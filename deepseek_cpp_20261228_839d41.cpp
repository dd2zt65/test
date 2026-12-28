// trainer.cpp - SCP:CB trainer v18 + fixes
//   v17 base + RVA pointer-chain persistence + AOB scanner + ptrscan + noclip
//   + fixed ProjectPoint (screenW for Y)
//   v18.1 fixes: RestOf helper (crash fix), tab-delimited .fav (space-in-module fix),
//     fav ptr (ptrscan->profile), esp handler restored, dllPath autodiscovery,
//     full missing command handlers + main() reconstructed.
//
// BUILD EXE:  cl /EHsc /O2 trainer.cpp /Fe:trainer.exe /link /MACHINE:X86
// BUILD DLL:  cl /EHsc /O2 /DBUILD_DLL /LD trainer.cpp /Fe:speedhack.dll /link /MACHINE:X86 winmm.lib

#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <tlhelp32.h>
#include <iostream>
#include <vector>
#include <string>
#include <cmath>
#include <thread>
#include <atomic>
#include <mutex>
#include <sstream>
#include <cstring>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <fstream>
#include <chrono>
#include <unordered_map>
#include <unordered_set>
#include <map>
#include <cwctype>
#include <cwchar>
#include <cfloat>
#include <limits>
#include <memory>
#undef min
#undef max

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif
static const float DEG2RAD = (float)(M_PI / 180.0);
static const float RAD2DEG = (float)(180.0 / M_PI);

#define SPEED_MAP_NAME L"Local\\SCPCBSpeed"
#define SPEED_MAP_SIZE 8

#ifdef BUILD_DLL
// ============================================================
//  DLL MODE - speedhack v18 (identical to v17)
// ============================================================
static HANDLE gMap = nullptr;
static void*  gMapPtr = nullptr;
static float* gSpeedPtr = nullptr;
static int*   gPatchPtr = nullptr;
static float  gSpeedLocal = 1.0f;
static CRITICAL_SECTION gCs;
static uint64_t gBaseRealMs = 0, gBaseFakeMs = 0;
static float    gLastSpeedMs = 1.0f;
typedef DWORD (WINAPI *TGT_t)(void);
typedef BOOL  (WINAPI *QPC_t)(LARGE_INTEGER*);
static TGT_t gRealTimeGetTime = nullptr;
static TGT_t gRealGetTickCount = nullptr;
static QPC_t gRealQPC = nullptr;
static LONGLONG gBaseQpc = 0, gBaseQpcFake = 0;
static float    gLastSpeedQpc = 1.0f;

static float ReadSpeed() {
    if (gSpeedPtr) { float s = *gSpeedPtr; if (s > 0.0f && s < 100.0f) return s; }
    return gSpeedLocal;
}
static DWORD GetCurrentMs() {
    LARGE_INTEGER c, f; QueryPerformanceCounter(&c); QueryPerformanceFrequency(&f);
    return (DWORD)((c.QuadPart * 1000) / f.QuadPart);
}
static DWORD ScaleMs(uint64_t real_ms) {
    float speed = ReadSpeed();
    if (gBaseRealMs == 0) {
        gBaseRealMs  = real_ms;
        gBaseFakeMs  = real_ms;
        gLastSpeedMs = speed;
        return (DWORD)real_ms;
    }
    if (speed != gLastSpeedMs) {
        uint64_t delta = real_ms - gBaseRealMs;
        gBaseFakeMs += (uint64_t)((double)delta * (double)gLastSpeedMs);
        gBaseRealMs  = real_ms;
        gLastSpeedMs = speed;
    }
    uint64_t delta = real_ms - gBaseRealMs;
    return (DWORD)(gBaseFakeMs + (uint64_t)((double)delta * (double)speed));
}
static DWORD WINAPI FakeTimeGetTime() {
    EnterCriticalSection(&gCs);
    DWORD v = ScaleMs((uint64_t)GetCurrentMs());
    LeaveCriticalSection(&gCs);
    return v;
}
static DWORD WINAPI FakeGetTickCount() {
    EnterCriticalSection(&gCs);
    DWORD v = ScaleMs((uint64_t)GetCurrentMs());
    LeaveCriticalSection(&gCs);
    return v;
}
static BOOL WINAPI FakeQPC(LARGE_INTEGER* lpCounter) {
    if (!gRealQPC) return FALSE;
    BOOL r = gRealQPC(lpCounter);
    if (!r || !lpCounter) return r;
    EnterCriticalSection(&gCs);
    LONGLONG val = lpCounter->QuadPart;
    float speed = ReadSpeed();
    if (gBaseQpc == 0) {
        gBaseQpc      = val;
        gBaseQpcFake  = val;
        gLastSpeedQpc = speed;
    } else if (speed != gLastSpeedQpc) {
        LONGLONG delta = val - gBaseQpc;
        gBaseQpcFake += (LONGLONG)((double)delta * (double)gLastSpeedQpc);
        gBaseQpc      = val;
        gLastSpeedQpc = speed;
    }
    LONGLONG delta = val - gBaseQpc;
    lpCounter->QuadPart = gBaseQpcFake + (LONGLONG)((double)delta * (double)speed);
    LeaveCriticalSection(&gCs);
    return r;
}
static bool PatchIATFor(HMODULE host, const char* dllName, const char* funcName, void* repl, void** orig) {
    BYTE* base = (BYTE*)host;
    IMAGE_DOS_HEADER* dos = (IMAGE_DOS_HEADER*)base;
    if (dos->e_magic != IMAGE_DOS_SIGNATURE) return false;
    IMAGE_NT_HEADERS* nt = (IMAGE_NT_HEADERS*)(base + dos->e_lfanew);
    if (nt->Signature != IMAGE_NT_SIGNATURE) return false;
    IMAGE_DATA_DIRECTORY* impDir = &nt->OptionalHeader.DataDirectory[IMAGE_DIRECTORY_ENTRY_IMPORT];
    if (!impDir->VirtualAddress) return false;
    bool patched = false;
    IMAGE_IMPORT_DESCRIPTOR* imp = (IMAGE_IMPORT_DESCRIPTOR*)(base + impDir->VirtualAddress);
    while (imp->Name) {
        const char* impDll = (const char*)(base + imp->Name);
        if (_stricmp(impDll, dllName) == 0) {
            IMAGE_THUNK_DATA* thunk = (IMAGE_THUNK_DATA*)(base + imp->OriginalFirstThunk);
            IMAGE_THUNK_DATA* firstThunk = (IMAGE_THUNK_DATA*)(base + imp->FirstThunk);
            if (!thunk) thunk = firstThunk;
            while (thunk->u1.AddressOfData) {
                if (!(thunk->u1.Ordinal & IMAGE_ORDINAL_FLAG)) {
                    IMAGE_IMPORT_BY_NAME* ibn = (IMAGE_IMPORT_BY_NAME*)(base + thunk->u1.AddressOfData);
                    if (strcmp((const char*)ibn->Name, funcName) == 0) {
                        if (orig && !*orig) *orig = (void*)firstThunk->u1.Function;
                        DWORD oldp;
                        if (VirtualProtect(&firstThunk->u1.Function, sizeof(void*), PAGE_READWRITE, &oldp)) {
                            firstThunk->u1.Function = (uintptr_t)repl;
                            VirtualProtect(&firstThunk->u1.Function, sizeof(void*), oldp, &oldp);
                            patched = true;
                        }
                    }
                }
                thunk++; firstThunk++;
            }
        }
        imp++;
    }
    return patched;
}
static DWORD WINAPI InitThread(LPVOID) {
    gMap = OpenFileMappingW(FILE_MAP_READ | FILE_MAP_WRITE, FALSE, SPEED_MAP_NAME);
    if (gMap) {
        gMapPtr = MapViewOfFile(gMap, FILE_MAP_ALL_ACCESS, 0, 0, SPEED_MAP_SIZE);
        if (gMapPtr) { gSpeedPtr = (float*)gMapPtr; gPatchPtr = (int*)((BYTE*)gMapPtr + 4); }
    }
    HMODULE host = GetModuleHandleW(nullptr);
    int status = 0;
    if (PatchIATFor(host, "winmm.dll", "timeGetTime", (void*)FakeTimeGetTime, (void**)&gRealTimeGetTime)) status |= 1;
    if (PatchIATFor(host, "kernel32.dll", "GetTickCount", (void*)FakeGetTickCount, (void**)&gRealGetTickCount)) status |= 4;
    if (PatchIATFor(host, "kernel32.dll", "QueryPerformanceCounter", (void*)FakeQPC, (void**)&gRealQPC)) status |= 8;
    if (gPatchPtr) *gPatchPtr = status;
    return 0;
}
BOOL APIENTRY DllMain(HMODULE hModule, DWORD reason, LPVOID) {
    if (reason == DLL_PROCESS_ATTACH) {
        InitializeCriticalSection(&gCs);
        DisableThreadLibraryCalls(hModule);
        CreateThread(nullptr, 0, InitThread, nullptr, 0, nullptr);
    } else if (reason == DLL_PROCESS_DETACH) {
        if (gMapPtr) { UnmapViewOfFile(gMapPtr); gMapPtr = nullptr; }
        if (gMap) { CloseHandle(gMap); gMap = nullptr; }
        DeleteCriticalSection(&gCs);
    }
    return TRUE;
}

#else
// ============================================================
//  EXE MODE - full trainer v18.1
// ============================================================
enum class VType { F32, F64, I32, U32, I64, U64, BOOL, BYTE, I16, U16 };

size_t TypeSize(VType t) {
    switch (t) {
    case VType::F32: return 4; case VType::F64: return 8;
    case VType::I32: return 4; case VType::U32: return 4;
    case VType::I64: return 8; case VType::U64: return 8;
    case VType::BOOL: return 1; case VType::BYTE: return 1;
    case VType::I16: return 2; case VType::U16: return 2;
    }
    return 4;
}
const char* TypeName(VType t) {
    switch (t) {
    case VType::F32: return "f32"; case VType::F64: return "f64";
    case VType::I32: return "i32"; case VType::U32: return "u32";
    case VType::I64: return "i64"; case VType::U64: return "u64";
    case VType::BOOL: return "bool"; case VType::BYTE: return "byte";
    case VType::I16: return "i16"; case VType::U16: return "u16";
    }
    return "?";
}
bool ParseType(const std::string& s, VType& out) {
    if (s == "f32") { out = VType::F32; return true; }
    if (s == "f64") { out = VType::F64; return true; }
    if (s == "i32") { out = VType::I32; return true; }
    if (s == "u32") { out = VType::U32; return true; }
    if (s == "i64") { out = VType::I64; return true; }
    if (s == "u64") { out = VType::U64; return true; }
    if (s == "bool") { out = VType::BOOL; return true; }
    if (s == "byte") { out = VType::BYTE; return true; }
    if (s == "i16") { out = VType::I16; return true; }
    if (s == "u16") { out = VType::U16; return true; }
    return false;
}
template<typename T> T BitsTo(uint64_t b) { T v; std::memcpy(&v, &b, sizeof(T)); return v; }
template<typename T> uint64_t ToBits(T v) { uint64_t b = 0; std::memcpy(&b, &v, sizeof(T)); return b; }

double AsDouble(VType t, uint64_t bits) {
    switch (t) {
    case VType::F32: return (double)BitsTo<float>(bits);
    case VType::F64: return BitsTo<double>(bits);
    case VType::I32: return (double)(int32_t)(uint32_t)bits;
    case VType::U32: return (double)(uint32_t)bits;
    case VType::I64: return (double)BitsTo<int64_t>(bits);
    case VType::U64: return (double)bits;
    case VType::BOOL: return (double)(bits & 0xFF);
    case VType::BYTE: return (double)(bits & 0xFF);
    case VType::I16: return (double)(int16_t)(uint16_t)bits;
    case VType::U16: return (double)(uint16_t)bits;
    }
    return 0;
}
int CompareBits(VType t, uint64_t a, uint64_t b) {
    switch (t) {
    case VType::F32: { float fa = BitsTo<float>(a), fb = BitsTo<float>(b); return fa < fb ? -1 : (fa > fb ? 1 : 0); }
    case VType::F64: { double da = BitsTo<double>(a), db = BitsTo<double>(b); return da < db ? -1 : (da > db ? 1 : 0); }
    case VType::I32: { int32_t ia = (int32_t)(uint32_t)a, ib = (int32_t)(uint32_t)b; return ia < ib ? -1 : (ia > ib ? 1 : 0); }
    case VType::U32: { uint32_t ua = (uint32_t)a, ub = (uint32_t)b; return ua < ub ? -1 : (ua > ub ? 1 : 0); }
    case VType::I64: { int64_t ia = BitsTo<int64_t>(a), ib = BitsTo<int64_t>(b); return ia < ib ? -1 : (ia > ib ? 1 : 0); }
    case VType::U64: return a < b ? -1 : (a > b ? 1 : 0);
    case VType::BOOL: case VType::BYTE: case VType::U16: {
        uint16_t ua = (uint16_t)a, ub = (uint16_t)b;
        return ua < ub ? -1 : (ua > ub ? 1 : 0);
    }
    case VType::I16: { int16_t ia = (int16_t)(uint16_t)a, ib = (int16_t)(uint16_t)b; return ia < ib ? -1 : (ia > ib ? 1 : 0); }
    }
    return 0;
}
bool IsChanged(VType t, uint64_t a, uint64_t b, double eps) {
    if (t == VType::F32) { float fa = BitsTo<float>(a), fb = BitsTo<float>(b); return std::fabs((double)fa - (double)fb) > eps; }
    if (t == VType::F64) { double da = BitsTo<double>(a), db = BitsTo<double>(b); return std::fabs(da - db) > eps; }
    if (t == VType::I32 || t == VType::U32 || t == VType::BOOL || t == VType::BYTE) return (uint32_t)a != (uint32_t)b;
    return a != b;
}

std::atomic<bool> gKeepZero{ true };
std::atomic<bool> gWritableOnly{ true };
std::atomic<bool> gModuleAuto{ true };
std::atomic<bool> gDryRun{ false };
std::atomic<bool> gRun{ true };
std::atomic<bool> gAlive{ true };

bool InRange(VType t, uint64_t bits, double lo, double hi) {
    if (t == VType::F32) {
        float f = BitsTo<float>(bits);
        int cls = std::fpclassify(f);
        if (cls == FP_NAN || cls == FP_INFINITE || cls == FP_SUBNORMAL) return false;
        if (!gKeepZero.load() && cls == FP_ZERO) return false;
        return (double)f >= lo && (double)f <= hi;
    }
    if (t == VType::F64) {
        double d = BitsTo<double>(bits);
        int cls = std::fpclassify(d);
        if (cls == FP_NAN || cls == FP_INFINITE || cls == FP_SUBNORMAL) return false;
        if (!gKeepZero.load() && cls == FP_ZERO) return false;
        return d >= lo && d <= hi;
    }
    if (!gKeepZero.load()) { if (AsDouble(t, bits) == 0.0) return false; }
    double v = AsDouble(t, bits);
    return v >= lo && v <= hi;
}
std::string FormatVal(VType t, uint64_t bits) {
    std::ostringstream os;
    switch (t) {
    case VType::F32: os << BitsTo<float>(bits); break;
    case VType::F64: os << BitsTo<double>(bits); break;
    case VType::I32: os << (int32_t)(uint32_t)bits; break;
    case VType::U32: os << (uint32_t)bits; break;
    case VType::I64: os << BitsTo<int64_t>(bits); break;
    case VType::U64: os << bits; break;
    case VType::BOOL: os << ((bits & 0xFF) ? "true" : "false"); break;
    case VType::BYTE: os << (int)(bits & 0xFF); break;
    case VType::I16: os << (int)(int16_t)(uint16_t)bits; break;
    case VType::U16: os << (int)(uint16_t)bits; break;
    }
    return os.str();
}
bool ParseVal(VType t, const std::string& s, uint64_t& bits) {
    try {
        switch (t) {
        case VType::F32: { size_t p = 0; float f = std::stof(s, &p); if (p != s.size()) return false; bits = ToBits(f); return true; }
        case VType::F64: { size_t p = 0; double d = std::stod(s, &p); if (p != s.size()) return false; bits = ToBits(d); return true; }
        case VType::I32: { size_t p = 0; long long v = std::stoll(s, &p); if (p != s.size()) return false; bits = (uint32_t)(int32_t)v; return true; }
        case VType::U32: { size_t p = 0; unsigned long long v = std::stoull(s, &p); if (p != s.size()) return false; bits = (uint32_t)v; return true; }
        case VType::I64: { size_t p = 0; long long v = std::stoll(s, &p); if (p != s.size()) return false; bits = (uint64_t)v; return true; }
        case VType::U64: { size_t p = 0; unsigned long long v = std::stoull(s, &p); if (p != s.size()) return false; bits = (uint64_t)v; return true; }
        case VType::BOOL: {
            if (s == "true" || s == "1" || s == "on") { bits = 1; return true; }
            if (s == "false" || s == "0" || s == "off") { bits = 0; return true; }
            return false;
        }
        case VType::BYTE: { size_t p = 0; unsigned long v = std::stoul(s, &p); if (p != s.size() || v > 255) return false; bits = v; return true; }
        case VType::I16: { size_t p = 0; long v = std::stol(s, &p); if (p != s.size() || v < -32768 || v > 32767) return false; bits = (uint16_t)(int16_t)v; return true; }
        case VType::U16: { size_t p = 0; unsigned long v = std::stoul(s, &p); if (p != s.size() || v > 65535) return false; bits = (uint16_t)v; return true; }
        }
    } catch (...) { return false; }
    return false;
}
void GetTypeBounds(VType t, double& lo, double& hi) {
    switch (t) {
    case VType::F32: lo = -(double)FLT_MAX; hi = (double)FLT_MAX; break;
    case VType::F64: lo = -DBL_MAX; hi = DBL_MAX; break;
    case VType::I32: lo = -2147483648.0; hi = 2147483647.0; break;
    case VType::U32: lo = 0.0; hi = 4294967295.0; break;
    case VType::I64: lo = -9223372036854775808.0; hi = 9223372036854775807.0; break;
    case VType::U64: lo = 0.0; hi = 18446744073709551615.0; break;
    case VType::BOOL: lo = 0.0; hi = 1.0; break;
    case VType::BYTE: lo = 0.0; hi = 255.0; break;
    case VType::I16: lo = -32768.0; hi = 32767.0; break;
    case VType::U16: lo = 0.0; hi = 65535.0; break;
    }
}

static std::string W2A(const std::wstring& w) {
    if (w.empty()) return "";
    int n = WideCharToMultiByte(CP_UTF8, 0, w.c_str(), -1, nullptr, 0, NULL, NULL);
    if (n <= 0) return "";
    std::string s((size_t)(n - 1), '\0');
    WideCharToMultiByte(CP_UTF8, 0, w.c_str(), -1, s.data(), n, NULL, NULL);
    return s;
}

// ============================================================
//  v18 POINTER CHAINS
// ============================================================
struct PointerChain {
    std::string modName;
    uint32_t baseRva = 0;
    std::vector<uint32_t> offsets;

    bool IsValid() const { return !modName.empty() && baseRva != 0; }

    std::string ToString() const {
        if (!IsValid()) return "raw";
        std::ostringstream os;
        os << modName << "|0x" << std::hex << baseRva << "|";
        for (uint32_t off : offsets) os << "0x" << off << "|";
        return os.str();
    }
};

uint32_t GetModuleBaseByName(DWORD pid, const std::string& modName);

struct Entry { uintptr_t addr; VType type; uint64_t bits; };
struct Frozen { uintptr_t addr; VType type; uint64_t bits; bool dead; int retries; PointerChain chain; };
struct Fav { std::string name; uintptr_t addr; VType type; uint64_t last_bits; bool stale; PointerChain chain; };
struct ModInfo { std::string name; uint32_t base; uint32_t size; };
struct SnapEntry { uintptr_t addr; VType type; uint64_t bits; };

struct EspTarget {
    std::string name;
    uintptr_t ptrAddr;
    uint32_t offX, offY, offZ;
    uint32_t offYaw;
    bool active;
};

struct RoomEspConfig {
    uintptr_t listHeadPtrAddr = 0;
    uint32_t offNext = 0x00;
    uint32_t offX = 0x0C;
    uint32_t offY = 0x10;
    uint32_t offZ = 0x14;
    uint32_t offTemplatePtr = 0;
    uint32_t offNameInTmpl = 0x0C;
    uint32_t maxRooms = 2000;
    bool active = false;
};
RoomEspConfig gRoomEsp;

struct DoorsConfig {
    uintptr_t headPtrAddr = 0;
    uint32_t offNext = 0x00;
    uint32_t offOpenState = 0;
    uint32_t offLocked = 0;
    uint32_t offKeyCard = 0;
    uint32_t offFastOpen = 0;
    uint32_t offTimer = 0;
    uint32_t maxDoors = 5000;
    bool haveOffs = false;
};
DoorsConfig gDoors;

struct ProcHandle {
    HANDLE h = nullptr; DWORD pid = 0; uint64_t ctime = 0;
    ~ProcHandle() { if (h) CloseHandle(h); }
    ProcHandle(HANDLE h_, DWORD p_, uint64_t c_) : h(h_), pid(p_), ctime(c_) {}
};

std::mutex gProcMtx; std::shared_ptr<ProcHandle> gProc;
std::mutex gResMtx; std::vector<Entry> gRes;
std::unordered_map<uintptr_t, std::string> gLabels;
std::mutex gFreezeMtx; std::vector<Frozen> gFreeze;
std::mutex gFavMtx; std::vector<Fav> gFavs;
std::mutex gSnapMtx; std::vector<SnapEntry> gSnap;
std::mutex gHistMtx; std::vector<std::string> gHistory;
std::mutex gAliasMtx; std::unordered_map<std::string, std::string> gAliases;
std::mutex gEspMtx; std::vector<EspTarget> gEspTargets;
std::atomic<bool> gEspEnabled{ false };
std::thread gEspThread;
uintptr_t gPlayerPtrAddr = 0;

uint32_t gPlayerOffX = 0x40;
uint32_t gPlayerOffY = 0x44;
uint32_t gPlayerOffZ = 0x48;
uint32_t gPlayerOffPitch = 0x4C;
uint32_t gPlayerOffYaw = 0x50;
uint32_t gPlayerOffRoll = 0x54;
float gEspFovDeg = 90.0f;
float gEspMaxDist = 3000.0f;

std::string gVer = "v18.1";
std::wstring gProcName = L"SCP - Containment Breach.exe";
VType gScanType = VType::F32;
std::string gScanModule;
uintptr_t gRegionBase = 0; size_t gRegionSize = 0;
float gEps = 1e-5f;
size_t gMaxHits = 2000000;
const size_t CHUNK = 1 << 20;

static const DWORD OPEN_RIGHTS =
    PROCESS_VM_READ | PROCESS_VM_WRITE | PROCESS_VM_OPERATION |
    PROCESS_QUERY_LIMITED_INFORMATION | SYNCHRONIZE;

struct HandleGuard {
    std::shared_ptr<ProcHandle> proc; HANDLE h; DWORD pid; uint64_t ctime;
    HandleGuard() {
        std::lock_guard<std::mutex> lk(gProcMtx);
        proc = gProc;
        if (proc) { h = proc->h; pid = proc->pid; ctime = proc->ctime; }
        else { h = nullptr; pid = 0; ctime = 0; }
    }
};

DWORD FindPid(const std::wstring& name) {
    HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
    if (snap == INVALID_HANDLE_VALUE) return 0;
    PROCESSENTRY32W pe; pe.dwSize = sizeof(pe);
    DWORD pid = 0;
    if (Process32FirstW(snap, &pe)) {
        do { if (_wcsicmp(pe.szExeFile, name.c_str()) == 0) { pid = pe.th32ProcessID; break; } } while (Process32NextW(snap, &pe));
    }
    CloseHandle(snap);
    return pid;
}
void ListScpProcs() {
    HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
    if (snap == INVALID_HANDLE_VALUE) return;
    PROCESSENTRY32W pe; pe.dwSize = sizeof(pe);
    std::wcout << L"processes matching 'scp':\n";
    if (Process32FirstW(snap, &pe)) {
        do {
            std::wstring n = pe.szExeFile; std::wstring low = n;
            for (auto& c : low) c = (wchar_t)towlower(c);
            if (low.find(L"scp") != std::wstring::npos)
                std::wcout << L"  pid=" << pe.th32ProcessID << L"  " << n << L"\n";
        } while (Process32NextW(snap, &pe));
    }
    CloseHandle(snap);
}
uint64_t GetProcCreateTime(HANDLE h) {
    if (!h) return 0;
    FILETIME c, e, k, u;
    if (!GetProcessTimes(h, &c, &e, &k, &u)) return 0;
    return ((uint64_t)c.dwHighDateTime << 32) | (uint64_t)c.dwLowDateTime;
}
std::vector<ModInfo> GetModules(DWORD pid) {
    std::vector<ModInfo> mods;
    HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPMODULE | TH32CS_SNAPMODULE32, pid);
    if (snap == INVALID_HANDLE_VALUE) return mods;
    MODULEENTRY32W me; me.dwSize = sizeof(me);
    if (Module32FirstW(snap, &me)) {
        do {
            ModInfo m; char buf[512];
            WideCharToMultiByte(CP_UTF8, 0, me.szModule, -1, buf, sizeof(buf), NULL, NULL);
            m.name = buf;
            m.base = (uint32_t)(uintptr_t)me.modBaseAddr;
            m.size = me.modBaseSize;
            mods.push_back(m);
        } while (Module32NextW(snap, &me));
    }
    CloseHandle(snap);
    return mods;
}
uint32_t GetModuleBaseByName(DWORD pid, const std::string& modName) {
    auto mods = GetModules(pid);
    for (const auto& m : mods) {
        if (_stricmp(m.name.c_str(), modName.c_str()) == 0) return m.base;
    }
    return 0;
}
bool CheckAliveOn(HANDLE h) {
    if (!h) { gAlive = false; return false; }
    DWORD w = WaitForSingleObject(h, 0);
    if (w == WAIT_OBJECT_0) { gAlive = false; return false; }
    if (w == WAIT_TIMEOUT) { gAlive = true; return true; }
    return gAlive.load();
}
bool ReadValOn(HANDLE h, uintptr_t addr, VType t, uint64_t& bits) {
    if (!h) return false;
    size_t n = TypeSize(t);
    uint64_t v = 0; SIZE_T rd = 0;
    if (!ReadProcessMemory(h, (void*)addr, &v, n, &rd) || rd != n) { CheckAliveOn(h); return false; }
    bits = v;
    return true;
}
bool WriteValOn(HANDLE h, uintptr_t addr, VType t, uint64_t bits) {
    if (!h) return false;
    if (gDryRun) return true;
    size_t n = TypeSize(t);
    SIZE_T wr = 0;
    if (!WriteProcessMemory(h, (void*)addr, &bits, n, &wr) || wr != n) { CheckAliveOn(h); return false; }
    return true;
}
bool ReadU32(HANDLE h, uintptr_t addr, uint32_t& out) {
    SIZE_T rd = 0; uint32_t v = 0;
    if (!ReadProcessMemory(h, (void*)addr, &v, 4, &rd) || rd != 4) return false;
    out = v; return true;
}
bool ReadF32(HANDLE h, uintptr_t addr, float& out) {
    SIZE_T rd = 0; float v = 0;
    if (!ReadProcessMemory(h, (void*)addr, &v, 4, &rd) || rd != 4) return false;
    out = v; return true;
}
bool IsWritableProtect(DWORD protect) {
    if (protect & (PAGE_GUARD | PAGE_NOACCESS)) return false;
    DWORD base = protect & 0xFF;
    return base == PAGE_READWRITE || base == PAGE_WRITECOPY ||
           base == PAGE_EXECUTE_READWRITE || base == PAGE_EXECUTE_WRITECOPY;
}
bool IsReadableProtect(DWORD protect) {
    if (protect & (PAGE_GUARD | PAGE_NOACCESS)) return false;
    DWORD base = protect & 0xFF;
    return base == PAGE_READONLY || base == PAGE_READWRITE ||
           base == PAGE_WRITECOPY || base == PAGE_EXECUTE_READ ||
           base == PAGE_EXECUTE_READWRITE || base == PAGE_EXECUTE_WRITECOPY;
}
bool IsWritableAddr(HANDLE h, uintptr_t addr) {
    if (!h) return false;
    MEMORY_BASIC_INFORMATION mbi;
    if (!VirtualQueryEx(h, (LPCVOID)addr, &mbi, sizeof(mbi))) return false;
    if (mbi.State != MEM_COMMIT) return false;
    return IsWritableProtect(mbi.Protect);
}

// ============================================================
//  v18 chain resolve / build
// ============================================================
uintptr_t ResolveChain(HANDLE h, DWORD pid, const PointerChain& pc, uintptr_t fallbackRaw = 0) {
    if (!pc.IsValid()) return fallbackRaw;
    uint32_t base = GetModuleBaseByName(pid, pc.modName);
    if (!base) return 0;

    uintptr_t cur = (uintptr_t)base + pc.baseRva;
    if (pc.offsets.empty()) return cur;

    uint32_t ptr = 0;
    if (!ReadU32(h, cur, ptr) || !ptr) return 0;

    for (size_t i = 0; i + 1 < pc.offsets.size(); ++i) {
        if (!ReadU32(h, (uintptr_t)ptr + pc.offsets[i], ptr) || !ptr) return 0;
    }
    return (uintptr_t)ptr + pc.offsets.back();
}

bool TryMakeStaticChain(DWORD pid, uintptr_t addr, PointerChain& outChain) {
    auto mods = GetModules(pid);
    for (const auto& m : mods) {
        if (addr >= m.base && addr < (uintptr_t)m.base + m.size) {
            outChain.modName = m.name;
            outChain.baseRva = (uint32_t)(addr - m.base);
            outChain.offsets.clear();
            return true;
        }
    }
    return false;
}

// ============================================================
//  v18 AOB scanner
// ============================================================
bool ParseAobPattern(const std::string& pat, std::vector<uint8_t>& outBytes, std::string& outMask) {
    outBytes.clear(); outMask.clear();
    std::istringstream ss(pat);
    std::string tok;
    while (ss >> tok) {
        if (tok == "?" || tok == "??") {
            outBytes.push_back(0);
            outMask.push_back('?');
        } else {
            if (tok.size() != 2) return false;
            try {
                outBytes.push_back((uint8_t)std::stoul(tok, nullptr, 16));
                outMask.push_back('x');
            } catch (...) { return false; }
        }
    }
    return !outBytes.empty();
}

std::vector<uintptr_t> ScanModuleAob(HANDLE h, DWORD pid, const std::string& modName, const std::string& pattern) {
    std::vector<uintptr_t> results;
    std::vector<uint8_t> pat;
    std::string mask;
    if (!ParseAobPattern(pattern, pat, mask)) return results;

    uint32_t base = 0, size = 0;
    for (const auto& m : GetModules(pid)) {
        if (_stricmp(m.name.c_str(), modName.c_str()) == 0) { base = m.base; size = m.size; break; }
    }
    if (!base || size < pat.size()) return results;

    std::vector<uint8_t> dump(size);
    SIZE_T rd = 0;
    if (!ReadProcessMemory(h, (void*)(uintptr_t)base, dump.data(), size, &rd) || rd < pat.size())
        return results;

    const size_t pLen = pat.size();
    const uint8_t* dPtr = dump.data();
    const uint8_t* pPtr = pat.data();

    for (size_t i = 0; i <= rd - pLen; ++i) {
        bool match = true;
        for (size_t j = 0; j < pLen; ++j) {
            if (mask[j] == 'x' && dPtr[i + j] != pPtr[j]) {
                match = false;
                break;
            }
        }
        if (match) results.push_back((uintptr_t)base + i);
    }
    return results;
}

void CmdAob(const std::string& args) {
    std::istringstream ss(args);
    int extractOff = -1;
    if (!(ss >> extractOff)) {
        std::cout << "usage: aob <extract_off|-1> <bytes...>\n";
        std::cout << "  ex: aob 1 A1 ?? ?? ?? ?? 85 C0\n";
        return;
    }
    std::string pat;
    std::getline(ss, pat);
    HandleGuard hg;
    if (!hg.h) { std::cout << "no process\n"; return; }

    std::string mod = gScanModule.empty() ? W2A(gProcName) : gScanModule;
    auto hits = ScanModuleAob(hg.h, hg.pid, mod, pat);
    uint32_t base = GetModuleBaseByName(hg.pid, mod);

    std::cout << "[aob] found " << hits.size() << " matches in " << mod << ":\n";
    for (size_t i = 0; i < std::min<size_t>(hits.size(), 20); ++i) {
        uintptr_t addr = hits[i];
        std::cout << "  [" << i << "] instr=0x" << std::hex << addr
                  << " (RVA 0x" << (addr - base) << ")";
        if (extractOff >= 0) {
            uint32_t ptrVal = 0;
            if (ReadU32(hg.h, addr + extractOff, ptrVal)) {
                std::cout << " -> target=0x" << ptrVal;
                if (ptrVal >= base) std::cout << " (RVA 0x" << (ptrVal - base) << ")";
            }
        }
        std::cout << std::dec << "\n";
    }
}

// ============================================================
//  v18 ptrscan
// ============================================================
struct PtrEntry { uint32_t addr; uint32_t val; };

void CmdPtrScan(const std::string& args) {
    std::istringstream ss(args);
    std::string addrStr;
    int maxDepth = 2;
    uint32_t maxOff = 0x200;
    if (!(ss >> addrStr)) {
        std::cout << "usage: ptrscan <target_hex_addr> [depth=2] [max_offset_hex=200]\n";
        return;
    }
    uintptr_t targetAddr = 0;
    try { targetAddr = std::stoull(addrStr, nullptr, 16); } catch (...) { std::cout << "bad addr\n"; return; }
    ss >> maxDepth;
    std::string offStr;
    if (ss >> offStr) { try { maxOff = (uint32_t)std::stoul(offStr, nullptr, 16); } catch (...) {} }

    HandleGuard hg;
    if (!hg.h) { std::cout << "no process\n"; return; }

    std::string exeName = W2A(gProcName);
    uint32_t exeBase = GetModuleBaseByName(hg.pid, exeName);
    uint32_t exeSize = 0;
    for (const auto& m : GetModules(hg.pid)) if (m.base == exeBase) exeSize = m.size;

    std::vector<PtrEntry> ptrMap;
    MEMORY_BASIC_INFORMATION mbi;
    uintptr_t cur = 0;
    std::vector<uint8_t> buf(1 << 20);

    while (cur < 0x7FFFFFFF && VirtualQueryEx(hg.h, (LPCVOID)cur, &mbi, sizeof(mbi))) {
        if (mbi.State == MEM_COMMIT && IsWritableProtect(mbi.Protect)) {
            uintptr_t base = (uintptr_t)mbi.BaseAddress;
            size_t total = mbi.RegionSize;
            for (size_t off = 0; off < total; off += buf.size()) {
                size_t want = std::min(buf.size(), total - off);
                SIZE_T rd = 0;
                if (ReadProcessMemory(hg.h, (void*)(base + off), buf.data(), want, &rd)) {
                    for (size_t i = 0; i + 4 <= rd; i += 4) {
                        uint32_t v = *(uint32_t*)(buf.data() + i);
                        if (v > 0x10000 && v < 0x7FFF0000 && (v % 4 == 0)) {
                            ptrMap.push_back({ (uint32_t)(base + off + i), v });
                        }
                    }
                }
            }
        }
        uintptr_t next = (uintptr_t)mbi.BaseAddress + mbi.RegionSize;
        if (next <= cur) break;
        cur = next;
    }

    std::cout << "[ptrscan] indexed " << ptrMap.size() << " pointers. Searching depth=" << maxDepth << "...\n";

    std::vector<uint32_t> currentOffsets;
    int foundCount = 0;

    auto dfs = [&](auto& self, uint32_t target, int depth) -> void {
        if (foundCount >= 50) return;
        for (const auto& pe : ptrMap) {
            if (pe.val <= target && (target - pe.val) <= maxOff) {
                uint32_t diff = target - pe.val;
                currentOffsets.push_back(diff);

                if (pe.addr >= exeBase && pe.addr < exeBase + exeSize) {
                    uint32_t rva = pe.addr - exeBase;
                    std::cout << "  [" << exeName << "|0x" << std::hex << rva << "|";
                    for (auto it = currentOffsets.rbegin(); it != currentOffsets.rend(); ++it) {
                        std::cout << "0x" << *it << "|";
                    }
                    std::cout << "]" << std::dec << "\n";
                    if (++foundCount >= 50) { currentOffsets.pop_back(); return; }
                } else if (depth < maxDepth) {
                    self(self, pe.addr, depth + 1);
                }
                currentOffsets.pop_back();
            }
        }
    };

    dfs(dfs, (uint32_t)targetAddr, 1);
    std::cout << "[ptrscan] done. total chains=" << foundCount << "\n";
}

void AutoSetModule() {
    if (!gModuleAuto || !gScanModule.empty()) return;
    HandleGuard hg;
    if (!hg.h) return;
    auto mods = GetModules(hg.pid);
    if (mods.empty()) return;
    std::wstring procLower = gProcName;
    for (auto& c : procLower) c = towlower(c);
    for (auto& m : mods) {
        std::wstring mname(m.name.begin(), m.name.end());
        for (auto& c : mname) c = towlower(c);
        if (mname == procLower) {
            gScanModule = m.name;
            std::cout << "[auto] module = " << gScanModule << "\n";
            return;
        }
    }
    gScanModule = mods[0].name;
    std::cout << "[auto] module = " << gScanModule << " (fallback)\n";
}

static void ForceHeapScope() {
    if (!gScanModule.empty()) {
        std::cout << "[scope] heap command -> module filter cleared (was "
                  << gScanModule << ")\n";
        gScanModule.clear();
        gModuleAuto = false;
    }
}
static void ForceExeScope() {
    gModuleAuto = true;
    gScanModule.clear();
    AutoSetModule();
}
void CmdScope(const std::string& args) {
    if (args == "heap")       { ForceHeapScope(); std::cout << "[scope] heap (whole address space)\n"; }
    else if (args == "exe")   { ForceExeScope(); std::cout << "[scope] exe (" << gScanModule << ")\n"; }
    else if (args == "auto")  { gScanModule.clear(); gModuleAuto = true; AutoSetModule(); }
    else if (args == "off")   { gScanModule.clear(); gModuleAuto = false; std::cout << "[scope] off (whole space)\n"; }
    else                      { std::cout << "usage: scope exe|heap|auto|off\n"; }
}

// ============================================================
// SPEEDHACK
// ============================================================
struct SpeedState {
    HANDLE map = nullptr; void* mapPtr = nullptr;
    float* ptr = nullptr; int* patchPtr = nullptr;
    bool injected = false; std::wstring dllPath;
    uint64_t dllBaseInTarget = 0;
    std::mutex mtx;
};
SpeedState gSpeed;

void SpeedInit(const std::wstring& dllPath) {
    gSpeed.dllPath = dllPath;
    gSpeed.map = CreateFileMappingW(INVALID_HANDLE_VALUE, nullptr, PAGE_READWRITE, 0, SPEED_MAP_SIZE, SPEED_MAP_NAME);
    if (gSpeed.map) {
        gSpeed.mapPtr = MapViewOfFile(gSpeed.map, FILE_MAP_ALL_ACCESS, 0, 0, SPEED_MAP_SIZE);
        if (gSpeed.mapPtr) {
            gSpeed.ptr = (float*)gSpeed.mapPtr;
            gSpeed.patchPtr = (int*)((BYTE*)gSpeed.mapPtr + 4);
            *gSpeed.ptr = 1.0f; *gSpeed.patchPtr = 0;
        }
    }
}
bool SpeedInject() {
    if (gSpeed.injected) return true;
    HandleGuard hg;
    if (!hg.h) { std::cout << "[speed] no process\n"; return false; }
    if (gSpeed.dllPath.empty()) { std::cout << "[speed] dll path not set\n"; return false; }
    if (GetFileAttributesW(gSpeed.dllPath.c_str()) == INVALID_FILE_ATTRIBUTES) {
        std::cout << "[speed] dll not found\n"; return false;
    }
    size_t len = (gSpeed.dllPath.size() + 1) * sizeof(wchar_t);
    void* remote = VirtualAllocEx(hg.h, nullptr, len, MEM_COMMIT, PAGE_READWRITE);
    if (!remote) { std::cout << "[speed] alloc fail\n"; return false; }
    WriteProcessMemory(hg.h, remote, gSpeed.dllPath.c_str(), len, nullptr);
    FARPROC loadLib = GetProcAddress(GetModuleHandleW(L"kernel32.dll"), "LoadLibraryW");
    if (!loadLib) { VirtualFreeEx(hg.h, remote, 0, MEM_RELEASE); return false; }
    HANDLE th = CreateRemoteThread(hg.h, nullptr, 0, (LPTHREAD_START_ROUTINE)loadLib, remote, 0, nullptr);
    if (!th) { VirtualFreeEx(hg.h, remote, 0, MEM_RELEASE); return false; }
    WaitForSingleObject(th, 5000);
    DWORD exitCode = 0; GetExitCodeThread(th, &exitCode);
    CloseHandle(th);
    VirtualFreeEx(hg.h, remote, 0, MEM_RELEASE);
    if (exitCode == 0) { std::cout << "[speed] LoadLibrary failed\n"; return false; }
    gSpeed.injected = true;
    gSpeed.dllBaseInTarget = exitCode;
    std::this_thread::sleep_for(std::chrono::milliseconds(200));
    std::cout << "[speed] dll injected at 0x" << std::hex << exitCode << std::dec << "\n";
    return true;
}
void SpeedSet(float mult) {
    if (mult <= 0.0f || mult > 50.0f) { std::cout << "[speed] invalid mult (0.01..50)\n"; return; }
    std::lock_guard<std::mutex> lk(gSpeed.mtx);
    if (!SpeedInject()) return;
    if (gSpeed.ptr) { *gSpeed.ptr = mult; std::cout << "[speed] " << mult << "x\n"; }
}
void SpeedOff() {
    std::lock_guard<std::mutex> lk(gSpeed.mtx);
    if (gSpeed.ptr) { *gSpeed.ptr = 1.0f; std::cout << "[speed] off\n"; }
}
void SpeedStatus() {
    std::lock_guard<std::mutex> lk(gSpeed.mtx);
    std::cout << "injected=" << (gSpeed.injected ? "yes" : "no");
    if (gSpeed.injected) std::cout << " base=0x" << std::hex << gSpeed.dllBaseInTarget << std::dec;
    if (gSpeed.ptr) std::cout << " mult=" << *gSpeed.ptr;
    if (gSpeed.patchPtr) {
        int st = *gSpeed.patchPtr;
        std::cout << " patch=" << st << " (";
        if (st & 1) std::cout << "timeGetTime ";
        if (st & 4) std::cout << "GetTickCount ";
        if (st & 8) std::cout << "QPC ";
        if (st == 0) std::cout << "none";
        std::cout << ")";
    }
    std::cout << "\n";
}

// ============================================================
// ESP OVERLAY
// ============================================================
struct Vec3 { float x, y, z; };
struct Mat3 { float m[3][3]; };

Mat3 RotX(float a) { float c = cosf(a), s = sinf(a); Mat3 r = {{{1,0,0},{0,c,-s},{0,s,c}}}; return r; }
Mat3 RotY(float a) { float c = cosf(a), s = sinf(a); Mat3 r = {{{c,0,s},{0,1,0},{-s,0,c}}}; return r; }
Mat3 RotZ(float a) { float c = cosf(a), s = sinf(a); Mat3 r = {{{c,-s,0},{s,c,0},{0,0,1}}}; return r; }
Mat3 Mul3(Mat3 a, Mat3 b) {
    Mat3 r;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            r.m[i][j] = a.m[i][0]*b.m[0][j] + a.m[i][1]*b.m[1][j] + a.m[i][2]*b.m[2][j];
    return r;
}
Vec3 MulVec3(Mat3 m, Vec3 v) {
    return {
        m.m[0][0]*v.x + m.m[0][1]*v.y + m.m[0][2]*v.z,
        m.m[1][0]*v.x + m.m[1][1]*v.y + m.m[1][2]*v.z,
        m.m[2][0]*v.x + m.m[2][1]*v.y + m.m[2][2]*v.z
    };
}

struct CamFrame {
    Vec3 pos;
    Mat3 inv;
    float twoTanHalfFov;
    bool valid;
};
CamFrame MakeCamFrame(float px, float py, float pz, float pitchDeg, float yawDeg, float rollDeg, float fovDeg) {
    CamFrame f;
    f.pos = { px, py, pz };
    float p = pitchDeg * DEG2RAD;
    float y = yawDeg * DEG2RAD;
    float r = rollDeg * DEG2RAD;
    Mat3 inv = Mul3(RotZ(-r), Mul3(RotX(-p), RotY(-y)));
    f.inv = inv;
    f.twoTanHalfFov = 2.0f * tanf(fovDeg * 0.5f * DEG2RAD);
    f.valid = true;
    return f;
}
bool ProjectPointFixed(const CamFrame& cf, float wx, float wy, float wz,
                       int screenW, int screenH, float& outSx, float& outSy, float& outDepth) {
    Vec3 d = { wx - cf.pos.x, wy - cf.pos.y, wz - cf.pos.z };
    Vec3 l = MulVec3(cf.inv, d);
    if (l.z <= 0.01f) return false;
    float denom = l.z * cf.twoTanHalfFov;
    if (denom <= 1e-6f) return false;
    outSx = screenW * 0.5f + (l.x * screenW) / denom;
    outSy = screenH * 0.5f - (l.y * screenW) / denom;
    outDepth = l.z;
    return true;
}

struct EspState { HWND overlay = nullptr; bool running = false; };
EspState gEspState;

static bool ReadBlitzString(HANDLE h, uintptr_t strPtr, std::string& out, size_t maxLen = 64) {
    if (!strPtr) return false;
    uint32_t len = 0;
    if (!ReadU32(h, strPtr, len)) return false;
    if (len == 0 || len > maxLen) return false;
    std::vector<char> buf(len + 1, 0);
    SIZE_T rd = 0;
    if (!ReadProcessMemory(h, (void*)(strPtr + 4), buf.data(), len, &rd) || rd != len) return false;
    out.assign(buf.data(), len);
    for (auto& c : out) if ((unsigned char)c < 0x20 || c == 0x7F) c = '?';
    return true;
}

static void DrawEspLineFrame(HDC dc, int sx, int sy, int boxSize, const char* label, COLORREF col) {
    HPEN pen = CreatePen(PS_SOLID, 1, col);
    HPEN oldPen = (HPEN)SelectObject(dc, pen);
    HBRUSH oldBrush = (HBRUSH)SelectObject(dc, GetStockObject(NULL_BRUSH));
    Rectangle(dc, sx - boxSize/2, sy - boxSize/2, sx + boxSize/2, sy + boxSize/2);
    SelectObject(dc, oldPen);
    SelectObject(dc, oldBrush);
    DeleteObject(pen);
    if (label && *label) TextOutA(dc, sx + boxSize/2 + 4, sy - 10, label, (int)strlen(label));
}

void EspOverlayLoop() {
    HWND gameWnd = FindWindowW(nullptr, L"SCP - Containment Breach");
    if (!gameWnd) gameWnd = FindWindowW(nullptr, L"SCP: Containment Breach");
    if (!gameWnd) { std::cout << "[esp] game window not found\n"; gEspEnabled = false; return; }

    RECT rc;
    GetClientRect(gameWnd, &rc);
    POINT pt = { 0, 0 };
    ClientToScreen(gameWnd, &pt);
    int w = rc.right - rc.left;
    int h = rc.bottom - rc.top;
    if (w <= 0 || h <= 0) { std::cout << "[esp] bad client rect\n"; gEspEnabled = false; return; }

    gEspState.overlay = CreateWindowExW(
        WS_EX_LAYERED | WS_EX_TRANSPARENT | WS_EX_TOPMOST,
        L"STATIC", L"", WS_POPUP,
        pt.x, pt.y, w, h, nullptr, nullptr, GetModuleHandleW(nullptr), nullptr);
    if (!gEspState.overlay) { std::cout << "[esp] overlay create failed\n"; gEspEnabled = false; return; }
    ShowWindow(gEspState.overlay, SW_SHOW);
    SetLayeredWindowAttributes(gEspState.overlay, RGB(0, 0, 0), 0, LWA_COLORKEY);

    HDC overlayDC = GetDC(gEspState.overlay);
    if (!overlayDC) { std::cout << "[esp] GetDC failed\n"; DestroyWindow(gEspState.overlay); gEspState.overlay = nullptr; gEspEnabled = false; return; }
    HDC memDC = CreateCompatibleDC(overlayDC);
    HBITMAP bmp = CreateCompatibleBitmap(overlayDC, w, h);
    SelectObject(memDC, bmp);
    HFONT font = CreateFontW(14, 0, 0, 0, FW_NORMAL, FALSE, FALSE, FALSE,
        DEFAULT_CHARSET, OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS,
        DEFAULT_QUALITY, DEFAULT_PITCH, L"Consolas");
    SelectObject(memDC, font);
    SetBkMode(memDC, TRANSPARENT);
    SetTextColor(memDC, RGB(255, 0, 0));

    std::cout << "[esp] overlay running (" << w << "x" << h << ") fov=" << gEspFovDeg << " deg\n";
    gEspState.running = true;

    while (gEspEnabled && gRun) {
        RECT grc;
        if (GetClientRect(gameWnd, &grc)) {
            POINT gpt = { 0, 0 };
            ClientToScreen(gameWnd, &gpt);
            int gw = grc.right - grc.left, gh = grc.bottom - grc.top;
            if (gw != w || gh != h || gpt.x != pt.x || gpt.y != pt.y) {
                w = gw; h = gh; pt.x = gpt.x; pt.y = gpt.y;
                SetWindowPos(gEspState.overlay, HWND_TOPMOST, pt.x, pt.y, w, h, SWP_NOACTIVATE);
                DeleteObject(bmp);
                bmp = CreateCompatibleBitmap(overlayDC, w, h);
                SelectObject(memDC, bmp);
                SelectObject(memDC, font);
                SetBkMode(memDC, TRANSPARENT);
                SetTextColor(memDC, RGB(255, 0, 0));
            }
        }

        HBRUSH black = CreateSolidBrush(RGB(0, 0, 0));
        RECT fullRect = { 0, 0, w, h };
        FillRect(memDC, &fullRect, black);
        DeleteObject(black);

        HandleGuard hg;
        if (hg.h && gPlayerPtrAddr) {
            uint32_t playerPtr = 0;
            if (ReadU32(hg.h, gPlayerPtrAddr, playerPtr) && playerPtr) {
                float px = 0, py = 0, pz = 0;
                float pp = 0, pyaw = 0, pr = 0;
                bool okP = ReadF32(hg.h, playerPtr + gPlayerOffX, px)
                        && ReadF32(hg.h, playerPtr + gPlayerOffY, py)
                        && ReadF32(hg.h, playerPtr + gPlayerOffZ, pz);
                ReadF32(hg.h, playerPtr + gPlayerOffPitch, pp);
                ReadF32(hg.h, playerPtr + gPlayerOffYaw, pyaw);
                ReadF32(hg.h, playerPtr + gPlayerOffRoll, pr);
                if (okP) {
                    CamFrame cf = MakeCamFrame(px, py, pz, pp, pyaw, pr, gEspFovDeg);

                    std::lock_guard<std::mutex> lk(gEspMtx);
                    for (auto& t : gEspTargets) {
                        if (!t.active) continue;
                        uint32_t entPtr = 0;
                        if (!ReadU32(hg.h, t.ptrAddr, entPtr) || !entPtr) continue;
                        float ex = 0, ey = 0, ez = 0;
                        if (!ReadF32(hg.h, entPtr + t.offX, ex)) continue;
                        if (!ReadF32(hg.h, entPtr + t.offY, ey)) continue;
                        if (!ReadF32(hg.h, entPtr + t.offZ, ez)) continue;
                        float dx = ex - px, dy = ey - py, dz = ez - pz;
                        float dist = sqrtf(dx*dx + dy*dy + dz*dz);
                        if (dist < 0.5f || dist > gEspMaxDist) continue;
                        float sx, sy, depth;
                        if (!ProjectPointFixed(cf, ex, ey, ez, w, h, sx, sy, depth)) continue;
                        int boxSize = (int)(60.0f / (depth + 0.1f) * 40.0f);
                        if (boxSize < 8) boxSize = 8;
                        if (boxSize > 220) boxSize = 220;
                        char label[256];
                        snprintf(label, sizeof(label), "%s %.0fm", t.name.c_str(), dist);
                        DrawEspLineFrame(memDC, (int)sx, (int)sy, boxSize, label, RGB(255, 0, 0));
                    }

                    if (gRoomEsp.active && gRoomEsp.listHeadPtrAddr) {
                        uint32_t head = 0;
                        if (ReadU32(hg.h, gRoomEsp.listHeadPtrAddr, head) && head) {
                            uint32_t cur = head;
                            uint32_t count = 0;
                            std::unordered_map<uint32_t, int> visited;
                            while (cur && count < gRoomEsp.maxRooms) {
                                if (visited[cur]++) break;
                                float rx = 0, ry = 0, rz = 0;
                                bool ok = ReadF32(hg.h, cur + gRoomEsp.offX, rx)
                                       && ReadF32(hg.h, cur + gRoomEsp.offY, ry)
                                       && ReadF32(hg.h, cur + gRoomEsp.offZ, rz);
                                if (ok) {
                                    float dx = rx - px, dy = ry - py, dz = rz - pz;
                                    float dist = sqrtf(dx*dx + dy*dy + dz*dz);
                                    if (dist <= gEspMaxDist) {
                                        float sx, sy, depth;
                                        if (ProjectPointFixed(cf, rx, ry, rz, w, h, sx, sy, depth)) {
                                            std::string rname = "room";
                                            if (gRoomEsp.offTemplatePtr) {
                                                uint32_t tpl = 0;
                                                if (ReadU32(hg.h, cur + gRoomEsp.offTemplatePtr, tpl) && tpl) {
                                                    std::string tmp;
                                                    if (ReadBlitzString(hg.h, tpl + gRoomEsp.offNameInTmpl, tmp)) rname = tmp;
                                                }
                                            }
                                            int boxSize = (int)(60.0f / (depth + 0.1f) * 40.0f);
                                            if (boxSize < 6) boxSize = 6;
                                            if (boxSize > 260) boxSize = 260;
                                            char label[256];
                                            snprintf(label, sizeof(label), "%s %.0fm", rname.c_str(), dist);
                                            DrawEspLineFrame(memDC, (int)sx, (int)sy, boxSize, label, RGB(255, 80, 40));
                                        }
                                    }
                                }
                                uint32_t next = 0;
                                if (!ReadU32(hg.h, cur + gRoomEsp.offNext, next)) break;
                                cur = next;
                                count++;
                            }
                        }
                    }
                }
            }
        }

        BitBlt(overlayDC, 0, 0, w, h, memDC, 0, 0, SRCCOPY);
        Sleep(16);
    }

    if (gEspState.overlay) {
        if (overlayDC) { ReleaseDC(gEspState.overlay, overlayDC); overlayDC = nullptr; }
        DestroyWindow(gEspState.overlay);
        gEspState.overlay = nullptr;
    }
    if (font)  { DeleteObject(font);  font = nullptr; }
    if (bmp)   { DeleteObject(bmp);   bmp = nullptr; }
    if (memDC) { DeleteDC(memDC);     memDC = nullptr; }
    gEspState.running = false;
    std::cout << "[esp] overlay stopped\n";
}

// ============================================================
//  v18 NOCLIP
// ============================================================
std::atomic<bool> gNoclip{ false };
float gNoclipSpeed = 0.08f;

void NoclipLoop() {
    while (gRun) {
        if (gNoclip && gAlive && gPlayerPtrAddr) {
            HandleGuard hg;
            uint32_t playerPtr = 0;
            if (hg.h && ReadU32(hg.h, gPlayerPtrAddr, playerPtr) && playerPtr) {
                float x = 0, y = 0, z = 0, pitch = 0, yaw = 0;
                if (ReadF32(hg.h, playerPtr + gPlayerOffX, x) &&
                    ReadF32(hg.h, playerPtr + gPlayerOffY, y) &&
                    ReadF32(hg.h, playerPtr + gPlayerOffZ, z)) {

                    ReadF32(hg.h, playerPtr + gPlayerOffPitch, pitch);
                    ReadF32(hg.h, playerPtr + gPlayerOffYaw, yaw);

                    float rYaw = yaw * DEG2RAD;
                    float rPitch = pitch * DEG2RAD;

                    float fwdX = -sinf(rYaw) * cosf(rPitch);
                    float fwdY = -sinf(rPitch);
                    float fwdZ =  cosf(rYaw) * cosf(rPitch);

                    float rightX = cosf(rYaw);
                    float rightZ = sinf(rYaw);

                    float spd = gNoclipSpeed;
                    if (GetAsyncKeyState(VK_SHIFT) & 0x8000) spd *= 4.0f;

                    if (GetAsyncKeyState('W') & 0x8000) { x += fwdX * spd; y += fwdY * spd; z += fwdZ * spd; }
                    if (GetAsyncKeyState('S') & 0x8000) { x -= fwdX * spd; y -= fwdY * spd; z -= fwdZ * spd; }
                    if (GetAsyncKeyState('D') & 0x8000) { x += rightX * spd; z += rightZ * spd; }
                    if (GetAsyncKeyState('A') & 0x8000) { x -= rightX * spd; z -= rightZ * spd; }
                    if (GetAsyncKeyState(VK_SPACE) & 0x8000)   { y += spd; }
                    if (GetAsyncKeyState(VK_CONTROL) & 0x8000) { y -= spd; }

                    if (!gDryRun) {
                        WriteProcessMemory(hg.h, (void*)(playerPtr + gPlayerOffX), &x, 4, nullptr);
                        WriteProcessMemory(hg.h, (void*)(playerPtr + gPlayerOffY), &y, 4, nullptr);
                        WriteProcessMemory(hg.h, (void*)(playerPtr + gPlayerOffZ), &z, 4, nullptr);
                    }
                }
            }
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(10));
    }
}

// ============================================================
// reattach / freeze loop (chain-aware)
// ============================================================
bool Reattach() {
    DWORD newPid = FindPid(gProcName);
    if (!newPid) return false;
    DWORD oldPid = 0; uint64_t oldCtime = 0;
    { std::lock_guard<std::mutex> lk(gProcMtx); if (gProc) { oldPid = gProc->pid; oldCtime = gProc->ctime; } }
    HANDLE h = OpenProcess(OPEN_RIGHTS, FALSE, newPid);
    if (!h) return false;
    uint64_t newCtime = GetProcCreateTime(h);
    if (!newCtime) { CloseHandle(h); return false; }
    bool changed = (newPid != oldPid) || (newCtime != oldCtime);
    { std::lock_guard<std::mutex> lk(gProcMtx); gProc = std::make_shared<ProcHandle>(h, newPid, newCtime); }
    gAlive = true;
    if (changed) {
        std::cout << "[reattach] new pid=" << newPid << " ctime=0x" << std::hex << newCtime << std::dec << "\n";
        { std::lock_guard<std::mutex> lk(gResMtx); gRes.clear(); gLabels.clear(); }
        { std::lock_guard<std::mutex> lk(gFreezeMtx); for (auto& f : gFreeze) {
            if (!f.chain.IsValid()) f.dead = true;
        } }
        { std::lock_guard<std::mutex> lk(gFavMtx); for (auto& fv : gFavs) fv.stale = true; }
        { std::lock_guard<std::mutex> lk(gSpeed.mtx); gSpeed.injected = false; }
        { std::lock_guard<std::mutex> lk(gEspMtx); gEspTargets.clear(); }
        gPlayerPtrAddr = 0;
        gRoomEsp.active = false;
        gScanModule.clear();
        gModuleAuto = true;
        AutoSetModule();
    }
    return true;
}

void FreezeLoop() {
    auto last_reattach = std::chrono::steady_clock::now() - std::chrono::seconds(10);
    while (gRun) {
        if (!gAlive) {
            auto now = std::chrono::steady_clock::now();
            if (std::chrono::duration_cast<std::chrono::seconds>(now - last_reattach).count() >= 5) {
                last_reattach = now; Reattach();
            }
            std::this_thread::sleep_for(std::chrono::milliseconds(100));
            continue;
        }
        std::vector<size_t> indices;
        { std::lock_guard<std::mutex> lk(gFreezeMtx);
          for (size_t i = 0; i < gFreeze.size(); i++) if (!gFreeze[i].dead) indices.push_back(i); }
        for (size_t idx : indices) {
            uintptr_t addr = 0; VType type = VType::F32; uint64_t bits = 0; bool ok = false;
            PointerChain chain;
            { std::lock_guard<std::mutex> lk(gFreezeMtx);
              if (idx < gFreeze.size() && !gFreeze[idx].dead) {
                  addr = gFreeze[idx].addr; type = gFreeze[idx].type;
                  bits = gFreeze[idx].bits; chain = gFreeze[idx].chain; ok = true;
              } }
            if (!ok) continue;
            bool wrote = false;
            { HandleGuard hg; if (hg.h) {
                uintptr_t target = addr;
                if (chain.IsValid()) {
                    uintptr_t resolved = ResolveChain(hg.h, hg.pid, chain, addr);
                    if (resolved) target = resolved;
                }
                wrote = WriteValOn(hg.h, target, type, bits);
            } }
            { std::lock_guard<std::mutex> lk(gFreezeMtx);
              if (idx < gFreeze.size()) {
                  if (wrote) gFreeze[idx].retries = 0;
                  else if (++gFreeze[idx].retries >= 3) gFreeze[idx].dead = true;
              } }
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(15));
    }
}

// ============================================================
// SCANNER
// ============================================================
struct ScanCtx { unsigned char carry[7] = { 0 }; size_t carry_len = 0; std::vector<unsigned char> eff; };

void ProcessChunk(ScanCtx& ctx, uintptr_t base, const unsigned char* data, size_t len,
                  VType t, double lo, double hi, size_t stride, bool unaligned, bool& capped) {
    size_t esize = TypeSize(t);
    size_t eff_len = ctx.carry_len + len;
    ctx.eff.resize(eff_len);
    if (ctx.carry_len) std::memcpy(ctx.eff.data(), ctx.carry, ctx.carry_len);
    std::memcpy(ctx.eff.data() + ctx.carry_len, data, len);
    uintptr_t eff_base = base - ctx.carry_len;
    if (eff_len >= esize) {
        size_t limit = eff_len - esize + 1;
        size_t start = unaligned ? 0 : ((esize - (eff_base & (esize - 1))) & (esize - 1));
        for (size_t i = start; i < limit; i += stride) {
            uint64_t bits = 0;
            std::memcpy(&bits, ctx.eff.data() + i, esize);
            if (!InRange(t, bits, lo, hi)) continue;
            if (gMaxHits == 0) { capped = true; break; }
            gRes.push_back({ eff_base + i, t, bits });
            if (gRes.size() >= gMaxHits) { capped = true; break; }
        }
    }
    size_t want_carry = esize - 1;
    if (eff_len >= want_carry) {
        std::memcpy(ctx.carry, ctx.eff.data() + eff_len - want_carry, want_carry);
        ctx.carry_len = want_carry;
    } else {
        std::memcpy(ctx.carry, ctx.eff.data(), eff_len);
        ctx.carry_len = eff_len;
    }
}

bool GetScanBounds(uintptr_t& start, uintptr_t& end) {
    HandleGuard hg;
    if (!hg.h) return false;
    if (!gScanModule.empty()) {
        auto mods = GetModules(hg.pid);
        for (auto& m : mods) {
            if (_stricmp(m.name.c_str(), gScanModule.c_str()) == 0) { start = m.base; end = m.base + m.size; return true; }
        }
        std::cout << "[scan] module not found: " << gScanModule << "\n";
        return false;
    }
    if (gRegionBase && gRegionSize) { start = gRegionBase; end = gRegionBase + gRegionSize; return true; }
    start = 0; end = (uintptr_t)UINTPTR_MAX;
    return true;
}

void FirstScan(double lo, double hi, bool unaligned, VType t) {
    if (!gAlive) { std::cout << "[first] process dead\n"; return; }
    if (!std::isfinite(lo) || !std::isfinite(hi) || lo > hi) { std::cout << "[first] invalid range\n"; return; }
    HandleGuard hg;
    if (!hg.h) { std::cout << "[first] no process\n"; return; }
    uintptr_t scan_start = 0, scan_end = 0;
    if (!GetScanBounds(scan_start, scan_end)) return;

    std::cout << "[first] type=" << TypeName(t) << " range=" << lo << ".." << hi
              << " module=" << (gScanModule.empty() ? "<all>" : gScanModule)
              << " wr=" << (gWritableOnly ? "on" : "off")
              << " kz=" << (gKeepZero ? "on" : "off") << "\n";

    std::lock_guard<std::mutex> lk(gResMtx);
    gRes.clear(); gLabels.clear(); gScanType = t;

    uintptr_t addr = scan_start;
    MEMORY_BASIC_INFORMATION mbi;
    size_t regions = 0, read_fail = 0, partial = 0;
    std::vector<unsigned char> buf(CHUNK);
    size_t stride = unaligned ? 1 : TypeSize(t);
    bool capped = false;
    auto last_progress = std::chrono::steady_clock::now();

    while (addr < scan_end && VirtualQueryEx(hg.h, (LPCVOID)addr, &mbi, sizeof(mbi))) {
        bool useRegion = gWritableOnly ? IsWritableProtect(mbi.Protect) : IsReadableProtect(mbi.Protect);
        if (mbi.State == MEM_COMMIT && useRegion) {
            uintptr_t base = (uintptr_t)mbi.BaseAddress;
            size_t total = mbi.RegionSize;
            if (base + total > scan_end) total = scan_end - base;
            size_t off = 0;
            regions++;
            auto now = std::chrono::steady_clock::now();
            if (std::chrono::duration_cast<std::chrono::milliseconds>(now - last_progress).count() >= 500) {
                std::cout << "  ... regions=" << regions << " hits=" << gRes.size() << "\n" << std::flush;
                last_progress = now;
            }
            ScanCtx ctx;
            while (off < total && !capped) {
                size_t want = std::min(CHUNK, total - off);
                SIZE_T rd = 0;
                BOOL ok = ReadProcessMemory(hg.h, (void*)(base + off), buf.data(), want, &rd);
                if (ok && rd == want) {
                    ProcessChunk(ctx, base + off, buf.data(), rd, t, lo, hi, stride, unaligned, capped);
                    off += rd;
                } else if (rd > 0) {
                    partial++;
                    ProcessChunk(ctx, base + off, buf.data(), rd, t, lo, hi, stride, unaligned, capped);
                    off += rd;
                } else {
                    read_fail++;
                    size_t page = 0;
                    const size_t PAGE = 4096;
                    while (page < want && !capped) {
                        size_t psize = std::min(PAGE, want - page);
                        SIZE_T prd = 0;
                        BOOL pok = ReadProcessMemory(hg.h, (void*)(base + off + page), buf.data(), psize, &prd);
                        if (pok && prd > 0) {
                            ProcessChunk(ctx, base + off + page, buf.data(), prd, t, lo, hi, stride, unaligned, capped);
                            page += prd;
                        } else { ctx.carry_len = 0; page += psize; }
                    }
                    off += want;
                }
            }
        }
        uintptr_t next = (uintptr_t)mbi.BaseAddress + mbi.RegionSize;
        if (next <= addr) break;
        addr = next;
        if (capped) break;
    }

    size_t zeros = 0;
    if (t == VType::F32) { for (auto& e : gRes) if (BitsTo<float>(e.bits) == 0.0f) zeros++; }
    else if (t == VType::F64) { for (auto& e : gRes) if (BitsTo<double>(e.bits) == 0.0) zeros++; }

    std::cout << "[first] regions=" << regions << " read_fail=" << read_fail
              << " partial=" << partial << " hits=" << gRes.size()
              << " stride=" << stride << (capped ? " [CAPPED]" : "") << "\n";

    if (capped) std::cout << "  WARNING: maxhits=" << gMaxHits << " reached\n";
    if (!gRes.empty() && zeros > gRes.size() / 2)
        std::cout << "  " << zeros << "/" << gRes.size() << " hits are 0.0 — try 'keepzero off'\n";
    if (gRes.empty()) {
        if (!gScanModule.empty()) std::cout << "  TIP: 0 hits in module. Try 'scope heap' / 'scope off'\n";
        else std::cout << "  TIP: no hits. Try 'wrscan off' or different range/type\n";
    }
}

enum class Mode { INC, DEC, CHG, UNCH, EXACT, UNSTABLE };

bool KeepForMode(VType t, Mode m, uint64_t old_bits, uint64_t new_bits, double eps, uint64_t exact_bits) {
    switch (m) {
    case Mode::INC: return CompareBits(t, new_bits, old_bits) > 0 && IsChanged(t, old_bits, new_bits, eps);
    case Mode::DEC: return CompareBits(t, new_bits, old_bits) < 0 && IsChanged(t, old_bits, new_bits, eps);
    case Mode::CHG: return IsChanged(t, old_bits, new_bits, eps);
    case Mode::UNCH: return !IsChanged(t, old_bits, new_bits, eps);
    case Mode::EXACT: return new_bits == exact_bits;
    case Mode::UNSTABLE: return false;
    }
    return false;
}

void NextScan(Mode m, uint64_t exact_bits = 0) {
    std::vector<Entry> snapshot;
    { std::lock_guard<std::mutex> lk(gResMtx); snapshot = gRes; }
    if (snapshot.empty()) { std::cout << "[scan] nothing to filter\n"; return; }
    HandleGuard hg;
    if (!hg.h) { gAlive = false; std::cout << "[scan] process dead\n"; return; }

    auto t0 = std::chrono::steady_clock::now();
    std::vector<Entry> keep;
    keep.reserve(snapshot.size());

    std::unordered_map<uint32_t, std::vector<size_t>> by_page;
    by_page.reserve(snapshot.size() / 4 + 16);
    for (size_t i = 0; i < snapshot.size(); i++)
        by_page[(uint32_t)(snapshot[i].addr & ~0xFFFULL)].push_back(i);

    std::vector<uint8_t> pagebuf(0x1000);
    size_t pages_ok = 0, pages_fail = 0;

    if (m == Mode::UNSTABLE) {
        for (auto& kv : by_page) {
            uint32_t page = kv.first;
            auto& indices = kv.second;
            SIZE_T rd1 = 0;
            if (!ReadProcessMemory(hg.h, (void*)(uintptr_t)page, pagebuf.data(), 0x1000, &rd1) || rd1 == 0) {
                pages_fail++; continue;
            }
            std::vector<uint64_t> firsts(indices.size(), 0);
            for (size_t k = 0; k < indices.size(); k++) {
                auto& e = snapshot[indices[k]];
                uint32_t off = (uint32_t)(e.addr & 0xFFF);
                size_t es = TypeSize(e.type);
                if (off + es > rd1) continue;
                std::memcpy(&firsts[k], pagebuf.data() + off, es);
            }
            SIZE_T rd2 = 0;
            if (!ReadProcessMemory(hg.h, (void*)(uintptr_t)page, pagebuf.data(), 0x1000, &rd2) || rd2 == 0) {
                pages_fail++; continue;
            }
            pages_ok++;
            for (size_t k = 0; k < indices.size(); k++) {
                auto& e = snapshot[indices[k]];
                uint32_t off = (uint32_t)(e.addr & 0xFFF);
                size_t es = TypeSize(e.type);
                if (off + es > rd2) continue;
                uint64_t second = 0;
                std::memcpy(&second, pagebuf.data() + off, es);
                if (IsChanged(e.type, firsts[k], second, gEps)) keep.push_back({ e.addr, e.type, second });
            }
        }
    } else {
        for (auto& kv : by_page) {
            uint32_t page = kv.first;
            auto& indices = kv.second;
            SIZE_T rd = 0;
            if (!ReadProcessMemory(hg.h, (void*)(uintptr_t)page, pagebuf.data(), 0x1000, &rd) || rd == 0) {
                pages_fail++;
                for (size_t idx : indices) {
                    auto& e = snapshot[idx];
                    uint64_t cur;
                    if (!ReadValOn(hg.h, e.addr, e.type, cur)) continue;
                    if (KeepForMode(e.type, m, e.bits, cur, gEps, exact_bits))
                        keep.push_back({ e.addr, e.type, cur });
                }
                continue;
            }
            pages_ok++;
            for (size_t idx : indices) {
                auto& e = snapshot[idx];
                uint32_t off = (uint32_t)(e.addr & 0xFFF);
                size_t es = TypeSize(e.type);
                if (off + es > rd) continue;
                uint64_t cur = 0;
                std::memcpy(&cur, pagebuf.data() + off, es);
                if (KeepForMode(e.type, m, e.bits, cur, gEps, exact_bits))
                    keep.push_back({ e.addr, e.type, cur });
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
    size_t before = snapshot.size(), after = keep.size();
    { std::lock_guard<std::mutex> lk(gResMtx); gRes = std::move(keep); }
    std::cout << "[scan] hits=" << before << " -> " << after
              << " pages=" << pages_ok << "/" << (pages_ok + pages_fail)
              << " " << ms << "ms\n";
}

// ============================================================
// SAVE / LOAD
// ============================================================
void Save(const std::string& path) {
    std::ofstream f(path);
    if (!f) { std::cout << "save fail\n"; return; }
    DWORD pid; uint64_t ctime;
    { HandleGuard hg; pid = hg.pid; ctime = hg.ctime; }
    if (!ctime) { std::cout << "save fail: no ctime\n"; return; }
    std::lock_guard<std::mutex> lk(gResMtx);
    f << "#pid=" << pid << " #ctime=" << std::hex << ctime << std::dec
      << " #ver=" << gVer << " #type=" << TypeName(gScanType)
      << " #count=" << gRes.size() << "\n";
    for (auto& e : gRes) {
        f << std::hex << e.addr << " " << e.bits << std::dec;
        auto it = gLabels.find(e.addr);
        if (it != gLabels.end()) f << " " << it->second;
        f << "\n";
    }
    f.flush();
    if (!f.good()) { std::cout << "save fail (write)\n"; return; }
    std::cout << "saved " << gRes.size() << " entries -> " << path << "\n";
}

void Load(const std::string& path) {
    std::ifstream f(path);
    if (!f) { std::cout << "load fail\n"; return; }
    std::string line;
    if (!std::getline(f, line)) { std::cout << "load fail (empty)\n"; return; }
    DWORD saved_pid = 0; uint64_t saved_ctime = 0; size_t expected_count = 0;
    std::string saved_ver, saved_type_str;
    { std::istringstream ms(line); std::string tok;
      while (ms >> tok) {
          if (tok.rfind("#pid=", 0) == 0) { try { saved_pid = (DWORD)std::stoul(tok.substr(5)); } catch (...) {} }
          else if (tok.rfind("#ctime=", 0) == 0) { try { saved_ctime = std::stoull(tok.substr(7), nullptr, 16); } catch (...) {} }
          else if (tok.rfind("#ver=", 0) == 0) saved_ver = tok.substr(5);
          else if (tok.rfind("#type=", 0) == 0) saved_type_str = tok.substr(6);
          else if (tok.rfind("#count=", 0) == 0) { try { expected_count = std::stoul(tok.substr(7)); } catch (...) {} }
      } }
    DWORD cur_pid; uint64_t cur_ctime;
    { HandleGuard hg; cur_pid = hg.pid; cur_ctime = hg.ctime; }
    if (saved_pid && saved_pid != cur_pid) std::cout << "[load] warn: pid mismatch\n";
    if (saved_ctime && saved_ctime != cur_ctime) std::cout << "[load] warn: ctime mismatch\n";
    VType scanType = gScanType;
    if (!saved_type_str.empty() && !ParseType(saved_type_str, scanType)) { std::cout << "[load] unknown type\n"; return; }
    std::vector<Entry> entries;
    std::unordered_map<uintptr_t, std::string> labels;
    size_t readCount = 0, validCount = 0, invalidCount = 0;
    HandleGuard hg;
    while (std::getline(f, line)) {
        if (line.empty()) continue;
        std::istringstream es(line);
        uintptr_t addr; uint64_t bits;
        if (!(es >> std::hex >> addr >> bits)) continue;
        uint64_t cur = 0;
        if (hg.h && ReadValOn(hg.h, addr, scanType, cur)) { entries.push_back({ addr, scanType, cur }); validCount++; }
        else { entries.push_back({ addr, scanType, bits }); invalidCount++; }
        std::string lbl; std::getline(es, lbl);
        size_t p0 = lbl.find_first_not_of(" \t");
        if (p0 != std::string::npos) {
            lbl = lbl.substr(p0); size_t e0 = lbl.find_last_not_of(" \t");
            if (e0 != std::string::npos) lbl = lbl.substr(0, e0 + 1);
            labels[addr] = lbl;
        }
        readCount++;
    }
    if (expected_count && readCount != expected_count)
        std::cout << "[load] warn: expected " << expected_count << " got " << readCount << "\n";
    { std::lock_guard<std::mutex> lk(gResMtx); gRes = std::move(entries); gLabels = std::move(labels); gScanType = scanType; }
    if (!saved_ver.empty()) gVer = saved_ver;
    std::cout << "loaded " << gRes.size() << " (" << validCount << " valid, " << invalidCount << " unreadable)\n";
}

// ============================================================
// PROFILES v18 — chain format (tab-delimited)
// ============================================================
static std::wstring ProfileDir() {
    wchar_t buf[MAX_PATH];
    GetModuleFileNameW(nullptr, buf, MAX_PATH);
    std::wstring p(buf);
    size_t slash = p.find_last_of(L"\\/");
    return (slash == std::wstring::npos) ? L"." : p.substr(0, slash);
}
static std::wstring ProfilePath(const std::string& name) {
    std::wstring wname(name.begin(), name.end());
    return ProfileDir() + L"\\" + wname + L".fav";
}

static PointerChain ParseChainField(const std::string& s) {
    PointerChain pc;
    if (s == "raw" || s.empty()) return pc;
    std::istringstream ss(s);
    std::string part;
    int idx = 0;
    while (std::getline(ss, part, '|')) {
        if (part.empty()) continue;
        if (idx == 0) { pc.modName = part; }
        else if (idx == 1) { try { pc.baseRva = (uint32_t)std::stoul(part, nullptr, 16); } catch (...) {} }
        else { try { pc.offsets.push_back((uint32_t)std::stoul(part, nullptr, 16)); } catch (...) {} }
        idx++;
    }
    return pc;
}

void ProfileSave(const std::string& name) {
    if (name.empty()) { std::cout << "usage: profile save <name>\n"; return; }
    std::wstring path = ProfilePath(name);
    std::ofstream f(path, std::ios::binary);
    if (!f) { std::cout << "profile save fail: " << W2A(path) << "\n"; return; }
    std::vector<Fav> favs;
    { std::lock_guard<std::mutex> lk(gFavMtx); favs = gFavs; }
    f << "SCPCBPROF v18\n";
    f << "#count=" << favs.size() << " #ver=" << gVer << "\n";
    for (auto& fv : favs) {
        std::string chainStr = fv.chain.IsValid() ? fv.chain.ToString() : std::string("raw");
        f << fv.name << "\t" << TypeName(fv.type) << "\t" << fv.last_bits << "\t"
          << chainStr << "\t" << std::hex << fv.addr << std::dec << "\n";
    }
    f.flush();
    if (!f.good()) { std::cout << "profile save fail (write)\n"; return; }
    std::cout << "profile saved " << favs.size() << " favs -> " << W2A(path) << "\n";
}

void ProfileLoad(const std::string& name) {
    if (name.empty()) { std::cout << "usage: profile load <name>\n"; return; }
    std::wstring path = ProfilePath(name);
    std::ifstream f(path, std::ios::binary);
    if (!f) { std::cout << "profile load fail: " << W2A(path) << "\n"; return; }
    std::string hdr; std::getline(f, hdr);
    if (hdr.find("SCPCBPROF") == std::string::npos) { std::cout << "bad profile header\n"; return; }
    std::string line; std::getline(f, line);

    std::vector<Fav> favs;
    HandleGuard hg;
    while (std::getline(f, line)) {
        if (line.empty()) continue;
        std::vector<std::string> cols;
        std::istringstream ls(line);
        std::string col;
        while (std::getline(ls, col, '\t')) cols.push_back(col);
        if (cols.size() < 4) continue;

        VType t;
        if (!ParseType(cols[1], t)) continue;

        Fav fv;
        fv.name = cols[0];
        fv.type = t;
        try { fv.last_bits = std::stoull(cols[2]); } catch (...) { continue; }
        fv.stale = false;
        fv.chain = ParseChainField(cols[3]);

        uintptr_t resolved = 0;
        if (fv.chain.IsValid() && hg.h) {
            resolved = ResolveChain(hg.h, hg.pid, fv.chain, 0);
            if (!resolved) fv.stale = true;
        } else if (cols.size() >= 5) {
            try { resolved = std::stoull(cols[4], nullptr, 16); } catch (...) {}
        }
        fv.addr = resolved;
        favs.push_back(fv);
    }
    { std::lock_guard<std::mutex> lk(gFavMtx); gFavs = std::move(favs); }
    std::cout << "profile loaded " << gFavs.size() << " favs from " << W2A(path) << "\n";
    for (auto& fv : gFavs) {
        std::cout << "  " << fv.name
                  << " chain=" << (fv.chain.IsValid() ? fv.chain.ToString() : "raw")
                  << " resolved=0x" << std::hex << fv.addr << std::dec
                  << (fv.stale ? " [STALE]" : "") << "\n";
    }
    std::cout << "  - use 'fav freeze <name>' to arm each, or 'godmode preset freeze'\n";
}

void ProfileList() {
    std::wstring pat = ProfileDir() + L"\\*.fav";
    WIN32_FIND_DATAW fd;
    HANDLE fh = FindFirstFileW(pat.c_str(), &fd);
    if (fh == INVALID_HANDLE_VALUE) { std::cout << "no profiles\n"; return; }
    do {
        std::wstring nm = fd.cFileName;
        size_t dot = nm.find_last_of(L'.');
        if (dot != std::wstring::npos) nm = nm.substr(0, dot);
        std::cout << "  " << W2A(nm) << "\n";
    } while (FindNextFileW(fh, &fd));
    FindClose(fh);
}
void ProfileDel(const std::string& name) {
    if (name.empty()) return;
    std::wstring path = ProfilePath(name);
    if (DeleteFileW(path.c_str())) std::cout << "deleted " << name << "\n";
    else std::cout << "delete fail\n";
}

// ============================================================
// safe rest-of-stream helper (fixes tellg()==-1 crash)
// ============================================================
static std::string RestOf(std::istringstream& ss) {
    std::string rest;
    std::getline(ss, rest);
    size_t p = rest.find_first_not_of(" \t");
    return (p == std::string::npos) ? "" : rest.substr(p);
}

// ============================================================
// FAV handlers
// ============================================================
void CmdFav(const std::string& args) {
    std::istringstream ss(args);
    std::string sub; ss >> sub;

    if (sub == "add") {
        std::string name; int idx = -1;
        if (!(ss >> name >> idx)) { std::cout << "usage: fav add <name> <result_index>\n"; return; }
        std::lock_guard<std::mutex> lk(gResMtx);
        if (idx < 0 || (size_t)idx >= gRes.size()) { std::cout << "bad index\n"; return; }
        Entry e = gRes[idx];
        Fav fv; fv.name = name; fv.addr = e.addr; fv.type = e.type;
        fv.last_bits = e.bits; fv.stale = false;
        PointerChain chain;
        HandleGuard hg;
        if (hg.h && TryMakeStaticChain(hg.pid, e.addr, chain)) {
            fv.chain = chain;
            std::cout << "  " << name << " chain=" << chain.ToString() << "\n";
        } else {
            std::cout << "  " << name << " raw=0x" << std::hex << e.addr << std::dec
                      << " (no static chain — will not survive restart; use ptrscan)\n";
        }
        { std::lock_guard<std::mutex> lk2(gFavMtx); gFavs.push_back(fv); }
        return;
    }
    if (sub == "ptr") {
        std::string name, typStr, valStr;
        if (!(ss >> name >> typStr >> valStr)) {
            std::cout << "usage: fav ptr <name> <type> <val> <mod|0xrva|0xoff1|...>\n";
            return;
        }
        VType t;
        if (!ParseType(typStr, t)) { std::cout << "bad type\n"; return; }
        uint64_t bits = 0;
        if (!ParseVal(t, valStr, bits)) { std::cout << "bad val\n"; return; }
        std::string chainStr = RestOf(ss);
        if (!chainStr.empty() && chainStr.front() == '[') chainStr.erase(0, 1);
        if (!chainStr.empty() && chainStr.back()  == ']') chainStr.pop_back();

        PointerChain pc = ParseChainField(chainStr);
        if (!pc.IsValid()) { std::cout << "invalid chain format\n"; return; }

        uintptr_t resolved = 0;
        HandleGuard hg;
        if (hg.h) resolved = ResolveChain(hg.h, hg.pid, pc, 0);

        Fav fv{ name, resolved, t, bits, (resolved == 0), pc };
        { std::lock_guard<std::mutex> lk(gFavMtx); gFavs.push_back(fv); }
        std::cout << "added ptr fav " << name << " -> " << pc.ToString()
                  << " (resolved=0x" << std::hex << resolved << std::dec << ")\n";
        return;
    }
    if (sub == "list") {
        std::lock_guard<std::mutex> lk(gFavMtx);
        for (size_t i = 0; i < gFavs.size(); i++) {
            auto& fv = gFavs[i];
            std::cout << "  [" << i << "] " << fv.name << " " << TypeName(fv.type)
                      << " chain=" << (fv.chain.IsValid() ? fv.chain.ToString() : "raw")
                      << " resolved=0x" << std::hex << fv.addr << std::dec
                      << (fv.stale ? " [STALE]" : "") << "\n";
        }
        return;
    }
    if (sub == "freeze") {
        std::string name; ss >> name;
        std::lock_guard<std::mutex> lk(gFavMtx);
        for (auto& fv : gFavs) {
            if (fv.name == name) {
                uint64_t bits = fv.last_bits;
                std::lock_guard<std::mutex> lk2(gFreezeMtx);
                gFreeze.push_back({ fv.addr, fv.type, bits, false, 0, fv.chain });
                std::cout << "armed " << name << " = " << FormatVal(fv.type, bits) << "\n";
                return;
            }
        }
        std::cout << "no such fav\n";
        return;
    }
    std::cout << "usage: fav add <name> <idx> | fav ptr <name> <type> <val> <chain> | fav list | fav freeze <name>\n";
}

// ============================================================
// v17 cheats (unchanged, arm via chain-aware fav)
// ============================================================
static void ArmNamed(const char* favName, VType wantType, uint64_t bits, bool& armed) {
    std::vector<Fav> favs;
    { std::lock_guard<std::mutex> lk(gFavMtx); favs = gFavs; }
    Fav* fv = nullptr;
    for (auto& f : favs) if (f.name == favName) { fv = &f; break; }
    if (!fv) { std::cout << "  missing fav: " << favName << "\n"; return; }
    bool dup = false;
    { std::lock_guard<std::mutex> lk(gFreezeMtx);
      for (auto& z : gFreeze) if (z.addr == fv->addr && z.type == fv->type) {
          z.bits = bits; z.dead = false; z.chain = fv->chain; dup = true; break;
      }
      if (!dup) gFreeze.push_back({ fv->addr, fv->type, bits, false, 0, fv->chain });
    }
    std::cout << "  armed " << favName << " @ 0x" << std::hex << fv->addr << std::dec
              << " = " << FormatVal(wantType, bits) << "\n";
    armed = true;
}

void CmdFullBright(const std::string& args) {
    ForceExeScope();
    std::istringstream ss(args); std::string sub; ss >> sub;
    if (sub == "arm") {
        bool ok = false;
        ArmNamed("fognear",   VType::F32, ToBits<float>(200.0f), ok);
        ArmNamed("fogfar",    VType::F32, ToBits<float>(250.0f), ok);
        ArmNamed("lightvol",  VType::F32, ToBits<float>(2.5f),   ok);
        ArmNamed("blurvol",   VType::F32, ToBits<float>(0.0f),   ok);
        std::cout << "[fullbright] done. missing favs above need calibration.\n";
        return;
    }
    std::cout << "===========================================================\n";
    std::cout << "  FULLBRIGHT / NOFOG (exe scope)\n";
    std::cout << "===========================================================\n";
    std::cout << "Four globals: CameraFogNear#, CameraFogFar#, LightVolume#, BlurVolume#\n";
    std::cout << "  Near 200 / Far 250 -> kill fog + UpdateRooms cull\n";
    std::cout << "  LightVolume=2.5 -> light HCZ/tunnels/pocket\n";
    std::cout << "  BlurVolume=0 -> no blur/427/939\n\n";
    std::cout << "Workflow: first f32 <lo> <hi> -> F3 tweak -> chg -> list 20 ->\n";
    std::cout << "  read 0 -> warp 0 <target> -> fav add <name> <i>\n";
    std::cout << "After all 4: profile save default -> fullbright arm\n";
    std::cout << "===========================================================\n";
}

void CmdInfBattery(const std::string& args) {
    ForceHeapScope();
    std::istringstream ss(args); std::string sub; ss >> sub;
    if (sub == "arm") {
        bool ok = false;
        ArmNamed("battery", VType::F32, ToBits<float>(100.0f), ok);
        std::cout << "[infbattery] done.\n";
        return;
    }
    std::cout << "  INFBATTERY: it\\state# f32 0..100, freeze 100.0f\n";
    std::cout << "  NOTE: exclude scp427 from your fav list (same field name).\n";
    std::cout << "  Workflow: first f32 50 100 -> drain -> dec -> unch -> list 30\n";
    std::cout << "  -> read 0 -> warp 0 100 -> fav add battery <i>\n";
    std::cout << "  -> profile save default -> infbattery arm\n";
}

void CmdDoorsOffs(const std::string& args) {
    std::istringstream ss(args);
    std::string a, b, c, d, e, f;
    if (!(ss >> a >> b >> c >> d)) {
        std::cout << "usage: doors offs <next> <openstate> <locked> <keycard> [fastopen] [timer]\n";
        return;
    }
    try {
        gDoors.offNext      = (uint32_t)std::stoul(a, nullptr, 16);
        gDoors.offOpenState = (uint32_t)std::stoul(b, nullptr, 16);
        gDoors.offLocked    = (uint32_t)std::stoul(c, nullptr, 16);
        gDoors.offKeyCard   = (uint32_t)std::stoul(d, nullptr, 16);
        if (ss >> e) gDoors.offFastOpen = (uint32_t)std::stoul(e, nullptr, 16);
        if (ss >> f) gDoors.offTimer    = (uint32_t)std::stoul(f, nullptr, 16);
        gDoors.haveOffs = true;
        std::cout << "[doors] offs: next=0x" << std::hex << gDoors.offNext
                  << " openstate=0x" << gDoors.offOpenState
                  << " locked=0x" << gDoors.offLocked
                  << " keycard=0x" << gDoors.offKeyCard
                  << " fastopen=0x" << gDoors.offFastOpen
                  << " timer=0x" << gDoors.offTimer << std::dec << "\n";
    } catch (...) { std::cout << "bad offsets\n"; }
}

void CmdDoorsList(const std::string& args) {
    std::istringstream ss(args);
    std::string a;
    if (!(ss >> a)) { std::cout << "usage: doors list <head_ptr_addr>\n"; return; }
    uintptr_t headAddr;
    try { headAddr = std::stoull(a, nullptr, 16); } catch (...) { std::cout << "bad addr\n"; return; }
    HandleGuard hg;
    if (!hg.h) { std::cout << "no process\n"; return; }
    uint32_t head = 0;
    if (!ReadU32(hg.h, headAddr, head) || !head) { std::cout << "[doors] head ptr null\n"; return; }
    uint32_t cur = head;
    uint32_t count = 0;
    std::unordered_set<uint32_t> visited;
    while (cur && count < gDoors.maxDoors) {
        if (!visited.insert(cur).second) break;
        std::cout << "  [" << count << "] 0x" << std::hex << cur << std::dec;
        if (gDoors.haveOffs) {
            float os = 0; int32_t lk = 0, kc = 0;
            ReadF32(hg.h, cur + gDoors.offOpenState, os);
            ReadProcessMemory(hg.h, (void*)(cur + gDoors.offLocked), &lk, 4, nullptr);
            ReadProcessMemory(hg.h, (void*)(cur + gDoors.offKeyCard), &kc, 4, nullptr);
            std::cout << "  os=" << os << " lk=" << lk << " kc=" << kc;
        }
        std::cout << "\n";
        uint32_t next = 0;
        if (!ReadU32(hg.h, cur + gDoors.offNext, next)) break;
        cur = next;
        count++;
    }
    std::cout << "[doors] total " << count << "\n";
}

void CmdDoorsOpenAll(const std::string& args, bool unlockOnly) {
    std::istringstream ss(args);
    std::string a;
    if (!(ss >> a)) {
        std::cout << "usage: doors " << (unlockOnly ? "unlockall" : "openall") << " <head_ptr_addr>\n";
        return;
    }
    uintptr_t headAddr;
    try { headAddr = std::stoull(a, nullptr, 16); } catch (...) { std::cout << "bad addr\n"; return; }
    gDoors.headPtrAddr = headAddr;
    if (!gDoors.haveOffs) { std::cout << "[doors] run 'doors offs ...' first\n"; return; }
    HandleGuard hg;
    if (!hg.h) { std::cout << "no process\n"; return; }
    uint32_t head = 0;
    if (!ReadU32(hg.h, headAddr, head) || !head) { std::cout << "[doors] head ptr null\n"; return; }
    uint32_t cur = head;
    uint32_t count = 0, wrote = 0, fail = 0;
    std::unordered_set<uint32_t> visited;
    while (cur && count < gDoors.maxDoors) {
        if (!visited.insert(cur).second) break;
        if (!unlockOnly) {
            float one = 1.0f;
            if (gDryRun) { wrote++; }
            else if (WriteProcessMemory(hg.h, (void*)(cur + gDoors.offOpenState), &one, 4, nullptr)) wrote++;
            else fail++;
        }
        {
            int32_t z = 0;
            if (gDryRun) wrote++;
            else if (WriteProcessMemory(hg.h, (void*)(cur + gDoors.offLocked), &z, 4, nullptr)) wrote++;
            else fail++;
            if (gDryRun) wrote++;
            else if (WriteProcessMemory(hg.h, (void*)(cur + gDoors.offKeyCard), &z, 4, nullptr)) wrote++;
            else fail++;
        }
        uint32_t next = 0;
        if (!ReadU32(hg.h, cur + gDoors.offNext, next)) break;
        cur = next;
        count++;
    }
    std::cout << "[doors] " << (unlockOnly ? "unlockall" : "openall")
              << " walked=" << count << " writes=" << wrote
              << " fail=" << fail << (gDryRun ? " (dryrun)" : "") << "\n";
}

void CmdDoors(const std::string& args) {
    ForceHeapScope();
    std::istringstream ss(args); std::string sub; ss >> sub;
    if (sub == "offs")      { CmdDoorsOffs(RestOf(ss)); return; }
    if (sub == "list")      { CmdDoorsList(RestOf(ss)); return; }
    if (sub == "openall")   { CmdDoorsOpenAll(RestOf(ss), false); return; }
    if (sub == "unlockall") { CmdDoorsOpenAll(RestOf(ss), true);  return; }
    std::cout << "DOORS: offs <next> <os> <lk> <kc> [fast] [timer] | list <head> | openall <head> | unlockall <head>\n";
}

void CmdGodMode() {
    ForceExeScope();
    std::cout << "  GODMODE 6-var (exe scope)\n";
    std::cout << "  Freeze cadence 15-20ms: godmode i32=1, injuries=0, bloodloss=0,\n";
    std::cout << "  infect=0, sanity=0, stamina=100.\n";
    std::cout << "  F3 marks UsedConsole=true — calibrate with F3, run clean after.\n";
    std::cout << "  After labelling all 6: profile save default -> godmode preset load default\n";
}

void CmdGodModePreset(const std::string& args) {
    ForceExeScope();
    std::istringstream ss(args); std::string sub; ss >> sub;

    static const char* want[] = { "godmode", "injuries", "bloodloss", "infect", "sanity", "stamina" };

    auto arm_all = [&]() {
        HandleGuard hg;
        if (!hg.h) { std::cout << "[godmode] no process\n"; return; }
        std::vector<Fav> favs;
        { std::lock_guard<std::mutex> lk(gFavMtx); favs = gFavs; }
        int armed = 0, missing = 0;
        for (auto& w : want) {
            Fav* fv = nullptr;
            for (auto& f : favs) if (f.name == w) { fv = &f; break; }
            if (!fv) { std::cout << "  missing fav: " << w << "\n"; missing++; continue; }
            uint64_t bits = 0;
            std::string nm = w;
            if (nm == "godmode")       bits = ToBits<uint32_t>(1);
            else if (nm == "stamina")  bits = ToBits<float>(100.0f);
            else                       bits = ToBits<float>(0.0f);
            bool dup = false;
            { std::lock_guard<std::mutex> lk(gFreezeMtx);
              for (auto& z : gFreeze) if (z.addr == fv->addr && z.type == fv->type) {
                  z.bits = bits; z.dead = false; z.chain = fv->chain; dup = true; break;
              }
              if (!dup) gFreeze.push_back({ fv->addr, fv->type, bits, false, 0, fv->chain });
            }
            std::cout << "  armed " << nm << " @ 0x" << std::hex << fv->addr << std::dec
                      << " = " << FormatVal(fv->type, bits) << "\n";
            armed++;
        }
        std::cout << "[godmode] armed=" << armed << " missing=" << missing << "\n";
    };

    if (sub == "save") { std::string pname; ss >> pname; ProfileSave(pname); }
    else if (sub == "load") { std::string pname; ss >> pname; ProfileLoad(pname); arm_all(); }
    else if (sub == "freeze" || sub.empty()) { arm_all(); }
    else std::cout << "usage: godmode preset [freeze] | save <name> | load <name>\n";
}

void CmdStamina() {
    ForceExeScope();
    std::cout << "STAMINA (exe): StaminaEffect# f32 1.0/0.5, Stamina# f32 100->0\n";
    std::cout << "  first f32 90 100 -> sprint -> dec -> rest -> inc\n";
    std::cout << "  -> list 20 -> read 0 -> warp 0 100 -> fav add stamina <i>\n";
}
void CmdScan427() {
    ForceHeapScope();
    std::cout << "SCP-427 Timer f32 counts up. 4200=1min refresh, 21000=swelling,\n";
    std::cout << "  29400=7min death. Freeze 0.0 for infinite safe wear.\n";
    std::cout << "  first f32 0 50000 -> wear open -> inc -> close -> unch\n";
    std::cout << "  -> list 30 -> read 0 -> warp 0 0 -> fav add scp427 <i>\n";
}
void CmdScan008() {
    ForceHeapScope();
    std::cout << "SCP-008 Infect# f32 0..1, +0.00002/tick. Freeze 0.0 = immune.\n";
    std::cout << "  first f32 0 1.5 -> infect -> inc -> wait 30s -> inc\n";
    std::cout << "  -> list 30 -> read 0 -> warp 0 0 -> fav add infect <i>\n";
}
void CmdScan106() {
    ForceHeapScope();
    std::cout << "SCP-106 Curr106\\State# f32: >0=countdown, <=0=chase.\n";
    std::cout << "  Full off: Contained106%=1  OR  freeze state=9999999.0\n";
    std::cout << "  first f32 40000 70000 -> dec -> list 30 -> read 0 -> freeze 9999999\n";
}
void CmdScanBlink() {
    ForceHeapScope();
    std::cout << "SCP-173: BlinkTimer# max = BlinkFreq# 980.0 (14s).\n";
    std::cout << "  Full off: n\\Idle%=1 OR n\\Speed#=0.0\n";
    std::cout << "  first f32 900 1000 -> blink -> dec -> list 20 -> read 0 -> freeze 980\n";
}
void CmdNo096() {
    std::cout << "NO096: freeze Idle%=1 + State#=0. Speed#=0 is NOT enough.\n";
}
void CmdFpsCap() {
    std::cout << "FPSfactor# = dt_ms / 14.2857, engine cap 5.0.\n";
}

// ============================================================
// HELP
// ============================================================
void CmdGuide() {
    std::cout << "===========================================================\n";
    std::cout << "  SCP:CB TRAINER " << gVer << " - GUIDE\n";
    std::cout << "===========================================================\n";
    std::cout << "SCAN:     first <type> <lo> <hi> [u] | inc|dec|chg|unch|exact <v> |\n";
    std::cout << "          list [n] | read <i> | warp <i> <v> | freeze <i> [v]\n";
    std::cout << "AOB:      aob <extract_off|-1> <hex bytes with ?? wildcards>\n";
    std::cout << "PTRSCAN:  ptrscan <heap_addr> [depth=2] [max_off_hex=200]\n";
    std::cout << "CHAINS:   fav add <name> <i>  — auto-RVA if in .exe, else use ptrscan\n";
    std::cout << "          fav ptr <name> <type> <val> <mod|0xrva|0xoff1|...>\n";
    std::cout << "PROFILE:  profile save|load|list|del <name>  (v18 chain format)\n";
    std::cout << "NOCLIP:   noclip [on|off] [speed=0.08]\n";
    std::cout << "ESP:      esp player <ptr> | esp on|off | esp add|del|list|clear\n";
    std::cout << "          esp target add <name> <ptr> <ox> <oy> <oz>\n";
    std::cout << "          esp rooms on <head> <next> <x> <y> <z> [tpl] [name]\n";
    std::cout << "SPEED:    speed <mult> | speed off | speed status\n";
    std::cout << "SCOPE:    scope exe|heap|auto|off\n";
    std::cout << "CHEATS:   godmode | godmode preset save|load <n> | fullbright arm |\n";
    std::cout << "          infbattery arm | doors offs|list|openall|unlockall\n";
    std::cout << "===========================================================\n";
}

// ============================================================
// ESP command handler (restored)
// ============================================================
void HandleEsp(const std::string& args) {
    std::istringstream ss(args); std::string sub; ss >> sub;

    // compat: "esp target add|del|list|clear ..." -> strip "target"
    if (sub == "target") {
        if (!(ss >> sub)) { std::cout << "usage: esp target add|del|list|clear ...\n"; return; }
    }

    if (sub == "on") {
        if (gEspEnabled.load()) { std::cout << "[esp] already on\n"; return; }
        gEspEnabled = true;
        if (!gEspThread.joinable()) gEspThread = std::thread(EspOverlayLoop);
        std::cout << "[esp] on\n";
        return;
    }
    if (sub == "off") { gEspEnabled = false; std::cout << "[esp] off\n"; return; }
    if (sub == "fov") {
        float v; if (ss >> v) { gEspFovDeg = v; std::cout << "[esp] fov=" << v << "\n"; }
        return;
    }
    if (sub == "maxdist") {
        float v; if (ss >> v) { gEspMaxDist = v; std::cout << "[esp] maxdist=" << v << "\n"; }
        return;
    }
    if (sub == "status") {
        std::lock_guard<std::mutex> lk(gEspMtx);
        std::cout << "[esp] enabled=" << (gEspEnabled ? "yes" : "no")
                  << " fov=" << gEspFovDeg << " maxdist=" << gEspMaxDist
                  << " player_ptr=0x" << std::hex << gPlayerPtrAddr << std::dec
                  << " targets=" << gEspTargets.size()
                  << " rooms=" << (gRoomEsp.active ? "on" : "off") << "\n";
        return;
    }
    if (sub == "offs") {
        int ox = 0, oy = 0, oz = 0, op = -1, oyaw = -1, orl = -1;
        if (!(ss >> ox >> oy >> oz)) {
            std::cout << "usage: esp offs <ox> <oy> <oz> [opitch] [oyaw] [oroll]\n"; return;
        }
        gPlayerOffX = (uint32_t)ox; gPlayerOffY = (uint32_t)oy; gPlayerOffZ = (uint32_t)oz;
        if (ss >> op)   gPlayerOffPitch = (uint32_t)op;
        if (ss >> oyaw) gPlayerOffYaw   = (uint32_t)oyaw;
        if (ss >> orl)  gPlayerOffRoll  = (uint32_t)orl;
        std::cout << "[esp] player offs: x=0x" << std::hex << gPlayerOffX
                  << " y=0x" << gPlayerOffY << " z=0x" << gPlayerOffZ << std::dec << "\n";
        return;
    }
    if (sub == "player") {
        std::string a; ss >> a;
        try { gPlayerPtrAddr = (uintptr_t)std::stoull(a, nullptr, 16);
              std::cout << "[esp] player_ptr=0x" << std::hex << gPlayerPtrAddr << std::dec << "\n"; }
        catch (...) { std::cout << "usage: esp player <ptr_addr_hex>\n"; }
        return;
    }
    if (sub == "add") {
        std::string name, ptrStr; int ox = 0, oy = 0, oz = 0, oyaw = 0;
        if (!(ss >> name >> ptrStr >> ox >> oy >> oz)) {
            std::cout << "usage: esp add <name> <ptr_addr_hex> <offX> <offY> <offZ> [offYaw]\n"; return;
        }
        ss >> oyaw;
        EspTarget t{};
        t.name = name;
        try { t.ptrAddr = (uintptr_t)std::stoull(ptrStr, nullptr, 16); } catch (...) { std::cout << "bad ptr\n"; return; }
        t.offX = (uint32_t)ox; t.offY = (uint32_t)oy; t.offZ = (uint32_t)oz;
        t.offYaw = (uint32_t)oyaw; t.active = true;
        std::lock_guard<std::mutex> lk(gEspMtx);
        gEspTargets.push_back(t);
        std::cout << "[esp] added " << name << " @ 0x" << std::hex << t.ptrAddr << std::dec << "\n";
        return;
    }
    if (sub == "list") {
        std::lock_guard<std::mutex> lk(gEspMtx);
        for (size_t i = 0; i < gEspTargets.size(); i++) {
            auto& t = gEspTargets[i];
            std::cout << "  [" << i << "] " << t.name
                      << " ptr=0x" << std::hex << t.ptrAddr
                      << " ox=0x" << t.offX << " oy=0x" << t.offY << " oz=0x" << t.offZ
                      << std::dec << " active=" << t.active << "\n";
        }
        return;
    }
    if (sub == "del") {
        size_t idx;
        if (ss >> idx) {
            std::lock_guard<std::mutex> lk(gEspMtx);
            if (idx < gEspTargets.size()) {
                gEspTargets.erase(gEspTargets.begin() + (ptrdiff_t)idx);
                std::cout << "[esp] removed " << idx << "\n";
            }
        }
        return;
    }
    if (sub == "clear") {
        std::lock_guard<std::mutex> lk(gEspMtx);
        gEspTargets.clear(); std::cout << "[esp] cleared\n";
        return;
    }
    if (sub == "roomoffs") {
        int onx = 0, ox = 0, oy = 0, oz = 0, otpl = 0, oname = 0;
        if (!(ss >> onx >> ox >> oy >> oz)) {
            std::cout << "usage: esp roomoffs <offNext> <offX> <offY> <offZ> [offTpl] [offNameInTpl]\n"; return;
        }
        ss >> otpl >> oname;
        gRoomEsp.offNext = (uint32_t)onx;
        gRoomEsp.offX = (uint32_t)ox; gRoomEsp.offY = (uint32_t)oy; gRoomEsp.offZ = (uint32_t)oz;
        gRoomEsp.offTemplatePtr = (uint32_t)otpl;
        if (oname) gRoomEsp.offNameInTmpl = (uint32_t)oname;
        std::cout << "[esp] roomoffs set (next=0x" << std::hex << gRoomEsp.offNext
                  << " x=0x" << gRoomEsp.offX << " y=0x" << gRoomEsp.offY
                  << " z=0x" << gRoomEsp.offZ << std::dec << ")\n";
        return;
    }
    if (sub == "rooms") {
        std::string op; ss >> op;
        if (op == "on") {
            std::string headStr; int onx = 0, ox = 0, oy = 0, oz = 0, otpl = 0, oname = 0;
            if (!(ss >> headStr >> onx >> ox >> oy >> oz)) {
                std::cout << "usage: esp rooms on <listHeadPtrAddr> <offNext> <offX> <offY> <offZ> [offTpl] [offNameInTpl]\n"; return;
            }
            ss >> otpl >> oname;
            try { gRoomEsp.listHeadPtrAddr = (uintptr_t)std::stoull(headStr, nullptr, 16); }
            catch (...) { std::cout << "bad head addr\n"; return; }
            gRoomEsp.offNext = (uint32_t)onx;
            gRoomEsp.offX = (uint32_t)ox; gRoomEsp.offY = (uint32_t)oy; gRoomEsp.offZ = (uint32_t)oz;
            gRoomEsp.offTemplatePtr = (uint32_t)otpl;
            if (oname) gRoomEsp.offNameInTmpl = (uint32_t)oname;
            gRoomEsp.active = true;
            std::cout << "[esp] rooms on head=0x" << std::hex << gRoomEsp.listHeadPtrAddr << std::dec << "\n";
            return;
        }
        if (op == "off") { gRoomEsp.active = false; std::cout << "[esp] rooms off\n"; return; }
        std::cout << "usage: esp rooms on <head> <next> <x> <y> <z> [tpl] [name]\n";
        return;
    }
    std::cout << "usage: esp on|off|fov|maxdist|status|offs|player|add|list|del|clear|rooms|roomoffs\n";
}

// ============================================================
// COMMAND DISPATCH
// ============================================================
std::string Trim(const std::string& s) {
    size_t a = s.find_first_not_of(" \t\r\n");
    if (a == std::string::npos) return "";
    size_t b = s.find_last_not_of(" \t\r\n");
    return s.substr(a, b - a + 1);
}

void HandleCmd(const std::string& line) {
    if (line.empty()) return;
    std::istringstream ss(line);
    std::string cmd; ss >> cmd;
    std::string args;
    std::getline(ss, args);
    size_t a0 = args.find_first_not_of(" \t");
    if (a0 != std::string::npos) args = args.substr(a0); else args.clear();

    if (cmd == "help" || cmd == "?") { CmdGuide(); return; }
    if (cmd == "guide")              { CmdGuide(); return; }
    if (cmd == "ver" || cmd == "version") { std::cout << gVer << "\n"; return; }
    if (cmd == "exit" || cmd == "quit")   { gRun = false; return; }
    if (cmd == "procs")              { ListScpProcs(); return; }
    if (cmd == "reattach")           { Reattach(); return; }
    if (cmd == "scope")              { CmdScope(args); return; }
    if (cmd == "aob")                { CmdAob(args); return; }
    if (cmd == "ptrscan")            { CmdPtrScan(args); return; }
    if (cmd == "fav")                { CmdFav(args); return; }
    if (cmd == "profile") {
        std::istringstream as(args); std::string sub; as >> sub;
        if (sub == "save") { std::string n; as >> n; ProfileSave(n); }
        else if (sub == "load") { std::string n; as >> n; ProfileLoad(n); }
        else if (sub == "list") ProfileList();
        else if (sub == "del") { std::string n; as >> n; ProfileDel(n); }
        else std::cout << "usage: profile save|load|list|del <name>\n";
        return;
    }
    if (cmd == "noclip") {
        std::istringstream as(args); std::string sub; as >> sub;
        if (sub == "on") { gNoclip = true; std::cout << "[noclip] on\n"; }
        else if (sub == "off") { gNoclip = false; std::cout << "[noclip] off\n"; }
        else if (!sub.empty()) {
            try { gNoclipSpeed = std::stof(sub); std::cout << "[noclip] speed=" << gNoclipSpeed << "\n"; } catch (...) {}
        } else {
            gNoclip = !gNoclip.load();
            std::cout << "[noclip] " << (gNoclip ? "on" : "off") << " speed=" << gNoclipSpeed << "\n";
        }
        return;
    }
    if (cmd == "player") {
        std::string a; std::istringstream as(args); as >> a;
        try { gPlayerPtrAddr = (uintptr_t)std::stoull(a, nullptr, 16);
              std::cout << "[player] ptr_addr=0x" << std::hex << gPlayerPtrAddr << std::dec << "\n"; }
        catch (...) { std::cout << "usage: player <ptr_addr_hex>\n"; }
        return;
    }
    if (cmd == "godmode") {
        std::istringstream as(args); std::string sub; as >> sub;
        if (sub == "preset") { CmdGodModePreset(RestOf(as)); }
        else CmdGodMode();
        return;
    }
    if (cmd == "fullbright") { CmdFullBright(args); return; }
    if (cmd == "infbattery") { CmdInfBattery(args); return; }
    if (cmd == "doors")      { CmdDoors(args); return; }
    if (cmd == "stamina")    { CmdStamina(); return; }
    if (cmd == "scp427")     { CmdScan427(); return; }
    if (cmd == "scp008")     { CmdScan008(); return; }
    if (cmd == "scp106")     { CmdScan106(); return; }
    if (cmd == "blink")      { CmdScanBlink(); return; }
    if (cmd == "no096")      { CmdNo096(); return; }
    if (cmd == "fpscap")     { CmdFpsCap(); return; }
    if (cmd == "dryrun") {
        std::string a; std::istringstream as(args); as >> a;
        if (a == "on") gDryRun = true; else if (a == "off") gDryRun = false;
        std::cout << "[dryrun] " << (gDryRun ? "on" : "off") << "\n";
        return;
    }
    if (cmd == "keepzero") {
        std::string a; std::istringstream as(args); as >> a;
        if (a == "on") gKeepZero = true; else if (a == "off") gKeepZero = false;
        std::cout << "[keepzero] " << (gKeepZero ? "on" : "off") << "\n";
        return;
    }
    if (cmd == "wrscan") {
        std::string a; std::istringstream as(args); as >> a;
        if (a == "on") gWritableOnly = true; else if (a == "off") gWritableOnly = false;
        std::cout << "[wrscan] " << (gWritableOnly ? "on" : "off") << "\n";
        return;
    }
    if (cmd == "maxhits") {
        try { gMaxHits = std::stoull(args); std::cout << "[maxhits] " << gMaxHits << "\n"; } catch (...) {}
        return;
    }
    if (cmd == "eps") {
        try { gEps = std::stof(args); std::cout << "[eps] " << gEps << "\n"; } catch (...) {}
        return;
    }

    // ---- SCAN ----
    if (cmd == "first") {
        std::istringstream as(args);
        std::string tStr; double lo = 0, hi = 0;
        if (!(as >> tStr >> lo >> hi)) {
            std::cout << "usage: first <type> <lo> <hi> [u]\n"; return;
        }
        VType t;
        if (!ParseType(tStr, t)) { std::cout << "bad type (f32/f64/i32/u32/i64/u64/bool/byte/i16/u16)\n"; return; }
        bool unaligned = false;
        std::string uStr;
        if (as >> uStr && (uStr == "u" || uStr == "unaligned")) unaligned = true;
        FirstScan(lo, hi, unaligned, t);
        return;
    }
    if (cmd == "inc")  { NextScan(Mode::INC); return; }
    if (cmd == "dec")  { NextScan(Mode::DEC); return; }
    if (cmd == "chg")  { NextScan(Mode::CHG); return; }
    if (cmd == "unch") { NextScan(Mode::UNCH); return; }
    if (cmd == "exact") {
        VType t;
        { std::lock_guard<std::mutex> lk(gResMtx); t = gScanType; }
        uint64_t bits = 0;
        if (!ParseVal(t, Trim(args), bits)) { std::cout << "bad value for " << TypeName(t) << "\n"; return; }
        NextScan(Mode::EXACT, bits);
        return;
    }
    if (cmd == "list") {
        size_t n = 20;
        { std::istringstream as(args); as >> n; if (n == 0) n = 20; }
        std::lock_guard<std::mutex> lk(gResMtx);
        size_t show = std::min(n, gRes.size());
        for (size_t i = 0; i < show; i++) {
            auto& e = gRes[i];
            std::cout << "  [" << i << "] 0x" << std::hex << e.addr << std::dec
                      << " " << TypeName(e.type) << " = " << FormatVal(e.type, e.bits);
            auto it = gLabels.find(e.addr);
            if (it != gLabels.end()) std::cout << " ; " << it->second;
            std::cout << "\n";
        }
        std::cout << "[list] showing " << show << " of " << gRes.size() << "\n";
        return;
    }
    if (cmd == "read") {
        size_t idx;
        if (!(std::istringstream(args) >> idx)) { std::cout << "usage: read <idx>\n"; return; }
        std::lock_guard<std::mutex> lk(gResMtx);
        if (idx >= gRes.size()) { std::cout << "bad idx\n"; return; }
        auto& e = gRes[idx];
        std::cout << "  [" << idx << "] 0x" << std::hex << e.addr << std::dec
                  << " " << TypeName(e.type) << " = " << FormatVal(e.type, e.bits);
        auto it = gLabels.find(e.addr);
        if (it != gLabels.end()) std::cout << " ; " << it->second;
        std::cout << "\n";
        return;
    }
    if (cmd == "warp") {
        std::istringstream as(args);
        size_t idx; std::string valStr;
        if (!(as >> idx >> valStr)) { std::cout << "usage: warp <idx> <value>\n"; return; }
        std::lock_guard<std::mutex> lk(gResMtx);
        if (idx >= gRes.size()) { std::cout << "bad idx\n"; return; }
        auto& e = gRes[idx];
        uint64_t bits = 0;
        if (!ParseVal(e.type, valStr, bits)) { std::cout << "bad value for " << TypeName(e.type) << "\n"; return; }
        HandleGuard hg;
        if (!hg.h) { std::cout << "no process\n"; return; }
        if (WriteValOn(hg.h, e.addr, e.type, bits)) {
            e.bits = bits;
            std::cout << "  [" << idx << "] 0x" << std::hex << e.addr << std::dec
                      << " <- " << FormatVal(e.type, bits) << "\n";
        } else {
            std::cout << "write failed\n";
        }
        return;
    }
    if (cmd == "freeze") {
        std::istringstream as(args);
        size_t idx;
        if (!(as >> idx)) { std::cout << "usage: freeze <idx> [value]\n"; return; }
        std::string valStr;
        bool haveVal = false;
        if (as >> valStr) haveVal = true;

        uintptr_t addr = 0; VType type = VType::F32; uint64_t bits = 0;
        {
            std::lock_guard<std::mutex> lk(gResMtx);
            if (idx >= gRes.size()) { std::cout << "bad idx\n"; return; }
            auto& e = gRes[idx];
            addr = e.addr; type = e.type;
            if (haveVal) {
                if (!ParseVal(e.type, valStr, bits)) { std::cout << "bad value\n"; return; }
            } else {
                bits = e.bits;
            }
        }
        PointerChain pc;
        { HandleGuard hg; if (hg.h) TryMakeStaticChain(hg.pid, addr, pc); }
        { std::lock_guard<std::mutex> lk(gFreezeMtx);
          gFreeze.push_back({ addr, type, bits, false, 0, pc }); }
        std::cout << "[freeze] armed idx " << idx << " = " << FormatVal(type, bits) << "\n";
        return;
    }
    if (cmd == "label") {
        std::istringstream as(args);
        size_t idx;
        if (!(as >> idx)) { std::cout << "usage: label <idx> <name>\n"; return; }
        std::string name = RestOf(as);
        if (name.empty()) { std::cout << "usage: label <idx> <name>\n"; return; }
        std::lock_guard<std::mutex> lk(gResMtx);
        if (idx >= gRes.size()) { std::cout << "bad idx\n"; return; }
        gLabels[gRes[idx].addr] = name;
        std::cout << "[label] [" << idx << "] = " << name << "\n";
        return;
    }

    // ---- SPEED ----
    if (cmd == "speed") {
        std::istringstream as(args);
        std::string sub; as >> sub;
        if (sub == "off") { SpeedOff(); return; }
        if (sub == "status" || sub.empty()) { SpeedStatus(); return; }
        try { SpeedSet(std::stof(sub)); }
        catch (...) { std::cout << "usage: speed <mult> | speed off | speed status\n"; }
        return;
    }

    // ---- ESP ----
    if (cmd == "esp") { HandleEsp(args); return; }

    std::cout << "unknown command: " << cmd << " (type 'help')\n";
}

// ============================================================
// main - EXE mode
// ============================================================
int main(int argc, char** argv) {
    SetConsoleOutputCP(CP_UTF8);

    std::wstring dllPath;
    if (argc > 1) {
        int n = MultiByteToWideChar(CP_UTF8, 0, argv[1], -1, nullptr, 0);
        if (n > 1) {
            dllPath.resize((size_t)(n - 1));
            MultiByteToWideChar(CP_UTF8, 0, argv[1], -1, dllPath.data(), n);
        }
    } else {
        dllPath = ProfileDir() + L"\\speedhack.dll";
    }
    SpeedInit(dllPath);

    if (FindPid(gProcName)) {
        Reattach();
        std::cout << "[init] attached to SCP:CB\n";
    } else {
        std::cout << "[init] no SCP process — launch game, then 'reattach'\n";
    }

    std::thread freezeTh(FreezeLoop);
    std::thread noclipTh(NoclipLoop);

    std::cout << "SCP:CB trainer " << gVer << " — 'help' for commands\n";
    std::string line;
    while (gRun && std::getline(std::cin, line)) {
        line = Trim(line);
        if (line.empty()) continue;
        HandleCmd(line);
    }

    gRun = false;
    gEspEnabled = false;
    if (gEspThread.joinable())  gEspThread.join();
    if (freezeTh.joinable())    freezeTh.join();
    if (noclipTh.joinable())    noclipTh.join();
    return 0;
}

#endif