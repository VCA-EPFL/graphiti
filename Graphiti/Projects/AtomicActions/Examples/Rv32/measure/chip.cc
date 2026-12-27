// Runs programs on the chip, through its pins only: the name, the number of cycles, the result.  "-" runs what the file has in its memories.
// "slow": the devices are ready, and answer, in one of 3 cycles at random.
#include CORE
#include <cstdio>
#include <cstring>
#include <fstream>
#include <random>
#include <vector>
int main(int c, char** v) {
  bool slow = !strcmp(v[1], "slow");
  for (int k = 2; k < c; k++) {
    cxxrtl_design::p_rv32i__chip t;
    if (strcmp(v[k], "-")) {
      std::ifstream f(v[k], std::ios::binary);
      std::vector<char> b((std::istreambuf_iterator<char>(f)), {}); b.resize(4096);
      for (int i = 0; i < 1024; i++) {
        uint32_t w; memcpy(&w, &b[4 * i], 4);
        auto& r = i & 1 ? t.memory_p_block1_2e_m : t.memory_p_block0_2e_m;
        r.data[i & ~1].set(w & 0x3ffff); r.data[i | 1].set(w >> 18);
        auto h = [](uint32_t x) { return (x & 255) | (x >> 8 & 255) << 9; };
        t.memory_p_block2_2e_m.data[i].set(h(w)); t.memory_p_block3_2e_m.data[i].set(h(w >> 16));
      }
    }
    std::mt19937 R(k); long n = 0; uint32_t r = 0; bool done = false, answer = false;
    for (; n < 900000 && !done; n++) {
      bool ready = !slow || R() % 3 == 0;
      t.p_mmio__req__ready.set(ready); t.p_mmio__resp__valid.set(answer && (!slow || R() % 3 == 0)); t.p_mmio__resp__data.set(uint32_t(0));
      t.p_clk.set(false); t.step();
      if (t.p_mmio__req__valid.get<bool>() && ready) { done = t.p_mmio__req__we.get<bool>(); r = t.p_mmio__req__data.get<uint32_t>(); answer = !done; }
      t.p_clk.set(true); t.step();
    }
    std::string name = v[k]; name = name.substr(name.rfind('/') + 1); if (name.size() > 4) name = name.substr(0, name.size() - 4);
    printf("%s %ld %08x\n", name.c_str(), n, r); fflush(stdout);
  }
}
