// Runs programs: the name, the number of cycles, and the result that the program writes to the device.
#include CORE
#include <cstdio>
#include <cstring>
#include <fstream>
#include <vector>
int main(int c, char** v) {
  for (int k = 1; k < c; k++) {
    std::ifstream f(v[k], std::ios::binary);
    std::vector<char> b((std::istreambuf_iterator<char>(f)), {});
    b.resize((b.size() + 3) & ~3u);
    cxxrtl_design::p_soc t;
    for (size_t i = 0; i < 16384; i++) {
      uint32_t w = 0;
      if (i * 4 + 3 < b.size()) memcpy(&w, &b[i * 4], 4);
#ifdef ONE
      t.memory_p_imem0_2e_m.data[i].set(w);
#else
      (i & 1 ? t.memory_p_imem1_2e_m : t.memory_p_imem0_2e_m).data[i >> 1].set(w);
#endif
      t.memory_p_dmem_2e_m.data[i].set(w);
    }
    t.step();
    long n = 0;
    uint32_t r = 0;
    for (bool done = false; n < 900000 && !done; n++) {
      t.p_clk.set(false); t.step();
      t.p_clk.set(true); t.step();
      if (t.p_dev__v.get<bool>()) { done = true; r = t.p_dev__d.get<uint32_t>(); }
    }
    std::string name = v[k];
    name = name.substr(name.rfind('/') + 1);
    printf("%s %ld %08x\n", name.substr(0, name.size() - 4).c_str(), n, r);
  }
}
