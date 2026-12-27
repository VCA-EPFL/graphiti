// Function of gsum_many.dot: the same sum is computed ten times. Reads a[0..1000], writes c[0..9], returns the counter.
#include "ref.h"

int main(void) {
  float *a = load("a").data;
  memory c = load("c");
  uint32_t i = 0;
  do {
    float s = 0.0f;
    uint32_t j = 0;
    do {
      float d = a[j], x = a[j + 1];
      if (!(d >= 0.0f)) { // fcmp_ult: true if less or unordered
      } else {
        float p = (x + f32(0x3F23D70A)) * x; // 0.64
        p = (p + f32(0x3F333333)) * x;       // 0.7
        p = (p + f32(0x3E570A3D)) * x;       // 0.21
        p = (p + f32(0x3EA8F5C3)) * x;       // 0.33
        s = s + p;
      }
      j = j + 1;
    } while (j < 1000);
    c.data[i] = s;
    i = i + 1;
  } while (i < 10);
  print_result(i);
  print_memory(c);
}
