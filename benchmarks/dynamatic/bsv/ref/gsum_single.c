// Function of gsum_single.dot. The circuit returns the loop counter; the sum ends in sink_0, so that the return value says
// nothing about the floating point. gsum_single_sum.dot (see the Makefile) swaps the two, for this reference with -DSUM.
#include "ref.h"

int main(void) {
  float *a = load("a").data;
  float s = 0.0f;
  uint32_t i = 0;
  do {
    float d = a[i], x = a[i + 1];
    if (!(d >= 0.0f)) { // fcmp_ult: true if less or unordered
    } else {
      float p = (x + f32(0x3F23D70A)) * x; // 0.64
      p = (p + f32(0x3F333333)) * x;       // 0.7
      p = (p + f32(0x3E570A3D)) * x;       // 0.21
      p = (p + f32(0x3EA8F5C3)) * x;       // 0.33
      s = s + p;
    }
    i = i + 1;
  } while (i < 999);
#ifdef SUM
  print_result(bits(s));
#else
  print_result(i);
#endif
}
