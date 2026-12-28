// Function of gemm.dot: C = beta * C + alpha * A * B on 20 x 20 matrices, stored in rows of 30 words. The return value comes
// from the counter of the middle loop, not from the outer one.
#include "ref.h"

int main(void) {
  float *A = load("A").data, *B = load("B").data, *args = load("args").data;
  float alpha = args[0], beta = args[1];
  memory C = load("C");
  uint32_t i = 0, j;
  do {
    j = 0;
    do {
      float s = C.data[i * 30 + j] * beta;
      uint32_t k = 0;
      do {
        s = s + (A[i * 30 + k] * alpha) * B[k * 30 + j];
        k = k + 1;
      } while (k < 20);
      C.data[i * 30 + j] = s;
      j = j + 1;
    } while (j < 20);
    i = i + 1;
  } while (i < 20);
  print_result(j);
  print_memory(C);
}
