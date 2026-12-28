// Function of mvt.dot: x1 += A * y1 and x2 += transpose(A) * y2 with a 30 x 30 matrix. Both loops start at the same time in the
// circuit, and only the second one gives the return value. They share no written memory.
#include "ref.h"

int main(void) {
  float *A = load("A").data, *y1 = load("y1").data, *y2 = load("y2").data;
  memory x1 = load("x1"), x2 = load("x2");
  uint32_t i = 0;
  do {
    float s = x1.data[i];
    uint32_t j = 0;
    do {
      s = s + A[i * 30 + j] * y1[j];
      j = j + 1;
    } while (j < 30);
    x1.data[i] = s;
    i = i + 1;
  } while (i < 30);
  i = 0;
  do {
    float s = x2.data[i];
    uint32_t j = 0;
    do {
      s = s + A[j * 30 + i] * y2[j];
      j = j + 1;
    } while (j < 30);
    x2.data[i] = s;
    i = i + 1;
  } while (i < 30);
  print_result(i);
  print_memory(x1);
  print_memory(x2);
}
