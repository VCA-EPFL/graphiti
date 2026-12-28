// Function of matvec.dot: Out = M * V with a 30 x 30 matrix. Returns the counter of the outer loop.
#include "ref.h"

int main(void) {
  float *V = load("V").data, *M = load("M").data;
  memory Out = load("Out");
  uint32_t i = 0;
  do {
    float s = 0.0f;
    uint32_t j = 0;
    do {
      s = s + V[j] * M[i * 30 + j];
      j = j + 1;
    } while (j < 30);
    Out.data[i] = s;
    i = i + 1;
  } while (i < 30);
  print_result(i);
  print_memory(Out);
}
