// Helpers of the C references: memories come from NAME.hex in the current directory, results go to stdout in the format of
// the testbench.
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  const char *name;
  size_t size;
  float *data;
} memory;

static inline float f32(uint32_t bits) {
  float f;
  memcpy(&f, &bits, sizeof f);
  return f;
}

static inline uint32_t bits(float f) {
  uint32_t u;
  memcpy(&u, &f, sizeof u);
  return u;
}

static inline memory load(const char *name) {
  char file[64];
  snprintf(file, sizeof file, "%s.hex", name);
  FILE *f = fopen(file, "r");
  if (!f) { perror(file); exit(1); }
  memory m = {name, 0, NULL};
  uint32_t word;
  while (fscanf(f, "%" SCNx32, &word) == 1) {
    m.data = realloc(m.data, (m.size + 1) * sizeof(float));
    m.data[m.size++] = f32(word);
  }
  fclose(f);
  return m;
}

static inline void print_result(uint32_t result) { printf("RESULT %08" PRIx32 "\n", result); }

static inline void print_memory(memory m) {
  for (size_t i = 0; i < m.size; i++) printf("MEM %s %04zx %08" PRIx32 "\n", m.name, i, bits(m.data[i]));
}
