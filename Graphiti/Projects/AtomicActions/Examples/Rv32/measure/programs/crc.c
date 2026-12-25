#include "lib.h"
u8 b[512]; int main(){for(int i=0;i<512;i++)b[i]=rnd();u32 c=~0u;for(int i=0;i<512;i++){c^=b[i];for(int k=0;k<8;k++)c=(c>>1)^((c&1)?0xEDB88320u:0);}return ~c;}
