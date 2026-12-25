#include "lib.h"
#ifdef NATIVE
static u32 e; static void wr(u32 v){e=v;} static u32 rd(void){return e+1;} static i32 rb(int k){return (signed char)((e+1)>>(8*k));} static u32 rh(int k){return (unsigned short)((e+1)>>(16*k));}
#else
#define D 0x80000010u
static void wr(u32 v){*(volatile u32*)D=v;} static u32 rd(void){return *(volatile u32*)D;} static i32 rb(int k){return ((volatile signed char*)D)[k];} static u32 rh(int k){return ((volatile unsigned short*)D)[k];}
#endif
u32 a[16]; int main(){u32 h=0;for(int i=0;i<200;i++){u32 v=rnd();a[v&15]+=h;wr(v^a[(v>>4)&15]);h=h*3^rd();a[(v>>8)&15]^=h;h+=rb(v&3);h^=rh((v>>2)&1)+a[(v>>8)&15];}return h;}
