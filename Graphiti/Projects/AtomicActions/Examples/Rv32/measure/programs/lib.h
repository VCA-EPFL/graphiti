typedef unsigned u32; typedef unsigned char u8; typedef int i32;
static u32 seed=12345; static u32 mulu(u32 a,u32 b){u32 r=0;while(b){if(b&1)r+=a;a<<=1;b>>=1;}return r;}
static u32 rnd(void){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
