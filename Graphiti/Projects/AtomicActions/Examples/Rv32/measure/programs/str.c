#include "lib.h"
char s[400],d[400]; __attribute__((noinline)) int len(const char*p){const char*q=p;while(*q)q++;return q-p;} __attribute__((noinline)) void cpy(char*d,const char*s){while((*d++=*s++));}
__attribute__((noinline)) int cmp(const char*a,const char*b){while(*a&&*a==*b){a++;b++;}return (u8)*a-(u8)*b;}
int main(){for(int i=0;i<399;i++)s[i]='a'+(rnd()&15);u32 h=0;for(int k=0;k<8;k++){s[390-k*20]=0;cpy(d,s);h+=len(d);h=h*3+cmp(d,s);int w=0;for(char*p=d;*p;p++)if(*p=='e')w++;h^=w<<k;}return h;}
