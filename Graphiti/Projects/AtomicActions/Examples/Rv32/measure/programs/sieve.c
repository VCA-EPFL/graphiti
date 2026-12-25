#include "lib.h"
u8 p[2000]; int main(){u32 c=0;for(int i=2;i<2000;i++)if(!p[i]){c+=i;for(int j=i+i;j<2000;j+=i)p[j]=1;}return c;}
