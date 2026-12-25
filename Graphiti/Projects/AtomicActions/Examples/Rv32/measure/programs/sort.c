#include "lib.h"
i32 a[256]; static void qs(i32*a,int l,int r){while(l<r){i32 p=a[(l+r)>>1];int i=l,j=r;while(i<=j){while(a[i]<p)i++;while(a[j]>p)j--;if(i<=j){i32 t=a[i];a[i]=a[j];a[j]=t;i++;j--;}}if(j-l<r-i){qs(a,l,j);l=i;}else{qs(a,i,r);r=j;}}}
int main(){for(int i=0;i<256;i++)a[i]=rnd();qs(a,0,255);u32 h=0;for(int i=0;i<256;i++){h=(h<<5|h>>27)^a[i];if(i&&a[i-1]>a[i])return 0xBAD;}return h;}
