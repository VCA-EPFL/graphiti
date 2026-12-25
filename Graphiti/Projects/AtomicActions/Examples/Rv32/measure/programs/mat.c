#include "lib.h"
i32 A[10][10],B[10][10],C[10][10]; int main(){for(int i=0;i<10;i++)for(int j=0;j<10;j++){A[i][j]=rnd()&255;B[i][j]=rnd()&255;}
for(int i=0;i<10;i++)for(int j=0;j<10;j++){i32 s=0;for(int k=0;k<10;k++)s+=mulu(A[i][k],B[k][j]);C[i][j]=s;}u32 h=0;for(int i=0;i<10;i++)for(int j=0;j<10;j++)h=h*2+C[i][j];return h;}
