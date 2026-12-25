#include "lib.h"
struct N{struct N*n;u32 v;} N[200]; int main(){for(int i=0;i<200;i++){N[i].v=rnd();N[i].n=&N[(i*7+3)%200<0?0:((i+77)>=200?i+77-200:i+77)];}u32 h=0;struct N*p=N;for(int i=0;i<2000;i++){h+=p->v;p->v=h^i;p=p->n;}return h;}
