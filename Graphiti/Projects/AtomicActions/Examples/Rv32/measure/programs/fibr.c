#include "lib.h"
__attribute__((noinline)) int f(int n){return n<2?n:f(n-1)+f(n-2);} int main(){return f(14);}
