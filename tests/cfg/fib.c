int fib(int n) {
  int a = 0, b = 1;
  while (n > 0) {
    int t = a + b;
    a = b;
    b = t;
    n = n - 1;
  }
  return a;
}
