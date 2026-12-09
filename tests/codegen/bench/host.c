#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long u64;
#define F(n) u64 n(u64);
F(fib) F(fact) F(gcd) F(sdiv) F(collatz) F(sort) F(sw) F(bits) F(mulhi) F(sumarr)
int main(int c, char **v) {
  u64 a = strtoul(v[2], 0, 0);
  struct { const char *n; u64 (*f)(u64); } t[] = {{"fib",fib},{"fact",fact},{"gcd",gcd},{"sdiv",sdiv},{"collatz",collatz},{"sort",sort},{"sw",sw},{"bits",bits},{"mulhi",mulhi},{"sumarr",sumarr}};
  for (unsigned i = 0; i < sizeof t / sizeof *t; i++) if (!strcmp(t[i].n, v[1])) { printf("%lu\n", t[i].f(a)); return 0; }
  return 1;
}
