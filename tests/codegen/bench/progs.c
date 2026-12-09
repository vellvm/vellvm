typedef unsigned long u64;
typedef long i64;
u64 fib(u64 n) { u64 a = 0, b = 1; while (n--) { u64 t = a + b; a = b; b = t; } return a; }
u64 fact(u64 n) { return n <= 1 ? 1 : n * fact(n - 1); }
u64 gcd2(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
i64 sdiv2(i64 a, i64 b) { return a / b + a % b; }
u64 collatz(u64 n) { u64 k = 0; while (n != 1) { n = (n & 1) ? 3 * n + 1 : n / 2; k++; } return k; }
u64 sort(u64 seed) {
  volatile unsigned a[24]; unsigned x = seed;
  for (int i = 0; i < 24; i++) { x = x * 1103515245u + 12345u; a[i] = x >> 16; }
  for (int i = 0; i < 24; i++) for (int j = 0; j + 1 < 24 - i; j++)
    if (a[j] > a[j + 1]) { unsigned t = a[j]; a[j] = a[j + 1]; a[j + 1] = t; }
  u64 h = 0; for (int i = 0; i < 24; i++) h = h * 31 + a[i]; return h;
}
u64 sw(u64 n) { u64 s = 0; for (u64 i = 0; i < n; i++) switch (i % 7) {
  case 0: s += 3; break; case 1: s ^= 0x55; break; case 2: s <<= 1; break; case 3: s -= 7; break;
  case 4: s = s * 5; break; case 5: s |= 0x100; break; default: s = ~s; } return s; }
u64 bits(u64 x) { return (u64)__builtin_popcountl(x) * 1000000 + __builtin_ctzl(x) * 1000 + __builtin_clzl(x); }
u64 mulhi2(u64 a, u64 b) { return (u64)(((unsigned __int128)a * b) >> 64) ^ (a * b); }
u64 sumarr(u64 n) { u64 a[64]; for (u64 i = 0; i < 64; i++) a[i] = i * i + n; u64 s = 0; for (u64 i = 0; i < 64; i++) s += a[i]; return s; }
u64 gcd(u64 a) { return gcd2(a * 462, 1071 * 1000); }
u64 mulhi(u64 a) { return mulhi2(a, a ^ 0x9E3779B97F4A7C15ul); }
u64 sdiv(u64 a) { return sdiv2(a, 37); }
