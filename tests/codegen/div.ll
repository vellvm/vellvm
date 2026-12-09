; udiv, urem, sdiv, srem by a register and by a constant: 14 + 2 + 14 + 2 + 33 - 3. Exit 62.
define i64 @id(i64 %x) {
  ret i64 %x
}
define i64 @main() {
  %a = call i64 @id(i64 100)
  %b = call i64 @id(i64 7)
  %n = call i64 @id(i64 -100)
  %q = udiv i64 %a, %b
  %r = urem i64 %a, %b
  %s = sdiv i64 %n, %b
  %t = srem i64 %n, %b
  %u = sdiv i64 %n, -3
  %v = udiv i64 %n, 4611686018427387904
  %w1 = add i64 %q, %r
  %w2 = sub i64 %w1, %s
  %w3 = sub i64 %w2, %t
  %w4 = add i64 %w3, %u
  %w5 = sub i64 %w4, %v
  ret i64 %w5
}
