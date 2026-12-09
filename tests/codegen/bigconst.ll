; 64-bit constants at the edges of the li expansion and of the 12-bit immediates. Exit 85.
define i64 @id(i64 %x) {
  ret i64 %x
}
define i64 @main() {
  %x = call i64 @id(i64 9223372036854775807)
  %y = call i64 @id(i64 -9223372036854775808)
  %z = call i64 @id(i64 -1)
  %a = add i64 %x, %y
  %b = mul i64 %a, %z
  %c = add i64 %b, 4294967296
  %d = lshr i64 %c, 32
  %e = add i64 %d, 2047
  %f = add i64 %e, -2048
  %g = add i64 %f, 2048
  %h = xor i64 %g, 6148914691236517205
  %i = and i64 %h, 255
  ret i64 %i
}
