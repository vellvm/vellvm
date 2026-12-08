; Eight arguments, a pointer argument, values live across calls. Exit 105.
define i64 @sum8(i64 %a, i64 %b, i64 %c, i64 %d, i64 %e, i64 %f, i64 %g, i64 %h) {
  %1 = add i64 %a, %b
  %2 = add i64 %1, %c
  %3 = add i64 %2, %d
  %4 = add i64 %3, %e
  %5 = add i64 %4, %f
  %6 = add i64 %5, %g
  %7 = add i64 %6, %h
  ret i64 %7
}
define i64 @bump(i64* %p, i64 %by) {
  %v = load i64, i64* %p
  %w = add i64 %v, %by
  store i64 %w, i64* %p
  ret i64 %w
}
define i64 @main() {
  %slot = alloca i64
  store i64 10, i64* %slot
  %x = call i64 @bump(i64* %slot, i64 5)
  %y = call i64 @bump(i64* %slot, i64 %x)
  %z = load i64, i64* %slot
  %s = call i64 @sum8(i64 %x, i64 %y, i64 %z, i64 1, i64 2, i64 3, i64 4, i64 5)
  %r = add i64 %s, %x
  ret i64 %r
}
