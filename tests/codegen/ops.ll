; Logic, shifts by constant and by register, immediates in and out of 12 bits, all icmp predicates. Exit 26.
define i64 @id(i64 %x) {
  ret i64 %x
}
define i64 @main() {
entry:
  %x = call i64 @id(i64 123456789012)
  %m = call i64 @id(i64 -1024)
  %n = call i64 @id(i64 3)
  %b = xor i64 %x, -2049
  %c = and i64 %b, 4095
  %d = or i64 %c, 4096
  %e = shl i64 %d, %n
  %f = lshr i64 %e, 2
  %g = ashr i64 %m, 4
  %g2 = ashr i64 %m, %n
  %h = sub i64 %f, %g
  %h2 = add i64 %h, %g2
  %i = mul i64 %h2, 7
  %c1 = icmp eq i64 %i, 0
  br i1 %c1, label %bad, label %n1
n1:
  %c2 = icmp ult i64 %g, %f
  br i1 %c2, label %bad, label %n2
n2:
  %c3 = icmp slt i64 %g, %f
  br i1 %c3, label %n3, label %bad
n3:
  %c4 = icmp uge i64 %g, %f
  br i1 %c4, label %n4, label %bad
n4:
  %c5 = icmp sle i64 %f, %f
  br i1 %c5, label %n5, label %bad
n5:
  %c6 = icmp ugt i64 %f, %g
  br i1 %c6, label %bad, label %n6
n6:
  %c7 = icmp sge i64 %g, 0
  br i1 %c7, label %bad, label %n7
n7:
  %c8 = icmp ule i64 %i, %i
  br i1 %c8, label %n8, label %bad
n8:
  %c9 = icmp ne i64 %x, %m
  br i1 %c9, label %ok, label %bad
ok:
  ret i64 %i
bad:
  ret i64 1
}
