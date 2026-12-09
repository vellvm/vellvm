; i8, i16 and i32 values: wrap-around arithmetic, signed and unsigned shifts, divisions and
; comparisons, zext/sext/trunc, narrow arguments, results and phis: 15 - 1 - 42 + 4464 + 1 + 2. Exit 87.
define i32 @add32(i32 %x, i32 %y) {
  %s = add i32 %x, %y
  ret i32 %s
}
define i8 @low(i64 %x) {
  %t = trunc i64 %x to i8
  ret i8 %t
}
define i16 @id16(i16 %x) {
  ret i16 %x
}
define i64 @main() {
entry:
  %a = call i32 @add32(i32 -1, i32 2)
  %b = call i8 @low(i64 511)
  %c = add i8 %b, 3
  %d = sext i8 %b to i32
  %e = ashr i32 %d, 28
  %f = lshr i32 %d, 28
  %g = zext i32 %f to i64
  %h = sext i32 %e to i64
  %n = call i16 @id16(i16 -300)
  %k = sdiv i16 %n, 7
  %k2 = sext i16 %k to i64
  %t = call i16 @id16(i16 1000)
  %m = mul i16 %t, 70
  %m2 = zext i16 %m to i64
  %c1 = icmp slt i8 %b, %c
  br i1 %c1, label %l, label %r
l:
  %c2 = icmp ult i8 %b, %c
  br i1 %c2, label %r, label %j
r:
  br label %j
j:
  %p = phi i32 [ %a, %l ], [ 77, %r ]
  %p2 = zext i32 %p to i64
  %c3 = zext i8 %c to i64
  %s1 = add i64 %g, %h
  %s2 = add i64 %s1, %k2
  %s3 = add i64 %s2, %m2
  %s4 = add i64 %s3, %p2
  %s5 = add i64 %s4, %c3
  ret i64 %s5
}
