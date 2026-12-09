; alloca, load and store at i8, i16, i32 and i64; a narrow store into a wider object keeps its
; other bytes; a store through a pointer argument; main returns an i32. Exit 193.
define i64 @put(ptr %p, i16 %v) {
  store i16 %v, ptr %p
  ret i64 0
}
define i32 @main() {
entry:
  %a = alloca i8
  %b = alloca i16
  %c = alloca i32
  %d = alloca i64
  store i8 200, ptr %a
  store i32 -2, ptr %c
  store i64 72623859790382856, ptr %d
  %z = call i64 @put(ptr %b, i16 -3)
  store i8 255, ptr %d
  %va = load i8, ptr %a
  %vb = load i16, ptr %b
  %vc = load i32, ptr %c
  %vd = load i64, ptr %d
  %lo = load i16, ptr %d
  %xa = zext i8 %va to i64
  %xb = zext i16 %vb to i64
  %xc = zext i32 %vc to i64
  %xl = zext i16 %lo to i64
  %s1 = add i64 %xa, %xb
  %s2 = add i64 %s1, %xc
  %s3 = add i64 %s2, %vd
  %s4 = add i64 %s3, %xl
  %r = trunc i64 %s4 to i32
  ret i32 %r
}
