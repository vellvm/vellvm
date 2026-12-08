; A pointer phi over two allocas, an alloca aligned to 16. Exit 49.
define i64 @id(i64 %x) {
  ret i64 %x
}
define i64 @main() {
entry:
  %x = alloca i64
  %y = alloca i64
  %z = alloca i64, align 16
  store i64 3, i64* %x
  store i64 4, i64* %y
  store i64 5, i64* %z
  %n = call i64 @id(i64 1)
  %c = icmp eq i64 %n, 1
  br i1 %c, label %l, label %r
l:
  br label %m
r:
  br label %m
m:
  %p = phi i64* [ %x, %l ], [ %y, %r ]
  store i64 40, i64* %p
  %vx = load i64, i64* %x
  %vy = load i64, i64* %y
  %vz = load i64, i64* %z
  %s = add i64 %vx, %vy
  %t = add i64 %s, %vz
  ret i64 %t
}
