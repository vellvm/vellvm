; clang-style numbered locals, nsw/nuw flags and align annotations. Exit 82.
define i64 @sq(i64 %0) {
  %2 = alloca i64, align 8
  store i64 %0, i64* %2, align 8
  %3 = load i64, i64* %2, align 8
  %4 = load i64, i64* %2, align 8
  %5 = mul nsw i64 %3, %4
  ret i64 %5
}
define i64 @main() {
  %1 = alloca i64, align 8
  store i64 0, i64* %1, align 8
  %2 = call i64 @sq(i64 9)
  %3 = add nuw nsw i64 %2, 1
  ret i64 %3
}
