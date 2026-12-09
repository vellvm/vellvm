; Twenty allocas whose addresses are live together: spilling plus frame addressing. Exit 42.
define i64 @id(i64 %x) {
  ret i64 %x
}
define i64 @main() {
  %s1 = alloca i64
  %s2 = alloca i64
  %s3 = alloca i64
  %s4 = alloca i64
  %s5 = alloca i64
  %s6 = alloca i64
  %s7 = alloca i64
  %s8 = alloca i64
  %s9 = alloca i64
  %s10 = alloca i64
  %s11 = alloca i64
  %s12 = alloca i64
  %s13 = alloca i64
  %s14 = alloca i64
  %s15 = alloca i64
  %s16 = alloca i64
  %s17 = alloca i64
  %s18 = alloca i64
  %s19 = alloca i64
  %s20 = alloca i64
  %n = call i64 @id(i64 2)
  store i64 1, i64* %s1
  store i64 2, i64* %s2
  store i64 3, i64* %s3
  store i64 4, i64* %s4
  store i64 5, i64* %s5
  store i64 6, i64* %s6
  store i64 7, i64* %s7
  store i64 8, i64* %s8
  store i64 9, i64* %s9
  store i64 10, i64* %s10
  store i64 11, i64* %s11
  store i64 12, i64* %s12
  store i64 13, i64* %s13
  store i64 14, i64* %s14
  store i64 15, i64* %s15
  store i64 16, i64* %s16
  store i64 17, i64* %s17
  store i64 18, i64* %s18
  store i64 19, i64* %s19
  store i64 20, i64* %s20
  %v1 = load i64, i64* %s1
  %v2 = load i64, i64* %s20
  %a = add i64 %v1, %v2
  %c = mul i64 %a, %n
  ret i64 %c
}
