; Fourteen values live at once: more than the 12 allocatable registers, so two are spilled. Exit 119.
define i64 @id(i64 %x) {
  ret i64 %x
}
define i64 @main() {
  %n = call i64 @id(i64 1)
  %a1 = add i64 %n, 1
  %a2 = add i64 %n, 2
  %a3 = add i64 %n, 3
  %a4 = add i64 %n, 4
  %a5 = add i64 %n, 5
  %a6 = add i64 %n, 6
  %a7 = add i64 %n, 7
  %a8 = add i64 %n, 8
  %a9 = add i64 %n, 9
  %a10 = add i64 %n, 10
  %a11 = add i64 %n, 11
  %a12 = add i64 %n, 12
  %a13 = add i64 %n, 13
  %a14 = add i64 %n, 14
  %s1 = add i64 %a1, %a2
  %s2 = add i64 %s1, %a3
  %s3 = add i64 %s2, %a4
  %s4 = add i64 %s3, %a5
  %s5 = add i64 %s4, %a6
  %s6 = add i64 %s5, %a7
  %s7 = add i64 %s6, %a8
  %s8 = add i64 %s7, %a9
  %s9 = add i64 %s8, %a10
  %s10 = add i64 %s9, %a11
  %s11 = add i64 %s10, %a12
  %s12 = add i64 %s11, %a13
  %s13 = add i64 %s12, %a14
  ret i64 %s13
}
