; main returns an i8: 100 + 100. Exit 200.
define i8 @main() {
  %x = add i8 100, 100
  ret i8 %x
}
