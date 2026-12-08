; main reads argc (0 from start.S); argv stays unused, so it is typed ptr.
; EXIT: 42
define i64 @main(i64 %argc, ptr %argv) {
  %r = add i64 %argc, 42
  ret i64 %r
}
