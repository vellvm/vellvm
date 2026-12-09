; An icmp result used as a branch condition in another block. Exit 11.
define i64 @id(i64 %x) {
  ret i64 %x
}
define i64 @main() {
entry:
  %n = call i64 @id(i64 3)
  %c = icmp slt i64 %n, 5
  br label %next
next:
  br i1 %c, label %a, label %b
a:
  ret i64 11
b:
  ret i64 22
}
