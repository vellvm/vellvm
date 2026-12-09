; Mutual recursion, and a call inside a loop with loop-carried values. Exit 56.
define i64 @id(i64 %x) {
  ret i64 %x
}
define i64 @even(i64 %n) {
entry:
  %c = icmp eq i64 %n, 0
  br i1 %c, label %yes, label %rec
yes:
  ret i64 1
rec:
  %m = sub i64 %n, 1
  %r = call i64 @odd(i64 %m)
  ret i64 %r
}
define i64 @odd(i64 %n) {
entry:
  %c = icmp eq i64 %n, 0
  br i1 %c, label %no, label %rec
no:
  ret i64 0
rec:
  %m = sub i64 %n, 1
  %r = call i64 @even(i64 %m)
  ret i64 %r
}
define i64 @main() {
entry:
  %n = call i64 @id(i64 6)
  br label %loop
loop:
  %i = phi i64 [ %n, %entry ], [ %i1, %loop ]
  %acc = phi i64 [ 0, %entry ], [ %acc1, %loop ]
  %e = call i64 @even(i64 %i)
  %sq = mul i64 %i, %i
  %t = mul i64 %e, %sq
  %acc1 = add i64 %acc, %t
  %i1 = sub i64 %i, 1
  %c = icmp sgt i64 %i1, 0
  br i1 %c, label %loop, label %done
done:
  ret i64 %acc1
}
