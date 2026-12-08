define i64 @factorial(i64 %n) {
entry:
  br label %loop
loop:
  %i = phi i64 [ %n, %entry ], [ %i1, %body ]
  %acc = phi i64 [ 1, %entry ], [ %acc1, %body ]
  %c = icmp sgt i64 %i, 0
  br i1 %c, label %body, label %done
body:
  %acc1 = mul i64 %acc, %i
  %i1 = sub i64 %i, 1
  br label %loop
done:
  ret i64 %acc
}
define i64 @main(i64 %argc, i8** %arcv) {
  %r = call i64 @factorial(i64 5)
  ret i64 %r
}
