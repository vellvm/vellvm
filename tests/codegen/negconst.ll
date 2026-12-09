; Negative constants in operands and in a phi: counts 50 down by -1 and adds -7 each step.
define i64 @main(i64 %argc, ptr %argv) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 50, %entry ], [ %i1, %loop ]
  %acc = phi i64 [ -100, %entry ], [ %acc1, %loop ]
  %acc1 = add i64 %acc, -7
  %i1 = add i64 %i, -1
  %c = icmp sgt i64 %i1, 0
  br i1 %c, label %loop, label %done
done:
  %r = sub i64 0, %acc1
  ret i64 %r
}
