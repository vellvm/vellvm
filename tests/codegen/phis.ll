; A phi swap (parallel-move cycle) on a critical back edge. Exit 12.
define i64 @id(i64 %x) {
  ret i64 %x
}
define i64 @main() {
entry:
  %n = call i64 @id(i64 7)
  br label %loop
loop:
  %a = phi i64 [ 1, %entry ], [ %b, %loop ]
  %b = phi i64 [ 2, %entry ], [ %a, %loop ]
  %i = phi i64 [ %n, %entry ], [ %i1, %loop ]
  %i1 = sub i64 %i, 1
  %c = icmp sgt i64 %i1, 0
  br i1 %c, label %loop, label %done
done:
  %r = mul i64 %a, 10
  %r2 = add i64 %r, %b
  ret i64 %r2
}
