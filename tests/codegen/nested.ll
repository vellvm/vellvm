; Nested loops, phis with several predecessors, critical edges out of the entry block. Exit 16.
define i64 @id(i64 %x) {
  ret i64 %x
}
define i64 @main() {
entry:
  %n = call i64 @id(i64 4)
  %c0 = icmp sgt i64 %n, 0
  br i1 %c0, label %outer, label %exit
outer:
  %i = phi i64 [ %n, %entry ], [ %i1, %latch ]
  %acc = phi i64 [ 0, %entry ], [ %acc2, %latch ]
  %c1 = icmp sgt i64 %i, 2
  br i1 %c1, label %inner, label %latch
inner:
  %j = phi i64 [ %i, %outer ], [ %j1, %inner ]
  %acc1 = phi i64 [ %acc, %outer ], [ %acc3, %inner ]
  %acc3 = add i64 %acc1, %j
  %j1 = sub i64 %j, 1
  %c2 = icmp sgt i64 %j1, 0
  br i1 %c2, label %inner, label %latch
latch:
  %acc2 = phi i64 [ %acc, %outer ], [ %acc3, %inner ]
  %i1 = sub i64 %i, 1
  %c3 = icmp sgt i64 %i1, 0
  br i1 %c3, label %outer, label %exit
exit:
  %r = phi i64 [ 77, %entry ], [ %acc2, %latch ]
  ret i64 %r
}
