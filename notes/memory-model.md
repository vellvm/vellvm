# MEMORY MODEL REFINEMENT:


There is an annoying problem, even in an infinite memory model, illustrated by the program below:

 - it allocates a (dead) memory slot 
 - then it loops forever, allocating new slots, making them observable by converting them to integers, and printing them
 
The problem is that with a "naive" memory model (even in an infinite semantics) for every source run of the program
there is a specific address that the target program can never print.  Therefore the set of behaviors of the source program does _not_ contain all of the behaviors in the _target_ and so there isn't 
a refinement.

```
declare i32 @printf(ptr, ...)

@fmt_print = private unnamed_addr constant [13 x i8] c"addr = %lld\0A\00"

define void @loop() {
  %dead = alloca i64         ;;; <-------- DEAD so target program can delete it
  br label %start

start:
  %live = alloca i64
  %int = ptrtoint ptr %live to i64
  %p0 = call i32 (ptr, ...) @printf(ptr @fmt_print, i64 %int)
  br label %start
}

define i32 @main() {
  call void @loop()
  ret i32 0
}
```

That seems to be true only in the case that `alloca` can (must) always succeed.

What if `alloca`'s spec allowed it to (nondeterministically) return poison *without* allocating an address?
Then any alloca that is dead could be explained by having it return poison
  - if the program never uses the address, the `poison` is ignored and it will run correctly without UB
  - if the program *does* use the value of the address, it will trigger UB and so that branch can be pruned
  
`LangRef` doesn't seem to say anything about whether `alloca` can return `poison`.

  

