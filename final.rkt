#lang rosette/safe

(require rosette/lib/match)
(require rosette/lib/synthax)
(require racket/sandbox)
; (require (only-in racket/base sqrt)) ; needed for an assertion in the naive/reference try for root

(define (get ignore1 ignore2) (print "!!! GET NOT IMPLEMENTED YET !!!"))
(define (set ignore1 ignore2) (print "!!! SET NOT IMPLEMENTED YET !!!"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Expressions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
(struct Var (x) #:transparent)
(struct Int (v) #:transparent)
(struct Add (a b) #:transparent)
(struct Minus (a b) #:transparent)
(struct Mul (a b) #:transparent)
(struct Div (a b) #:transparent)
(struct Mod (a b) #:transparent)
; (struct Xor (a b) #:transparent) ; rosette/safe doesn't have xor for arbitrary precision integers
(struct And (a b) #:transparent)
(struct Or (a b) #:transparent)
(struct Eq (a b) #:transparent)
(struct Neq (a b) #:transparent)
(struct Lth (a b) #:transparent)
(struct Gth (a b) #:transparent)
(struct Leq (a b) #:transparent)
(struct Geq (a b) #:transparent)

(define (eval-expr e st) ; Will evaluate to an integer
  (match e
    [(Var x) (get st x)] ; TODO: HOW WILL WE HANDLE VARIABLES (maybe just use Rosette variables?)
    [(Int v) v] ; NOTE: Expects v t already be int32!
    [(Add a b)
     (+ (eval-expr a st)
        (eval-expr b st))]
    [(Minus a b)
     (- (eval-expr a st)
        (eval-expr b st))]
    [(Mul a b)
     (* (eval-expr a st)
        (eval-expr b st))]
    [(Div a b)
     (/ (eval-expr a st)
        (eval-expr b st))]
    [(Mod a b)
     (modulo
        (eval-expr a st)
        (eval-expr b st))]
    [(Eq a b)
     (if (= (eval-expr a st) (eval-expr b st))
          1
          0)]
    [(Neq a b)
     (if (not (= (eval-expr a st) (eval-expr b st)))
          1
          0)]
    [(Lth a b)
     (if (< (eval-expr a st) (eval-expr b st))
          1
          0)]
    [(Gth a b)
     (if (> (eval-expr a st) (eval-expr b st))
          1
          0)]
    [(Leq a b)
     (if (<= (eval-expr a st) (eval-expr b st))
          1
          0)]
    [(Geq a b)
     (if (>= (eval-expr a st) (eval-expr b st))
          1
          0)]
    [(And a b)
     (if (&& (eval-boolexpr a st) (eval-boolexpr b st))
          1
          0)]
    [(Or a b)
     (if (|| (eval-boolexpr a st) (eval-boolexpr b st))
          1
          0)]))
(define (eval-boolexpr e st)
  (= 1 (eval-expr e st)))

; ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
; ;; Statements
; ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
(struct Seq (s1 s2) #:transparent)
(struct Skip () #:transparent)
(struct Swap (x y) #:transparent)
(struct Assign+ (x e) #:transparent)
(struct Assign- (x e) #:transparent)
; (struct Assign^ (x e) #:transparent) ; rosette/safe doesn't have xor for arbitrary precision integers
(struct IfFi (c1 s1 s2 c2) #:transparent)
(struct Loop (from_c do_s loop_s until_c) #:transparent)

(define MAX_ITERATIONS 15)

(define (exec s st)
  (match s
    [(Seq s1 s2)
     (let* ([st_ (exec s1 st)])
           (exec s2 st_))]
    [(Skip)
     st]
    [(Swap x y)
     (let ([temp (get st x)])
          (set (set st x (get st y)) y temp))]
    [(Assign+ x e) ; TODO: Check e doesn't include x?
     (set st x (+ (get st x) (eval-expr e st)))]
    [(Assign- x e) ; TODO: Check e doesn't include x?
     (set st x (- (get st x) (eval-expr e st)))]
    [(IfFi c1 s1 s2 c2)
     (let* ([c1_val (eval-boolexpr c1 st)]
            [st_ (if c1_val 
                     (begin (assume c1_val) (exec s1 st)) 
                     (begin (assume (not c1_val)) (exec s2 st)))]
            [c2_val (eval-boolexpr c2 st_)])
       (assert (equal? c1_val c2_val))
       st_)]
    [(Loop from_c do_s loop_s until_c)
     (begin
        ; First iteration
        (assert (eval-boolexpr from_c st))
        (let* ([st_ (exec do_s st)]
               [until_c0 (eval-boolexpr until_c st_)])
         (if until_c0 ; SPECULATIVELY RUN 
             st_
             ; Following iterations (bounded by #max_iterations)
             (exec-innerloop from_c do_s loop_s until_c st_ MAX_ITERATIONS))))]
))

(define (exec-innerloop from_c do_s loop_s until_c st max_iterations)
  (let* ([st_ (exec loop_s st)])
    (begin
      (assert (not (eval-boolexpr from_c st_)))
       (let* ([st__ (exec do_s st_)]
              [until_c_val (eval-boolexpr until_c st__)])
         (if (or until_c_val (<= max_iterations 0))
             st__
             (exec-innerloop from_c do_s loop_s until_c st__ (- max_iterations 1)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Synthesis experiments
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define run_all_experiments #f)

;;----------------------------------------------
;; Trivial Conditional
;;----------------------------------------------
(define run_trivial_conditional #f)
(when (or run_all_experiments run_trivial_conditional)
  (printf "----------------------------------------------\n")
  (printf " Synthesizing Trivial Conditional\n")
  (printf "----------------------------------------------\n")
  ; Defining state
  (struct State (a b) #:transparent)
  (define (get1 st x)
    (match x
      ['a (State-a st)]
      ['b (State-b st)]))
  (define (set1 st x v)
    (match x
      ['a (State v (State-b st))]
      ['b (State (State-a st) v)]))
  (set! get get1)
  (set! set set1)
  ; Synthesizing
  (define-grammar (bool-expr)
    [bool-expr (choose ((boolop) (bool-expr) (bool-expr))
                      ((compop) (int-expr) (int-expr)))]
    [int-expr  (choose (Var 'a) (Var 'b)
                      (Int (?? integer?))
                      ((intop) (int-expr) (int-expr)))]
    [boolop (choose And Or)]
    [compop (choose Eq Neq Lth Gth Leq Geq)]
    [intop  (choose Add Minus Mul Div Mod)])
  
  (define trivial_conditional
    (IfFi (Eq (Var 'a) (Var 'b))
          (Skip)
          (Skip)
          (bool-expr #:depth 1))) ; Expect: (Eq (Var 'a) (Var 'b))))

  (define-symbolic a b integer?)
  (define (check-prog prog a b)
    (define st (State a b))
    (exec prog st))

  (define sol
    (time
    (synthesize
    #:forall (list a b)
    #:guarantee (check-prog trivial_conditional a b)))
    )
  (if (sat? sol)
      (begin
        (printf "Synthesis successful!\n")
        (define finalized-prog (evaluate trivial_conditional sol))
        (pretty-print finalized-prog))
      (printf "Synthesis failed.\n"))
  (clear-vc!)
  )

;;----------------------------------------------
;; Fibonacci
;;----------------------------------------------
(define run_fibonacci #f)
(when (or run_all_experiments run_fibonacci)
  (printf "----------------------------------------------\n")
  (printf " Synthesizing Fibonacci\n")
  (printf "----------------------------------------------\n")
  ; Defining state
  (struct State (n i x1 x2) #:transparent)
  (define (get_ st x)
    (match x
      ['n (State-n st)]
      ['i (State-i st)]
      ['x1 (State-x1 st)]
      ['x2 (State-x2 st)]))
  (define (set_ st x v)
    (match x
      ['n  (State  v           (State-i st) (State-x1 st) (State-x2 st))]
      ['i  (State (State-n st)  v           (State-x1 st) (State-x2 st))]
      ['x1 (State (State-n st) (State-i st)  v            (State-x2 st))]
      ['x2 (State (State-n st) (State-i st) (State-x1 st)  v)]))
  (set! get get_)
  (set! set set_)
  ; Synthesizing
  (define-grammar (bool-expr)
    [bool-expr (choose ((boolop) (bool-expr) (bool-expr))
                      ((compop) (int-expr) (int-expr)))]
    [int-expr  (choose (Var 'n) (Var 'i) (Var 'x1) (Var 'x2)
                      (Int (?? integer?))
                      ((intop) (int-expr) (int-expr)))]
    [boolop (choose And Or)]
    [compop (choose Eq Neq Lth Gth Leq Geq)]
    [intop  (choose Add Minus Mul Div Mod)])
  
  ; Fibonacci program
  ; // Variables: n i x1 x2
  ; // Where we assume n>2, i=n, x1=1, and x2=1
  ; from i = n
  ; do
  ; x1 += x2
  ; x1 <=> x2
  ; i -= 1
  ; until i = 2
  ; (struct Loop (from_c do_s loop_s until_c))

  (define fibonacci
    (Loop
      (bool-expr #:depth 1) ; Expect (Eq (Var 'i) (Var 'n))
      (Seq
        (Assign+ 'x1 (Var 'x2))
        (Seq
          (Swap 'x1 'x2)
          (Assign- 'i (Int 1))))
      (Skip)
      (Eq (Var 'i) (Int 2))))

  (define-symbolic n i x1 x2 integer?)
  
  ; NAIVE (Doesn't end up actually running the loop)
  ; RESULTED IN:  (Eq (Var 'i) (Var 'n)) (SKIP ENTIRE LOOP)
  ; (define sol
  ;   (time
  ;   (synthesize
  ;   #:forall (list n i x1 x2)
  ;   #:guarantee (begin
  ;                 (define st (State n i x1 x2))
  ;                 ; (assume (and (> n 2) (= i n) (= x1 1) (= x2 1))) ; WITH THIS WE UNSURPRISINGLY GET: (Eq (Var 'n) (Var 'i))
  ;                 ; (assume (and (> n 2) (= x1 1) (= x2 1))) ; WITH THIS WE GET: (Eq (Var 'x2) (Var 'x1))
  ;                 ; (assume (and (> n 2) (= x1 1))) ; WITH THIS IT FAILS
  ;                 (exec fibonacci st))))
  ;   )
  
  ; Examples guided
  ; ; RESULTED IN: Geq (Int 1) (Var 'x2)) 
  ; ; Define a few concrete test cases: (List of (Input-State . Expected-x1))
  ; ; 1. Define your concrete test cases
  (define examples
    (list
     (cons (State 3 3 1 1) 2)   ; fib(3) = 2
     (cons (State 4 4 1 1) 3)   ; fib(4) = 3
     (cons (State 5 5 1 1) 5))) ; fib(5) = 5
     ; (cons (State 6 6 1 1) 8))) ; fib(6) = 8 ; WITH THIS EXAMPLE WE GET: (Leq (Var 'x2) (Var 'x1))
  ;; 2. Recursive helper to apply assertions across the list
  (define (assert-all-examples ex-list)
    (cond
      [(null? ex-list) (void)] ; Base case: nothing left to assert
      [else
       (let* ([ex (car ex-list)]
              [in-st (car ex)]
              [expected-x2 (cdr ex)]
              [out-st (exec fibonacci in-st)])
         (assert (= (State-x2 out-st) expected-x2))
         (assert-all-examples (cdr ex-list)))])) ; Tail recursion
  ;; 3. Run synthesis
  (define sol
    (time
     (synthesize
      #:forall '() ; No symbolic variables to universally quantify
      #:guarantee (assert-all-examples examples))))
  
  ; NON-TRIVIALITY/PROGRESS CONSTRAINT
  ; RESULTED IN: (Eq (Var 'x2) (Var 'x1))
  ; (define sol
  ;   (time
  ;   (synthesize
  ;   #:forall (list n i x1 x2)
  ;   #:guarantee (begin
  ;                 (assume (and (> n 3) (= i n) (= x1 1) (= x2 1))) ; n > 3 forces multi-step
                  
  ;                 (define st (State n i x1 x2))
  ;                 ;; Execute just the loop body once to see what the state looks like
  ;                 (define st-after-one (exec (Loop-do_s fibonacci) st))
                  
  ;                 ;; NON-TRIVIALITY: The synthesized guard MUST be false after 1 step
  ;                 ;; This prevents the solver from using (Geq (Var 'n) (Var 'n))
  ;                 (assert (not (eval-boolexpr (Loop-until_c fibonacci) st-after-one)))

  ;                 ;; Run the full execution cleanly
  ;                 (exec fibonacci st)))))

  ; SYMBOLIC WITH TARGET IMPLEMETATION
  ; RESULTED IN: "call-with-deep-time-limit: out of time"
  ; (define (target-fib n)
  ;   (if (<= n 2)
  ;       1
  ;       (+ (target-fib (- n 1)) (target-fib (- n 2)))))
  ; (define sol
  ;   (with-deep-time-limit 900 ; Run for 15 minutes
  ;   (time
  ;   (synthesize
  ;   #:forall (list n i x1 x2)
  ;   #:guarantee (begin
  ;                 (define st (State n i x1 x2))
  ;                 ;; 1. Bound n so it fits within MAX_ITERATIONS unrolling depth
  ;                 (assume (and (> n 2) (<= n MAX_ITERATIONS) (= i n) (= x1 1) (= x2 1)))
                  
  ;                 ;; 2. Run the program to get the final state
  ;                 (define final-st (exec fibonacci st))
                  
  ;                 ;; 3. ASSERT DATA CORRECTNESS, NOT CONTROL FLOW
  ;                 ;; We don't mention 'i' here at all!
  ;                 (assert (= (State-x1 final-st) (target-fib n))))))))

  (if (sat? sol)
      (begin
        (printf "Synthesis successful!\n")
        (define finalized-prog (evaluate fibonacci sol))
        (pretty-print finalized-prog))
      (printf "Synthesis failed.\n"))
  (clear-vc!)


  (printf "----------------------------------------------\n")
  (printf " Verifying the correct Fibonacci assertion\n")
  (printf "----------------------------------------------\n")

  (define fibonacci-corrrect
    (Loop
      (Eq (Var 'i) (Var 'n))
      (Seq
        (Assign+ 'x1 (Var 'x2))
        (Seq
          (Swap 'x1 'x2)
          (Assign- 'i (Int 1))))
      (Skip)
      (Eq (Var 'i) (Int 2)))) ;(bool-expr #:depth 1))) ; Expect: (Eq (Var 'i) (Int 2))))
  (define (verify-reversibility)
    (define result
      (verify (begin
                  (define st (State n i x1 x2))
                  (assume (and (> n 2) (= i n) (= x1 1) (= x2 1)))
                  (exec fibonacci-corrrect st))))
    (cond
      [(sat? result)
      (define n-val (evaluate n result))
      (define i-val (evaluate i result))
      (define x1-val (evaluate x1 result))
      (define x2-val (evaluate x2 result))
      (printf "Counterexample found:\n")
      (printf "n: ~a, i: ~a, x1: ~a, x2: ~a\n" n-val i-val x1-val x2-val)]
      [(unsat? result)
      (printf "Verification successful!\n")]
      [else (printf "Unknown result\n")]))
  (verify-reversibility)
  (clear-vc!)
  )

;;----------------------------------------------
;; Root
;;----------------------------------------------
(define run_root #t)
(when (or run_all_experiments run_root)
  (printf "----------------------------------------------\n")
  (printf " Synthesizing Root\n")
  (printf "----------------------------------------------\n")
  ; Defining state
  (struct State (num root z bit) #:transparent)
  (define (get_ st x)
    (match x
      ['num  (State-num st)]
      ['root (State-root st)]
      ['z    (State-z st)]
      ['bit  (State-bit st)]))
  (define (set_ st x v)
    (match x
      ['num  (State  v             (State-root st) (State-z st) (State-bit st))]
      ['root (State (State-num st)  v              (State-z st) (State-bit st))]
      ['z    (State (State-num st) (State-root st)  v           (State-bit st))]
      ['bit  (State (State-num st) (State-root st) (State-z st)  v)]))
  (set! get get_)
  (set! set set_)
  ; Synthesizing
  (define-grammar (bool-expr)
    [bool-expr (choose ((boolop) (bool-expr) (bool-expr))
                      ((compop) (int-expr) (int-expr)))]
    [int-expr  (choose (Var 'num) (Var 'root) (Var 'z) (Var 'bit)
                      (Int (?? integer?))
                      ((intop) (int-expr) (int-expr)))]
    [boolop (choose And Or)]
    [compop (choose Eq Neq Lth Gth Leq Geq)]
    [intop  (choose Add Minus Mul Div Mod)])
  
  ; Fibonacci program
  ; INLINED ROOT PROGRAM
  ; num root   z bit
  ; bit += 1
  ; from  bit=1     // find exponential ball park
  ; loop
  ;       z += bit
  ;       bit += z
  ;       z -= bit/2
  ; until (bit*bit)>num
  ; from  (bit*bit)>num
  ; do
  ;       z += bit/2
  ;       bit -= z
  ;       z -= bit
  ;       if    ((root+bit)*(root+bit))<=num
  ;       then  root += bit
  ;       fi    ((root/bit)%2) != 0
  ; until bit=1
  ; bit -= 1
  ; num -= root*root

  ; (struct Loop (from_c do_s loop_s until_c) #:transparent)

  (define root-program ; NEED TO INSERT SOME SYNTHESIS POINTS INSTEAD OF ASSERTIONS
    (Seq
      (Assign+ 'bit (Int 1))
      (Seq
        (Loop
          (bool-expr #:depth 1) ; Expect (Eq (Var 'bit) (Int 1))
          (Skip)
          (Seq
            (Assign+ 'z (Div (Var 'bit) (Int 2)))
            (Seq
              (Assign- 'bit (Var 'z))
              (Assign- 'z (Var 'bit))))
          (Gth (Mul (Var 'bit) (Var 'bit)) (Var 'num)))
        (Seq
          (Loop
            ; Expect
            (Gth (Mul (Var 'bit) (Var 'bit)) (Var 'num))
            ; (bool-expr #:depth 2) ; Also with this one left-out Synthesis failed.
            (Seq
              (Assign+ 'z (Div (Var 'bit) (Int 2)))
              (Seq
                (Assign- 'bit (Var 'z))
                (Seq
                  (Assign- 'z (Var 'bit))
                  (IfFi
                    (Leq (Mul (Add (Var 'root) (Var 'bit)) (Add (Var 'root) (Var 'bit))) (Var 'num))
                    (Assign+ 'root (Var 'bit))
                    (Skip)
                    ; Expect
                    (Neq (Mod (Div (Var 'root) (Var 'bit)) (Int 2)) (Int 0))))))
                    ; (bool-expr #:depth 3))))) ; With this one left-out Synthesis failed.
            (Skip)
            (Eq (Var 'bit) (Int 1)))
          (Seq
            (Assign- 'bit (Int 1))
            (Assign- 'num (Mul (Var 'root) (Var 'root))))))))

  (define-symbolic num root z bit integer?)
  
  ; NAIVE (Doesn't end up actually running the loop)
  ; RESULTED IN:  Synthesis failed
  ; (define sol
  ;   (time
  ;   (synthesize
  ;   #:forall (list num root z bit)
  ;   #:guarantee (begin
  ;                 (define st (State num root z bit))
  ;                 (assume (and (>= num 1) (= root 0) (= z 0) (= bit 0))) ; With this it fails
  ;                 (define st_out  (exec root-program st))
  ;                 ; (assert (= (get st_out 'num) (floor (sqrt num)))))))) ; even adding this it still fails
  
  ; Examples guided
  ; RESULTED IN: Synthesis failed
  ; Define a few concrete test cases: (List of (Input-State . Expected-x1))
  ; 1. Define your concrete test cases
  (define (make-example res)
    (cons (State (* res res) 0 0 0) res))
  (define examples
    (list (make-example 1) (make-example 2) (make-example 3) (make-example 4)))
  ;; 2. Recursive helper to apply assertions across the list
  (define (assert-all-examples ex-list)
    (cond
      [(null? ex-list) (void)] ; Base case: nothing left to assert
      [else
       (let* ([ex (car ex-list)]
              [in-st (car ex)]
              [expected-root (cdr ex)]
              [out-st (exec root-program in-st)])
         (assert (= (State-root out-st) expected-root))
         (assert-all-examples (cdr ex-list)))])) ; Tail recursion
  ;; 3. Run synthesis
  (define sol
    (time
     (synthesize
      #:forall '() ; No symbolic variables to universally quantify
      #:guarantee (assert-all-examples examples))))
  
  ; I HAVEN'T UPDATED THIS ONE!
  ; NON-TRIVIALITY/PROGRESS CONSTRAINT
  ; RESULTED IN: (Eq (Var 'x2) (Var 'x1))
  ; (define sol
  ;   (time
  ;   (synthesize
  ;   #:forall (list n i x1 x2)
  ;   #:guarantee (begin
  ;                 (assume (and (> n 3) (= i n) (= x1 1) (= x2 1))) ; n > 3 forces multi-step
                  
  ;                 (define st (State n i x1 x2))
  ;                 ;; Execute just the loop body once to see what the state looks like
  ;                 (define st-after-one (exec (Loop-do_s fibonacci) st))
                  
  ;                 ;; NON-TRIVIALITY: The synthesized guard MUST be false after 1 step
  ;                 ;; This prevents the solver from using (Geq (Var 'n) (Var 'n))
  ;                 (assert (not (eval-boolexpr (Loop-until_c fibonacci) st-after-one)))

  ;                 ;; Run the full execution cleanly
  ;                 (exec fibonacci st)))))

  ; I ALSO HAVEN'T UPDATED THIS ONE...
  ; SYMBOLIC WITH TARGET IMPLEMETATION 
  ; RESULTED IN: "call-with-deep-time-limit: out of time"
  ; (define (target-fib n)
  ;   (if (<= n 2)
  ;       1
  ;       (+ (target-fib (- n 1)) (target-fib (- n 2)))))
  ; (define sol
  ;   (with-deep-time-limit 900 ; Run for 15 minutes
  ;   (time
  ;   (synthesize
  ;   #:forall (list n i x1 x2)
  ;   #:guarantee (begin
  ;                 (define st (State n i x1 x2))
  ;                 ;; 1. Bound n so it fits within MAX_ITERATIONS unrolling depth
  ;                 (assume (and (> n 2) (<= n MAX_ITERATIONS) (= i n) (= x1 1) (= x2 1)))
                  
  ;                 ;; 2. Run the program to get the final state
  ;                 (define final-st (exec fibonacci st))
                  
  ;                 ;; 3. ASSERT DATA CORRECTNESS, NOT CONTROL FLOW
  ;                 ;; We don't mention 'i' here at all!
  ;                 (assert (= (State-x1 final-st) (target-fib n))))))))

  (if (sat? sol)
      (begin
        (printf "Synthesis successful!\n")
        (define finalized-prog (evaluate root-program sol))
        (pretty-print finalized-prog))
      (printf "Synthesis failed.\n"))
  (clear-vc!)


  (printf "----------------------------------------------\n")
  (printf " Verifying the correct Root assertions\n")
  (printf "----------------------------------------------\n")

  (define root-correct
    (Seq
      (Assign+ 'bit (Int 1))
      (Seq
        (Loop
          (Eq (Var 'bit) (Int 1))
          (Skip)
          (Seq
            (Assign+ 'z (Div (Var 'bit) (Int 2)))
            (Seq
              (Assign- 'bit (Var 'z))
              (Assign- 'z (Var 'bit))))
          (Gth (Mul (Var 'bit) (Var 'bit)) (Var 'num)))
        (Seq
          (Loop
            (Gth (Mul (Var 'bit) (Var 'bit)) (Var 'num))
            (Seq
              (Assign+ 'z (Div (Var 'bit) (Int 2)))
              (Seq
                (Assign- 'bit (Var 'z))
                (Seq
                  (Assign- 'z (Var 'bit))
                  (IfFi
                    (Leq (Mul (Add (Var 'root) (Var 'bit)) (Add (Var 'root) (Var 'bit))) (Var 'num))
                    (Assign+ 'root (Var 'bit))
                    (Skip)
                    (Neq (Mod (Div (Var 'root) (Var 'bit)) (Int 2)) (Int 0))))))
            (Skip)
            (Eq (Var 'bit) (Int 1)))
          (Seq
            (Assign- 'bit (Int 1))
            (Assign- 'num (Mul (Var 'root) (Var 'root))))))))
  
  (define (verify-reversibility)
    (define result
      ; (with-deep-time-limit 900 ; Gets Unknown result (in "cpu time: 34 real time: 33535 gc time: 2")
        (time
          (verify (begin
                    (define st (State num root z bit))
                    (assume (and (= bit 0)))
                    (exec root-correct st))))) ;)
    (cond
      [(sat? result)
      (define num-val (evaluate num result))
      (define root-val (evaluate root result))
      (define z-val (evaluate z result))
      (define bit-val (evaluate bit result))
      (printf "Counterexample found:\n")
      (printf "num: ~a, root: ~a, z: ~a, bit: ~a\n" num-val root-val z-val bit-val)]
      [(unsat? result)
      (printf "Verification successful!\n")]
      [else (printf "Unknown result\n")]))
  (verify-reversibility)
  (clear-vc!)
  )


; ORIGINAL ROOT PROGRAM
; num root   z bit
; procedure root        // root := floor (sqrt(num))
;       bit += 1
;       from  bit=1     // find exponential ball park
;       loop  call doublebit
;       until (bit*bit)>num
;       from  (bit*bit)>num
;       do    uncall doublebit
;             if    ((root+bit)*(root+bit))<=num
;             then  root += bit
;             fi    ((root/bit)%2) != 0
;       until bit=1
;       bit -= 1
;       num -= root*root
; procedure doublebit
;       z += bit
;       bit += z
;       z -= bit/2
; procedure main_fwd
;       num+=100
;       call root

; INLINED ROOT PROGRAM
; num root   z bit
; bit += 1
; from  bit=1     // find exponential ball park
; loop
;       z += bit
;       bit += z
;       z -= bit/2
; until (bit*bit)>num
; from  (bit*bit)>num
; do
;       z += bit/2
;       bit -= z
;       z -= bit
;       ; z += bit
;       ; bit += z
;       ; z -= bit/2
;       if    ((root+bit)*(root+bit))<=num
;       then  root += bit
;       fi    ((root/bit)%2) != 0
; until bit=1
; bit -= 1
; num -= root*root


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Verification Setup
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Ensure these are defined in a way the solver understands
;(define int32? (bitvector 32)) ; NOTE: THERE WERE WAY TOO MANY DISCREPANCIES!!
#|
(define-symbolic a b integer?)

;; Initial state 
;(define st0 (Store (hash 'a a 'b b)))
(define st0 (State a b))

;; A sample Janus program
(define my-prog 
  (Seq (Assign+ 'a (Var 'b))
  (Seq (Assign- 'b (Var 'a))
       (Assign+ 'a (Var 'b)))))

(define my-prog2
  (IfFi (And (Leq (Var 'a) (Var 'b)) (And (Geq (Var 'a) (Int 0)) (Geq (Var 'b) (Int 0))))
        (Assign- 'a (Var 'b))
        (Seq (Swap 'a 'b) (Assign- 'a (Var 'b)))
        (Lth (Var 'a) (Var 'b))))

(define my-prog4
  (IfFi (Eq (Var 'a) (Var 'b))
        (Skip)
        (Skip)
        (Eq (Var 'a) (Var 'b))))

#|
(define reversible-prog
  (IfFi (Gth (Var 'a) (Var 'b))
        (Assign^ 'a (Var 'b)) ; 'a = a ^ b
        (Assign^ 'b (Var 'a)) ; 'b = b ^ a
        (Gth (Var 'a) (Var 'b)))) ;(bool-expr #:depth 10))) ; We want it to find (Gth (Var 'a) (Var 'b))
(define (janus-view val)
  (bitvector->natural val))
|#




(define (verify-reversibility)
  (define result (verify (exec my-prog4 st0)))
  
  (cond
    [(sat? result)
     (define a-val (evaluate a result))
     (define b-val (evaluate b result))
     (printf "Counterexample found:\n")
     (printf "a: ~a, b: ~a\n" a-val b-val)]
    [(unsat? result)
     (printf "Verification successful!\n")]
    [else (printf "Unknown result\n")]))
(verify-reversibility)
|#

;; Synthesis setup

#|
(struct Var (x) #:transparent)
(struct Int (v) #:transparent)
(struct Add (a b) #:transparent)
(struct Minus (a b) #:transparent)
(struct Mul (a b) #:transparent)
(struct Div (a b) #:transparent)
(struct Mod (a b) #:transparent)
(struct And (a b) #:transparent)
(struct Or (a b) #:transparent)
(struct Eq (a b) #:transparent)
(struct Neq (a b) #:transparent)
(struct Lth (a b) #:transparent)
(struct Gth (a b) #:transparent)
(struct Leq (a b) #:transparent)
(struct Geq (a b) #:transparent)
|#


; (define-grammar (bool-expr)
;   [bool-expr (choose ((boolop) (bool-expr) (bool-expr))
;                      ((compop) (int-expr) (int-expr)))]
;   [int-expr  (choose (Var 'a) (Var 'b)
;                      (Int (?? integer?))
;                      ((intop) (int-expr) (int-expr)))]
;   [boolop (choose And Or)]
;   [compop (choose Eq Neq Lth Gth Leq Geq)]
;   [intop  (choose Add Minus Mul Div Mod)])

; (define-grammar (bool-expr)  ; Grammar of int32 expressions over two inputs:
;   [bool-expr
;    (choose ((boolop) (bool-expr) (bool-expr))
;            ((compop) (int-expr) (int-expr)))]
;   [int-expr ; TODO: Is there a way here to make it so we don't have to put all of these variables manually?
;    (choose (Var 'a) (Var 'b)
;            (Int (?? integer?))
;            ((intop) (int-expr) (int-expr)))]
;   [boolop
;    (choose And Or)]
;   [compop
;    (choose Eq Neq Lth Gth Leq Geq)]
;   [intop
;    (choose Add Minus Mul Div Mod)])


#|
(define reversible-prog
  (IfFi (Gth (Var 'a) (Var 'b))
        (Assign^ 'a (Var 'b)) ; 'a = a ^ b
        (Assign^ 'b (Var 'a)) ; 'b = b ^ a
        (Gth (Var 'a) (Var 'b)))) ;(bool-expr #:depth 10))) ; We want it to find (Gth (Var 'a) (Var 'b))
|#

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; State
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
; (struct State (a b) #:transparent)

; (define (get2 st x)
;   (match x
;     ['a (State-a st)]
;     ['b (State-b st)]))

; (define (set2 st x v)
;   (match x
;     ['a (State v (State-b st))]
;     ['b (State (State-a st) v)]))

; (set! get get2)
; (set! set set2)

; (define my-prog4
;   (IfFi (Eq (Var 'a) (Var 'b))
;         (Skip)
;         (Skip)
;         ;(Eq (Var 'a) (Var 'b))))
;         (bool-expr #:depth 1)))

; (define (check-prog prog a b)
;   (define st1 (State a b))
;   (exec prog st1))

; (define-symbolic a b integer?)

; (define sol
;   (time
;   (synthesize
;    #:forall (list a b)
;    #:guarantee (check-prog my-prog4 a b))) ; Fixed the 'v' to 'b'
;   )

; ;; Evaluate and print the solution
; (if (sat? sol)
;     (begin
;       (printf "Synthesis successful!\n")
;       ;; Apply the solution (sol) to your original program structure
;       (define finalized-prog (evaluate my-prog4 sol))
;       (pretty-print finalized-prog)) ; pretty-print is better for nested structs
;     (printf "Synthesis failed.\n"))