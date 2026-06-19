#lang rosette/safe

(require rosette/lib/match)
(require rosette/lib/synthax)
(require racket/sandbox)
;(require (only-in racket/base sqrt)) ; needed for reference implementation
(require
  (only-in racket/base
           sqrt
           with-handlers
           exn:fail?
           exn-message))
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
; rosette/safe doesn't have xor for arbitrary precision integers
; (struct Xor (a b) #:transparent)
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
    [(Var x) (get st x)]
    [(Int v) v]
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
     (let* ([val-a (eval-expr a st)]
            [val-b (eval-expr b st)])
           (begin
            ; Without this it seems to synthesize b to be 0, which will result in an error
            (assert (> val-b 0))
            (modulo val-a val-b)))]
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
; rosette/safe doesn't have xor for arbitrary precision integers
; (struct Assign^ (x e) #:transparent)
(struct IfFi (c1 s1 s2 c2) #:transparent)
(struct Loop (from_c do_s loop_s until_c) #:transparent)

(define MAX_ITERATIONS 15)

(define (exec s st)
  (match s
    [(Seq s1 s2)
     (let* ([st_ (exec s1 st)])
           (exec s2 st_))]
    [(Skip) st]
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
(define (print_result program sol)
  (if (sat? sol)
      (begin
        (printf "Synthesis successful!\n")
        (define finalized-prog (evaluate program sol))
        (pretty-print finalized-prog))
      (printf "Synthesis failed.\n"))
  (clear-vc!))

(define run_all_experiments #t)
;;----------------------------------------------
;; Simple Conditional
;;----------------------------------------------
(define run_simple_conditional #f)
(when (or run_all_experiments run_simple_conditional)
  (printf "----------------------------------------------\n")
  (printf " Synthesizing Simple Conditional\n")
  (printf "----------------------------------------------\n")
  ; Program
  (define program
    (IfFi (Geq (Var 'x) (Var 'y))
          (Seq
            (Assign+ 'diff (Var 'x))
            (Assign- 'diff (Var 'y)))
          (Seq
            (Assign+ 'diff (Var 'y))
            (Assign- 'diff (Var 'x)))
          (bool-expr #:depth 1))) ; Expect: (Geq (Var 'x) (Var 'y))
  
  ; Defining state
  (struct State (x y diff) #:transparent)
  (define (get_ st x)
    (match x
      ['x    (State-x st)]
      ['y    (State-y st)]
      ['diff (State-diff st)]))
  (define (set_ st x v)
    (match x
      ['x    (State  v          (State-y st) (State-diff st))]
      ['x    (State (State-x st) v           (State-diff st))]
      ['diff (State (State-x st) (State-y st) v)]))
  (set! get get_)
  (set! set set_)
  ; Defining the grammar 
  (define-grammar (bool-expr)
    [bool-expr (choose ((boolop) (bool-expr) (bool-expr))
                      ((compop) (int-expr) (int-expr)))]
    [int-expr  (choose (Var 'x) (Var 'y) (Var 'diff)
                      (Int (?? integer?))
                      ((intop) (int-expr) (int-expr)))]
    [boolop (choose And Or)]
    [compop (choose Eq Neq Lth Gth Leq Geq)]
    [intop  (choose Add Minus Mul Div Mod)])
  
  (define-symbolic x y diff integer?)
  ; Synthesizing without assumptions
  (begin
    (printf "* Synthesizing Without Assumption *\n")
    (define sol
      (time
      (synthesize
      #:forall (list x y diff)
      #:guarantee (begin
                    (define st (State x y diff))
                    (exec program st)))))
    (print_result program sol))
  ; Synthesizing with assumptions
  (begin
    (printf "\n* Synthesizing With Assumption (x > 0 /\\ y > 0 /\\ diff = 0) *\n")
    (define sol_
      (time
      (synthesize
      #:forall (list x y diff)
      #:guarantee (begin
                    (assume (and (> x 0) (> y 0) (= diff 0)))
                    (define st (State x y diff))
                    (exec program st)))))
    (print_result program sol_)))

;;----------------------------------------------
;; Simple Loop (Free Fall)
;;----------------------------------------------
(define run_simple_loop #f)
(when (or run_all_experiments run_simple_loop)
  (printf "----------------------------------------------\n")
  (printf " Simple Loop (Free Fall)\n")
  (printf "----------------------------------------------\n")
  (define program
    (Loop
      (bool-expr #:depth 1) ;Expect: (Eq (Var 't) (Int 0))
      (Skip)
      (Seq
        (Assign+ 'v (Int 10))
        (Seq
          (Assign+ 'h (Minus (Div (Int 10) (Int 2)) (Var 'v)))
          (Assign+ 't (Int 1))))
      (Eq (Var 't) (Var 'tend))))
  
  ; Defining state
  (struct State (t v h tend) #:transparent)
  (define (get_ st x)
    (match x
      ['t    (State-t st)]
      ['v    (State-v st)]
      ['h    (State-h st)]
      ['tend (State-tend st)]))
  (define (set_ st x v)
    (match x
      ['t    (State  v           (State-v st) (State-h st) (State-tend st))]
      ['v    (State (State-t st)  v           (State-h st) (State-tend st))]
      ['h    (State (State-t st) (State-v st)  v           (State-tend st))]
      ['tend (State (State-t st) (State-v st) (State-h st)  v)]))
  (set! get get_)
  (set! set set_)

  ; Defining the grammar 
  (define-grammar (bool-expr)
    [bool-expr (choose ((boolop) (bool-expr) (bool-expr))
                      ((compop) (int-expr) (int-expr)))]
    [int-expr  (choose (Var 't) (Var 'v) (Var 'h) (Var 'tend)
                      (Int (?? integer?))
                      ((intop) (int-expr) (int-expr)))]
    [boolop (choose And Or)]
    [compop (choose Eq Neq Lth Gth Leq Geq)]
    [intop  (choose Add Minus Mul Div Mod)])
  
  (define-symbolic t v h tend integer?)
  ; Synthesizing without assumptions
  (begin
    (printf "* Synthesizing Without Assumption *\n")
    (define sol
      (time
      (synthesize
      #:forall (list t v h tend)
      #:guarantee (begin
                    (define st (State t v h tend))
                    (exec program st)))))
    (print_result program sol))
  ; Synthesizing with assumptions
  (begin
    (printf "\n* Synthesizing With Assumption (t = 0) (i.e. with the original assertion) *\n")
    (define sol_
      (time
      (synthesize
      #:forall (list t v h tend)
      #:guarantee (begin
                    (assume (= t 0))
                    (define st (State t v h tend))
                    (exec program st)))))
    (print_result program sol_))
  ; Synthesizing from examples
  (define (assert-all-examples ex-list)
    (cond
      [(null? ex-list) (void)] ; Base case: nothing left to assert
      [else
      (let* ([ex (car ex-list)]
              [in-st (car ex)]
              [expected-h (cdr ex)]
              [out-st (exec program in-st)])
        (assert (= (State-h out-st) expected-h))
        (assert-all-examples (cdr ex-list)))])) ; Tail recursion
  (begin
    (printf "\n* Synthesizing From 1 Example *\n")
    (define examples
      (list
        (cons (State 0 3  10 1)  2)))
    (define sol__
      (time
      (synthesize
        #:forall '()
        #:guarantee (assert-all-examples examples))))
    (print_result program sol__))
  (begin
    (printf "\n* Synthesizing From 2 Examples *\n")
    (define examples_
      (list
        (cons (State 0 3  10 1)  2)
        (cons (State 0 0 150 5) 25)))
    (define sol___
      (time
      (synthesize
        #:forall '() ; No symbolic variables to universally quantify
        #:guarantee (assert-all-examples examples_))))
    (print_result program sol___))
  (begin
    (printf "\n* Synthesizing From 3 Examples *\n")
    (define examples__
      (list
        (cons (State 0 3  10 1)   2)
        (cons (State 0 0 150 5)  25)
        (cons (State 0 0 176 3) 131)))
    (define sol____
      (time
      (synthesize
        #:forall '() ; No symbolic variables to universally quantify
        #:guarantee (assert-all-examples examples__))))
    (print_result program sol____))
  ; Synthesizing from reference implementation
  (define (target-free-fall t v h tend)
    (if (= t tend)
        (State t v h tend)
        (target-free-fall (+ t 1) (+ v 10) (+ h (- (/ 10 2) v)))))
  (begin
    (printf "\n* Synthesizing With Reference Implementation *\n")
    (define sol_____
      (time
      (synthesize
      #:forall (list t v h tend)
      #:guarantee (begin
                    (define st (State t v h tend))
                    (define st_ (exec program st))
                    (assert (= st_ (target-free-fall t v h tend)))))))
    (print_result program sol__)))

;;----------------------------------------------
;; Fibonacci
;;----------------------------------------------
(define run_fibonacci #f)
(when (or run_all_experiments run_fibonacci)
  (printf "----------------------------------------------\n")
  (printf " Synthesizing Fibonacci\n")
  (printf "----------------------------------------------\n")
  ; Program
  (define program
    (Loop
      (bool-expr #:depth 1) ; Expect (Eq (Var 'i) (Var 'n))
      (Seq
        (Assign+ 'x1 (Var 'x2))
        (Seq
          (Swap 'x1 'x2)
          (Assign- 'i (Int 1))))
      (Skip)
      (Eq (Var 'i) (Int 2))))
  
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

  ; Defining the grammar 
  (define-grammar (bool-expr)
    [bool-expr (choose ((boolop) (bool-expr) (bool-expr))
                      ((compop) (int-expr) (int-expr)))]
    [int-expr  (choose (Var 'n) (Var 'i) (Var 'x1) (Var 'x2)
                      (Int (?? integer?))
                      ((intop) (int-expr) (int-expr)))]
    [boolop (choose And Or)]
    [compop (choose Eq Neq Lth Gth Leq Geq)]
    [intop  (choose Add Minus Mul Div Mod)])
  
  (define-symbolic n i x1 x2 integer?)
  
  ; Synthesizing without assumptions
  (begin
    (printf "* Synthesizing Without Assumption *\n")

    (define sol
      (time
      (synthesize
      #:forall (list n i x1 x2)
      #:guarantee (begin
                    (define st (State n i x1 x2))
                    (exec program st)))))
    (print_result program sol))
  ; Synthesizing with assumptions
  (begin
    (printf "\n* Synthesizing With 1 Assumption (n > 2) *\n")
    (define sol_
      (time
      (synthesize
      #:forall (list n i x1 x2)
      #:guarantee (begin
                    (define st (State n i x1 x2))
                    (assume (and (> n 2)))
                    (exec program st)))))
    (print_result program sol_))
  (begin
    (printf "\n* Synthesizing With 3 Assumptions (n > 2 /\\ x1 = 1 /\\ x2 = 1) *\n")
    (define sol__
      (time
      (synthesize
      #:forall (list n i x1 x2)
      #:guarantee (begin
                    (define st (State n i x1 x2))
                    (assume (and (> n 2) (= x1 1) (= x2 1)))
                    (exec program st)))))
    (print_result program sol__))
  (begin
    (printf "\n* Synthesizing With 4 Assumptions (n > 2 /\\ x1 = 1 /\\ x2 = 1 /\\ i = n)")
    (printf "\n  (i.e. with the original assertion)  *\n")
    (define sol___
      (time
      (synthesize
      #:forall (list n i x1 x2)
      #:guarantee (begin
                    (define st (State n i x1 x2))
                    (assume (and (> n 2) (= x1 1) (= x2 1) (= i n)))
                    (exec program st)))))
    (print_result program sol___))
  ; Synthesizing from examples
  (define (assert-all-examples ex-list)
    (cond
      [(null? ex-list) (void)] ; Base case: nothing left to assert
      [else
       (let* ([ex (car ex-list)]
              [in-st (car ex)]
              [expected-x2 (cdr ex)]
              [out-st (exec program in-st)])
         (assert (= (State-x2 out-st) expected-x2))
         (assert-all-examples (cdr ex-list)))])) ; Tail recursion
  (begin
    (printf "\n* Synthesizing From 1 Example *\n")
    (define examples
      (list
        (cons (State 3 3 1 1) 2))) ; fib(3) = 2
    (define sol____
      (time
      (synthesize
        #:forall '()
        #:guarantee (assert-all-examples examples))))
    (print_result program sol____))
  (begin
    (printf "\n* Synthesizing From 2 Examples *\n")
    (define examples_
      (list
        (cons (State 3 3 1 1) 2)   ; fib(3) = 2
        (cons (State 4 4 1 1) 3))) ; fib(4) = 3
    (define sol_____
      (time
      (synthesize
        #:forall '() ; No symbolic variables to universally quantify
        #:guarantee (assert-all-examples examples_))))
    (print_result program sol_____))
  (begin
    (printf "\n* Synthesizing From 3 Examples *\n")
    (define examples__
      (list
        (cons (State 3 3 1 1) 2)   ; fib(3) = 2
        (cons (State 4 4 1 1) 3)   ; fib(4) = 3
        (cons (State 5 5 1 1) 5))) ; fib(5) = 5
    (define sol______
      (time
      (synthesize
        #:forall '() ; No symbolic variables to universally quantify
        #:guarantee (assert-all-examples examples__))))
    (print_result program sol______))
  ; Synthesizing from reference implementation
  (define (target-fib n)
    (if (<= n 2)
        1
        (+ (target-fib (- n 1)) (target-fib (- n 2)))))
  (begin
    (printf "\n* Synthesizing From Reference Implementation Without Assumptions *\n")
    (define sol_______
      (with-handlers ([exn:fail?
        (lambda (e)
          (printf "Verification timed out or failed: ~a\n"
                  (exn-message e))
          'timeout)])
      (with-deep-time-limit (* 60 30) ; Run for 30 minutes
      (time
      (synthesize
      #:forall (list n i x1 x2)
      #:guarantee (begin
                    (define st (State n i x1 x2))
                    (define final-st (exec program st))
                    (assert (= (State-x2 final-st) (target-fib n)))))))))
    (print_result program sol_______))
  (begin
    (printf "\n* Synthesizing From Reference Implementation With Assumptions")
    (printf "\n  Bounding #iterations (n > 2 /\\ n <= MAX_ITERATIONS) *\n")
    (define sol________
      (with-handlers ([exn:fail?
        (lambda (e)
          (printf "Verification timed out or failed: ~a\n"
                  (exn-message e))
          'timeout)])
      (with-deep-time-limit (* 60 30) ; Run for 30 minutes
      (time
      (synthesize
      #:forall (list n i x1 x2)
      #:guarantee (begin
                    (define st (State n i x1 x2))
                    (assume (and (> n 2) (<= n MAX_ITERATIONS)))
                    (define final-st (exec program st))
                    (assert (= (State-x2 final-st) (target-fib n)))))))))
    (print_result program sol________)))

;;----------------------------------------------
;; Square Root
;;----------------------------------------------
(define run_root #f)
(when (or run_all_experiments run_root)
  (printf "----------------------------------------------\n")
  (printf " Synthesizing Square Root\n")
  (printf "----------------------------------------------\n")
  ; Program (with choices for which assertion to try to synthesize)
  (define (program_generator synth1 synth2 synth3)
    (Seq
      (Assign+ 'bit (Int 1))
      (Seq
        (Loop
          (if synth1
            (bool-expr #:depth 1)
            (Eq (Var 'bit) (Int 1))); What we expect
          (Skip)
          (Seq
            (Assign+ 'z (Var 'bit))
            (Seq
              (Assign+ 'bit (Var 'z))
              (Assign- 'z (Div (Var 'bit) (Int 2)))))
          (Gth (Mul (Var 'bit) (Var 'bit)) (Var 'num)))
        (Seq
          (Loop
            (if synth2
              (bool-expr #:depth 2)
              (Gth (Mul (Var 'bit) (Var 'bit)) (Var 'num))) ; What we expect
            (Seq
              (Assign+ 'z (Div (Var 'bit) (Int 2)))
              (Seq
                (Assign- 'bit (Var 'z))
                (Seq
                  (Assign- 'z (Var 'bit))
                  (IfFi
                    (Leq
                     (Mul (Add (Var 'root) (Var 'bit)) (Add (Var 'root) (Var 'bit)))
                     (Var 'num))
                    (Assign+ 'root (Var 'bit))
                    (Skip)
                    (if synth3
                      (bool-expr #:depth 3)
                      ; What we expect
                      (Neq (Mod (Div (Var 'root) (Var 'bit)) (Int 2)) (Int 0)))))))
            (Skip)
            (Eq (Var 'bit) (Int 1)))
          (Seq
            (Assign- 'bit (Int 1))
            (Assign- 'num (Mul (Var 'root) (Var 'root))))))))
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
  
  ; Defining the grammar
  (define-grammar (bool-expr)
    [bool-expr (choose ((boolop) (bool-expr) (bool-expr))
                      ((compop) (int-expr) (int-expr)))]
    [int-expr  (choose (Var 'num) (Var 'root) (Var 'z) (Var 'bit)
                      (Int (?? integer?))
                      ((intop) (int-expr) (int-expr)))]
    [boolop (choose And Or)]
    [compop (choose Eq Neq Lth Gth Leq Geq)]
    [intop  (choose Add Minus Mul Div Mod)])
  
  (define-symbolic num root z bit integer?)

  (define (try_synthesizing assumptions_time_limit
                            examples_time_limit
                            reference_time_limit
                            program)
    ; Synthesizing without assumptions
    ; This resulted in the following error:
    ; expected a procedure that can be applied to arguments given: (unknown)
    ; I have not been able to track down what the cause of this is.
    #|
    (begin
      (printf "* Synthesizing Without Assumption *\n")
      (define sol
        (time
        (synthesize
        #:forall (list num root z bit)
        #:guarantee (begin
                      (define st (State num root z bit))
                      (exec program st)))))
      (print_result program sol))
    |#
    
    ; Synthesizing with assumptions
    (begin
      (printf "\n* Synthesizing With Assumptions ")
      (printf "(num >= 1 /\\ root = 0 /\\ z = 0 /\\ bit = 0) *\n")
      (define sol_
        (with-handlers ([exn:fail?
          (lambda (e)
            (printf "Verification timed out or failed: ~a\n"
                    (exn-message e))
            'timeout)])
        (with-deep-time-limit assumptions_time_limit
        (time
        (synthesize
        #:forall (list num root z bit)
        #:guarantee (begin
                      (define st (State num root z bit))
                      (assume (and (>= num 1) (= root 0) (= z 0) (= bit 0)))
                      (exec program st)))))))
      (print_result program sol_))
    ; Synthesizing from examples
    (define (make-example res)
      (cons (State (* res res) 0 0 0) res))
    (define (assert-all-examples ex-list)
      (cond
        [(null? ex-list) (void)] ; Base case: nothing left to assert
        [else
        (let* ([ex (car ex-list)]
                [in-st (car ex)]
                [expected-root (cdr ex)]
                [out-st (exec program in-st)])
          (assert (= (State-root out-st) expected-root))
          (assert-all-examples (cdr ex-list)))])) ; Tail recursion
    (begin
      (printf "\n* Synthesizing From 1 Example *\n")
      (define sol__
        (with-handlers ([exn:fail?
          (lambda (e)
            (printf "Verification timed out or failed: ~a\n"
                    (exn-message e))
            'timeout)])
        (with-deep-time-limit examples_time_limit
        (time
        (synthesize
          #:forall '() ; No symbolic variables to universally quantify
          #:guarantee (assert-all-examples (list (make-example 2))))))))
      (print_result program sol__))
    (begin
      (printf "\n* Synthesizing From 2 Examples *\n")
      (define sol___
        (with-handlers ([exn:fail?
          (lambda (e)
            (printf "Verification timed out or failed: ~a\n"
                    (exn-message e))
            'timeout)])
        (with-deep-time-limit examples_time_limit
        (time
        (synthesize
          #:forall '() ; No symbolic variables to universally quantify
          #:guarantee (assert-all-examples (list (make-example 2)
                                                 (make-example 3))))))))
      (print_result program sol___))
    (begin
      (printf "\n* Synthesizing From 3 Examples *\n")
      (define sol____
        (with-handlers ([exn:fail?
          (lambda (e)
            (printf "Verification timed out or failed: ~a\n"
                    (exn-message e))
            'timeout)])
        (with-deep-time-limit examples_time_limit
        (time
        (synthesize
          #:forall '() ; No symbolic variables to universally quantify
          #:guarantee (assert-all-examples (list (make-example 2)
                                                 (make-example 3)
                                                 (make-example 4))))))))
      (print_result program sol____))
    (begin
      (printf "\n* Synthesizing From 4 Examples *\n")
      (define sol_____
        (with-handlers ([exn:fail?
          (lambda (e)
            (printf "Verification timed out or failed: ~a\n"
                    (exn-message e))
            'timeout)])
        (with-deep-time-limit examples_time_limit
        (time
        (synthesize
          #:forall '() ; No symbolic variables to universally quantify
          #:guarantee (assert-all-examples (list (make-example 2)
                                                 (make-example 3)
                                                 (make-example 4)
                                                 (make-example 5))))))))
      (print_result program sol_____))
    ; Synthesizing from reference implementation
    (begin
      (printf "\n* Synthesizing From Reference Implementation Without Assumptions *\n")
      (define sol______
        (with-handlers ([exn:fail?
          (lambda (e)
            (printf "Verification timed out or failed: ~a\n"
                    (exn-message e))
            'timeout)])
        (with-deep-time-limit reference_time_limit
        (time
        (synthesize
        #:forall (list num root z bit)
        #:guarantee (begin
                      (define st (State num root z bit))
                      (define st_out  (exec program st))
                      (assert (= (get st_out 'num) (floor (sqrt num))))))))))
      (print_result program sol______))
    (begin
      (printf "\n* Synthesizing From Reference Implementation With Assumptions *\n")
      (define sol_______
        (with-handlers ([exn:fail?
          (lambda (e)
            (printf "Verification timed out or failed: ~a\n"
                    (exn-message e))
            'timeout)])
        (with-deep-time-limit reference_time_limit
        (time
        (synthesize
        #:forall (list num root z bit)
        #:guarantee (begin
                      (define st (State num root z bit))
                      (assume (and (>= num 1) (= root 0) (= z 0) (= bit 0)))
                      (define st_out  (exec program st))
                      (assert (= (get st_out 'num) (floor (sqrt num))))))))))
      (print_result program sol_______)))
  ; The smaller time-limits are based on experience from running it and
  ; the larger time-limis are things that we expect to not be able to synthesize
  ; within "reasonable" time.
  (printf "|| Synthesizing Only First Loop Assertion ||\n")
  (try_synthesizing (* 60 15) 60 10 (program_generator #t #f #f))
  (printf "|| Synthesizing Only Second Loop Assertion ||\n")
  (try_synthesizing (* 60 15) 30 10 (program_generator #f #t #f))
  (printf "|| Synthesizing Only Conditional Assertion ||\n")
  (try_synthesizing (* 60 15) (* 60 15) (* 60 15) (program_generator #f #f #t))
  (printf "|| Synthesizing All 3 Assertions ||\n")
  (try_synthesizing (* 60 15) (* 60 15) (* 60 15) (program_generator #t #t #t)))