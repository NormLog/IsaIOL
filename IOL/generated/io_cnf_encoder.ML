structure IO_CNF_Encoder : sig
  datatype 'a pformula = Atom of 'a | Bottom | Neg of 'a pformula |
    Conj of 'a pformula * 'a pformula | Disj of 'a pformula * 'a pformula
  type nat
  val dimacs_cnf : string pformula list -> (IntInf.int list) list
  val string_compile_cnf : string pformula list -> ((nat * bool) list) list
end = struct

type 'a equal = {equal : 'a -> 'a -> bool};
val equal = #equal : 'a equal -> 'a -> 'a -> bool;

val equal_literal = {equal = (fn a => fn b => ((a : string) = b))} :
  string equal;

datatype num = One | Bit0 of num | Bit1 of num;

val one_integera : IntInf.int = (1 : IntInf.int);

type 'a one = {one : 'a};
val one = #one : 'a one -> 'a;

val one_integer = {one = one_integera} : IntInf.int one;

type 'a plus = {plus : 'a -> 'a -> 'a};
val plus = #plus : 'a plus -> 'a -> 'a -> 'a;

val plus_integer = {plus = (fn a => fn b => IntInf.+ (a, b))} : IntInf.int plus;

type 'a zero = {zero : 'a};
val zero = #zero : 'a zero -> 'a;

val zero_integer = {zero = (0 : IntInf.int)} : IntInf.int zero;

type 'a semigroup_add = {plus_semigroup_add : 'a plus};
val plus_semigroup_add = #plus_semigroup_add : 'a semigroup_add -> 'a plus;

type 'a numeral =
  {one_numeral : 'a one, semigroup_add_numeral : 'a semigroup_add};
val one_numeral = #one_numeral : 'a numeral -> 'a one;
val semigroup_add_numeral = #semigroup_add_numeral :
  'a numeral -> 'a semigroup_add;

val semigroup_add_integer = {plus_semigroup_add = plus_integer} :
  IntInf.int semigroup_add;

val numeral_integer =
  {one_numeral = one_integer, semigroup_add_numeral = semigroup_add_integer} :
  IntInf.int numeral;

type 'a times = {times : 'a -> 'a -> 'a};
val times = #times : 'a times -> 'a -> 'a -> 'a;

type 'a power = {one_power : 'a one, times_power : 'a times};
val one_power = #one_power : 'a power -> 'a one;
val times_power = #times_power : 'a power -> 'a times;

val times_integer = {times = (fn a => fn b => IntInf.* (a, b))} :
  IntInf.int times;

val power_integer = {one_power = one_integer, times_power = times_integer} :
  IntInf.int power;

type 'a ab_semigroup_add = {semigroup_add_ab_semigroup_add : 'a semigroup_add};
val semigroup_add_ab_semigroup_add = #semigroup_add_ab_semigroup_add :
  'a ab_semigroup_add -> 'a semigroup_add;

type 'a semigroup_mult = {times_semigroup_mult : 'a times};
val times_semigroup_mult = #times_semigroup_mult :
  'a semigroup_mult -> 'a times;

type 'a semiring =
  {ab_semigroup_add_semiring : 'a ab_semigroup_add,
    semigroup_mult_semiring : 'a semigroup_mult};
val ab_semigroup_add_semiring = #ab_semigroup_add_semiring :
  'a semiring -> 'a ab_semigroup_add;
val semigroup_mult_semiring = #semigroup_mult_semiring :
  'a semiring -> 'a semigroup_mult;

val ab_semigroup_add_integer =
  {semigroup_add_ab_semigroup_add = semigroup_add_integer} :
  IntInf.int ab_semigroup_add;

val semigroup_mult_integer = {times_semigroup_mult = times_integer} :
  IntInf.int semigroup_mult;

val semiring_integer =
  {ab_semigroup_add_semiring = ab_semigroup_add_integer,
    semigroup_mult_semiring = semigroup_mult_integer}
  : IntInf.int semiring;

type 'a mult_zero = {times_mult_zero : 'a times, zero_mult_zero : 'a zero};
val times_mult_zero = #times_mult_zero : 'a mult_zero -> 'a times;
val zero_mult_zero = #zero_mult_zero : 'a mult_zero -> 'a zero;

val mult_zero_integer =
  {times_mult_zero = times_integer, zero_mult_zero = zero_integer} :
  IntInf.int mult_zero;

type 'a monoid_add =
  {semigroup_add_monoid_add : 'a semigroup_add, zero_monoid_add : 'a zero};
val semigroup_add_monoid_add = #semigroup_add_monoid_add :
  'a monoid_add -> 'a semigroup_add;
val zero_monoid_add = #zero_monoid_add : 'a monoid_add -> 'a zero;

type 'a comm_monoid_add =
  {ab_semigroup_add_comm_monoid_add : 'a ab_semigroup_add,
    monoid_add_comm_monoid_add : 'a monoid_add};
val ab_semigroup_add_comm_monoid_add = #ab_semigroup_add_comm_monoid_add :
  'a comm_monoid_add -> 'a ab_semigroup_add;
val monoid_add_comm_monoid_add = #monoid_add_comm_monoid_add :
  'a comm_monoid_add -> 'a monoid_add;

type 'a semiring_0 =
  {comm_monoid_add_semiring_0 : 'a comm_monoid_add,
    mult_zero_semiring_0 : 'a mult_zero, semiring_semiring_0 : 'a semiring};
val comm_monoid_add_semiring_0 = #comm_monoid_add_semiring_0 :
  'a semiring_0 -> 'a comm_monoid_add;
val mult_zero_semiring_0 = #mult_zero_semiring_0 :
  'a semiring_0 -> 'a mult_zero;
val semiring_semiring_0 = #semiring_semiring_0 : 'a semiring_0 -> 'a semiring;

val monoid_add_integer =
  {semigroup_add_monoid_add = semigroup_add_integer,
    zero_monoid_add = zero_integer}
  : IntInf.int monoid_add;

val comm_monoid_add_integer =
  {ab_semigroup_add_comm_monoid_add = ab_semigroup_add_integer,
    monoid_add_comm_monoid_add = monoid_add_integer}
  : IntInf.int comm_monoid_add;

val semiring_0_integer =
  {comm_monoid_add_semiring_0 = comm_monoid_add_integer,
    mult_zero_semiring_0 = mult_zero_integer,
    semiring_semiring_0 = semiring_integer}
  : IntInf.int semiring_0;

type 'a monoid_mult =
  {semigroup_mult_monoid_mult : 'a semigroup_mult,
    power_monoid_mult : 'a power};
val semigroup_mult_monoid_mult = #semigroup_mult_monoid_mult :
  'a monoid_mult -> 'a semigroup_mult;
val power_monoid_mult = #power_monoid_mult : 'a monoid_mult -> 'a power;

type 'a semiring_numeral =
  {monoid_mult_semiring_numeral : 'a monoid_mult,
    numeral_semiring_numeral : 'a numeral,
    semiring_semiring_numeral : 'a semiring};
val monoid_mult_semiring_numeral = #monoid_mult_semiring_numeral :
  'a semiring_numeral -> 'a monoid_mult;
val numeral_semiring_numeral = #numeral_semiring_numeral :
  'a semiring_numeral -> 'a numeral;
val semiring_semiring_numeral = #semiring_semiring_numeral :
  'a semiring_numeral -> 'a semiring;

type 'a zero_neq_one = {one_zero_neq_one : 'a one, zero_zero_neq_one : 'a zero};
val one_zero_neq_one = #one_zero_neq_one : 'a zero_neq_one -> 'a one;
val zero_zero_neq_one = #zero_zero_neq_one : 'a zero_neq_one -> 'a zero;

type 'a semiring_1 =
  {semiring_numeral_semiring_1 : 'a semiring_numeral,
    semiring_0_semiring_1 : 'a semiring_0,
    zero_neq_one_semiring_1 : 'a zero_neq_one};
val semiring_numeral_semiring_1 = #semiring_numeral_semiring_1 :
  'a semiring_1 -> 'a semiring_numeral;
val semiring_0_semiring_1 = #semiring_0_semiring_1 :
  'a semiring_1 -> 'a semiring_0;
val zero_neq_one_semiring_1 = #zero_neq_one_semiring_1 :
  'a semiring_1 -> 'a zero_neq_one;

val monoid_mult_integer =
  {semigroup_mult_monoid_mult = semigroup_mult_integer,
    power_monoid_mult = power_integer}
  : IntInf.int monoid_mult;

val semiring_numeral_integer =
  {monoid_mult_semiring_numeral = monoid_mult_integer,
    numeral_semiring_numeral = numeral_integer,
    semiring_semiring_numeral = semiring_integer}
  : IntInf.int semiring_numeral;

val zero_neq_one_integer =
  {one_zero_neq_one = one_integer, zero_zero_neq_one = zero_integer} :
  IntInf.int zero_neq_one;

val semiring_1_integer =
  {semiring_numeral_semiring_1 = semiring_numeral_integer,
    semiring_0_semiring_1 = semiring_0_integer,
    zero_neq_one_semiring_1 = zero_neq_one_integer}
  : IntInf.int semiring_1;

datatype 'a pformula = Atom of 'a | Bottom | Neg of 'a pformula |
  Conj of 'a pformula * 'a pformula | Disj of 'a pformula * 'a pformula;

fun eq A_ a b = equal A_ a b;

fun equal_pformulaa A_ (Conj (x41, x42)) (Disj (x51, x52)) = false
  | equal_pformulaa A_ (Disj (x51, x52)) (Conj (x41, x42)) = false
  | equal_pformulaa A_ (Neg x3) (Disj (x51, x52)) = false
  | equal_pformulaa A_ (Disj (x51, x52)) (Neg x3) = false
  | equal_pformulaa A_ (Neg x3) (Conj (x41, x42)) = false
  | equal_pformulaa A_ (Conj (x41, x42)) (Neg x3) = false
  | equal_pformulaa A_ Bottom (Disj (x51, x52)) = false
  | equal_pformulaa A_ (Disj (x51, x52)) Bottom = false
  | equal_pformulaa A_ Bottom (Conj (x41, x42)) = false
  | equal_pformulaa A_ (Conj (x41, x42)) Bottom = false
  | equal_pformulaa A_ Bottom (Neg x3) = false
  | equal_pformulaa A_ (Neg x3) Bottom = false
  | equal_pformulaa A_ (Atom x1) (Disj (x51, x52)) = false
  | equal_pformulaa A_ (Disj (x51, x52)) (Atom x1) = false
  | equal_pformulaa A_ (Atom x1) (Conj (x41, x42)) = false
  | equal_pformulaa A_ (Conj (x41, x42)) (Atom x1) = false
  | equal_pformulaa A_ (Atom x1) (Neg x3) = false
  | equal_pformulaa A_ (Neg x3) (Atom x1) = false
  | equal_pformulaa A_ (Atom x1) Bottom = false
  | equal_pformulaa A_ Bottom (Atom x1) = false
  | equal_pformulaa A_ (Disj (x51, x52)) (Disj (y51, y52)) =
    equal_pformulaa A_ x51 y51 andalso equal_pformulaa A_ x52 y52
  | equal_pformulaa A_ (Conj (x41, x42)) (Conj (y41, y42)) =
    equal_pformulaa A_ x41 y41 andalso equal_pformulaa A_ x42 y42
  | equal_pformulaa A_ (Neg x3) (Neg y3) = equal_pformulaa A_ x3 y3
  | equal_pformulaa A_ (Atom x1) (Atom y1) = eq A_ x1 y1
  | equal_pformulaa A_ Bottom Bottom = true;

fun equal_pformula A_ = {equal = equal_pformulaa A_} : 'a pformula equal;

datatype nat = Zero_nat | Suc of nat;

fun id x = (fn xa => xa) x;

fun maps f [] = []
  | maps f (x :: xs) = f x @ maps f xs;

fun foldr f [] = id
  | foldr f (x :: xs) = f x o foldr f xs;

fun concat xss = foldr (fn a => fn b => a @ b) xss [];

fun member A_ [] y = false
  | member A_ (x :: xs) y = eq A_ x y orelse member A_ xs y;

fun remdups A_ [] = []
  | remdups A_ (x :: xs) =
    (if member A_ xs x then remdups A_ xs else x :: remdups A_ xs);

fun map f [] = []
  | map f (x21 :: x22) = f x21 :: map f x22;

fun cnf_index A_ [] a = Zero_nat
  | cnf_index A_ (x :: xs) a =
    (if eq A_ x a then Zero_nat else Suc (cnf_index A_ xs a));

fun of_nat_aux A_ inc Zero_nat i = i
  | of_nat_aux A_ inc (Suc n) i = of_nat_aux A_ inc n (inc i);

fun of_nat A_ n =
  of_nat_aux A_
    (fn i =>
      plus ((plus_semigroup_add o semigroup_add_numeral o
              numeral_semiring_numeral o semiring_numeral_semiring_1)
             A_)
        i (one ((one_numeral o numeral_semiring_numeral o
                  semiring_numeral_semiring_1)
                 A_)))
    n (zero ((zero_mult_zero o mult_zero_semiring_0 o semiring_0_semiring_1)
              A_));

fun integer_of_nat x = of_nat semiring_1_integer x;

fun cnf_signed (n, b) =
  (if b then integer_of_nat (Suc n) else IntInf.~ (integer_of_nat (Suc n)));

fun cnf_definitions (Atom a) = []
  | cnf_definitions Bottom = [[(Bottom, false)]]
  | cnf_definitions (Neg p) =
    [[(Neg p, false), (p, false)], [(Neg p, true), (p, true)]] @
      cnf_definitions p
  | cnf_definitions (Conj (p, q)) =
    [[(Conj (p, q), false), (p, true)], [(Conj (p, q), false), (q, true)],
      [(Conj (p, q), true), (p, false), (q, false)]] @
      cnf_definitions p @ cnf_definitions q
  | cnf_definitions (Disj (p, q)) =
    [[(Disj (p, q), true), (p, false)], [(Disj (p, q), true), (q, false)],
      [(Disj (p, q), false), (p, true), (q, true)]] @
      cnf_definitions p @ cnf_definitions q;

fun formula_cnf ps = maps (fn p => [(p, true)] :: cnf_definitions p) ps;

fun fst (x1, x2) = x1;

fun cnf_variables A_ cs = remdups A_ (map fst (concat cs));

fun number_cnf A_ cs =
  map (map (fn (a, b) => (cnf_index A_ (cnf_variables A_ cs) a, b))) cs;

fun compile_cnf A_ ps = number_cnf (equal_pformula A_) (formula_cnf ps);

fun dimacs_cnf ps = map (map cnf_signed) (compile_cnf equal_literal ps);

fun string_compile_cnf x = compile_cnf equal_literal x;

end; (*struct IO_CNF_Encoder*)
