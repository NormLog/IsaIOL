structure IO_Backend_Engine : sig
  datatype 'a pformula = Atom of 'a | Bottom | Neg of 'a pformula |
    Conj of 'a pformula * 'a pformula | Disj of 'a pformula * 'a pformula
  type nat
  datatype io_mode = Simple | Basic | Reusable | Basic_Reusable
  val dimacs_cnf : string pformula list -> (IntInf.int list) list
  val runtime_sat : string pformula list -> bool
  val backend_answer :
    (string pformula list -> bool) ->
      bool -> (string pformula list) list -> string pformula -> bool
  val backend_prepare_basis :
    (string pformula list -> bool) ->
      bool ->
        io_mode ->
          (string pformula * string pformula) list ->
            string pformula list -> string pformula list
  val backend_decide :
    (string pformula list -> bool) ->
      bool ->
        io_mode ->
          (string pformula * string pformula) list ->
            string pformula list -> string pformula -> bool
  val runtime_decide :
    bool ->
      io_mode ->
        (string pformula * string pformula) list ->
          string pformula list -> string pformula -> bool
  val backend_id_family :
    (string pformula list -> bool) ->
      (string -> string pformula * string pformula) ->
        bool ->
          io_mode ->
            string list ->
              string pformula list -> string pformula list -> (string list) list
  val runtime_id_favor : string -> string list -> string list -> bool
  val runtime_id_family :
    (string -> string pformula * string pformula) ->
      bool ->
        io_mode ->
          string list ->
            string pformula list -> string pformula list -> (string list) list
  val backend_id_credulous :
    (string pformula list -> bool) ->
      (string list -> string list -> bool) ->
        (string -> string pformula * string pformula) ->
          bool ->
            io_mode ->
              string list ->
                string pformula list ->
                  string pformula list -> string pformula -> bool
  val backend_id_skeptical :
    (string pformula list -> bool) ->
      (string list -> string list -> bool) ->
        (string -> string pformula * string pformula) ->
          bool ->
            io_mode ->
              string list ->
                string pformula list ->
                  string pformula list -> string pformula -> bool
  val backend_selected_ids :
    (string pformula list -> bool) ->
      (string list -> string list -> bool) ->
        (string -> string pformula * string pformula) ->
          bool ->
            io_mode ->
              string list ->
                string pformula list ->
                  string pformula list -> (string list) list
  val backend_tier_preference :
    (string list) list -> string list -> string list -> bool
  val backend_direct_prepare_alternatives :
    (string pformula list -> bool) ->
      (string -> string pformula * string pformula) ->
        bool ->
          io_mode ->
            string pformula list ->
              (string list) list -> (string pformula list) list
  val backend_prepare_alternatives :
    (string pformula list -> bool) ->
      (string -> string pformula * string pformula) ->
        bool ->
          io_mode ->
            string pformula list ->
              (string list) list -> (string pformula list) list
  val backend_prepare_selected :
    (string pformula list -> bool) ->
      (string -> string pformula * string pformula) ->
        bool ->
          io_mode ->
            string pformula list ->
              bool * (string list) list -> (string pformula list) list
  val backend_direct_selected_ids :
    (string pformula list -> bool) ->
      (string list -> string list -> bool) ->
        (string -> string pformula * string pformula) ->
          bool ->
            io_mode ->
              string list ->
                string pformula list ->
                  string pformula list -> (string list) list
  val backend_adaptive_selected_ids :
    (string pformula list -> bool) ->
      (string list -> string list -> bool) ->
        (string -> string pformula * string pformula) ->
          bool ->
            io_mode ->
              string list ->
                string pformula list ->
                  string pformula list -> bool * (string list) list
  val runtime_id_preferred_skeptical :
    (string list -> string list -> bool) ->
      (string -> string pformula * string pformula) ->
        bool ->
          io_mode ->
            string list ->
              string pformula list ->
                string pformula list -> string pformula -> bool
end = struct

type 'a equal = {equal : 'a -> 'a -> bool};
val equal = #equal : 'a equal -> 'a -> 'a -> bool;

val equal_literal = {equal = (fn a => fn b => ((a : string) = b))} :
  string equal;

fun eq A_ a b = equal A_ a b;

fun equal_proda A_ B_ (x1, x2) (y1, y2) = eq A_ x1 y1 andalso eq B_ x2 y2;

fun equal_prod A_ B_ = {equal = equal_proda A_ B_} : ('a * 'b) equal;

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

datatype 'a mus_item = InputClause of 'a pformula |
  NormClause of ('a pformula * 'a pformula);

datatype io_mode = Simple | Basic | Reusable | Basic_Reusable;

fun id x = (fn xa => xa) x;

fun maps f [] = []
  | maps f (x :: xs) = f x @ maps f xs;

fun null [] = true
  | null (x :: xs) = false;

fun foldr f [] = id
  | foldr f (x :: xs) = f x o foldr f xs;

fun fun_upd A_ f a b = (fn x => (if eq A_ x a then b else f x));

fun concat xss = foldr (fn a => fn b => a @ b) xss [];

fun filter p [] = []
  | filter p (x :: xs) = (if p x then x :: filter p xs else filter p xs);

fun member A_ [] y = false
  | member A_ (x :: xs) y = eq A_ x y orelse member A_ xs y;

fun list_ex p [] = false
  | list_ex p (x :: xs) = p x orelse list_ex p xs;

fun remdups A_ [] = []
  | remdups A_ (x :: xs) =
    (if member A_ xs x then remdups A_ xs else x :: remdups A_ xs);

fun distinct A_ [] = true
  | distinct A_ (x :: xs) = not (member A_ xs x) andalso distinct A_ xs;

fun map f [] = []
  | map f (x21 :: x22) = f x21 :: map f x22;

fun map_filter f [] = []
  | map_filter f (x :: xs) =
    (case f x of NONE => map_filter f xs | SOME y => y :: map_filter f xs);

fun cnf_index A_ [] a = Zero_nat
  | cnf_index A_ (x :: xs) a =
    (if eq A_ x a then Zero_nat else Suc (cnf_index A_ xs a));

fun snd (x1, x2) = x2;

fun fst (x1, x2) = x1;

fun exec_material n = map (fn na => Disj (Neg (fst na), snd na)) n;

fun support_valuations A_ [] = [(fn _ => false)]
  | support_valuations A_ (a :: ats) =
    map (fn v => fun_upd A_ v a false) (support_valuations A_ ats) @
      map (fn v => fun_upd A_ v a true) (support_valuations A_ ats);

fun formula_atoms (Atom a) = [a]
  | formula_atoms Bottom = []
  | formula_atoms (Neg p) = formula_atoms p
  | formula_atoms (Conj (p, q)) = formula_atoms p @ formula_atoms q
  | formula_atoms (Disj (p, q)) = formula_atoms p @ formula_atoms q;

fun support_atoms A_ ps = remdups A_ (maps formula_atoms ps);

fun holds v (Atom a) = v a
  | holds v Bottom = false
  | holds v (Neg p) = not (holds v p)
  | holds v (Conj (p, q)) = holds v p andalso holds v q
  | holds v (Disj (p, q)) = holds v p orelse holds v q;

fun list_all p [] = true
  | list_all p (x :: xs) = p x andalso list_all p xs;

fun prop_sat A_ ps =
  list_ex (fn v => list_all (holds v) ps)
    (support_valuations A_ (support_atoms A_ ps));

fun exec_entails A_ a p = not (prop_sat A_ (Neg p :: a));

fun exec_equiv A_ p q = exec_entails A_ [p] q andalso exec_entails A_ [q] p;

fun exec_norm_equiv A_ B_ n m =
  exec_equiv A_ (fst n) (fst m) andalso exec_equiv B_ (snd n) (snd m);

fun exec_same_norms A_ B_ n m =
  list_all (fn na => list_ex (exec_norm_equiv A_ B_ na) m) n andalso
    list_all (fn ma => list_ex (exec_norm_equiv A_ B_ ma) n) m;

fun while_option b c s = (if b s then while_option b c (c s) else SOME s);

fun exec_trigger A_ n a = filter (fn na => exec_entails A_ a (fst na)) n;

fun exec_step A_ n a s = exec_trigger A_ n (a @ map snd s);

fun exec_run3 A_ n a =
  while_option (fn s => not (exec_same_norms A_ A_ (exec_step A_ n a s) s))
    (exec_step A_ n a) [];

fun the (SOME x2) = x2;

fun exec_B3 A_ n a = map snd (the (exec_run3 A_ n a));

fun exec_B1 A_ n a = map snd (exec_trigger A_ n a);

fun disjunction [] = Bottom
  | disjunction (p :: ps) = Disj (p, disjunction ps);

fun support_list [] = []
  | support_list (InputClause p :: c) = support_list c
  | support_list (NormClause n :: c) = n :: support_list c;

fun mus_query a n = map InputClause a @ map NormClause n;

fun mus_B2_with A_ enumerate n a =
  (if prop_sat A_ a
    then map (fn c => disjunction (map snd (support_list c)))
           (enumerate (mus_query a n))
    else map snd n);

fun sublists [] = [[]]
  | sublists (x :: xs) = sublists xs @ map (fn a => x :: a) (sublists xs);

fun equal_mus_item A_ (InputClause x1) (NormClause x2) = false
  | equal_mus_item A_ (NormClause x2) (InputClause x1) = false
  | equal_mus_item A_ (NormClause x2) (NormClause y2) =
    equal_proda (equal_pformula A_) (equal_pformula A_) x2 y2
  | equal_mus_item A_ (InputClause x1) (InputClause y1) =
    equal_pformulaa A_ x1 y1;

fun item_formula (InputClause p) = p
  | item_formula (NormClause n) = Neg (fst n);

fun exec_mus_test A_ c =
  not (prop_sat A_ (map item_formula c)) andalso
    list_all
      (fn ca =>
        prop_sat A_
          (map_filter
            (fn x =>
              (if not (equal_mus_item A_ x ca) then SOME (item_formula x)
                else NONE))
            c))
      c;

fun exec_muses A_ d = filter (exec_mus_test A_) (sublists d);

fun exec_MUS_B2 A_ n a = mus_B2_with A_ (exec_muses A_) n a;

fun mus_basis A_ Simple n a = exec_B1 A_ n a
  | mus_basis A_ Basic n a = exec_MUS_B2 A_ n a
  | mus_basis A_ Reusable n a = exec_B3 A_ n a
  | mus_basis A_ Basic_Reusable n a = exec_MUS_B2 A_ n (a @ exec_material n);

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

fun cnf_variables A_ cs = remdups A_ (map fst (concat cs));

fun number_cnf A_ cs =
  map (map (fn (a, b) => (cnf_index A_ (cnf_variables A_ cs) a, b))) cs;

fun compile_cnf A_ ps = number_cnf (equal_pformula A_) (formula_cnf ps);

fun dimacs_cnf ps = map (map cnf_signed) (compile_cnf equal_literal ps);

fun exec_throughput_basis A_ Simple n a = a @ exec_B1 A_ n a
  | exec_throughput_basis A_ Basic n a = a @ exec_material n
  | exec_throughput_basis A_ Reusable n a = a @ exec_B3 A_ n a
  | exec_throughput_basis A_ Basic_Reusable n a = a @ exec_material n;

fun exec_weak A_ a s =
  not (null s) andalso exec_entails A_ a (disjunction (map fst s));

fun exec_B2 A_ n a =
  map_filter
    (fn x =>
      (if exec_weak A_ a x then SOME (disjunction (map snd x)) else NONE))
    (sublists n);

fun exec_basis A_ Simple n a = exec_B1 A_ n a
  | exec_basis A_ Basic n a = exec_B2 A_ n a
  | exec_basis A_ Reusable n a = exec_B3 A_ n a
  | exec_basis A_ Basic_Reusable n a = exec_B2 A_ n (a @ exec_material n);

fun exec_effective_basis A_ through mode n a =
  (if through then exec_throughput_basis A_ mode n a
    else exec_basis A_ mode n a);

fun mus_effective_basis A_ through mode n a =
  (if through then exec_effective_basis A_ true mode n a
    else mus_basis A_ mode n a);

fun mus_decide A_ through mode n a p =
  exec_entails A_ (mus_effective_basis A_ through mode n a) p;

fun mus_consistent A_ through mode a c n =
  prop_sat A_ (mus_effective_basis A_ through mode n a @ c);

fun be_entails query a p = not (query (Neg p :: a));

fun be_trigger query n a = filter (fn na => be_entails query a (fst na)) n;

fun be_B1 query n a = map snd (be_trigger query n a);

fun be_mus_test A_ query c =
  not (query (map item_formula c)) andalso
    list_all
      (fn ca =>
        query (map_filter
                (fn x =>
                  (if not (equal_mus_item A_ x ca) then SOME (item_formula x)
                    else NONE))
                c))
      c;

fun be_muses A_ query d = filter (be_mus_test A_ query) (sublists d);

fun be_B2 A_ query n a =
  (if query a
    then map (fn c => disjunction (map snd (support_list c)))
           (be_muses A_ query (mus_query a n))
    else map snd n);

fun be_step query n a s = be_trigger query n (a @ map snd s);

fun be_equiv query p q = be_entails query [p] q andalso be_entails query [q] p;

fun be_norm_equiv query n m =
  be_equiv query (fst n) (fst m) andalso be_equiv query (snd n) (snd m);

fun be_same query n m =
  list_all (fn na => list_ex (be_norm_equiv query na) m) n andalso
    list_all (fn ma => list_ex (be_norm_equiv query ma) n) m;

fun be_run3 query n a =
  while_option (fn s => not (be_same query (be_step query n a s) s))
    (be_step query n a) [];

fun be_B3 query n a = map snd (the (be_run3 query n a));

fun exec_prefer better f =
  filter (fn m => not (list_ex (fn k => better k m andalso not (better m k)) f))
    f;

fun map_option f NONE = NONE
  | map_option f (SOME x2) = SOME (f x2);

fun less_nat n Zero_nat = false
  | less_nat m (Suc n) = less_eq_nat m n
and less_eq_nat Zero_nat n = true
  | less_eq_nat (Suc m) n = less_nat m n;

fun be_basis A_ query Simple n a = be_B1 query n a
  | be_basis A_ query Basic n a = be_B2 A_ query n a
  | be_basis A_ query Reusable n a = be_B3 query n a
  | be_basis A_ query Basic_Reusable n a =
    be_B2 A_ query n (a @ exec_material n);

fun id_favor A_ i m k = (if member A_ k i then member A_ m i else true);

fun be_answer query some bases p =
  (if some then list_ex (fn b => be_entails query b p) bases
    else list_all (fn b => be_entails query b p) bases);

fun be_throughput query Simple n a = a @ be_B1 query n a
  | be_throughput query Basic n a = a @ exec_material n
  | be_throughput query Reusable n a = a @ be_B3 query n a
  | be_throughput query Basic_Reusable n a = a @ exec_material n;

fun be_effective_basis A_ query through mode n a =
  (if through then be_throughput query mode n a
    else be_basis A_ query mode n a);

fun be_decide A_ query through mode n a p =
  be_entails query (be_effective_basis A_ query through mode n a) p;

fun id_decide B_ code through mode l a p =
  mus_decide B_ through mode (map code l) a p;

fun id_consistent B_ code through mode a c l =
  mus_consistent B_ through mode a c (map code l);

fun id_subset A_ m k = list_all (member A_ k) m;

fun id_family A_ B_ code through mode n a c =
  exec_prefer (fn m => fn k => id_subset A_ k m)
    (filter (id_consistent B_ code through mode a c) (sublists n));

fun tier_rank A_ [] x = NONE
  | tier_rank A_ (t :: ts) x =
    (if member A_ t x then SOME Zero_nat
      else map_option Suc (tier_rank A_ ts x));

fun be_consistent A_ query through mode a c n =
  query (be_effective_basis A_ query through mode n a @ c);

fun be_id_family A_ B_ query code through mode n a c =
  exec_prefer (fn m => fn k => id_subset B_ k m)
    (filter (fn l => be_consistent A_ query through mode a c (map code l))
      (sublists n));

fun runtime_sat x = prop_sat equal_literal x;

fun backend_answer x = be_answer x;

fun backend_prepare_basis query through mode n a =
  be_effective_basis equal_literal query through mode
    (remdups
      (equal_prod (equal_pformula equal_literal) (equal_pformula equal_literal))
      n)
    a;

fun backend_decide query through mode n a p =
  be_entails query (backend_prepare_basis query through mode n a) p;

fun tier_at_least A_ ts x y =
  eq A_ x y orelse
    (case (tier_rank A_ ts x, tier_rank A_ ts y) of (NONE, _) => false
      | (SOME _, NONE) => false | (SOME i, SOME a) => less_eq_nat i a);

fun be_fiber_family A_ query code through mode n a c =
  map (fn p =>
        filter
          (fn i =>
            member (equal_prod (equal_pformula A_) (equal_pformula A_)) p
              (code i))
          n)
    (be_id_family A_ (equal_prod (equal_pformula A_) (equal_pformula A_)) query
      id through mode
      (remdups (equal_prod (equal_pformula A_) (equal_pformula A_))
        (map code n))
      a c);

fun be_id_preferred_family A_ B_ query better code through mode n a c =
  exec_prefer better (be_id_family A_ B_ query code through mode n a c);

fun be_id_credulous A_ B_ query better code through mode n a c p =
  list_ex (fn m => be_decide A_ query through mode (map code m) a p)
    (be_id_preferred_family A_ B_ query better code through mode n a c);

fun be_id_skeptical A_ B_ query better code through mode n a c p =
  list_all (fn m => be_decide A_ query through mode (map code m) a p)
    (be_id_preferred_family A_ B_ query better code through mode n a c);

fun be_selected_ids A_ query better code through mode n a c =
  exec_prefer better (be_fiber_family A_ query code through mode n a c);

fun runtime_decide through mode n a p =
  mus_decide equal_literal through mode
    (remdups
      (equal_prod (equal_pformula equal_literal) (equal_pformula equal_literal))
      n)
    a p;

fun backend_id_family x = be_id_family equal_literal equal_literal x;

fun runtime_id_favor x = id_favor equal_literal x;

fun runtime_id_family x = id_family equal_literal equal_literal x;

fun backend_id_credulous x = be_id_credulous equal_literal equal_literal x;

fun backend_id_skeptical x = be_id_skeptical equal_literal equal_literal x;

fun backend_selected_ids x = be_selected_ids equal_literal x;

fun id_preferred_family A_ B_ better code through mode n a c =
  exec_prefer better (id_family A_ B_ code through mode n a c);

fun exec_tier_preference A_ ts ms ks =
  null ts orelse
    list_all
      (fn y =>
        member A_ ms y orelse
          list_ex (fn x => not (member A_ ks x) andalso tier_at_least A_ ts x y)
            ms)
      ks;

fun backend_tier_preference x = exec_tier_preference equal_literal x;

fun id_preferred_skeptical A_ B_ better code through mode n a c p =
  list_all (fn m => id_decide B_ code through mode m a p)
    (id_preferred_family A_ B_ better code through mode n a c);

fun be_prepare_alternatives A_ query code through mode a f =
  map (fn m =>
        be_effective_basis A_ query through mode
          (remdups (equal_prod (equal_pformula A_) (equal_pformula A_))
            (map code m))
          a)
    f;

fun backend_direct_prepare_alternatives query code through mode a f =
  map (fn m =>
        be_effective_basis equal_literal query through mode (map code m) a)
    f;

fun backend_prepare_alternatives x = be_prepare_alternatives equal_literal x;

fun backend_prepare_selected query code through mode a choice =
  (if fst choice
    then backend_direct_prepare_alternatives query code through mode a
           (snd choice)
    else backend_prepare_alternatives query code through mode a (snd choice));

fun backend_direct_selected_ids x =
  be_id_preferred_family equal_literal equal_literal x;

fun backend_adaptive_selected_ids query better code through mode n a c =
  (if distinct
        (equal_prod (equal_pformula equal_literal)
          (equal_pformula equal_literal))
        (map code n)
    then (true,
           backend_direct_selected_ids query better code through mode n a c)
    else (false, backend_selected_ids query better code through mode n a c));

fun runtime_id_preferred_skeptical x =
  id_preferred_skeptical equal_literal equal_literal x;

end; (*struct IO_Backend_Engine*)
