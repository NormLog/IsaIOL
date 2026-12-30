structure IO_Runtime_Engine : sig
  datatype 'a pformula = Atom of 'a | Bottom | Neg of 'a pformula |
    Conj of 'a pformula * 'a pformula | Disj of 'a pformula * 'a pformula
  datatype io_mode = Simple | Basic | Reusable | Basic_Reusable
  val runtime_sat : string pformula list -> bool
  val runtime_favor :
    string pformula * string pformula ->
      (string pformula * string pformula) list ->
        (string pformula * string pformula) list -> bool
  val runtime_decide :
    bool ->
      io_mode ->
        (string pformula * string pformula) list ->
          string pformula list -> string pformula -> bool
  val runtime_family :
    bool ->
      io_mode ->
        (string pformula * string pformula) list ->
          string pformula list ->
            string pformula list ->
              ((string pformula * string pformula) list) list
  val runtime_id_favor : string -> string list -> string list -> bool
  val runtime_credulous :
    bool ->
      io_mode ->
        (string pformula * string pformula) list ->
          string pformula list ->
            string pformula list -> string pformula -> bool
  val runtime_id_family :
    (string -> string pformula * string pformula) ->
      bool ->
        io_mode ->
          string list ->
            string pformula list -> string pformula list -> (string list) list
  val runtime_skeptical :
    bool ->
      io_mode ->
        (string pformula * string pformula) list ->
          string pformula list ->
            string pformula list -> string pformula -> bool
  val runtime_preferred_family :
    ((string pformula * string pformula) list ->
      (string pformula * string pformula) list -> bool) ->
      bool ->
        io_mode ->
          (string pformula * string pformula) list ->
            string pformula list ->
              string pformula list ->
                ((string pformula * string pformula) list) list
  val runtime_id_preferred_family :
    (string list -> string list -> bool) ->
      (string -> string pformula * string pformula) ->
        bool ->
          io_mode ->
            string list ->
              string pformula list -> string pformula list -> (string list) list
  val runtime_preferred_credulous :
    ((string pformula * string pformula) list ->
      (string pformula * string pformula) list -> bool) ->
      bool ->
        io_mode ->
          (string pformula * string pformula) list ->
            string pformula list ->
              string pformula list -> string pformula -> bool
  val runtime_preferred_skeptical :
    ((string pformula * string pformula) list ->
      (string pformula * string pformula) list -> bool) ->
      bool ->
        io_mode ->
          (string pformula * string pformula) list ->
            string pformula list ->
              string pformula list -> string pformula -> bool
  val runtime_id_preferred_credulous :
    (string list -> string list -> bool) ->
      (string -> string pformula * string pformula) ->
        bool ->
          io_mode ->
            string list ->
              string pformula list ->
                string pformula list -> string pformula -> bool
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

fun maps f [] = []
  | maps f (x :: xs) = f x @ maps f xs;

fun null [] = true
  | null (x :: xs) = false;

fun fun_upd A_ f a b = (fn x => (if eq A_ x a then b else f x));

fun filter p [] = []
  | filter p (x :: xs) = (if p x then x :: filter p xs else filter p xs);

fun member A_ [] y = false
  | member A_ (x :: xs) y = eq A_ x y orelse member A_ xs y;

fun list_ex p [] = false
  | list_ex p (x :: xs) = p x orelse list_ex p xs;

fun remdups A_ [] = []
  | remdups A_ (x :: xs) =
    (if member A_ xs x then remdups A_ xs else x :: remdups A_ xs);

fun map f [] = []
  | map f (x21 :: x22) = f x21 :: map f x22;

fun map_filter f [] = []
  | map_filter f (x :: xs) =
    (case f x of NONE => map_filter f xs | SOME y => y :: map_filter f xs);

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

fun exec_norm_subset A_ B_ n m =
  list_all (fn na => list_ex (exec_norm_equiv A_ B_ na) m) n;

fun exec_favor A_ B_ n m k =
  (if exec_norm_subset A_ B_ [n] k then exec_norm_subset A_ B_ [n] m else true);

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

fun exec_maximals A_ B_ f =
  filter
    (fn m =>
      not (list_ex
            (fn k =>
              exec_norm_subset A_ B_ m k andalso
                not (exec_norm_subset A_ B_ k m))
            f))
    f;

fun exec_prune A_ B_ na n = filter (fn m => not (exec_norm_equiv A_ B_ na m)) n;

fun exec_descend A_ B_ Zero_nat ok n = (if ok n then [n] else [])
  | exec_descend A_ B_ (Suc k) ok n =
    (if ok n then [n]
      else maps (fn na => exec_descend A_ B_ k ok (exec_prune A_ B_ na n)) n);

fun length_tailrec [] n = n
  | length_tailrec (x :: xs) n = length_tailrec xs (Suc n);

fun size_list xs = length_tailrec xs Zero_nat;

fun mus_consistent A_ through mode a c n =
  prop_sat A_ (mus_effective_basis A_ through mode n a @ c);

fun mus_family A_ through mode n a c =
  exec_maximals A_ A_
    (exec_descend A_ A_ (size_list n) (mus_consistent A_ through mode a c) n);

fun mus_credulous A_ through mode n a c p =
  list_ex (fn m => mus_decide A_ through mode m a p)
    (mus_family A_ through mode n a c);

fun mus_skeptical A_ through mode n a c p =
  list_all (fn m => mus_decide A_ through mode m a p)
    (mus_family A_ through mode n a c);

fun exec_prefer better f =
  filter (fn m => not (list_ex (fn k => better k m andalso not (better m k)) f))
    f;

fun id_favor A_ i m k = (if member A_ k i then member A_ m i else true);

fun exec_preferred_family A_ better through mode n a c =
  exec_prefer better (mus_family A_ through mode n a c);

fun id_decide B_ code through mode l a p =
  mus_decide B_ through mode (map code l) a p;

fun id_consistent B_ code through mode a c l =
  mus_consistent B_ through mode a c (map code l);

fun id_subset A_ m k = list_all (member A_ k) m;

fun id_family A_ B_ code through mode n a c =
  exec_prefer (fn m => fn k => id_subset A_ k m)
    (filter (id_consistent B_ code through mode a c) (sublists n));

fun exec_preferred_credulous A_ better through mode n a c p =
  list_ex (fn m => mus_decide A_ through mode m a p)
    (exec_preferred_family A_ better through mode n a c);

fun exec_preferred_skeptical A_ better through mode n a c p =
  list_all (fn m => mus_decide A_ through mode m a p)
    (exec_preferred_family A_ better through mode n a c);

fun runtime_sat x = prop_sat equal_literal x;

fun runtime_favor x = exec_favor equal_literal equal_literal x;

fun runtime_decide through mode n a p =
  mus_decide equal_literal through mode
    (remdups
      (equal_prod (equal_pformula equal_literal) (equal_pformula equal_literal))
      n)
    a p;

fun runtime_family x = mus_family equal_literal x;

fun runtime_id_favor x = id_favor equal_literal x;

fun runtime_credulous x = mus_credulous equal_literal x;

fun runtime_id_family x = id_family equal_literal equal_literal x;

fun runtime_skeptical x = mus_skeptical equal_literal x;

fun id_preferred_family A_ B_ better code through mode n a c =
  exec_prefer better (id_family A_ B_ code through mode n a c);

fun id_preferred_credulous A_ B_ better code through mode n a c p =
  list_ex (fn m => id_decide B_ code through mode m a p)
    (id_preferred_family A_ B_ better code through mode n a c);

fun id_preferred_skeptical A_ B_ better code through mode n a c p =
  list_all (fn m => id_decide B_ code through mode m a p)
    (id_preferred_family A_ B_ better code through mode n a c);

fun runtime_preferred_family x = exec_preferred_family equal_literal x;

fun runtime_id_preferred_family x =
  id_preferred_family equal_literal equal_literal x;

fun runtime_preferred_credulous x = exec_preferred_credulous equal_literal x;

fun runtime_preferred_skeptical x = exec_preferred_skeptical equal_literal x;

fun runtime_id_preferred_credulous x =
  id_preferred_credulous equal_literal equal_literal x;

fun runtime_id_preferred_skeptical x =
  id_preferred_skeptical equal_literal equal_literal x;

end; (*struct IO_Runtime_Engine*)
