import Std
namespace Twelve92

abbrev I := Fin 9
abbrev X := I → Bool
def ids : List I := List.finRange 9
def zero : X := fun _ => false
def flip (i : I) (x : X) : X := fun j => if j = i then !x j else x j
def plus (a b : X) : X := fun j => xor (a j) (b j)
infixl:65 " ⊻ " => plus
def basis (i : I) : X := fun j => decide (j=i)
def weight (a : X) := (ids.filter a).length
def sign (b : Bool) : Int := if b then -1 else 1
def ch (a x : X) := (ids.map (fun i => sign (a i && x i))).prod

def cube : List I → List X
  | [] => [zero]
  | i::l => cube l ++ (cube l).map (flip i)
def sum (l : List X) (f : X → Int) := (l.map f).sum
def W (f : X → Int) (p : X) := sum (cube ids) (fun x => ch p x * f x)
def unit : X → Int := fun _ => 1
def times (f g : X → Int) := fun x => f x * g x

theorem commute (i j : I) (x : X) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  simp only [flip]
  split <;> split <;> rfl

theorem twice (i : I) (x : X) : flip i (flip i x) = x := by
  funext j
  by_cases e : j = i <;> simp [flip,e]

theorem symmetry (l : List I) (i : I) (h : i ∈ l) (f : X → Int) :
    sum (cube l) (fun x => f (flip i x)) = sum (cube l) f := by
  induction l generalizing f with
  | nil => simp at h
  | cons j l ih =>
    simp only [sum,cube,List.map_append,List.map_map,List.sum_append,Function.comp_def]
    rcases List.mem_cons.mp h with e|e
    · subst j
      simp only [twice]
      exact Int.add_comm _ _
    · have a := ih e f
      have b := ih e (fun x => f (flip j x))
      simp only [sum] at a b
      simp only [commute i j]
      rw [a,b]

theorem ch_mul (a b x : X) : ch (a ⊻ b) x = ch a x * ch b x := by
  have eq (i : I) :
      sign ((a ⊻ b) i && x i) = sign (a i && x i) * sign (b i && x i) := by
    simp only [plus]
    cases a i <;> cases b i <;> cases x i <;> decide
  unfold ch
  induction ids with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [ih,eq i]
    ac_rfl

theorem ch_basis (i : I) (x : X) : ch (basis i) x = sign (x i) := by
  have aux (l : List I) (nd : l.Nodup) :
      (l.map (fun j => sign (basis i j && x j))).prod =
      if i ∈ l then sign (x i) else 1 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨e,d⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons,List.prod_cons,ih d]
      by_cases h : j=i
      · subst j; simp [basis,e]
      · have ne := Ne.symm h
        simp [basis,h,ne,sign]
  have h : ids.Nodup := by decide
  have e : i ∈ ids := List.mem_finRange _
  exact (aux ids h).trans (if_pos e)

theorem ch_sym (a x : X) : ch a x = ch x a := by
  simp only [ch,Bool.and_comm]

theorem nonzero (p : X) (h : weight p > 0) : W unit p = 0 := by
  obtain ⟨i,hp⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h)
  obtain ⟨hi,he⟩ := List.mem_filter.mp hp
  have e (x : X) : ch p (flip i x) = -ch p x := by
    have eq : flip i x = x ⊻ basis i := by
      funext j
      by_cases hj : j=i <;> simp [flip,plus,basis,hj]
    rw [ch_sym,eq,ch_mul,ch_basis,he,ch_sym x]
    simp [sign]
  have s := symmetry ids i hi (ch p)
  have aux (l : List X) : (l.map (fun x => -ch p x)).sum = -(l.map (ch p)).sum := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  simp only [sum,e,aux] at s
  simp only [W,unit,Int.mul_one,sum]
  change (List.map (ch p) (cube ids)).sum = 0
  omega

theorem step_weight (a : X) (i : I) : weight a ≤ weight (a ⊻ basis i) + 1 := by
  have aux (l : List I) (nd : l.Nodup) :
      (l.filter a).length ≤ (l.filter (a ⊻ basis i)).length + 1 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨e,d⟩ := List.nodup_cons.mp nd
      by_cases h : j=i
      · subst j
        have eq : l.filter a = l.filter (a ⊻ basis i) := by
          apply List.filter_congr
          intro k hk
          have ne : k ≠ i := by intro u; subst k; exact e hk
          simp [plus,basis,ne]
        simp only [List.filter_cons,eq]
        split <;> split <;> try simp only [List.length_cons]
        all_goals omega
      · have a1 : (a ⊻ basis i) j = a j := by simp [plus,basis,h]
        simp only [List.filter_cons,a1]
        split <;> simpa using ih d
  exact aux ids (by decide)
inductive Tree : Nat → Type where
  | leaf (a : Bool) : Tree 0
  | node {d : Nat} (i : I) (l r : Tree d) : Tree (d+1)

def run {d : Nat} (t : Tree d) (x : X) : Int :=
  match t with
  | .leaf a => sign a
  | .node i l r => if x i then run r x else run l x

theorem splitW {d : Nat} (i : I) (l r : Tree d) (f : X → Int) (p : X) :
    2 * W (times f (run (.node i l r))) p =
    W (times f (run l)) p + W (times f (run r)) p +
    W (times f (run l)) (p ⊻ basis i) - W (times f (run r)) (p ⊻ basis i) := by
  have h (x : X) :
      2*(ch p x * (f x * run (.node i l r) x)) =
        ch p x * (f x * run l x) + ch p x * (f x * run r x) +
        ch (p ⊻ basis i) x * (f x * run l x) - ch (p ⊻ basis i) x * (f x * run r x) := by
    rw [ch_mul,ch_basis]
    cases e : x i <;> simp [run,e,sign,Int.neg_mul] <;> omega
  unfold W sum times
  induction cube ids with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have hx := h x
    omega

theorem leafW (f : X → Int) (p : X) (a : Bool) :
    W (times f (run (.leaf a))) p = W f p * sign a := by
  unfold W sum times
  induction cube ids with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Int.add_mul,run] at *
    rw [ih,Int.mul_assoc]

theorem shift_support {d : Nat} (t : Tree d) (f : X → Int) (p : X)
    (nz : W (times f (run t)) p ≠ 0) :
    ∃ q, W f q ≠ 0 ∧ weight (p ⊻ q) ≤ d := by
  induction t generalizing p with
  | leaf a =>
    rw [leafW] at nz
    have z : p ⊻ p = zero := by funext i; simp [plus,zero]
    refine ⟨p,?_,by rw [z]; decide⟩
    intro e; rw [e,Int.zero_mul] at nz; contradiction
  | @node d i l r il ir =>
    have plain {u : Tree d} (ih : ∀ p, W (times f (run u)) p ≠ 0 →
        ∃ q, W f q ≠ 0 ∧ weight (p ⊻ q) ≤ d) (b : Bool)
        (e : W (times f (run u)) (if b then p ⊻ basis i else p) ≠ 0) :
        ∃ q, W f q ≠ 0 ∧ weight (p ⊻ q) ≤ d + 1 := by
      obtain ⟨q, h, j⟩ := ih _ e
      refine ⟨q,h,?_⟩
      cases b
      · exact Nat.le.step j
      · have r : p ⊻ basis i ⊻ q = p ⊻ q ⊻ basis i := by
          funext k
          simp only [plus]
          cases p k <;> cases q k <;> cases basis i k <;> decide
        change weight (p ⊻ basis i ⊻ q) ≤ d at j
        rw [r] at j
        exact Nat.le_trans (step_weight _ i) (Nat.succ_le_succ j)
    have h := splitW i l r f p
    by_cases a : W (times f (run l)) p = 0
    · by_cases b : W (times f (run r)) p = 0
      · by_cases c : W (times f (run l)) (p ⊻ basis i) = 0
        · exact plain ir true (by simp only [if_true]; omega)
        · exact plain il true c
      · exact plain ir false b
    · exact plain il false a

theorem bounded {d e : Nat} (t : Tree d) (f : X → Int)
    (h : ∀ p, e < weight p → W f p = 0) (p : X) (far : d+e < weight p) :
    W (times f (run t)) p = 0 := by
  induction t generalizing p with
  | leaf a => rw [leafW,h p (by omega),Int.zero_mul]
  | node i l r il ir =>
    have s := splitW i l r f p
    have z := step_weight p i
    rw [il p (by omega),ir p (by omega),il _ (by omega),ir _ (by omega)] at s
    omega

theorem band {d : Nat} (t : Tree d) (p : X) (far : d < weight p) :
    W (run t) p = 0 := by
  have a := bounded t unit nonzero p (by omega)
  have hu : times unit (run t) = run t := by funext x; simp [times,unit]
  rwa [hu] at a
theorem chi0 (x : X) : ch zero x = 1 := by
  simp [ch,zero,sign]
  decide

theorem signed (p x : X) : ch p x = 1 ∨ ch p x = -1 := by
  have aux (l : List I) :
      (l.map (fun i => sign (p i && x i))).prod = 1 ∨
      (l.map (fun i => sign (p i && x i))).prod = -1 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons]
      rcases ih with h|h <;> rw [h] <;> unfold sign <;> split <;> decide
  exact aux ids

theorem sign_run {d : Nat} (t : Tree d) (x : X) : run t x = 1 ∨ run t x = -1 := by
  induction t with
  | leaf a => cases a <;> simp [run,sign]
  | node i l r il ir =>
    simp only [run]; split <;> assumption

abbrev D := Tree 3
def good (s : X) (l : D) (x : X) := ch s x = run l x
def pair (s t : X) (l r : D) (x : X) : Int :=
  if ch s x = run l x ∧ ch t x = run r x then 1 else 0

theorem expand (s t p : X) (l r : D) :
    4 * W (pair s t l r) p = W unit p + W (run l) (p ⊻ s) +
      W (run r) (p ⊻ t) + W (times (run l) (run r)) (p ⊻ s ⊻ t) := by
  have h (x : X) : 4 * (ch p x * pair s t l r x) =
      ch p x * unit x + ch (p ⊻ s) x * run l x +
      ch (p ⊻ t) x * run r x + ch (p ⊻ s ⊻ t) x * times (run l) (run r) x := by
    simp only [pair,ch_mul,times,unit,← Int.mul_assoc]
    rcases signed s x with e|e <;> rcases signed t x with f|f <;>
      rcases sign_run l x with a|a <;> rcases sign_run r x with b|b <;>
        simp [e,f,a,b] <;> omega
  unfold W sum
  induction cube ids with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have q := h x
    omega

theorem blocked (s t p : X) (l r : D)
    (h0 : 0 < weight p) (h1 : 3 < weight (p ⊻ s))
    (h2 : 3 < weight (p ⊻ t)) (h3 : 6 < weight (p ⊻ s ⊻ t)) :
    W (pair s t l r) p = 0 := by
  have h := expand s t p l r
  rw [nonzero p h0, band l _ h1, band r _ h2, bounded r _ (band l) _ h3] at h
  omega

theorem zero_left (p : X) : zero ⊻ p = p := by
  funext i; simp [zero,plus]

theorem atZero (f : X → Int) : W f zero = sum (cube ids) f := by
  simp [W,chi0]

theorem joint (s t : X) (l r : D)
    (h1 : 3 < weight s) (h2 : 3 < weight t) (h3 : 6 < weight (s ⊻ t)) :
    sum (cube ids) (pair s t l r) = 128 := by
  have h := expand s t zero l r
  have n (m : List I) : sum (cube m) unit = 2^m.length := by
    induction m with
    | nil => simp [cube,sum,unit]
    | cons i m ih =>
      simp only [sum,cube,List.map_append,List.map_map,List.sum_append,Function.comp_def,unit,
        List.length_cons,Int.pow_succ] at *
      change (List.map (fun _ : X => (1:Int)) (cube m)).sum = _ at ih
      change (List.map (fun _ : X => (1:Int)) (cube m)).sum + (List.map (fun _ : X => (1:Int)) (cube m)).sum = _
      omega
  rw [atZero,atZero,n,zero_left,zero_left,band l _ h1,band r _ h2,
    bounded r _ (band l) _ h3] at h
  have len : ids.length = 9 := by decide
  rw [len] at h
  omega
def mark (A : X → Bool) : X → Int := fun x => if A x then 1 else 0

theorem fills (A : X → Bool) (s t : X) (l r : D)
    (large : 128 ≤ sum (cube ids) (mark A))
    (h1 : 3 < weight s) (h2 : 3 < weight t) (h3 : 6 < weight (s ⊻ t))
    (accept : ∀ x, A x → good s l x ∧ good t r x) :
    ∀ x ∈ cube ids, mark A x = pair s t l r x := by
  have le (x : X) : mark A x ≤ pair s t l r x := by
    by_cases h : A x
    · obtain ⟨hs,ht⟩ := accept x h
      unfold good at hs ht
      simp [mark,pair,h,hs,ht]
    · simp [mark,h,pair]; split <;> omega
  have aux (u : List X) :
      sum u (mark A) ≤ sum u (pair s t l r) ∧
      (sum u (pair s t l r) ≤ sum u (mark A) → ∀ x ∈ u, mark A x = pair s t l r x) := by
    induction u with
    | nil => simp [sum]
    | cons y u ih =>
      obtain ⟨a,b⟩ := ih
      have e := le y
      simp only [sum,List.map_cons,List.sum_cons] at *
      refine ⟨by omega,?_⟩
      intro g x hx
      rcases List.mem_cons.mp hx with rfl|h
      · omega
      · exact b (by omega) x h
  exact (aux _).2 (by rw [joint s t l r h1 h2 h3]; exact large)

theorem W_congr {f g : X → Int} (eq : ∀ x ∈ cube ids, f x = g x) (p : X) :
    W f p = W g p := by
  unfold W sum
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [eq x hx]

theorem forced (A : X → Bool) (s t p : X) (l r : D)
    (large : 128 ≤ sum (cube ids) (mark A))
    (h1 : 3 < weight s) (h2 : 3 < weight t) (h3 : 6 < weight (s ⊻ t))
    (accept : ∀ x, A x → good s l x ∧ good t r x)
    (k0 : 0 < weight p) (k1 : 3 < weight (p ⊻ s))
    (k2 : 3 < weight (p ⊻ t)) (k3 : 6 < weight (p ⊻ s ⊻ t)) :
    W (mark A) p = 0 := by
  rw [W_congr (fills A s t l r large h1 h2 h3 accept) p]
  exact blocked s t p l r k0 k1 k2 k3

def pass (s : X) (l : D) : X → Int := fun x => if ch s x = run l x then 1 else 0

theorem correction (A : X → Bool) (s t p : X) (l r : D)
    (fill : ∀ x ∈ cube ids, mark A x = pair s t l r x) :
    2*W (mark A) p = W (pass s l) p + W (times (pass s l) (run r)) (p ⊻ t) := by
  have h (x : X) :
      2*(ch p x * pair s t l r x) =
       ch p x * pass s l x + ch (p ⊻ t) x * times (pass s l) (run r) x := by
    simp only [pair,pass,ch_mul,times]
    by_cases a : ch s x = run l x
    · rcases signed t x with e|e <;> rcases sign_run r x with f|f <;>
        simp [a,e,f] <;> omega
    · simp [a]
  rw [W_congr fill]
  unfold W sum
  induction cube ids with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have hx := h x
    omega

theorem omitted (A : X → Bool) (s t p : X) (l r : D)
    (fill : ∀ x ∈ cube ids, mark A x = pair s t l r x)
    (gap : ∀ q, W (pass s l) q ≠ 0 → 3 < weight (p ⊻ t ⊻ q)) :
    2*W (mark A) p = W (pass s l) p := by
  have h := correction A s t p l r fill
  by_cases z : W (times (pass s l) (run r)) (p ⊻ t) = 0
  · omega
  obtain ⟨q,hq,low⟩ := shift_support r _ _ z
  exact False.elim (Nat.not_lt_of_ge low (gap q hq))

theorem sameHalf (s t u : X) (l r k : D) (x : X)
    (eq : pair s t l r x = pair s u l k x) (h : ch s x = run l x) :
    run k x = ch (t ⊻ u) x * run r x := by
  rw [ch_mul]
  unfold pair at eq
  rcases signed t x with a|a <;> rcases signed u x with b|b <;>
    rcases sign_run r x with c|c <;> rcases sign_run k x with d|d <;>
    simp [h,a,b,c,d] at *
-- A two-bit label has a cell of size at least 128, including unused labels.
def fiber (f : X → Fin 4) (i : Fin 4) : X → Bool := fun x => decide (f x = i)

theorem pigeonhole (f : X → Fin 4) :
    ∃ i, 128 ≤ sum (cube ids) (mark (fiber f i)) := by
  have tot (l : List X) : sum l (mark (fiber f 0)) + sum l (mark (fiber f 1)) +
      sum l (mark (fiber f 2)) + sum l (mark (fiber f 3)) = (l.length : Int) := by
    induction l with
    | nil => simp [sum]
    | cons x xs ih =>
      have h : mark (fiber f 0) x + mark (fiber f 1) x +
          mark (fiber f 2) x + mark (fiber f 3) x = 1 := by
        have e : f x = 0 ∨ f x = 1 ∨ f x = 2 ∨ f x = 3 := by omega
        rcases e with e|e|e|e <;> simp [mark,fiber,e]
      simp only [sum,List.map_cons,List.sum_cons,List.length_cons] at *
      omega
  have cl (l : List I) : (cube l).length = 2^l.length := by
    induction l with
    | nil => simp [cube]
    | cons i l ih => simp [cube,ih,Nat.pow_succ,Nat.mul_two]
  have h := tot (cube ids)
  rw [cl,show ids.length=9 from by decide] at h
  apply Classical.byContradiction
  intro hn
  have small (i) : ¬ 128 ≤ sum (cube ids) (mark (fiber f i)) := fun k => hn ⟨i,k⟩
  have s0 := small 0
  have s1 := small 1
  have s2 := small 2
  have s3 := small 3
  omega

def mask (s : Nat) : X := fun i => s.testBit i.val
def core : List Nat := [47,135,316,54,397,406,99,120,464]

theorem anchors :
    ([ (99,397),(99,316),(99,406),(397,120),(397,54),(397,99) ] : List (Nat × Nat)).all
      (fun e => core.contains e.1 && core.contains e.2 &&
      decide (weight (mask e.1) > 3 ∧ weight (mask e.2) > 3 ∧
        weight (mask e.1 ⊻ mask e.2) > 6)) = true := by
  decide +kernel

theorem reduce (f : X → Fin 4) (tables : Fin 4 → Nat → D)
    (valid : ∀ x s, s ∈ core → good (mask s) (tables (f x) s) x) :
    ∃ i, ∀ s t, s ∈ core → t ∈ core → 3 < weight (mask s) → 3 < weight (mask t) →
      6 < weight (mask s ⊻ mask t) →
      ∀ x ∈ cube ids, mark (fiber f i) x =
        pair (mask s) (mask t) (tables i s) (tables i t) x := by
  obtain ⟨i,hi⟩ := pigeonhole f
  refine ⟨i,?_⟩
  intro s t hs ht d e z
  apply fills _ _ _ _ _ hi d e z
  intro x hx
  have h : f x = i := of_decide_eq_true hx
  rw [← h]
  exact ⟨valid x s hs,valid x t ht⟩


-- An entry (s,u,v) permits computing s from the stored u,v and the
-- coordinates in the support of s plus a chosen combination of u,v.
def requests : List Nat := [29,339,218] ++ core
def short (s u v d : Nat) : Bool :=
  [0,u,v,u ^^^ v].any (fun p => decide (weight (mask s ⊻ mask p) ≤ d))
def deletion : List (Nat × Nat × Nat) :=
  [(29,35,411),(339,37,476),(218,7,280),(47,28,451),(135,44,479),
   (316,7,472),(54,69,287),(397,7,345),(406,7,346),(99,23,335),
   (120,7,411),(464,115,156)]

theorem recover (s p x : X) : ch s x = ch p x * ch (s ⊻ p) x := by
  rw [ch_mul]
  rcases signed p x with h|h <;> simp [h]

theorem use_pair (u v : Nat) (x : X) :
    ch (mask (u ^^^ v)) x = ch (mask u) x * ch (mask v) x := by
  have h : mask (u ^^^ v) = mask u ⊻ mask v := by
    funext i
    simp only [mask,plus,Nat.testBit_xor]
  rw [h,ch_mul]

theorem short_spec (s u v d : Nat) (h : short s u v d = true) (x : X) :
    ∃ p ∈ [0,u,v,u ^^^ v], weight (mask s ⊻ mask p) ≤ d ∧
      ch (mask s) x = ch (mask p) x * ch (mask s ⊻ mask p) x := by
  obtain ⟨p,hp,he⟩ := List.any_eq_true.mp h
  exact ⟨p,hp,of_decide_eq_true he,recover _ _ _⟩

set_option maxHeartbeats 20000000 in
theorem upper_bounds :
    requests.all (fun s => short s 511 0 4) = true ∧
    requests.all (fun s => s == 29 || short s 35 411 3) = true ∧
    deletion.map Prod.fst = requests ∧
    deletion.all (fun e => requests.all
      (fun s => s == e.1 || short s e.2.1 e.2.2 3)) = true := by
  decide +kernel


end Twelve92

#print axioms Twelve92.commute
#print axioms Twelve92.twice
#print axioms Twelve92.symmetry
#print axioms Twelve92.ch_mul
#print axioms Twelve92.ch_basis
#print axioms Twelve92.ch_sym
#print axioms Twelve92.nonzero
#print axioms Twelve92.step_weight
#print axioms Twelve92.splitW
#print axioms Twelve92.leafW
#print axioms Twelve92.shift_support
#print axioms Twelve92.bounded
#print axioms Twelve92.band
#print axioms Twelve92.chi0
#print axioms Twelve92.signed
#print axioms Twelve92.sign_run
#print axioms Twelve92.expand
#print axioms Twelve92.blocked
#print axioms Twelve92.zero_left
#print axioms Twelve92.atZero
#print axioms Twelve92.joint
#print axioms Twelve92.fills
#print axioms Twelve92.W_congr
#print axioms Twelve92.forced
#print axioms Twelve92.correction
#print axioms Twelve92.omitted
#print axioms Twelve92.sameHalf
#print axioms Twelve92.pigeonhole
#print axioms Twelve92.anchors
#print axioms Twelve92.reduce
#print axioms Twelve92.recover
#print axioms Twelve92.use_pair
#print axioms Twelve92.short_spec
#print axioms Twelve92.upper_bounds
