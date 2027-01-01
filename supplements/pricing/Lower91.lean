import Std

/- Seven-site model, deterministic clockless trees and a joint lower bound.
   Single-site shocks form a subproblem of both menus. -/
namespace Lower91
def bit (x i : Nat) : Nat := (x >>> i) % 2

/-- 低七位为当前开启掩码，第 7、8 位分别是第 3、5 个群体的滞后状态。 -/
def free (x : Nat) : Nat :=
  let a := bit x 0
  let b := bit x 1
  let c := bit x 7
  let d := bit x 3
  let e := bit x 8
  let f := bit x 5
  let g := bit x 6
  (if 6 ≤ a+3*c+2*f+2*g then 1 else 0) +
  (if 6 ≤ 3*b+3*d+3*e+f+g then 2 else 0) +
  (if 7 ≤ a+b+3*c+3*d then 4 else 0) +
  (if 6 ≤ a+b+3*e+2*g then 8 else 0) +
  (if 6 ≤ 2*b+c+3*d+f then 16 else 0) +
  (if 4 ≤ a+c+3*f then 32 else 0) +
  (if 4 ≤ 2*a+b+3*c+3*e+g then 64 else 0) +
  128 * bit x 2 + 256 * bit x 4


def view (y d : Nat) := y &&& (127-d)
def hit (y d : Nat) := 128 * (y/128) + view y d
def nxt (y d : Nat) := free (hit y d)
def out (y d : Nat) := nxt y d % 128

def D : List Nat := [0,1,2,4,8,16,32,64]
abbrev A := 383
abbrev B := 506
abbrev C := 479
abbrev I := Fin 7
def val (o : Nat) (i : I) := o.testBit i.val
inductive Tree (k : Nat) where
  | leaf (answer : Nat) (new : Fin k)
  | ask (i : I) (more : Bool → Tree k)

variable {k : Nat}
def reply (o : Nat) : Tree k → Nat × Fin k
  | .leaf a m => (a,m)
  | .ask i f => reply o (f (val o i))
def trace (o : Nat) : Tree k → List I
  | .leaf _ _ => []
  | .ask i f => i :: trace o (f (val o i))

theorem common (o p : Nat) (t : Tree k)
    (h : ∀ i ∈ trace o t, i ∈ trace p t → val o i = val p i) :
    reply o t = reply p t := by
  induction t with
  | leaf => rfl
  | ask i f ih =>
    simp only [trace] at h
    have e := h i (by simp) (by simp)
    rw [e] at h
    rw [reply,reply,e]
    exact ih _ (fun j hj hk => h j (List.mem_cons_of_mem _ hj) (List.mem_cons_of_mem _ hk))

theorem tight {α : Type} {l r : List α} (nd : l.Nodup) (s : l ⊆ r)
    (le : r.length ≤ l.length) : r ⊆ l := by
  intro x hx
  apply Classical.byContradiction
  intro h
  have s' : x :: l ⊆ r := fun _ hmem => (List.mem_cons.mp hmem).elim
    (fun e => e.symm ▸ hx) (fun ht => s ht)
  have a := (List.nodup_cons.mpr ⟨h,nd⟩).length_le_of_subset s'
  simp only [List.length_cons] at a
  omega

theorem capacity {l : List (Fin k)} (h : l.Nodup) : l.length ≤ k := by
  have t : l ⊆ List.finRange k := fun i _ => List.mem_finRange i
  simpa using h.length_le_of_subset t

structure Policy (k : Nat) where
  init : Nat → Fin k
  tree : Fin k → Tree k
abbrev State (k : Nat) := Nat × Fin k
def next (c : Policy k) (s : State k) (d : Nat) : State k :=
  (nxt s.1 d,(reply (view s.1 d) (c.tree s.2)).2)

abbrev Word := Nat × List Nat
def legal (a : Word) : Bool :=
  a.1 < 128 && ((List.range 7).map (bit a.1)).sum ≤ 2 && a.2.all (D.contains ·)
def start (c : Policy k) (u : Nat) : State k := (511-u,c.init u)
def arrival (c : Policy k) (a : Word) := a.2.foldl (next c) (next c (start c a.1) 0)
def row (a : Word) := a.2.foldl nxt (nxt (511-a.1) 0)
def R (c : Policy k) (x : Nat) (m : Fin k) :=
  ∃ a, legal a = true ∧ arrival c a = (x,m)

-- Only require correctness from the first post-initial transition onward.
def Valid (c : Policy k) :=
  ∀ x m, R c x m → ∀ d ∈ D, (reply (view x d) (c.tree m)).1 = out x d
def seqs (c : Policy k) (x : Nat) (m : Fin k) (d : Nat := 0) :=
  trace (view x d) (c.tree m)
def reads (c : Policy k) (x : Nat) (m : Fin k) :=
  (seqs c x m 0).length

variable {c : Policy k} {x y : Nat} {m : Fin k}

theorem advance (h : R c x m) {d : Nat} (hd : d ∈ D) :
    R c (nxt x d) (reply (view x d) (c.tree m)).2 := by
  obtain ⟨⟨u,l⟩,ok,eq⟩ := h
  refine ⟨(u,l++[d]),?_,?_⟩
  · simp only [legal,List.all_append,Bool.and_eq_true] at *
    simpa [ok,hd] using ok.2
  · simp only [arrival,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    rw [eq]
    rfl

def sig (x d : Nat) := (out x d,out (nxt x d) 0)

theorem separate (v : Valid c) (h : R c x m) (g : R c y m)
    {d e : Nat} (hd : d ∈ D) (he : e ∈ D)
    (agr : ∀ i ∈ seqs c x m d, i ∈ seqs c y m e →
      val (view x d) i = val (view y e) i) :
    sig x d = sig y e := by
  have z := common (view x d) (view y e) (c.tree m) agr
  have first : out x d = out y e := by rw [← v x _ h d hd,← v y _ g e he,z]
  have low (u : Nat) : view u 0 = u % 128 := by
    show u &&& 127 = u % 128
    exact Nat.and_two_pow_sub_one_eq_mod u 7
  have ev : view (nxt x d) 0 = view (nxt y e) 0 := by rw [low,low]; exact first
  have z0 : 0 ∈ D := by decide
  unfold sig
  rw [← v _ _ (advance h hd) _ z0,← v _ _ (advance g he) _ z0,z,ev,first]

theorem mustRead (v : Valid c) (h : R c x m) (g : R c y m)
    {e : Nat} (he : e ∈ D) (i : I)
    (diff : sig x 0 ≠ sig y e)
    (only : ∀ j : I, j ≠ i → val (view x 0) j = val (view y e) j) :
    i ∈ seqs c x m 0 := by
  apply Classical.byContradiction
  intro n
  exact diff (separate v h g (by decide) he
    (fun j hj _ => only j (fun eq => n (eq ▸ hj))))


def IA : List I := [0,1,2,3,4,5,6]
def IB : List I := [1,3,4,5,6]
def IC : List I := [0,1,2,3,4,6]

theorem singleTests (v : Valid c) (h : R c x m) (l : List I)
    (t : ∀ i : I, i ∈ l →
      (2^i.val) ∈ D ∧ sig x 0 ≠ sig x (2^i.val) ∧
      ∀ j : I, j ≠ i → val (view x 0) j = val (view x (2^i.val)) j) :
    l ⊆ seqs c x m 0 := by
  intro i hi
  have r := t i hi
  exact mustRead v h h r.1 i r.2.1 r.2.2

theorem aSeven (v : Valid c) (h : R c A m) : 7 ≤ reads c A m :=
  List.Nodup.length_le_of_subset (l₁:=IA) (by decide)
    (singleTests v h IA (by decide +kernel))

theorem bMask (v : Valid c) (h : R c B m) : IB ⊆ seqs c B m 0 :=
  singleTests v h IB (by decide +kernel)

theorem cMask (v : Valid c) (h : R c C m) : IC ⊆ seqs c C m 0 :=
  singleTests v h IC (by decide +kernel)

theorem bFive (v : Valid c) (h : R c B m) : 5 ≤ reads c B m :=
  List.Nodup.length_le_of_subset (l₁:=IB) (by decide) (bMask v h)

theorem bShare (v : Valid c) (h : R c B m) (g : R c A m) :
    7 ≤ reads c B m := by
  have i := mustRead v h g (e:=4) (by decide) 0 (by decide +kernel) (by decide +kernel)
  have j := mustRead v h g (e:=1) (by decide) 2 (by decide +kernel) (by decide +kernel)
  have l := bMask v h
  have s : IA ⊆ seqs c B m 0 := by
    intro q hq
    have split : ∀ u : I, u ∈ IA → u = 0 ∨ u = 2 ∨ u ∈ IB := by decide
    rcases split q hq with rfl|rfl|r
    · exact i
    · exact j
    · exact l r
  exact List.Nodup.length_le_of_subset (by decide) s

theorem bcSeparate (v : Valid c) (h : R c B m) (g : R c C m)
    (hb : reads c B m ≤ 5) (hc : reads c C m ≤ 6) : False := by
  have b := tight (by decide) (bMask v h) hb
  have d := tight (by decide) (cMask v g) hc
  have same : ∀ i : I, i ∈ IB → i ∈ IC → val (view B 0) i = val (view C 0) i := by decide
  have ne : sig B 0 ≠ sig C 0 := by decide +kernel
  exact ne (separate v h g (by decide) (by decide) (fun i hi hj => same i (b hi) (d hj)))

theorem row_eq (c : Policy k) (a : Word) :
    (arrival c a).1 = row a := by
  have aux (s : State k) (l : List Nat) :
      (l.foldl (next c) s).1 = l.foldl nxt s.1 := by
    induction l generalizing s with
    | nil => rfl
    | cons d ds ih => exact ih (next c s d)
  exact aux _ _

theorem witness (c : Policy k) (a : Word) (l : legal a = true) :
    ∃ m, R c (row a) m :=
  ⟨(arrival c a).2,a,l,by rw [← row_eq c a]⟩

def anchors : List Nat := [127,255,383,511]
theorem reached (c : Policy k) : ∀ p ∈ anchors, ∃ m, R c p m := by
  intro p hp
  simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact witness c (20,[]) (by decide)
  · exact witness c (17,[]) (by decide)
  · exact witness c (5,[]) (by decide)
  · exact witness c (1,[]) (by decide)

theorem anchor_diff (v : Valid c) {a b : Fin k} (hx : x ∈ anchors)
    (hy : y ∈ anchors) (neq : x ≠ y) (h : R c x a) (g : R c y b) : a ≠ b := by
  rintro rfl
  have cert : ∀ i ∈ anchors, ∀ j ∈ anchors, i ≠ j →
      view i 0 = view j 0 ∧ sig i 0 ≠ sig j 0 := by decide +kernel
  have z := cert x hx y hy neq
  exact z.2 (separate v h g (by decide) (by decide) (fun _ _ _ => by rw [z.1]))


theorem foundation (v : Valid c) :
    ∃ l : List (Fin k), l.length = 4 ∧ l.Nodup ∧ ∀ m ∈ l, ∃ x ∈ anchors, R c x m := by
  obtain ⟨a,ha⟩ := reached c 127 (by decide)
  obtain ⟨b,hb⟩ := reached c 255 (by decide)
  obtain ⟨d,hd⟩ := reached c 383 (by decide)
  obtain ⟨e,he⟩ := reached c 511 (by decide)
  refine ⟨[a,b,d,e],rfl,?_,?_⟩
  · have ab := anchor_diff v (by decide) (by decide) (by decide) ha hb
    have ad := anchor_diff v (by decide) (by decide) (by decide) ha hd
    have ae := anchor_diff v (by decide) (by decide) (by decide) ha he
    have bd := anchor_diff v (by decide) (by decide) (by decide) hb hd
    have be := anchor_diff v (by decide) (by decide) (by decide) hb he
    have de := anchor_diff v (by decide) (by decide) (by decide) hd he
    simp [ab,ad,ae,bd,be,de]
  · intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact ⟨127,by decide,ha⟩
    · exact ⟨255,by decide,hb⟩
    · exact ⟨383,by decide,hd⟩
    · exact ⟨511,by decide,he⟩

theorem minimum (v : Valid c) : 4 ≤ k := by
  obtain ⟨l,h,nd,_⟩ := foundation v
  exact h ▸ capacity nd

theorem bOutside (v : Valid c) (h : R c B m) (hb : reads c B m ≤ 5)
    (p : ∃ x ∈ anchors, R c x m) : False := by
  obtain ⟨u,hu,g⟩ := p
  have t : ∀ x ∈ anchors, sig B 0 ≠ sig x 0 ∧
      ∀ i : I, i ∈ IB → val (view B 0) i = val (view x 0) i := by decide +kernel
  have s := tight (by decide) (bMask v h) hb
  exact (t u hu).1 (separate v h g (by decide) (by decide)
    (fun i hi _ => (t u hu).2 i (s hi)))

theorem cOutside (v : Valid c) (h : R c C m) (hc : reads c C m ≤ 6)
    (p : ∃ x ∈ anchors, R c x m) : False := by
  obtain ⟨u,hu,g⟩ := p
  have t : ∀ x ∈ anchors, sig C 0 ≠ sig x 0 ∧
      ∀ i : I, i ∈ IC → val (view C 0) i = val (view x 0) i := by decide +kernel
  have s := tight (by decide) (cMask v h) hc
  exact (t u hu).1 (separate v h g (by decide) (by decide)
    (fun i hi _ => (t u hu).2 i (s hi)))

def boundB (c : Policy k) (b : Nat) := ∀ m, R c B m → b ≤ reads c B m
def fullC (c : Policy k) := ∀ m, R c C m → 7 ≤ reads c C m

theorem fourBudget (v : Valid c) (hk : k = 4) : fullC c ∧ boundB c 6 := by
  obtain ⟨l,hl,nd,g⟩ := foundation v
  have all (a : Fin k) : a ∈ l := by
    apply Classical.byContradiction
    intro no
    have t := capacity (List.nodup_cons.mpr ⟨no,nd⟩)
    simp only [List.length_cons] at t
    omega
  constructor
  · intro a h
    have s : ¬ reads c C a ≤ 6 := fun u => cOutside v h u (g a (all a))
    omega
  · intro a h
    have s : ¬ reads c B a ≤ 5 := fun u => bOutside v h u (g a (all a))
    omega

theorem fiveBudget (v : Valid c) (hk : k = 5) : fullC c ∨ boundB c 6 := by
  obtain ⟨l,hl,nd,g⟩ := foundation v
  apply Classical.or_iff_not_imp_left.mpr
  intro notC b hb
  by_cases t : reads c B b ≤ 5
  · exfalso
    apply notC
    intro a ha
    apply Classical.byContradiction
    intro low
    have u : reads c C a ≤ 6 := by omega
    have na : a ∉ l := fun h => cOutside v ha u (g a h)
    have nb : b ∉ l := fun h => bOutside v hb t (g b h)
    have ne : b ≠ a := by
      rintro rfl
      exact bcSeparate v hb ha t u
    have len := capacity (List.nodup_cons.mpr
      ⟨show b ∉ a::l by simp [ne,nb], List.nodup_cons.mpr ⟨na,nd⟩⟩)
    simp only [List.length_cons] at len
    omega
  · omega


-- The anchor shortage also forces a shared color along the chain
-- 511,479,478,474,506. Each edge has a reachable 3-clique of blockers.
def clashing (x y : Nat) : Bool :=
  let ds : List Nat := [0,1,4,32]
  ds.any fun d => ds.any fun e =>
    view x d == view y e && out x d != out y e

theorem clash_distinct (v : Valid c) {a b : Fin k} (h : R c x a) (g : R c y b)
    (z : clashing x y = true) : a ≠ b := by
  rintro rfl
  have sub : [0,1,4,32] ⊆ D := by decide
  simp only [clashing,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at z
  obtain ⟨d,hd,e,he,o,n⟩ := z
  exact n (by rw [← v _ _ h d (sub hd),← v _ _ g e (sub he),o])

def blocked (x y : Nat) (a b t : Word) : Bool :=
  legal a && legal b && legal t &&
  clashing (row a) (row b) && clashing (row a) (row t) && clashing (row b) (row t) &&
  clashing x (row a) && clashing x (row b) && clashing x (row t) &&
  clashing y (row a) && clashing y (row b) && clashing y (row t)

theorem force (v : Valid c) (hk : k = 4) {a b : Fin k}
    (h : R c x a) (g : R c y b) (u w t : Word)
    (ok : blocked x y u w t = true) : a = b := by
  simp only [blocked,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lu,lw⟩,lt⟩,z1⟩,z2⟩,z3⟩,z4⟩,z5⟩,z6⟩,z7⟩,z8⟩,z9⟩ := ok
  obtain ⟨i,hi⟩ := witness c u lu
  obtain ⟨j,hj⟩ := witness c w lw
  obtain ⟨r,hr⟩ := witness c t lt
  have n1 := clash_distinct v hi hj z1
  have n2 := clash_distinct v hi hr z2
  have n3 := clash_distinct v hj hr z3
  have n4 := clash_distinct v h hi z4
  have n5 := clash_distinct v h hj z5
  have n6 := clash_distinct v h hr z6
  have n7 := clash_distinct v g hi z7
  have n8 := clash_distinct v g hj z8
  have n9 := clash_distinct v g hr z9
  apply Classical.byContradiction
  intro n0
  have nd : [a,b,i,j,r].Nodup := by simp [n0,n1,n2,n3,n4,n5,n6,n7,n8,n9]
  have lim := capacity nd
  simp only [List.length_cons,List.length_nil] at lim
  omega

set_option maxHeartbeats 3000000 in
theorem ab_disjoint (v : Valid c) (hk : k = 4) (h : R c A m) (g : R c B m) : False := by
  obtain ⟨a,ha⟩ := reached c 511 (by decide)
  obtain ⟨b,hb⟩ : ∃ t, R c 479 t := witness c (32,[]) (by decide)
  obtain ⟨d,hd⟩ : ∃ t, R c 478 t := witness c (33,[]) (by decide)
  obtain ⟨e,he⟩ : ∃ t, R c 474 t := witness c (5,[1]) (by decide)
  have e1 := force v hk ha hb (20,[]) (17,[]) (5,[]) (by decide +kernel)
  have e2 := force v hk hb hd (9,[32]) (48,[]) (36,[]) (by decide +kernel)
  have e3 := force v hk hd he (40,[1]) (34,[1]) (33,[4]) (by decide +kernel)
  have e4 := force v hk he g (12,[1]) (6,[1]) (5,[4,0]) (by decide +kernel)
  exact (clash_distinct v ha h (by decide +kernel)) (e1.trans (e2.trans (e3.trans e4)))


-- r, w are prices in a common integer unit. A step includes the update
-- that follows its prediction, even at the last date counted.
def switch (w : Nat) (m n : Fin k) := if m = n then 0 else w
def pay (c : Policy k) (r w : Nat) (s : State k) (d : Nat) :=
  (seqs c s.1 s.2 d).length * r + switch w s.2 (next c s d).2
def ledger (c : Policy k) (r w : Nat) (s : State k) : List Nat → Nat
  | [] => 0
  | d :: ds => pay c r w s d + ledger c r w (next c s d) ds
def total (c : Policy k) (r w : Nat) (a : Word) :=
  ledger c r w (start c a.1) (0 :: a.2)

-- Every return consumes at least j units, at every reachable label.
def Lap (c : Policy k) (r w x j : Nat) : Prop :=
  ∀ m, R c x m →
    j ≤ pay c r w (x,m) 0 + pay c r w (next c (x,m) 0) 0

theorem zeroStep (h : R c x m) :
    R c (nxt x 0) (next c (x,m) 0).2 := advance h (d:=0) (by decide)

theorem aLap (v : Valid c) (r w b : Nat) (hb : boundB c b) :
    Lap c r w A (min (14*r) (7*r+b*r+2*w)) := by
  intro a ha
  let t := (next c (A,a) 0).2
  let u := (next c (B,t) 0).2
  have ht : R c B t := zeroStep ha
  have hu : R c A u := zeroStep ht
  have ap := Nat.mul_le_mul_right r (aSeven v ha)
  have bp := Nat.mul_le_mul_right r (hb t ht)
  rw [show next c (A,a) 0 = (B,t) from Prod.ext (show nxt A 0 = B by decide +kernel) rfl]
  change _ ≤ reads c A a*r + switch w a t + (reads c B t*r + switch w t u)
  by_cases e : a=t ∨ t=u
  · have g : R c A t := by
      rcases e with h|h
      · rw [← h]; exact ha
      · rw [h]; exact hu
    have extra := Nat.mul_le_mul_right r (bShare v ht g)
    omega
  · have ne : a ≠ t := fun p => e (Or.inl p)
    have nf : t ≠ u := fun p => e (Or.inr p)
    rw [switch,if_neg ne,switch,if_neg nf]
    omega

theorem aFourLap (v : Valid c) (hk : k = 4) (r w : Nat) :
    Lap c r w A (13*r+2*w) := by
  intro a ha
  let t := (next c (A,a) 0).2
  let u := (next c (B,t) 0).2
  have ht : R c B t := zeroStep ha
  have hu : R c A u := zeroStep ht
  have ap := Nat.mul_le_mul_right r (aSeven v ha)
  have bp := Nat.mul_le_mul_right r ((fourBudget v hk).2 t ht)
  have ne : a ≠ t := fun p => ab_disjoint v hk (show R c A t from p ▸ ha) ht
  have nf : t ≠ u := fun p => ab_disjoint v hk (show R c A t from p.symm ▸ hu) ht
  rw [show next c (A,a) 0 = (B,t) from Prod.ext (show nxt A 0 = B by decide +kernel) rfl]
  change _ ≤ reads c A a*r + switch w a t + (reads c B t*r + switch w t u)
  rw [switch,if_neg ne,switch,if_neg nf]
  omega

theorem cLap (g : fullC c) (r w : Nat) : Lap c r w C (14*r) := by
  intro a ha
  let t := (next c (C,a) 0).2
  let u := (next c (C,t) 0).2
  have ht : R c C t := zeroStep ha
  have ap := Nat.mul_le_mul_right r (g a ha)
  have bp := Nat.mul_le_mul_right r (g t ht)
  rw [show next c (C,a) 0 = (C,t) from Prod.ext (show nxt C 0 = C by decide +kernel) rfl]
  change _ ≤ reads c C a*r + switch w a t + (reads c C t*r + switch w t u)
  omega

theorem iterate_lap (r w j : Nat)
    (f : nxt (nxt x 0) 0 = x) (g : Lap c r w x j)
    (n : Nat) (h : R c x m) :
    (n / 2)*j ≤ ledger c r w (x,m) (List.replicate n 0) := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    match n with
    | 0 | 1 => simp
    | n+2 =>
      let t := next c (x,m) 0
      let u := next c t 0
      have hu : R c u.1 u.2 := zeroStep (zeroStep h)
      have e : u.1 = x := f
      rw [e] at hu
      have lo := ih n (by omega) hu
      have step := g m h
      rw [List.replicate_succ,List.replicate_succ,ledger,ledger]
      change _ ≤ pay c r w (x,m) 0 + (pay c r w t 0 + ledger c r w u _)
      have eu : (x,u.2) = u := by rw [← e]
      rw [eu] at lo
      rw [show (n+2)/2=n/2+1 by omega,Nat.add_mul,Nat.one_mul]
      exact Nat.le_trans (Nat.add_le_add lo step) (by
        rw [Nat.add_comm (ledger _ _ _ _ _),Nat.add_assoc]; exact Nat.le_refl _)


def runWord (d n : Nat) : Word := (0,d::List.replicate n 0)

theorem runWordLegal {d : Nat} (hd : d ∈ D) (n : Nat) :
    legal (runWord d n) = true := by
  have l : (List.replicate n 0).all (D.contains ·) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    decide
  have z : legal (0,[]) = true := by decide
  simp only [runWord,legal,List.all_cons,l,Bool.and_true]
  simp only [legal,Bool.and_eq_true] at z ⊢
  exact ⟨z.1,by simpa using hd⟩

theorem warmup {d : Nat} (hd : d ∈ D) (hx : row (0,[d]) = x)
    (f : nxt (nxt x 0) 0 = x) {r w j : Nat} (g : Lap c r w x j)
    (n : Nat) : (n / 2)*j ≤ total c r w (runWord d n) := by
  let s := arrival c (0,[d])
  have e : s.1 = x := (row_eq c _).trans hx
  have se : (x,s.2) = s := Prod.ext e.symm rfl
  have h : R c x s.2 := ⟨(0,[d]),runWordLegal hd 0,se.symm⟩
  have l := iterate_lap r w j f g n h
  rw [se] at l
  exact Nat.le_trans l (Nat.le_trans
    (Nat.le_add_left _ (pay c r w (next c (start c 0) 0) d))
    (Nat.le_add_left _ (pay c r w (start c 0) 0)))

theorem aCost {r w j : Nat} (g : Lap c r w A j) (n : Nat) :
    (n/2)*j ≤ total c r w (runWord 4 n) :=
  warmup (by decide) (by decide +kernel) (by decide +kernel) g n

theorem cCost {r w j : Nat} (g : Lap c r w C j) (n : Nat) :
    (n/2)*j ≤ total c r w (runWord 32 n) :=
  warmup (by decide) (by decide +kernel) (by decide +kernel) g n

-- Twice the optimal mean cost. The branch k < 4 is unreachable by minimum.
def target (k r w : Nat) :=
  if k = 4 then max (14*r) (13*r+2*w)
  else if k = 5 then min (14*r) (13*r+2*w)
  else min (14*r) (12*r+2*w)

def experiment (c : Policy k) (r w n : Nat) :=
  max (total c r w (runWord 4 n)) (total c r w (runWord 32 n))

-- One infinite path works at all lengths, even if the controller
-- reaches the same physical state with several possible labels.
theorem forever (v : Valid c) (r w : Nat) :
    ∃ d, (d = 4 ∨ d = 32) ∧
      ∀ n, (n/2) * target k r w ≤ total c r w (runWord d n) := by
  unfold target
  by_cases hk : k = 4
  · rw [if_pos hk]
    cases Nat.le_total (14*r) (13*r+2*w) with
    | inl h =>
      rw [Nat.max_eq_right h]
      exact ⟨4,Or.inl rfl,aCost (aFourLap v hk r w)⟩
    | inr h =>
      rw [Nat.max_eq_left h]
      exact ⟨32,Or.inr rfl,cCost (cLap (fourBudget v hk).1 r w)⟩
  rw [if_neg hk]
  by_cases ht : k = 5
  · rw [if_pos ht]
    rcases fiveBudget v ht with l|l
    · exact ⟨32,Or.inr rfl,fun n => Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))
        (cCost (cLap l r w) n)⟩
    · have a := aCost (aLap v r w 6 l)
      rw [show 7*r+6*r=13*r by omega] at a
      exact ⟨4,Or.inl rfl,a⟩
  rw [if_neg ht]
  have a := aCost (aLap v r w 5 (fun _ h => bFive v h))
  rw [show 7*r+5*r=12*r by omega] at a
  exact ⟨4,Or.inl rfl,a⟩

theorem twoWitnesses (v : Valid c) (r w n : Nat) :
    (n/2) * target k r w ≤ experiment c r w n := by
  obtain ⟨d,hd,p⟩ := forever v r w
  rcases hd with rfl | rfl
  · exact Nat.le_trans (p n) (Nat.le_max_left _ _)
  · exact Nat.le_trans (p n) (Nat.le_max_right _ _)

-- Any upper envelope W for the actual finite-horizon worst cost. Words
-- have one initial step, with no additional shock, then a.2.length shocks.
def Covers (c : Policy k) (r w : Nat) (W : Nat → Nat) :=
  ∀ a, legal a = true → total c r w a ≤ W (a.2.length+1)

theorem finite_lower (v : Valid c) {r w : Nat} {W : Nat → Nat}
    (h : Covers c r w W) (T : Nat) :
    T * target k r w ≤ 2 * W T + 3 * target k r w := by
  let j := target k r w
  by_cases small : T < 2
  · have p := Nat.mul_le_mul_right j (show T ≤ 3 by omega)
    exact Nat.le_trans p (Nat.le_add_left _ _)
  let n := T - 2
  have len (d : Nat) : (runWord d n).2.length+1 = T := by
    simp only [runWord,List.length_cons,List.length_replicate,n]
    omega
  have p : (n / 2)*j ≤ W T := by
    apply Nat.le_trans (twoWitnesses v r w n)
    apply Nat.max_le.mpr
    constructor
    · rw [← len 4]
      exact h _ (runWordLegal (by decide) n)
    · rw [← len 32]
      exact h _ (runWordLegal (by decide) n)
  have bound : T ≤ 2*(n/2)+3 := by omega
  have full := Nat.mul_le_mul_right j bound
  rw [Nat.add_mul,Nat.mul_assoc] at full
  exact Nat.le_trans full (Nat.add_le_add (Nat.mul_le_mul_left 2 p) (Nat.le_refl _))

-- A rational epsilon version of the lower limit, without a library of reals.
theorem limiting_lower (v : Valid c) {r w : Nat} {W : Nat → Nat}
    (h : Covers c r w W) (q : Nat) :
    ∃ N : Nat, ∀ T ≥ N, q * (T * target k r w) ≤ q * (2 * W T) + T := by
  refine ⟨q * (3 * target k r w), ?_⟩
  intro T hT
  have m := Nat.mul_le_mul_left q (finite_lower v h T)
  rw [Nat.mul_add] at m
  exact Nat.le_trans m (Nat.add_le_add (Nat.le_refl _) hT)

theorem split_cost (c : Policy k) (r w : Nat) (a : Word) :
    total c r w a = total c 1 0 a * r + total c 0 1 a * w := by
  have aux (s : State k) (l : List Nat) :
      ledger c r w s l = ledger c 1 0 s l * r + ledger c 0 1 s l * w := by
    induction l generalizing s with
    | nil => simp [ledger]
    | cons d ds ih =>
      simp only [ledger, ih (next c s d), pay, switch, Nat.add_mul, Nat.mul_one, Nat.mul_zero]
      split <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega
  exact aux _ _

-- Losing a read relative to 7 on the alternating route requires a write.
-- At k=5 the stronger coefficient is valid on one of the two routes.
theorem exchange (v : Valid c) (r : Nat) (hr : r = 1 ∨ r = 2 ∧ k ≤ 5) :
    ∃ d, (d = 4 ∨ d = 32) ∧ ∀ n,
      (n/2) * (14*r) ≤ total c 1 0 (runWord d n) * r + total c 0 1 (runWord d n) := by
  have l : 14*r ≤ target k r 1 := by
    have hk := minimum v
    unfold target
    split
    · omega
    · split <;> omega
  obtain ⟨d,hd,p⟩ := forever v r 1
  refine ⟨d,hd,?_⟩
  intro n
  have g := Nat.le_trans (Nat.mul_le_mul_left (n/2) l) (p n)
  rw [split_cost,Nat.mul_one] at g
  exact g


-- Four labels force full-rate updates on a specific infinite route.
theorem hardFour (v : Valid c) (hk : k = 4) (n : Nat) :
    (n/2) * 2 ≤ total c 0 1 (runWord 4 n) :=
  aCost (aFourLap v hk 0 1) n

-- At five labels, any saving on C leaves exactly one possible label for A.
def uniqueA (c : Policy k) := ∀ a b, R c A a → R c A b → a = b

theorem oneA (v : Valid c) (hk : k = 5) (g : ¬ fullC c) : uniqueA c := by
  intro a b ha hb
  apply Classical.byContradiction
  intro diff
  apply g
  intro m hm
  apply Classical.byContradiction
  intro low
  have lm : reads c C m ≤ 6 := by omega
  obtain ⟨i,hi⟩ := reached c 127 (by decide)
  obtain ⟨j,hj⟩ := reached c 255 (by decide)
  obtain ⟨t,ht⟩ := reached c 511 (by decide)
  have ma : m ≠ a := fun e : m = a => cOutside v hm lm ⟨A,by decide,e.symm ▸ ha⟩
  have mb : m ≠ b := fun e : m = b => cOutside v hm lm ⟨A,by decide,e.symm ▸ hb⟩
  have mi : m ≠ i := fun e : m = i => cOutside v hm lm ⟨127,by decide,e.symm ▸ hi⟩
  have mj : m ≠ j := fun e : m = j => cOutside v hm lm ⟨255,by decide,e.symm ▸ hj⟩
  have mt : m ≠ t := fun e : m = t => cOutside v hm lm ⟨511,by decide,e.symm ▸ ht⟩
  have ai := anchor_diff v (by decide) (by decide) (by decide) ha hi
  have aj := anchor_diff v (by decide) (by decide) (by decide) ha hj
  have at' := anchor_diff v (by decide) (by decide) (by decide) ha ht
  have bi := anchor_diff v (by decide) (by decide) (by decide) hb hi
  have bj := anchor_diff v (by decide) (by decide) (by decide) hb hj
  have bt := anchor_diff v (by decide) (by decide) (by decide) hb ht
  have ij := anchor_diff v (by decide) (by decide) (by decide) hi hj
  have it := anchor_diff v (by decide) (by decide) (by decide) hi ht
  have jt := anchor_diff v (by decide) (by decide) (by decide) hj ht
  have nd : [m,a,b,i,j,t].Nodup := by
    simp [ma,mb,mi,mj,mt,diff,ai,aj,at',bi,bj,bt,ij,it,jt]
  have size := capacity nd
  simp only [List.length_cons,List.length_nil] at size
  omega

theorem lock (v : Valid c) (g : uniqueA c) : Lap c 1 0 A 14 ∨ Lap c 0 1 A 2 := by
  obtain ⟨a,ha⟩ := reached c A (by decide)
  let t := (next c (A,a) 0).2
  have ht : R c B t := zeroStep ha
  have hs : next c (A,a) 0 = (B,t) := Prod.ext (show nxt A 0 = B by decide +kernel) rfl
  by_cases eq : a = t
  · left
    intro b hb
    rw [g b a hb ha,hs]
    have ap := aSeven v ha
    have bp := bShare v ht (eq ▸ ha)
    change _ ≤ reads c A a*1 + switch 0 a t + (reads c B t*1 + _)
    omega
  · right
    intro b hb
    rw [g b a hb ha,hs]
    have back : R c A (next c (B,t) 0).2 := zeroStep ht
    simp [pay, g _ a back ha, hs, switch, eq, Ne.symm eq]

-- Either the alternating route forces unit write rate, or one fixed
-- route forces seven reads per step. These alternatives need not be exclusive.
theorem hardFive (v : Valid c) (hk : k = 5) :
    (∀ n, (n/2)*2 ≤ total c 0 1 (runWord 4 n)) ∨
    ∃ d, (d = 4 ∨ d = 32) ∧ ∀ n, (n/2)*14 ≤ total c 1 0 (runWord d n) := by
  by_cases g : fullC c
  · exact Or.inr ⟨32,Or.inr rfl,cCost (cLap g 1 0)⟩
  rcases lock v (oneA v hk g) with h|h
  · exact Or.inr ⟨4,Or.inl rfl,aCost h⟩
  · exact Or.inl (aCost h)

end Lower91

#print axioms Lower91.common
#print axioms Lower91.tight
#print axioms Lower91.capacity
#print axioms Lower91.advance
#print axioms Lower91.separate
#print axioms Lower91.mustRead
#print axioms Lower91.singleTests
#print axioms Lower91.aSeven
#print axioms Lower91.bMask
#print axioms Lower91.cMask
#print axioms Lower91.bFive
#print axioms Lower91.bShare
#print axioms Lower91.bcSeparate
#print axioms Lower91.row_eq
#print axioms Lower91.witness
#print axioms Lower91.reached
#print axioms Lower91.anchor_diff
#print axioms Lower91.foundation
#print axioms Lower91.minimum
#print axioms Lower91.bOutside
#print axioms Lower91.cOutside
#print axioms Lower91.fourBudget
#print axioms Lower91.fiveBudget
#print axioms Lower91.clash_distinct
#print axioms Lower91.force
#print axioms Lower91.ab_disjoint
#print axioms Lower91.zeroStep
#print axioms Lower91.aLap
#print axioms Lower91.aFourLap
#print axioms Lower91.cLap
#print axioms Lower91.iterate_lap
#print axioms Lower91.runWordLegal
#print axioms Lower91.warmup
#print axioms Lower91.aCost
#print axioms Lower91.cCost
#print axioms Lower91.forever
#print axioms Lower91.twoWitnesses
#print axioms Lower91.finite_lower
#print axioms Lower91.limiting_lower
#print axioms Lower91.split_cost
#print axioms Lower91.exchange
#print axioms Lower91.hardFour
#print axioms Lower91.oneA
#print axioms Lower91.lock
#print axioms Lower91.hardFive
