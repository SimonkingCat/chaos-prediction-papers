import Std

/- Seven-site model, deterministic clockless trees and a joint lower bound.
   Single-site shocks form a subproblem of both menus. -/
namespace Hard92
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

def switch (w : Nat) (m n : Fin k) := if m = n then 0 else w
def pay (c : Policy k) (r w : Nat) (s : State k) (d : Nat) :=
  (seqs c s.1 s.2 d).length * r + switch w s.2 (next c s d).2
def ledger (c : Policy k) (r w : Nat) (s : State k) : List Nat → Nat
  | [] => 0
  | d :: ds => pay c r w s d + ledger c r w (next c s d) ds
def total (c : Policy k) (r w : Nat) (a : Word) :=
  ledger c r w (start c a.1) (0 :: a.2)

theorem zeroStep (h : R c x m) :
    R c (nxt x 0) (next c (x,m) 0).2 := advance h (d:=0) (by decide)


-- Endpoint and list of A labels for a chain of n returns.
def toB (c : Policy k) (a : Fin k) := (next c (A,a) 0).2
def toA (c : Policy k) (b : Fin k) := (next c (B,b) 0).2
def turn (c : Policy k) (a : Fin k) := toA c (toB c a)
def dest (c : Policy k) (a : Fin k) : Nat → Fin k
  | 0 => a
  | n+1 => dest c (turn c a) n
def chain (c : Policy k) (a : Fin k) : Nat → List (Fin k)
  | 0 => []
  | n+1 => a :: chain c (turn c a) n
variable {a b : Fin k} {n : Nat}

theorem toBr (ha : R c A a) : R c B (toB c a) := zeroStep ha
theorem turnR (ha : R c A a) : R c A (turn c a) := zeroStep (toBr ha)

theorem lenChain (c : Policy k) (a : Fin k) (n : Nat) : (chain c a n).length = n := by
  induction n generalizing a <;> simp_all [chain]

theorem continue_turn (n : Nat) (c : Policy k) (a : Fin k) :
    dest c a (n+1) = turn c (dest c a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (turn c a)

theorem member_dest (h : b ∈ chain c a n) : ∃ i < n, dest c a i = b := by
  induction n generalizing a with
  | zero => simp [chain] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with e|g
    · exact ⟨0,by omega,e.symm⟩
    obtain ⟨i,lt,eq⟩ := ih g
    exact ⟨i+1,by omega,eq⟩

theorem reached_chain (ha : R c A a) (h : b ∈ chain c a n) : R c A b := by
  induction n generalizing a with
  | zero => simp [chain] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with e|g
    · exact e.symm ▸ ha
    exact ih (turnR ha) g

def Return (c : Policy k) (n : Nat) := ∃ a, R c A a ∧ 0 < n ∧ dest c a n = a

theorem clean (ha : R c A a) (no : ∀ j < n, ¬ Return c j) :
    (chain c a n).Nodup ∧ ((chain c a n).map (toB c)).Nodup := by
  induction n generalizing a with
  | zero => simp [chain]
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (turnR ha) (fun j h => no _ (by omega))
    rw [chain,List.map_cons,List.nodup_cons,List.nodup_cons]
    refine ⟨⟨?_,u⟩,⟨?_,v⟩⟩
    · intro mem
      obtain ⟨i,h,e⟩ := member_dest mem
      exact no (i+1) (by omega) ⟨a,ha,by omega,e⟩
    · intro mem
      obtain ⟨j,jm,je⟩ := List.mem_map.mp mem
      obtain ⟨i,h,e⟩ := member_dest jm
      apply no (i+1) (by omega)
      refine ⟨turn c a, turnR ha,by omega,?_⟩
      rw [continue_turn,e]
      exact congrArg (toA c) je

theorem cycle (c : Policy k) : ∃ n, Return c n ∧ ∀ j < n, ¬ Return c j := by
  have someR : ∃ i, Return c i := by
    apply Classical.byContradiction
    intro no
    obtain ⟨a,ha⟩ := reached c A (by decide)
    have l := capacity (clean ha (n:=k+1) (fun i _ z => no ⟨i,z⟩)).1
    rw [lenChain] at l
    omega
  obtain ⟨i,hi⟩ := someR
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases m : ∃ j < i, Return c j
    · obtain ⟨j,hj,rj⟩ := m
      exact ih j hj rj
    exact ⟨i,hi,fun j u v => m ⟨j,u,v⟩⟩

def bList (c : Policy k) (a : Fin k) (n : Nat) := (chain c a n).map (toB c)
def under (c : Policy k) (n : Nat) (l : List (Fin k)) :=
  l.filter (fun m => decide (reads c B m ≤ n))

theorem distinct_extras (v : Valid c) (ha : R c A a) (no : ∀ j < n, ¬ Return c j)
    (hc : ¬fullC c) :
    n + 4 + (under c 5 (bList c a n)).length ≤ k := by
  let l := chain c a n
  let u := under c 5 (bList c a n)
  obtain ⟨dl,db⟩ := clean ha no
  have du : u.Nodup := List.Pairwise.filter _ db
  obtain ⟨i,hi⟩ := reached c 127 (by decide)
  obtain ⟨j,hj⟩ := reached c 255 (by decide)
  obtain ⟨t,ht⟩ := reached c 511 (by decide)
  have e : ∃ z, R c C z ∧ reads c C z ≤ 6 := by
    apply Classical.byContradiction
    intro h
    apply hc
    intro z hz
    have r : ¬ reads c C z ≤ 6 := fun r => h ⟨z,hz,r⟩
    omega
  obtain ⟨z,hz,rz⟩ := e
  have ij := anchor_diff v (by decide) (by decide) (by decide) hi hj
  have it := anchor_diff v (by decide) (by decide) (by decide) hi ht
  have jt := anchor_diff v (by decide) (by decide) (by decide) hj ht
  have head : [i,j,t].Nodup := by simp [ij,it,jt]
  have all : ∀ x ∈ [i,j,t] ++ l, ∃ p ∈ anchors, R c p x := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact ⟨_,by decide,hi⟩
      · exact ⟨_,by decide,hj⟩
      · exact ⟨_,by decide,ht⟩
    exact ⟨A,by decide,reached_chain ha h⟩
  have dh : ([i,j,t] ++ l).Nodup := by
    refine List.nodup_append.mpr ⟨head,dl,?_⟩
    intro x hx y hy
    have ry := reached_chain ha hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact anchor_diff v (by decide) (by decide) (by decide) hi ry
    · exact anchor_diff v (by decide) (by decide) (by decide) hj ry
    · exact anchor_diff v (by decide) (by decide) (by decide) ht ry
  have dd : (z :: ([i,j,t] ++ l)).Nodup :=
    List.nodup_cons.mpr ⟨fun h => cOutside v hz rz (all z h),dh⟩
  have final : ((z :: ([i,j,t] ++ l)) ++ u).Nodup := by
    refine List.nodup_append.mpr ⟨dd,du,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨mem,r⟩ := List.mem_filter.mp hy
    obtain ⟨b,bb,be⟩ := List.mem_map.mp mem
    have h : R c B x := be ▸ toBr (reached_chain ha bb)
    have rh : reads c B x ≤ 5 := of_decide_eq_true r
    rcases List.mem_cons.mp hx with h'|h'
    · exact bcSeparate v h (h'.symm ▸ hz) rh (h'.symm ▸ rz)
    exact bOutside v h rh (all x h')
  have size := capacity final
  simp only [List.length_append,List.length_cons,List.length_nil,l,lenChain] at size
  change n+4+u.length ≤ k
  omega


def ticks (n : Nat) := List.replicate (2*n) 0
def charge (c : Policy k) (r w : Nat) (a : Fin k) (n : Nat) :=
  ledger c r w (A,a) (ticks n)

theorem twoSteps (c : Policy k) (a : Fin k) (r w n : Nat) :
    charge c r w a (n+1) =
      reads c A a*r + switch w a (toB c a) +
      (reads c B (toB c a)*r + switch w (toB c a) (turn c a)) +
      charge c r w (turn c a) n := by
  have t : next c (A,a) 0 = (B,toB c a) :=
    Prod.ext (show nxt A 0 = B by decide +kernel) rfl
  have u : next c (B,toB c a) 0 = (A,turn c a) :=
    Prod.ext (show nxt B 0 = A by decide +kernel) rfl
  unfold charge ticks
  rw [Nat.mul_add,Nat.mul_one,List.replicate_succ,List.replicate_succ,
      ledger,t,ledger,u,← Nat.add_assoc]
  rfl

theorem filtered_counts (c : Policy k) (l : List (Fin k)) :
    (under c 5 l).length ≤ (under c 6 l).length ∧ (under c 6 l).length ≤ l.length := by
  induction l with
  | nil => simp [under]
  | cons x l ih =>
    simp only [under,List.filter_cons,decide_eq_true_eq,List.length_cons] at ih ⊢
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem read_count (v : Valid c) (ha : R c A a) (n : Nat) :
    14*n ≤ charge c 1 0 a n + (under c 6 (bList c a n)).length +
      (under c 5 (bList c a n)).length := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    have u := ih (turnR ha)
    have ra := aSeven v ha
    have rb := bFive v (toBr ha)
    rw [twoSteps]
    simp only [bList,under,chain,List.map_cons,List.filter_cons,decide_eq_true_eq,
       Nat.mul_one] at u ⊢
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem write_count (v : Valid c) (ha : R c A a)
    (good : ∀ i ∈ chain c a n, turn c i ≠ i ∨ reads c B (toB c i) ≤ 6) :
    n + (under c 6 (bList c a n)).length ≤ charge c 0 1 a n := by
  induction n generalizing a with
  | zero => simp [under,bList,chain]
  | succ n ih =>
    have u := ih (turnR ha) (fun i h => good i (List.mem_cons_of_mem _ h))
    have t := good a (List.mem_cons_self)
    have g (e : a = toB c a ∨ toB c a = turn c a) :
        7 ≤ reads c B (toB c a) := by
      apply bShare v (toBr ha)
      rcases e with e|e
      · rw [← e]
        exact ha
      · rw [e]
        exact turnR ha
    rw [twoSteps]
    simp only [bList,under,chain,List.map_cons,List.filter_cons,decide_eq_true_eq,
      Nat.mul_zero,Nat.zero_add] at u ⊢
    unfold switch
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> grind

theorem doubled (c : Policy k) (a : Fin k) (n : Nat) :
    (ticks n).foldl (next c) (A,a) = (A,dest c a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have t : next c (A,a) 0 = (B,toB c a) :=
      Prod.ext (show nxt A 0 = B by decide +kernel) rfl
    have u : next c (B,toB c a) 0 = (A,turn c a) :=
      Prod.ext (show nxt B 0 = A by decide +kernel) rfl
    rw [ticks,Nat.mul_add,Nat.mul_one,List.replicate_succ,List.replicate_succ,
      List.foldl_cons,t,List.foldl_cons,u]
    exact ih _

theorem ledger_append (c : Policy k) (r w : Nat) (s : State k) (u v : List Nat) :
    ledger c r w s (u++v) = ledger c r w s u + ledger c r w (u.foldl (next c) s) v := by
  induction u generalizing s <;> simp_all [ledger,Nat.add_assoc]

-- An entirely integral upper bound on a limsup. The additive constant
-- may depend on the reciprocal error tolerance e.
def Rate (c : Policy k) (r w q p : Nat) :=
  ∀ e : Nat, ∃ L : Nat, ∀ u, legal u = true →
    total c r w u * (q*e) ≤ (u.2.length+1)*(p*e+1)+L

theorem cancel_tail {x y l : Nat} (g : ∀ i : Nat, i*x ≤ i*y+l) : x ≤ y := by
  by_cases h : y+1 ≤ x
  · have t := Nat.mul_le_mul_left (l+1) h
    rw [Nat.mul_add,Nat.mul_one] at t
    have u := g (l+1)
    omega
  omega

theorem local_cap {r w q p : Nat} (bound : Rate c r w q p)
    (ha : R c x a) (ds : List Nat) (legalD : ds.all (D.contains ·) = true)
    (back : ds.foldl (next c) (x,a) = (x,a)) :
    ledger c r w (x,a) ds * q ≤ ds.length * p := by
  obtain ⟨⟨d,l⟩,ok,atx⟩ := ha
  let seg (i : Nat) := (List.replicate i ds).flatten
  have stats (i : Nat) :
      (seg i).length = i*ds.length ∧ (seg i).all (D.contains ·) = true ∧
      ledger c r w (x,a) (seg i) = i*ledger c r w (x,a) ds := by
    induction i with
    | zero => simp [seg,ledger]
    | succ i ih =>
      rw [show seg (i+1) = ds ++ seg i by simp [seg,List.replicate_succ],ledger_append,back]
      simp only [List.all_append,List.length_append,legalD,ih.1,ih.2.1,ih.2.2,Nat.succ_mul]
      simp [Nat.add_comm]
  have estimate (e : Nat) :
      ledger c r w (x,a) ds * (q*e) ≤ ds.length * (p*e+1) := by
    obtain ⟨L,h⟩ := bound e
    apply cancel_tail (l:=(l.length+1)*(p*e+1)+L)
    intro i
    have len := (stats i).1
    have t := h (d,l++seg i) (by simpa only [legal,List.all_append,(stats i).2.1,Bool.and_true] using ok)
    have arr : (0::l).foldl (next c) (start c d) = (x,a) := atx
    have s : i*ledger c r w (x,a) ds ≤ total c r w (d,l++seg i) := by
      change _ ≤ ledger c r w (start c d) ((0::l)++seg i)
      rw [ledger_append,arr,(stats i).2.2]
      omega
    have high := Nat.le_trans (Nat.mul_le_mul_right (q*e) s) t
    dsimp only at high
    rw [List.length_append,len, Nat.add_right_comm, Nat.add_mul,Nat.mul_assoc i,
      Nat.mul_assoc i] at high
    omega
  apply cancel_tail (l:=ds.length)
  intro i
  have u := estimate i
  rw [← Nat.mul_assoc,Nat.mul_add,← Nat.mul_assoc,Nat.mul_one] at u
  rw [Nat.mul_comm i, Nat.mul_comm i]
  exact u

theorem cost_cap {r w q p : Nat} (bound : Rate c r w q p)
    (ha : R c A a) (back : dest c a n = a) :
    charge c r w a n * q ≤ (2*n)*p := by
  have good : (ticks n).all (D.contains ·) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    rw [(List.mem_replicate.mp hi).2]
    decide
  have t := local_cap bound ha (ticks n) good (by rw [doubled,back])
  simpa only [charge,ticks,List.length_replicate] using t


theorem full_read {q r : Nat} (bound : Rate c 1 0 q r) (g : fullC c) :
    7*q ≤ r := by
  have chargeC (n : Nat) (b : Fin k) (hb : R c C b) :
      n*7 ≤ ledger c 1 0 (C,b) (List.replicate n 0) := by
    induction n generalizing b with
    | zero => simp
    | succ n ih =>
      let t := (next c (C,b) 0).2
      have ht : R c C t := zeroStep hb
      have bs := g b hb
      have lb := ih _ ht
      rw [List.replicate_succ,ledger,
        show next c (C,b) 0 = (C,t) from Prod.ext (show nxt C 0 = C by decide +kernel) rfl]
      change _ ≤ reads c C b*1 + switch 0 b t + _
      omega
  let b := (arrival c (32,[])).2
  have eq : next c (start c 32) 0 = (C,b) :=
    Prod.ext (show nxt (511-32) 0 = C by decide +kernel) rfl
  have hb : R c C b := ⟨(32,[]),by decide,eq⟩
  have est (e : Nat) : 7*(q*e) ≤ r*e+1 := by
    obtain ⟨L,se⟩ := bound e
    apply cancel_tail (l:=r*e+1+L)
    intro i
    have z := se (32,List.replicate i 0) (by
      have ok : (List.replicate i 0).all (D.contains ·) = true := by
        apply List.all_eq_true.mpr
        intro j hj
        rw [(List.mem_replicate.mp hj).2]
        decide
      simpa only [legal,ok,Bool.and_true,List.all_nil] using (show legal (32,[]) = true by decide))
    dsimp only [total] at z
    rw [ledger,eq,List.length_replicate,Nat.add_mul,Nat.succ_mul] at z
    have h := Nat.mul_le_mul_right (q*e) (chargeC i b hb)
    rw [Nat.mul_assoc] at h
    omega
  apply cancel_tail (l:=1)
  intro i
  rw [Nat.mul_comm i,Nat.mul_comm i,Nat.mul_assoc]
  exact est i

structure Shape (k n h p : Nat) : Prop where
  pos : 0 < h
  five : p ≤ h
  cheap : h ≤ n
  room : n + 4 + p ≤ k

def Fits (q r w n h p : Nat) :=
  (14*n - (h+p))*q ≤ (2*n)*r ∧ (n+h)*q ≤ (2*n)*w
def Region (k q r w : Nat) :=
  7*q ≤ r ∨ ∃ n h p, Shape k n h p ∧ h ≤ p+1 ∧ Fits q r w n h p

theorem compress {q r w h p : Nat} (s : Shape k n h p)
    (f : Fits q r w n h p) : Region k q r w := by
  induction n using Nat.strongRecOn generalizing h p with
  | ind n ih =>
    by_cases e : 7*q ≤ r
    · exact Or.inl e
    by_cases g : h ≤ p+1
    · exact Or.inr ⟨_,_,_,s,g,f⟩
    obtain ⟨hp,ph,hn,room⟩ := s
    obtain ⟨fr,fw⟩ := f
    have new : Shape k (n-1) (h-1) (p+1) := by constructor <;> omega
    apply ih (n-1) (by omega) new
    apply And.intro
    · rw [show 14*n-(h+p)=14*(n-1)-((h-1)+(p+1))+14 by omega,
          Nat.add_mul,show 2*n=2*(n-1)+2 by omega,Nat.add_mul] at fr
      omega
    · by_cases t : w ≤ q
      · rw [show n+h=n-1+(h-1)+2 by omega,Nat.add_mul,
            show 2*n=2*(n-1)+2 by omega,Nat.add_mul _ 2 w] at fw
        omega
      exact Nat.le_trans (Nat.mul_le_mul_right q (by omega : n-1+(h-1) ≤ 2*(n-1)))
        (Nat.mul_le_mul_left _ (by omega))

theorem necessity {q r w : Nat} (v : Valid c)
    (readsCap : Rate c 1 0 q r) (writeCap : Rate c 0 1 q w) :
    Region k q r w := by
  by_cases full : fullC c
  · exact Or.inl (full_read readsCap full)
  obtain ⟨d,⟨z,hz,dpos,back⟩,no⟩ := cycle c
  have space := distinct_extras v hz no full
  have counts := filtered_counts c (bList c z d)
  rw [bList,List.length_map,lenChain] at counts
  let h := (under c 6 (bList c z d)).length
  let p := (under c 5 (bList c z d)).length
  change p ≤ h ∧ h ≤ d at counts
  have rc := cost_cap readsCap hz back
  have readBD : 14*d ≤ charge c 1 0 z d + h + p := read_count v hz d
  by_cases hpos : 0 < h
  · have nontrivial : ∀ i ∈ chain c z d, turn c i ≠ i ∨ reads c B (toB c i) ≤ 6 := by
      intro i hi
      by_cases d1 : d=1
      · subst d
        simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hi
        subst i
        apply Or.inr
        change 0 < (under c 6 (bList c z 1)).length at hpos
        simp [under,bList,chain] at hpos
        exact hpos
      apply Or.inl
      intro g
      exact no 1 (by omega) ⟨i,reached_chain hz hi,by decide,g⟩
    have wc := cost_cap writeCap hz back
    have wr : d + h ≤ charge c 0 1 z d := write_count v hz nontrivial
    exact compress (show Shape k d h p from ⟨hpos,counts.1,counts.2,space⟩)
      ⟨Nat.le_trans (Nat.mul_le_mul_right q (by omega)) rc,
       Nat.le_trans (Nat.mul_le_mul_right q wr) wc⟩
  left
  have e : 14*d ≤ charge c 1 0 z d := by omega
  apply Nat.le_of_mul_le_mul_left (c:=2*d) _ (by omega)
  rw [← Nat.mul_assoc,show 2*d*7=14*d by omega]
  exact Nat.le_trans (Nat.mul_le_mul_right q e) rc

-- Maximal feasible h and p at a fixed period.
def cheapMax (q w n : Nat) :=
  min n ((2*n*w)/q - n : Nat)
def fiveMax (k n h : Nat) := min h (k-(n+4))


def Formula (k q r w : Nat) := 7*q ≤ r ∨
  ∃ n, let h := cheapMax q w n
       let p := fiveMax k n h
       1 ≤ n ∧ n+4 ≤ k ∧ 0 < h ∧ (14*n-(h+p))*q ≤ (2*n)*r

theorem region_formula {q r w : Nat} (hq : 0 < q) :
    Region k q r w ↔ Formula k q r w := by
  constructor
  · rintro (u|⟨n,h,p,⟨hp,ph,hn,mk⟩,_,fr,fw⟩)
    · exact Or.inl u
    have le := (Nat.le_div_iff_mul_le hq).mpr fw
    refine Or.inr ⟨n,?_⟩
    dsimp only [cheapMax,fiveMax]
    refine ⟨by omega,by omega,by omega,Nat.le_trans (Nat.mul_le_mul_right q ?_) fr⟩
    omega
  rintro (u|⟨n,g⟩)
  · exact Or.inl u
  dsimp only [cheapMax,fiveMax] at g
  obtain ⟨hn,mk,hp,fr⟩ := g
  apply compress (h:=cheapMax q w n) (n:=n) (p:=fiveMax k n (cheapMax q w n))
  · constructor <;> simp only [cheapMax,fiveMax] <;> omega
  refine ⟨fr,(Nat.le_div_iff_mul_le hq).mp ?_⟩
  unfold cheapMax
  omega


-- The finite threshold and rank certificates from R91.
def raw := 0xfffffdfe3bfdfedf63f5fafd3e1b5daed3617fbfddee33f9fcde6375badd2e1359acd261eff7b9fc2afd7a9f42e5f2b93c0a5d2a93406fb799ec22f9789e4265b2992c0259289240fbfdbcfe2bbddacf62f1f8bc3e0b1d8ac3607bbd9cee23b9d8ce6271b89c2e031988c260eb75b8dc2ab55a8d42e170b81c0a150a81406b3598cc22b1588c426130980c0211088040fd76bd5c2bd56ad542f572bd1c0b552ad1407d369d4c23d168d44275329d0c035128d040e572b95c2a552a9542e572b91c0a552a91406532994c22512894426532990c0251289040f974bc582b954ac502f170bc180b150ac10079349c48239148c40271309c08031108c000e170b8582a150a8502e170b8180a150a8100613098482211088402613098080211088000fbfdfcbe1bbddecb61f0f87c3e1b0d86c3617bbddcae13b9dcca6170b85c2e130984c261ebf5b8bc0abd5a8b40e0f0383c0a0d0283406bb598ac02b9588a4060b0182c0209008240fbfdbcba0bbddacb20f0f83c3a0b0d82c3207bbd9caa03b9d8ca2070b81c2a030980c220eb75b8980ab55a8900e07038180a050281006b35988802b1588800603018080201008000f964b4180b944a4100f06034180b04024100792494080390484000702014080300004000e160b0180a140a0100e06030180a04020100612090080210080000602010080200000000d964b41809944a4100d06034180904024100592494080190484000502014080100004000c160b01808140a0100c06030180804020100412090080010080000402010080000000000
def heights := 0xded5dcd5aa647753cc6499536654443397946664655344438753544255433322bb75b67455445433555454524444323266646664443344334443443233332222c7a46554a5435433c763644265434322555444445533443355533332553333228553554354434432444333224342222144434443443344323333222233322221bb64bb5344443333555455434444333376536643333333334443443233332222bb63b6524443333255535442444332326643664233333332444244313332222185335522433332224432332142322121433343223333322233222211322221115533552233332222443233213232212133333322333322223322221122221110

def table (x : Nat) := (raw >>> (9*x)) % 512
def level (x : Nat) := (heights >>> (4*x)) % 16
set_option maxHeartbeats 10000000 in
theorem transcription :
    (List.range 512).all (fun x => table x == free x && level x ≤ 14) = true := by
  decide +kernel


def recurrent (y o z : Nat) : Bool :=
  (y == 0 && o == 0 && z == 0) ||
  (y == 478 && o == 94 && z == y) ||
  (y == 479 && o == 95 && z == y) ||
  (y == 511 && (o == 126 || o == 127) && z == y) ||
  (y == 383 && o == 127 && z == 506) ||
  (y == 506 && o == 122 && z == 383)

def valid (y d : Nat) : Bool :=
  let x := hit y d
  let z := table x
  x < 512 && view y d < 128 &&
    (level z < level y || (level z == level y && recurrent y (view y d) z))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 120000000 in
theorem audit :
    (List.range 512).all (fun y => (List.range 128).all (valid y)) = true := by
  decide +kernel

theorem descent (y d : Nat) (hy : y < 512) (hd : d < 128) :
    nxt y d < 512 ∧ view y d < 128 ∧
    (level (nxt y d) < level y ∨
      level (nxt y d) = level y ∧ recurrent y (view y d) (nxt y d) = true) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp audit y (List.mem_range.mpr hy))
    d (List.mem_range.mpr hd)
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have e := List.all_eq_true.mp transcription (hit y d) (List.mem_range.mpr h.1.1)
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  have ht : nxt y d = table (hit y d) := e.1.symm
  rw [ht]
  exact ⟨Nat.mod_lt _ (by decide),h.1.2,h.2⟩

def bad (d : Nat) := decide (view 383 d = view 506 d ∧ out 383 d ≠ out 506 d)

def five (y : Nat) := if y = 383 ∨ y = 506 then 4 else y/128
def decode (m o : Nat) :=
  if m = 4 then free (128 * (if o &&& 122 = o then 3 else 2) + o)
  else free (128*m+o)

theorem special :
    (List.range 128).all (fun d =>
      bad d || (decode 4 (view 383 d) == nxt 383 d &&
                decode 4 (view 506 d) == nxt 506 d)) = true := by
  decide +kernel

theorem five_correct (y d : Nat) (hy : y < 512) (hd : d < 128) (ok : bad d = false) :
    five y < 5 ∧ decode (five y) (view y d) = nxt y d := by
  have s := List.all_eq_true.mp special d (List.mem_range.mpr hd)
  simp only [ok,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at s
  by_cases e : y = 383 ∨ y = 506
  · unfold five
    rw [if_pos e]
    rcases e with rfl|rfl
    · exact ⟨by decide,s.1⟩
    · exact ⟨by decide,s.2⟩
  · unfold five
    rw [if_neg e]
    refine ⟨by omega,?_⟩
    unfold decode
    rw [if_neg (by omega)]
    rfl


inductive Scheme
  | four | fast5 | fast6 | steady
  deriving DecidableEq

def size : Scheme → Nat
  | .four => 4
  | .fast5 | .steady => 5
  | .fast6 => 6

def code (s : Scheme) (y : Nat) : Nat :=
  if s = .steady then five y else
  if s = .fast6 ∧ y = 506 then 5 else
  if s ≠ .four ∧ (y = 478 ∨ y = 479) then 4 else y/128

-- A single access to a bit of the current display. The accumulator stores
-- the number of accesses and the value of the bits already acquired.
def probe (o : Nat) (i : Fin 7) (a : Nat × Nat) : Nat × Nat :=
  (a.1+1,a.2 + bit o i.val * (2^i.val))

def batch (o : Nat) : List (Fin 7) → Nat × Nat
  | [] => (0,0)
  | i::is => probe o i (batch o is)

def scan (s : Scheme) (m o : Nat) : Nat × Nat :=
  if s = .steady then batch o [0,1,2,3,4,5,6] else
  if m = 5 then batch o [1,3,4,5,6] else
  if m = 4 then batch o [0,1,2,3,4,6] else
  let a := batch o [1,2,3,4,5,6]
  if (m = 3 ∧ (a.2 = 126 ∨ a.2 = 122)) ∨ (m = 0 ∧ a.2 = 0) then a
  else probe o 0 a

def infer (s : Scheme) (m u : Nat) :=
  if s = .steady then decode m u else
  if m = 4 ∨ m = 5 then free (384+u) else free (128*m+u)

def predict (s : Scheme) (m o : Nat) := infer s m (scan s m o).2
theorem size_ok (s : Scheme) (y : Nat) (hy : y < 512) : code s y < size s := by
  cases s <;> simp [code, five, size] <;> (repeat' split) <;> omega

theorem probe_limit (s : Scheme) (m o : Nat) : (scan s m o).1 ≤ 7 := by
  unfold scan
  split
  · exact Nat.le_refl 7
  split
  · exact (show 5 ≤ 7 by decide)
  split
  · exact (show 6 ≤ 7 by decide)
  dsimp only
  split
  · exact (show 6 ≤ 7 by decide)
  · exact Nat.le_refl 7

set_option maxHeartbeats 10000000 in
theorem lag_tests :
    (List.range 4).all (fun m => (List.range 128).all (fun o =>
       predict .four m o == free (128*m+o))) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem extra_tests :
    (List.range 128).all (fun d =>
      predict .fast6 5 (view 506 d) == nxt 506 d &&
      predict .fast6 4 (view 478 d) == nxt 478 d &&
      predict .fast6 4 (view 479 d) == nxt 479 d) = true := by
  decide +kernel

theorem full_tests :
    (List.range 128).all (fun o => (batch o [0,1,2,3,4,5,6]).2 == o) = true := by
  decide +kernel

theorem scan_same (s : Scheme) (ns : s ≠ .steady) (m o : Nat) :
    predict s m o = predict .four m o := by
  simp [predict,infer,scan,ns]

theorem correct (s : Scheme) (y d : Nat) (hy : y < 512) (hd : d < 128) (ok : bad d = false) :
    predict s (code s y) (view y d) = nxt y d := by
  have vo := (descent y d hy hd).2.1
  by_cases e : s = .steady
  · subst s
    have t := List.all_eq_true.mp full_tests (view y d) (List.mem_range.mpr vo)
    simp only [beq_iff_eq] at t
    simpa [predict,infer,scan,code,t] using (five_correct y d hy hd ok).2
  rw [scan_same s e]
  have l := List.all_eq_true.mp extra_tests d (List.mem_range.mpr hd)
  simp only [Bool.and_eq_true,beq_iff_eq,scan_same .fast6 (by decide)] at l
  unfold code
  rw [if_neg e]
  split
  · next h => rw [h.2]; exact l.1.1
  split
  · next h =>
      rcases h.2 with rfl|rfl
      · exact l.1.2
      · exact l.2
  have lt : y/128 < 4 := by omega
  have t := List.all_eq_true.mp (List.all_eq_true.mp lag_tests (y/128)
    (List.mem_range.mpr lt)) (view y d) (List.mem_range.mpr vo)
  exact beq_iff_eq.mp t

def Safe (ds : List Nat) := ∀ d ∈ ds, d < 128 ∧ bad d = false

def single : List Nat := [0,1,2,4,8,16,32,64]
def joint : List Nat := (List.range 128).filter fun d =>
  (d &&& 5) != 5 || out 383 d == out 506 d

set_option maxHeartbeats 5000000 in
theorem menus :
    joint.length = 104 ∧ single ⊆ joint ∧
    joint.all (fun d => d < 128 && !bad d) = true := by
  decide +kernel

theorem safe_initial {ds : List Nat} (ok : ds ⊆ joint) : Safe (0 :: ds) := by
  intro d hd
  have m : d ∈ joint := (List.mem_cons.mp hd).elim
    (fun e => e.symm ▸ menus.2.1 (show 0 ∈ single by decide)) (fun t => ok t)
  have t := List.all_eq_true.mp menus.2.2 d m
  simpa using t

theorem free_bound (x : Nat) : free x < 512 := by
  have cost (a b n : Nat) : (if a ≤ b then n else 0) ≤ n := by
    split <;> omega
  have lag (i : Nat) : bit x i < 2 := Nat.mod_lt _ (by decide)
  have u := lag 2
  have v := lag 4
  unfold free
  dsimp only
  generalize (bit x 0) = a
  generalize (bit x 1) = b
  generalize (bit x 7) = c
  generalize (bit x 3) = d
  generalize (bit x 8) = e
  generalize (bit x 5) = f
  generalize (bit x 6) = g
  have e1 := cost 6 (a+3*c+2*f+2*g) 1
  have e2 := cost 6 (3*b+3*d+3*e+f+g) 2
  have e3 := cost 7 (a+b+3*c+3*d) 4
  have e4 := cost 6 (a+b+3*e+2*g) 8
  have e5 := cost 6 (2*b+c+3*d+f) 16
  have e6 := cost 4 (a+c+3*f) 32
  have e7 := cost 4 (2*a+b+3*c+3*e+g) 64
  omega


-- CONSTRUCT

-- A zero-saving plan n=1,h=p=0 uses the merged tag on A and B.
structure Plan (k : Nat) where
  n : Nat
  h : Nat
  p : Nat
  hn : 0 < n
  hp : p ≤ h
  nh : h ≤ n
  short : h ≤ p+1
  room : n + 4 + p ≤ k
  idle : h = 0 → n = 1

variable (P : Plan k)

def ca (i : Nat) := if P.h=0 then 4 else if i=0 then 2 else 4+i
def cb (i : Nat) :=
  if i < P.p then 4+P.n+i else if i < P.h then 3 else ca P i

def label (y i : Nat) :=
  if y=A then ca P i else if y=B then cb P i else
  if P.h=0 then y/128 else code .fast5 y

def phaseA (m : Nat) := if m=2 then 0 else m-4
def phaseB (m : Nat) :=
  if m ≥ 4+P.n then m-(4+P.n) else if m=3 then P.p else m-4

def succI (i : Nat) := if i+1=P.n then 0 else i+1
def move (m z : Nat) :=
  if z=A then succI P (phaseB P m % P.n) else
  if z=B then phaseA m % P.n else 0

def printCode (m : Nat) : Scheme × Nat :=
  if P.h=0 then (.steady,m) else
  if m<5 then (.fast5,m) else
  if m<4+P.n then (.steady,4) else (.fast6,5)

theorem ca_decode {i : Nat} (hi : i < P.n) : phaseA (ca P i) = i := by
  have h := P.idle
  unfold phaseA ca
  grind

theorem cb_decode {i : Nat} (hi : i < P.n) : phaseB P (cb P i) = i := by
  have h := P.idle
  have g := P.short
  have t := P.hp
  unfold phaseB cb ca
  grind

theorem succ_ok {i : Nat} (hi : i < P.n) : succI P i < P.n := by
  unfold succI
  split <;> omega

theorem move_ok (m z : Nat) : move P m z < P.n := by
  unfold move
  split
  · exact succ_ok P (Nat.mod_lt _ P.hn)
  split
  · exact Nat.mod_lt _ P.hn
  exact P.hn

theorem label_ok {i y : Nat} (hy : y < 512) (hi : i < P.n) : label P y i < k := by
  have sk := P.room
  have z : code .fast5 y < 5 := size_ok _ _ hy
  unfold label cb ca
  (repeat' split) <;> omega

theorem tag_a {i : Nat} (hi : i < P.n) :
    printCode P (ca P i) = if P.h=0 ∨ i>0 then (.steady,4) else (.fast5,2) := by
  unfold printCode ca
  (repeat' split) <;> first | rfl | omega

theorem tag_b {i : Nat} (hi : i < P.n) :
    printCode P (cb P i) = if i<P.p then (.fast6,5) else
      if i<P.h then (.fast5,3) else (.steady,4) := by
  have g := P.hp
  unfold printCode cb ca
  (repeat' split) <;> first | rfl | omega

def day (m o : Nat) :=
  let v := printCode P m
  predict v.1 v.2 o
def num (m o : Nat) :=
  let v := printCode P m
  (scan v.1 v.2 o).1

theorem day_ok {y d i : Nat} (hy : y < 512) (hi : i < P.n) (hd : d < 128) (ok : bad d = false) :
    day P (label P y i) (view y d) = nxt y d := by
  unfold day label
  split
  · next h =>
      subst y
      rw [tag_a P hi]
      split
      · exact correct .steady A d (by decide) hd ok
      exact correct .fast5 A d (by decide) hd ok
  split
  · next h =>
      subst y
      rw [tag_b P hi]
      split
      · exact correct .fast6 B d (by decide) hd ok
      split
      · exact correct .fast5 B d (by decide) hd ok
      exact correct .steady B d (by decide) hd ok
  split
  · next h =>
      rw [printCode,if_pos h]
      have z := correct .steady y d hy hd ok
      have f : code .steady y = y/128 := by simp [code,five]; simp only [A,B] at *; omega
      rw [f] at z
      exact z
  · next h =>
      have t : code .fast5 y < 5 := size_ok _ _ hy
      rw [printCode,if_neg h,if_pos t]
      exact correct .fast5 y d hy hd ok

def clip (m : Nat) : Fin k := ⟨m%k,Nat.mod_lt _ (by have := P.room; omega)⟩

def deliver (m z : Nat) := (z%128,clip P (label P z (move P m z)))

def runTree (o : Nat) (t : Tree k) := (reply o t,(trace o t).length)

def askList : List I → (Nat → Tree k) → Tree k
  | [],f => f 0
  | i::is,f => askList is fun a => .ask i fun b => f (a+b.toNat*2^i.val)

theorem bitEq :
    (List.range 128).all (fun o => (List.finRange 7).all
      (fun i => (val o i).toNat == bit o i.val)) = true := by
  decide +kernel

theorem ask_ok {o : Nat} (ho : o<128) (l : List I) (f : Nat → Tree k) :
    runTree o (askList l f) =
    let a := batch o l
    let r := runTree o (f a.2)
    (r.1,r.2+a.1) := by
  induction l generalizing f with
  | nil => simp [askList,batch]
  | cons i is ih =>
    have t := List.all_eq_true.mp (List.all_eq_true.mp bitEq o (List.mem_range.mpr ho))
      i (List.mem_finRange i)
    have e := beq_iff_eq.mp t
    rw [askList,ih]
    simp only [runTree,reply,trace,List.length_cons,e,batch,probe]
    apply Prod.ext
    · rfl
    · dsimp only
      omega

def emit (m : Nat) (s : Scheme) (t u : Nat) : Tree k :=
  let a := deliver P m (infer s t u)
  .leaf a.1 a.2

def build (m : Nat) (s : Scheme) (t : Nat) : Tree k :=
  if s = .steady then askList [0,1,2,3,4,5,6] (emit P m s t) else
  if t = 5 then askList [1,3,4,5,6] (emit P m s t) else
  if t = 4 then askList [0,1,2,3,4,6] (emit P m s t) else
  askList [1,2,3,4,5,6] fun a =>
    if (t=3 ∧ (a=126 ∨ a=122)) ∨ (t=0 ∧ a=0) then emit P m s t a
    else .ask 0 fun b => emit P m s t (a + b.toNat)

theorem build_ok (m : Nat) (s : Scheme) (t o : Nat) (ho : o < 128) :
    runTree o (build P m s t) = (deliver P m (predict s t o),(scan s t o).1) := by
  have v := List.all_eq_true.mp (List.all_eq_true.mp bitEq o (List.mem_range.mpr ho)) 0
    (List.mem_finRange _)
  have e := beq_iff_eq.mp v
  unfold build predict scan
  split
  · rw [ask_ok ho]; simp only [emit,runTree,reply,trace,List.length_nil,Nat.zero_add]
  split
  · rw [ask_ok ho]; simp only [emit,runTree,reply,trace,List.length_nil,Nat.zero_add]
  split
  · rw [ask_ok ho]; simp only [emit,runTree,reply,trace,List.length_nil,Nat.zero_add]
  rw [ask_ok ho]
  dsimp only
  split
  · simp only [emit,runTree,reply,trace,List.length_nil,Nat.zero_add]
  · simp only [emit,runTree,reply,trace,List.length_nil,List.length_cons,e,probe,
      Fin.val_zero,Nat.pow_zero,Nat.mul_one,Nat.zero_add,Nat.add_comm 1]

def trained : Policy k where
  init u := clip P (label P (511-u) 0)
  tree b := build P b.val (printCode P b.val).1 (printCode P b.val).2

def st (y i : Nat) : State k := (y,clip P (label P y i))

theorem clip_ok {y i : Nat} (hy : y < 512) (hi : i < P.n) :
    (clip P (label P y i)).val = label P y i := Nat.mod_eq_of_lt (label_ok P hy hi)

theorem action {y d i : Nat} (hy : y < 512) (hi : i < P.n) (hd : d < 128) (ok : bad d = false) :
    runTree (view y d) ((trained P).tree (st P y i).2) =
    (deliver P (label P y i) (nxt y d),num P (label P y i) (view y d)) := by
  simp only [trained,st,clip_ok P hy hi]
  rw [build_ok P _ _ _ _ (descent y d hy hd).2.1]
  have e := day_ok P hy hi hd ok
  unfold day at e
  rw [e]
  rfl


theorem follows {y d i : Nat} (hy : y < 512) (hi : i < P.n) (hd : d < 128) (ok : bad d = false) :
    next (trained P) (st P y i) d = st P (nxt y d) (move P (label P y i) (nxt y d)) := by
  exact Prod.ext rfl (congrArg (fun z => z.1.2) (action P hy hi hd ok))

theorem responds {y d i : Nat} (hy : y < 512) (hi : i < P.n) (hd : d < 128) (ok : bad d = false) :
    (reply (view y d) ((trained P).tree (st P y i).2)).1 = out y d :=
  congrArg (fun z => z.1.1) (action P hy hi hd ok)

def meter (w : Bool) (r m l : Nat) :=
  if w then (if m=l then 0 else 1) else r
def burn (w : Bool) (y i o z : Nat) :=
  let m := label P y i
  meter w (num P m o) m (label P z (move P m z))

theorem pay_eq (w : Bool) {y d i : Nat}
    (hy : y < 512) (hi : i < P.n) (hd : d < 128) (ok : bad d = false) :
    pay (trained P) (!w).toNat w.toNat (st P y i) d =
      burn P w y i (view y d) (nxt y d) := by
  have t : (seqs (trained P) y (st P y i).2 d).length =
      num P (label P y i) (view y d) :=
    congrArg Prod.snd (action P hy hi hd ok)
  rw [pay,follows P hy hi hd ok]
  have e : (st P y i).2 = (st P (nxt y d) (move P (label P y i) (nxt y d))).2 ↔
      label P y i = label P (nxt y d) (move P (label P y i) (nxt y d)) := by
    rw [Fin.ext_iff]
    simp only [st,clip_ok P hy hi,clip_ok P (descent y d hy hd).1 (move_ok P _ _)]
  change (seqs (trained P) y _ d).length * _ + _ = _
  rw [t,switch]
  simp only [e]
  cases w <;> simp [burn,meter]

def flag (i l : Nat) : Nat := if i<l then 1 else 0
def gain (i l : Nat) := P.n*(min i l)+l*(P.n-i)
def loss (i : Nat) := P.n*(P.h-i)+P.h*i
theorem gain_step {i l : Nat} (hi : i<P.n) (hl : l ≤ P.n) :
    gain P (succI P i) l + l = gain P i l + P.n*flag i l := by
  unfold gain succI flag
  split
  · next eq =>
    rw [← eq]
    by_cases t : i<l
    · rw [if_pos t, Nat.min_eq_left (by omega : i ≤ l)]
      simp only [Nat.zero_min,Nat.sub_zero,Nat.mul_zero,
        Nat.zero_add,Nat.mul_one,show i+1-i=1 by omega, show l=i+1 by omega]
      rw [Nat.mul_succ]
    rw [if_neg t, Nat.min_eq_right (by omega : l ≤ i), Nat.mul_comm l]
    simp only [Nat.zero_min,Nat.sub_zero,Nat.mul_zero,Nat.zero_add,Nat.add_zero,
      show i+1-i=1 by omega,Nat.mul_one]
  · by_cases t : i<l
    · rw [if_pos t, Nat.min_eq_left (by omega : i+1 ≤ l),Nat.min_eq_left (by omega : i ≤ l),
        Nat.mul_succ,show P.n-i=P.n-(i+1)+1 by omega,Nat.mul_succ,Nat.mul_one]
      omega
    rw [if_neg t, Nat.min_eq_right (by omega : l ≤ i+1),Nat.min_eq_right (by omega : l ≤ i),
      show P.n-i=P.n-(i+1)+1 by omega,Nat.mul_succ,Nat.mul_zero]
    omega

theorem loss_step {i : Nat} (_hi : i<P.n) :
    loss P (succI P i) + P.n*flag i P.h = loss P i + P.h := by
  have t := P.nh
  unfold loss succI flag
  split
  · next eq =>
    rw [← eq]
    by_cases z : i<P.h
    · have e : P.h=i+1 := by omega
      rw [if_pos z,e]
      simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_zero,Nat.mul_one,
        show i+1-i=1 by omega]
      rw [Nat.mul_succ]
      omega
    rw [if_neg z, show P.h-i=0 by omega,Nat.sub_zero,Nat.mul_comm (i+1) P.h,Nat.mul_succ]
    simp
  · by_cases z : i<P.h
    · rw [if_pos z,Nat.mul_succ,show P.h-i=P.h-(i+1)+1 by omega,Nat.mul_one,Nat.mul_succ]
      omega
    rw [if_neg z,Nat.mul_succ,show P.h-i=0 by omega,show P.h-(i+1)=0 by omega]
    simp

def tollA (w : Bool) (i : Nat) :=
  if w then flag i P.h else 7
def tollB (w : Bool) (i : Nat) :=
  if w then (if P.h=0 then 0 else 1) else 7-(flag i P.h+flag i P.p)

theorem onA (w : Bool) {i : Nat} (hi : i < P.n) :
    burn P w A i 127 B = tollA P w i := by
  have m : move P (ca P i) B = i := by
    rw [move,if_neg (by decide : B≠A),if_pos rfl,ca_decode P hi,Nat.mod_eq_of_lt hi]
  simp only [burn,label,if_pos,if_neg (by decide : B≠A),m]
  cases w
  · simp only [meter,num,tollA,Bool.false_eq_true,if_false]
    rw [tag_a P hi]
    split <;> rfl
  · have hp := P.hp
    unfold meter tollA flag cb ca
    grind

theorem onB (w : Bool) {i : Nat} (hi : i < P.n) :
    burn P w B i 122 A ≤ tollB P w i := by
  have m : move P (cb P i) A = succI P i := by
    rw [move,if_pos rfl,cb_decode P hi,Nat.mod_eq_of_lt hi]
  simp only [burn,label,if_pos,if_neg (by decide : B≠A),m]
  have hp := P.hp
  cases w
  · simp only [meter,num,tollB,Bool.false_eq_true,if_false]
    rw [tag_b P hi]
    by_cases u : i < P.p
    · rw [if_pos u,flag,if_pos (by omega : i < P.h),flag,if_pos u]
      exact Nat.le_refl 5
    by_cases v : i < P.h
    · rw [if_neg u,if_pos v,flag,if_pos v,flag,if_neg u]
      exact Nat.le_refl 6
    rw [if_neg u,if_neg v,flag,if_neg v,flag,if_neg u]
    exact Nat.le_refl 7
  · unfold meter tollB cb ca
    grind

def target (w : Bool) :=
  if w then (if P.h=0 then 0 else P.n+P.h) else 14*P.n-(P.h+P.p)

def base (w : Bool) (i : Nat) :=
  if w then 2*loss P i else 2*(gain P i P.h+gain P i P.p)

theorem cycle_price (w : Bool) {i : Nat} (hi : i<P.n) :
    2*P.n*tollA P w i + 2*P.n*tollB P w i + base P w (succI P i)
      ≤ target P w + (base P w i + target P w) := by
  have nh := P.nh
  have hp := P.hp
  cases w
  · have f := gain_step P hi nh
    have g := gain_step P hi (Nat.le_trans hp nh)
    have t : flag i P.h + flag i P.p ≤ 7 := by unfold flag; grind
    simp only [tollA,tollB,base,target,Bool.false_eq_true,if_false,Nat.mul_sub,
      Nat.mul_add,Nat.mul_assoc]
    have u := Nat.mul_le_mul_left P.n t
    rw [Nat.mul_add] at u
    omega
  · have f := loss_step P hi
    simp only [tollA,tollB,base,target,if_true,Nat.mul_assoc]
    split
    · next h => simp [flag,loss,h]
    · simp only [Nat.mul_one]; omega


def offset (w : Bool) (y i : Nat) :=
  if y=A then base P w i+target P w else
  if y=B then base P w (succI P i) + 2*P.n*tollB P w i else 0

theorem on_self (w : Bool) (y i o : Nat)
    (h : (y=0 ∧ o=0) ∨ (y=478 ∧ o=94) ∨ (y=479 ∧ o=95) ∨
      (y=511 ∧ (o=126 ∨ o=127))) :
    2*P.n*burn P w y i o y ≤ target P w := by
  have f : y ≠ A ∧ y ≠ B ∧ y<512 := by unfold A B; omega
  have g : label P y i = label P y (move P (label P y i) y) := by simp [label,f]
  have hn := P.nh
  have hp := P.hp
  cases w
  · simp only [burn,meter,Bool.false_eq_true,if_false,target]
    by_cases u : P.h=0
    · have z : num P (label P y i) o ≤ 7 := probe_limit _ _ _
      have e := Nat.mul_le_mul_left (2*P.n) z
      omega
    have z : num P (label P y i) o ≤ 6 := by
      have t : code .fast5 y < 5 := size_ok _ _ f.2.2
      simp only [num,label,if_neg f.1,if_neg f.2.1,if_neg u,printCode,if_pos t]
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,(rfl|rfl)⟩ <;> decide +kernel
    have e := Nat.mul_le_mul_left (2*P.n) z
    omega
  · simp only [burn,meter,if_true,if_pos g,Nat.mul_zero,Nat.zero_le]

theorem core_drift (w : Bool) {y z i o : Nat} (hi : i<P.n)
    (h : recurrent y o z = true) :
    2*P.n*burn P w y i o z + offset P w z (move P (label P y i) z)
      ≤ target P w + offset P w y i := by
  simp only [recurrent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,or_assoc,and_assoc] at h
  by_cases eq : y=z
  · subst z
    have t : y ≠ A ∧ y ≠ B := by unfold A B; omega
    simpa only [offset,if_neg t.1,if_neg t.2,Nat.add_zero] using
      on_self P w y i o (by omega)
  have h' : (y=A ∧ o=127 ∧ z=B) ∨ (y=B ∧ o=122 ∧ z=A) := by unfold A B; omega
  rcases h' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have m : move P (label P A i) B = i := by
      rw [label,if_pos rfl,move,if_neg (by decide : B≠A),if_pos rfl,ca_decode P hi,
        Nat.mod_eq_of_lt hi]
    rw [onA P w hi,m]
    simp only [offset,if_pos,if_neg (by decide : B≠A)]
    have t := cycle_price P w hi
    omega
  have m : move P (label P B i) A = succI P i := by
    rw [label,if_neg (by decide : B≠A),if_pos rfl,move,if_pos rfl,cb_decode P hi,
      Nat.mod_eq_of_lt hi]
  rw [m]
  simp only [offset,if_pos,if_neg (by decide : B≠A)]
  have t := Nat.mul_le_mul_left (2*P.n) (onB P w hi)
  omega


def limit := 8*(P.n*P.n)+14*P.n
theorem offset_bound (w : Bool) (y : Nat) {i : Nat} (hi : i < P.n) :
    offset P w y i ≤ limit P := by
  have h := P.nh
  have p := P.hp
  have mult {a b : Nat} (x : a ≤ P.n) (z : b ≤ P.n) :
      a*b ≤ P.n*P.n := Nat.mul_le_mul x z
  have base_b {j : Nat} (hj : j < P.n) : base P w j ≤ 8*(P.n*P.n) := by
    have b1 := mult (Nat.le_refl _) (by omega : min j P.h ≤ P.n)
    have b2 := mult h (by omega : P.n-j ≤ P.n)
    have b3 := mult (Nat.le_refl _) (by omega : min j P.p ≤ P.n)
    have b4 := mult (Nat.le_trans p h) (by omega : P.n-j ≤ P.n)
    have b5 := mult (Nat.le_refl _) (by omega : P.h-j ≤ P.n)
    have b6 := mult h (by omega : j ≤ P.n)
    unfold base gain loss
    split <;> omega
  have bt : tollB P w i ≤ 7 := by unfold tollB; (repeat' split) <;> omega
  have tc := Nat.mul_le_mul_left (2*P.n) bt
  have tr : target P w ≤ 14*P.n := by unfold target; (repeat' split) <;> omega
  have u := base_b hi
  have v := base_b (succ_ok P hi)
  unfold offset limit
  (repeat' split) <;> omega

def pen (w : Bool) (y i : Nat) :=
  level y*(14*P.n+limit P) + offset P w y i

theorem any_drift (w : Bool) {y i d : Nat}
    (hy : y<512) (hi : i < P.n) (hd : d<128) :
    2*P.n*burn P w y i (view y d) (nxt y d) +
    pen P w (nxt y d) (move P (label P y i) (nxt y d)) ≤ target P w + pen P w y i := by
  unfold pen
  rcases (descent y d hy hd).2.2 with hl|⟨hl,re⟩
  · have b : num P (label P y i) (view y d) ≤ 7 := probe_limit _ _ _
    have f : burn P w y i (view y d) (nxt y d) ≤ 7 := by
      simp only [burn,meter]
      (repeat' split) <;> omega
    have p := Nat.mul_le_mul_left (2*P.n) f
    have t := offset_bound P w (nxt y d) (move_ok P (label P y i) (nxt y d))
    have u := Nat.mul_le_mul_right (14*P.n+limit P) (show level (nxt y d)+1 ≤ level y from hl)
    rw [Nat.succ_mul] at u
    omega
  · have e := core_drift P w hi re
    rw [hl]
    omega

theorem ledger_cap (w : Bool) {y i : Nat} (hy : y<512) (hi : i < P.n)
    (ds : List Nat) (ok : Safe ds) :
    2*P.n*ledger (trained P) (!w).toNat w.toNat (st P y i) ds ≤
      ds.length * target P w + pen P w y i := by
  induction ds generalizing y i with
  | nil => simp [ledger]
  | cons d ds ih =>
    obtain ⟨hd,okd⟩ := ok d (by simp)
    have rest : Safe ds := fun e he => ok e (List.mem_cons_of_mem _ he)
    have tail := ih (descent y d hy hd).1 (move_ok P (label P y i) (nxt y d)) rest
    have z := any_drift P w hy hi hd
    rw [ledger,pay_eq P w hy hi hd okd,follows P hy hi hd okd,Nat.mul_add,
      List.length_cons,Nat.succ_mul ds.length]
    omega

def excess := 14*(14*P.n+limit P)+limit P

theorem physical_bound (w : Bool) (u : Nat) (ds : List Nat) (ok : ds ⊆ joint) :
    2*P.n*total (trained P) (!w).toNat w.toNat (u,ds) ≤
      (ds.length+1)*target P w + excess P := by
  have hy : 511-u < 512 := by omega
  have t := ledger_cap P w hy P.hn _ (safe_initial ok)
  have g := List.all_eq_true.mp transcription _ (List.mem_range.mpr hy)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at g
  have a := Nat.mul_le_mul_right (14*P.n+limit P) g.2
  have b := offset_bound P w (511-u) P.hn
  exact Nat.le_trans t (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add a b))


def Exact (c : Policy k) : State k → List Nat → Prop
  | _,[] => True
  | s,d::ds => (reply (view s.1 d) (c.tree s.2)).1 = out s.1 d ∧
      Exact c (next c s d) ds

theorem exact_run {y i : Nat} (hy : y<512) (hi : i<P.n) (ds : List Nat) (ok : Safe ds) :
    Exact (trained P) (st P y i) ds := by
  induction ds generalizing y i with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd,okd⟩ := ok d (by simp)
    refine And.intro (responds P hy hi hd okd) ?_
    rw [follows P hy hi hd okd]
    exact ih (descent y d hy hd).1 (move_ok P _ _)
      (fun e h => ok _ (List.mem_cons_of_mem _ h))

def Joint (c : Policy k) (q r w : Nat) :=
  ∃ L, ∀ u, u < 128 → ∀ ds : List Nat, ds ⊆ joint →
    Exact c (start c u) (0::ds) ∧
    total c 1 0 (u,ds) * q ≤ (ds.length+1)*r + L ∧
    total c 0 1 (u,ds) * q ≤ (ds.length+1)*w + L

theorem scale_bound {q r m t e f M : Nat} (pos : 0<m) (fit : t*q≤m*r)
    (bound : m*e ≤ f*t+M) : e*q ≤ f*r+M*q := by
  have a := Nat.mul_le_mul_right q bound
  have b := Nat.mul_le_mul_left f fit
  rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc f] at a
  have c := Nat.mul_le_mul_right (M*q) (show 1≤m by omega)
  rw [Nat.one_mul] at c
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add, Nat.mul_left_comm m f r]
  omega

theorem realizes {q r w : Nat} (rf : target P false * q ≤ (2*P.n)*r)
    (wf : target P true * q ≤ (2*P.n)*w) :
    Joint (trained P) q r w := by
  refine ⟨excess P*q,?_⟩
  intro u _ ds legalD
  have pos : 0 < 2*P.n := by have := P.hn; omega
  exact ⟨exact_run P (y:=511-u) (by omega) P.hn _ (safe_initial legalD),
    scale_bound pos rf (physical_bound P false u ds legalD),
    scale_bound pos wf (physical_bound P true u ds legalD)⟩

theorem sufficiency {q r w : Nat} (hk : 5 ≤ k) (cond : Region k q r w) :
    ∃ c : Policy k, Joint c q r w := by
  rcases cond with e|⟨n,h,p,⟨hp,ph,hn,mk⟩,sh,fr,fw⟩
  · let idle : Plan k := ⟨1,0,0,by decide,by decide,by decide,by decide,hk,fun _ => rfl⟩
    refine ⟨_,realizes idle ?_ ?_⟩
    · change 14*q ≤ 2*r
      omega
    change 0*q ≤ 2*w
    omega
  let fast : Plan k :=
    ⟨n,h,p,by omega,ph,hn,sh,mk,by omega⟩
  refine ⟨_,realizes fast fr ?_⟩
  simpa only [target,fast,if_true,if_neg (by omega : h≠0)] using fw

theorem legal_sub {u : Nat} {ds : List Nat} (h : legal (u,ds) = true) :
    u < 128 ∧ ds ⊆ joint := by
  simp [legal] at h
  exact ⟨h.1.1,fun x hx => menus.2.1 (h.2 x hx)⟩

theorem exact_end {s : State k} {ds : List Nat} {d : Nat}
    (h : Exact c s (ds++[d])) :
    let y := ds.foldl (next c) s
    (reply (view y.1 d) (c.tree y.2)).1 = out y.1 d := by
  induction ds generalizing s with
  | nil => exact h.1
  | cons _ _ ih => exact ih h.2

theorem joint_to_lower {q r w : Nat} (g : Joint c q r w) :
    Valid c ∧ Rate c 1 0 q r ∧ Rate c 0 1 q w := by
  obtain ⟨L,g⟩ := g
  have scale {n f u : Nat} (t : n*q ≤ f*u+L) (e : Nat) :
      n*(q*e) ≤ f*(u*e+1)+L*e := by
    have a := Nat.mul_le_mul_right e t
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at a
    rw [Nat.mul_add]
    omega
  refine ⟨?_,?_,?_⟩
  · intro x m h d hd
    obtain ⟨⟨u,ds⟩,ok,z⟩ := h
    obtain ⟨hu,sub⟩ := legal_sub ok
    have add : ds++[d] ⊆ joint := by
      intro i hi
      rcases List.mem_append.mp hi with u|u
      · exact sub u
      rw [List.mem_singleton.mp u]
      exact menus.2.1 hd
    have t := exact_end (ds:=0::ds) (d:=d) (g u hu _ add).1
    have atx : (0::ds).foldl (next c) (start c u) = (x,m) := z
    dsimp only at t
    rw [atx] at t
    exact t
  · refine fun e => ⟨L*e,?_⟩
    rintro ⟨u,ds⟩ ok
    obtain ⟨hu,sub⟩ := legal_sub ok
    exact scale (g u hu _ sub).2.1 e
  · refine fun e => ⟨L*e,?_⟩
    rintro ⟨u,ds⟩ ok
    obtain ⟨hu,sub⟩ := legal_sub ok
    exact scale (g u hu _ sub).2.2 e

theorem hard_budget {q r w : Nat} (hk : 5 ≤ k) (hq : 0 < q) :
    ((∃ c : Policy k, Valid c ∧ Rate c 1 0 q r ∧ Rate c 0 1 q w) ↔
      Formula k q r w) ∧
    ((∃ c : Policy k, Joint c q r w) ↔ Formula k q r w) := by
  have f : (∃ c : Policy k, Valid c ∧ Rate c 1 0 q r ∧ Rate c 0 1 q w) →
      Formula k q r w := by
    rintro ⟨_,v,a,b⟩
    exact (region_formula hq).mp (necessity v a b)
  have g : Formula k q r w → ∃ c : Policy k, Joint c q r w :=
    fun x => sufficiency hk ((region_formula hq).mpr x)
  have t : (∃ c : Policy k, Joint c q r w) →
      (∃ c : Policy k, Valid c ∧ Rate c 1 0 q r ∧ Rate c 0 1 q w) := by
    rintro ⟨c,h⟩
    exact ⟨c,joint_to_lower h⟩
  exact ⟨⟨f,fun x => t (g x)⟩,⟨fun x => f (t x),g⟩⟩

end Hard92

#print axioms Hard92.common
#print axioms Hard92.tight
#print axioms Hard92.capacity
#print axioms Hard92.advance
#print axioms Hard92.separate
#print axioms Hard92.mustRead
#print axioms Hard92.singleTests
#print axioms Hard92.aSeven
#print axioms Hard92.bMask
#print axioms Hard92.cMask
#print axioms Hard92.bFive
#print axioms Hard92.bShare
#print axioms Hard92.bcSeparate
#print axioms Hard92.row_eq
#print axioms Hard92.witness
#print axioms Hard92.reached
#print axioms Hard92.anchor_diff
#print axioms Hard92.bOutside
#print axioms Hard92.cOutside
#print axioms Hard92.zeroStep
#print axioms Hard92.toBr
#print axioms Hard92.turnR
#print axioms Hard92.lenChain
#print axioms Hard92.continue_turn
#print axioms Hard92.member_dest
#print axioms Hard92.reached_chain
#print axioms Hard92.clean
#print axioms Hard92.cycle
#print axioms Hard92.distinct_extras
#print axioms Hard92.twoSteps
#print axioms Hard92.filtered_counts
#print axioms Hard92.read_count
#print axioms Hard92.write_count
#print axioms Hard92.doubled
#print axioms Hard92.ledger_append
#print axioms Hard92.cancel_tail
#print axioms Hard92.local_cap
#print axioms Hard92.cost_cap
#print axioms Hard92.full_read
#print axioms Hard92.compress
#print axioms Hard92.necessity
#print axioms Hard92.region_formula
#print axioms Hard92.transcription
#print axioms Hard92.audit
#print axioms Hard92.descent
#print axioms Hard92.special
#print axioms Hard92.five_correct
#print axioms Hard92.size_ok
#print axioms Hard92.probe_limit
#print axioms Hard92.lag_tests
#print axioms Hard92.extra_tests
#print axioms Hard92.full_tests
#print axioms Hard92.scan_same
#print axioms Hard92.correct
#print axioms Hard92.menus
#print axioms Hard92.safe_initial
#print axioms Hard92.free_bound
#print axioms Hard92.ca_decode
#print axioms Hard92.cb_decode
#print axioms Hard92.succ_ok
#print axioms Hard92.move_ok
#print axioms Hard92.label_ok
#print axioms Hard92.tag_a
#print axioms Hard92.tag_b
#print axioms Hard92.day_ok
#print axioms Hard92.bitEq
#print axioms Hard92.ask_ok
#print axioms Hard92.build_ok
#print axioms Hard92.clip_ok
#print axioms Hard92.action
#print axioms Hard92.follows
#print axioms Hard92.responds
#print axioms Hard92.pay_eq
#print axioms Hard92.gain_step
#print axioms Hard92.loss_step
#print axioms Hard92.onA
#print axioms Hard92.onB
#print axioms Hard92.cycle_price
#print axioms Hard92.on_self
#print axioms Hard92.core_drift
#print axioms Hard92.offset_bound
#print axioms Hard92.any_drift
#print axioms Hard92.ledger_cap
#print axioms Hard92.physical_bound
#print axioms Hard92.exact_run
#print axioms Hard92.scale_bound
#print axioms Hard92.realizes
#print axioms Hard92.sufficiency
#print axioms Hard92.legal_sub
#print axioms Hard92.exact_end
#print axioms Hard92.joint_to_lower
#print axioms Hard92.hard_budget
