import Std

/- Adaptive lower bound for time-dependent policies. The adversary may start
   from 511 and stop shocking the four selected histories after day four. -/
namespace Window92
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


abbrev Policy (k : Nat) := Nat → Fin k → Tree k
def critical (d : Nat) := view A d = view B d ∧ out A d ≠ out B d
def allowed (j : Bool) (d : Nat) := d ∈ D ∨ (j = true ∧ d < 128 ∧ ¬ critical d)
def takeStep (c : Policy k) (t x : Nat) (m : Fin k) (d : Nat) :=
  (reply (view x d) (c t m)).2

-- Date 0 is the first post-initial transition. The starting label is arbitrary.
inductive R (c : Policy k) (j : Bool) (i : Fin k) : Nat → Nat → Fin k → Prop where
  | init : R c j i 0 511 i
  | step {t x m d} : R c j i t x m → allowed j d →
      R c j i (t+1) (nxt x d) (takeStep c t x m d)

def Valid (c : Policy k) (j : Bool) (i : Fin k) :=
  ∀ t x m, R c j i t x m → ∀ d, allowed j d → (reply (view x d) (c t m)).1 = out x d
def seqs (c : Policy k) (t x : Nat) (m : Fin k) (d : Nat := 0) :=
  trace (view x d) (c t m)
def reads (c : Policy k) (t x : Nat) (m : Fin k) := (seqs c t x m 0).length
variable {c : Policy k} {x y t : Nat} {m i : Fin k} {j : Bool}

theorem advance (h : R c j i t x m) {d : Nat} (hd : d ∈ D) :
    R c j i (t+1) (nxt x d) (reply (view x d) (c t m)).2 := R.step h (.inl hd)

def sig (x d : Nat) := (out x d,out (nxt x d) 0)
theorem separate (v : Valid c j i) (h : R c j i t x m) (g : R c j i t y m)
    {d e : Nat} (hd : d ∈ D) (he : e ∈ D)
    (agr : ∀ z ∈ seqs c t x m d, z ∈ seqs c t y m e →
      val (view x d) z = val (view y e) z) :
    sig x d = sig y e := by
  have z := common (view x d) (view y e) (c t m) agr
  have first : out x d = out y e := by rw [← v _ _ _ h d (.inl hd),← v _ _ _ g e (.inl he),z]
  have low (u : Nat) : view u 0 = u % 128 := by
    show u &&& 127 = u % 128
    exact Nat.and_two_pow_sub_one_eq_mod u 7
  have ev : view (nxt x d) 0 = view (nxt y e) 0 := by rw [low,low]; exact first
  have z0 : 0 ∈ D := by decide
  unfold sig
  rw [← v _ _ _ (advance h hd) _ (.inl z0),← v _ _ _ (advance g he) _ (.inl z0),z,ev,first]

theorem mustRead (v : Valid c j i) (h : R c j i t x m) (g : R c j i t y m)
    {e : Nat} (he : e ∈ D) (i : I)
    (diff : sig x 0 ≠ sig y e)
    (only : ∀ j : I, j ≠ i → val (view x 0) j = val (view y e) j) :
    i ∈ seqs c t x m 0 := by
  apply Classical.byContradiction
  intro n
  exact diff (separate v h g (by decide) he
    (fun j hj _ => only j (fun eq => n (eq ▸ hj))))


def IA : List I := [0,1,2,3,4,5,6]
def IB : List I := [1,3,4,5,6]
def IC : List I := [0,1,2,3,4,6]

theorem singleTests (v : Valid c j i) (h : R c j i t x m) (l : List I)
    (cert : ∀ i : I, i ∈ l →
      (2^i.val) ∈ D ∧ sig x 0 ≠ sig x (2^i.val) ∧
      ∀ j : I, j ≠ i → val (view x 0) j = val (view x (2^i.val)) j) :
    l ⊆ seqs c t x m 0 := by
  intro i hi
  have r := cert i hi
  exact mustRead v h h r.1 i r.2.1 r.2.2

theorem aSeven (v : Valid c j i) (h : R c j i t A m) : 7 ≤ reads c t A m :=
  List.Nodup.length_le_of_subset (l₁:=IA) (by decide)
    (singleTests v h IA (by decide +kernel))

theorem bMask (v : Valid c j i) (h : R c j i t B m) : IB ⊆ seqs c t B m 0 :=
  singleTests v h IB (by decide +kernel)

theorem cMask (v : Valid c j i) (h : R c j i t C m) : IC ⊆ seqs c t C m 0 :=
  singleTests v h IC (by decide +kernel)

theorem bFive (v : Valid c j i) (h : R c j i t B m) : 5 ≤ reads c t B m :=
  List.Nodup.length_le_of_subset (l₁:=IB) (by decide) (bMask v h)

def anchors : List Nat := [127,255,383,511]
theorem anchor_diff (v : Valid c j i) {a b : Fin k} (hx : x ∈ anchors)
    (hy : y ∈ anchors) (neq : x ≠ y) (h : R c j i t x a) (g : R c j i t y b) : a ≠ b := by
  rintro rfl
  have cert : ∀ i ∈ anchors, ∀ j ∈ anchors, i ≠ j →
      view i 0 = view j 0 ∧ sig i 0 ≠ sig j 0 := by decide +kernel
  have z := cert x hx y hy neq
  exact z.2 (separate v h g (by decide) (by decide) (fun _ _ _ => by rw [z.1]))


theorem bOutside (v : Valid c j i) (h : R c j i t B m) (hb : reads c t B m ≤ 5)
    (p : ∃ x ∈ anchors, R c j i t x m) : False := by
  obtain ⟨u,hu,g⟩ := p
  have cert : ∀ x ∈ anchors, sig B 0 ≠ sig x 0 ∧
      ∀ i : I, i ∈ IB → val (view B 0) i = val (view x 0) i := by decide +kernel
  have s := tight (by decide) (bMask v h) hb
  exact (cert u hu).1 (separate v h g (by decide) (by decide)
    (fun i hi _ => (cert u hu).2 i (s hi)))

theorem cOutside (v : Valid c j i) (h : R c j i t C m) (hc : reads c t C m ≤ 6)
    (p : ∃ x ∈ anchors, R c j i t x m) : False := by
  obtain ⟨u,hu,g⟩ := p
  have cert : ∀ x ∈ anchors, sig C 0 ≠ sig x 0 ∧
      ∀ i : I, i ∈ IC → val (view C 0) i = val (view x 0) i := by decide +kernel
  have s := tight (by decide) (cMask v h) hc
  exact (cert u hu).1 (separate v h g (by decide) (by decide)
    (fun i hi _ => (cert u hu).2 i (s hi)))


theorem dSix (v : Valid c j i) (h : R c j i t 511 m) : 6 ≤ reads c t 511 m :=
  List.Nodup.length_le_of_subset (l₁:=[1,2,3,4,5,6]) (by decide)
    (singleTests v h _ (by decide +kernel))

theorem cSix (v : Valid c j i) (h : R c j i t C m) : 6 ≤ reads c t C m :=
  List.Nodup.length_le_of_subset (l₁:=IC) (by decide) (cMask v h)

def Has (c : Policy k) (j : Bool) (i : Fin k) (t x : Nat) := ∃ m, R c j i t x m

theorem wait (c : Policy k) (j : Bool) (i : Fin k) (t : Nat) : Has c j i t 511 := by
  induction t with
  | zero => exact ⟨i,R.init⟩
  | succ n ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,advance h (d:=0) (by decide)⟩

theorem Has.go (h : Has c j i t x) {d : Nat} (hd : d ∈ D) :
    Has c j i (t+1) (nxt x d) := by
  obtain ⟨_,e⟩ := h
  exact ⟨_,advance e hd⟩

theorem synced (c : Policy k) (j : Bool) (i : Fin k) (t : Nat) :
    Has c j i (t+3) 127 ∧ Has c j i (t+3) 255 ∧ Has c j i (t+3) 374 ∧
    Has c j i (t+3) A ∧ Has c j i (t+3) B ∧ Has c j i (t+3) C := by
  have go2 := (wait c j i (t+1)).go (d:=2) (by decide)
  have grow : Has c j i (t+1) A := (wait c j i t).go (d:=4) (by decide)
  have reach : Has c j i (t+2) B := grow.go (d:=0) (by decide)
  exact ⟨go2.go (d:=4) (by decide), (wait c j i (t+2)).go (d:=16) (by decide),
    reach.go (d:=64) (by decide), (wait c j i (t+2)).go (d:=4) (by decide),
    ((wait c j i (t+1)).go (d:=4) (by decide)).go (d:=0) (by decide),
    (wait c j i (t+2)).go (d:=32) (by decide)⟩

def clash (j : Bool) (x y d e : Nat) : Prop :=
  (d ∈ D ∨ (j = true ∧ d < 128 ∧ ¬(view A d = view B d ∧ out A d ≠ out B d))) ∧
  (e ∈ D ∨ (j = true ∧ e < 128 ∧ ¬(view A e = view B e ∧ out A e ≠ out B e))) ∧
  view x d = view y e ∧ out x d ≠ out y e

instance (j : Bool) (x y d e : Nat) : Decidable (clash j x y d e) := by
  unfold clash
  infer_instance

theorem clash_ne {a b : Fin k} (v : Valid c j i) (h : R c j i t x a)
    (g : R c j i t y b) {d e : Nat} (p : clash j x y d e) : a ≠ b := by
  rintro rfl
  have hx := v _ _ _ h d p.1
  have hy := v _ _ _ g e p.2.1
  rw [p.2.2.1,hy] at hx
  exact p.2.2.2 hx.symm


structure Tracks (c : Policy k) (j : Bool) (i : Fin k) where
  a : Nat → Fin k
  b : Nat → Fin k
  u : Nat → Fin k
  d : Nat → Fin k
  ha : ∀ t, R c j i (t+3) A (a t)
  hb : ∀ t, R c j i (t+3) B (b t)
  hu : ∀ t, R c j i (t+3) C (u t)
  hd : ∀ t, R c j i (t+3) 511 (d t)
  ab : ∀ t, b (t+1) = takeStep c (t+3) A (a t) 0
  ba : ∀ t, a (t+1) = takeStep c (t+3) B (b t) 0
  uu : ∀ t, u (t+1) = takeStep c (t+3) C (u t) 0
  dd : ∀ t, d (t+1) = takeStep c (t+3) 511 (d t) 0

theorem tracks (p : Policy k) (j : Bool) (o : Fin k) : Nonempty (Tracks p j o) := by
  obtain ⟨_,_,_,⟨a,ha⟩,⟨b,hb⟩,⟨u,hu⟩⟩ := synced p j o 0
  obtain ⟨d,hd⟩ := wait p j o 3
  let F (t : Nat) := {q : Fin k × Fin k × Fin k × Fin k //
     R p j o (t+3) A q.1 ∧ R p j o (t+3) B q.2.1 ∧
     R p j o (t+3) C q.2.2.1 ∧ R p j o (t+3) 511 q.2.2.2}
  let step : ∀ t, F t → F (t+1) := fun _ q =>
    ⟨(_,_,_,_),advance q.2.2.1 (d:=0) (by decide),advance q.2.1 (d:=0) (by decide),
      advance q.2.2.2.1 (d:=0) (by decide),advance q.2.2.2.2 (d:=0) (by decide)⟩
  let z : ∀ t, F t := Nat.rec (motive:=F) ⟨(a,b,u,d),ha,hb,hu,hd⟩ step

  exact ⟨⟨fun t => (z t).1.1,fun t => (z t).1.2.1,fun t => (z t).1.2.2.1,
    fun t => (z t).1.2.2.2,fun t => (z t).2.1,fun t => (z t).2.2.1,
    fun t => (z t).2.2.2.1,fun t => (z t).2.2.2.2,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩

theorem cross {a b : Fin k} {s : Nat} (v : Valid c j i) (h : R c j i t x a)
    (g : R c j i s y b) (eq : c t = c s) {d e : Nat} (p : clash j x y d e) : a ≠ b := by
  rintro rfl
  have hx := v _ _ _ h d p.1
  have hy := v _ _ _ g e p.2.1
  rw [eq,p.2.2.1,hy] at hx
  exact p.2.2.2 hx.symm

theorem seven {s : Nat} (v : Valid c j i) (h : R c j i t B m)
    (g : R c j i s A m) (eq : c t = c s) : 7 ≤ reads c t B m := by
  have extra (d : Nat) (hd : d ∈ D) (z : I) (dif : out B 0 ≠ out A d)
      (only : ∀ l : I, l ≠ z → val (view B 0) l = val (view A d) l) :
      z ∈ seqs c t B m 0 := by
    apply Classical.byContradiction
    intro bad
    have e := common (view B 0) (view A d) (c t m)
      (fun l hl _ => only l (fun f => bad (f ▸ hl)))
    apply dif
    rw [← v _ _ _ h 0 (.inl (by decide)), ← v _ _ _ g d (.inl hd), e, eq]
  have h0 := extra 4 (by decide) 0 (by decide +kernel) (by decide)
  have h2 := extra 1 (by decide) 2 (by decide +kernel) (by decide)
  have s : IA ⊆ seqs c t B m 0 := by
    intro q hq
    have split : ∀ u : I, u ∈ IA → u = 0 ∨ u = 2 ∨ u ∈ IB := by decide
    rcases split q hq with rfl|rfl|r
    · exact h0
    · exact h2
    · exact bMask v h r
  exact List.Nodup.length_le_of_subset (by decide) s

def sw (a b : Fin k) := if a = b then 0 else 1
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

variable (z : Tracks c j i)
def cost (t : Nat) := sw (z.a t) (z.b (t+1)) + sw (z.b t) (z.a (t+1))
def cheap (t : Nat) := if reads c (t+3) B (z.b t) ≤ 6 then 1 else 0
def abReads (t : Nat) := reads c (t+3) A (z.a t) + reads c (t+3) B (z.b t)
def cReads (t : Nat) := reads c (t+3) C (z.u t)
def cw (t : Nat) := sw (z.u t) (z.u (t+1))

theorem tri (a b d : Fin k) : sw a d ≤ sw a b + sw b d := by
  unfold sw
  grind

theorem span (t n : Nat) :
    sum (cost z) t +
    (if n % 2 = 0 then sw (z.a t) (z.a (t+n)) + sw (z.b t) (z.b (t+n))
     else sw (z.a t) (z.b (t+n)) + sw (z.b t) (z.a (t+n))) ≤ sum (cost z) (t+n) := by
  induction n with
  | zero => simp [sw]
  | succ n ih =>
    rw [← Nat.add_assoc,sum,cost]
    have f := tri (z.a t) (z.a (t+n)) (z.b (t+n+1))
    have g := tri (z.b t) (z.b (t+n)) (z.a (t+n+1))
    have r := tri (z.a t) (z.b (t+n)) (z.a (t+n+1))
    have q := tri (z.b t) (z.a (t+n)) (z.b (t+n+1))
    simp only [← Nat.add_assoc]
    split at ih <;> split <;> omega


def Period (c : Policy k) (p : Nat) := ∀ t, c (t+p) = c t

theorem cheapEdge (v : Valid c j i) {t u : Nat} (eq : c (t+3) = c (u+3)) :
    cheap z t ≤ sw (z.b t) (z.a u) := by
  unfold cheap sw
  split
  · split
    · rename_i he
      have g := z.ha u
      rw [← he] at g
      have := seven v (z.hb t) g eq
      omega
    · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem window (v : Valid c j i) {p : Nat} (per : Period c p) (odd : p % 2 = 1) (t : Nat) :
    sum (cost z) t + cheap z t + cheap z (t+p) ≤ sum (cost z) (t+p) := by
  have eq : c (t+p+3) = c (t+3) := by rw [Nat.add_right_comm]; exact per _
  have f := cheapEdge z v eq
  have g := cheapEdge z v eq.symm
  have r := span z t p
  have h : sw (z.b (t+p)) (z.a t) = sw (z.a t) (z.b (t+p)) := by simp [sw,eq_comm]
  rw [h] at f
  rw [if_neg (by omega)] at r
  omega

def pot (f : Nat → Nat) (t p : Nat) := sum (fun s => sum f (t+s)) p

theorem slide (f : Nat → Nat) (t p : Nat) :
    pot f (t+1) p + sum f t = pot f t p + sum f (t+p) := by
  unfold pot
  induction p with
  | zero => simp [sum]
  | succ n ih =>
    change (sum (fun s => sum f (t+1+s)) n + sum f (t+1+n)) + sum f t =
      (sum (fun s => sum f (t+s)) n + sum f (t+n)) + sum f (t+n+1)
    rw [Nat.add_right_comm t 1 n]
    omega

theorem mono (f : Nat → Nat) (t n : Nat) : sum f t ≤ sum f (t+n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [← Nat.add_assoc,sum]; omega

theorem potBound (f : Nat → Nat) (t p : Nat) :
    pot f t p ≤ p * sum f (t+p) := by
  unfold pot
  induction p with
  | zero => simp [sum]
  | succ p ih =>
    have r : sum f (t+p) ≤ sum f (t+(p+1)) := mono f (t+p) 1
    have h := Nat.mul_le_mul_left p r
    rw [sum,Nat.succ_mul]
    omega

theorem counted (v : Valid c j i) {p : Nat} (per : Period c p) (odd : p % 2 = 1) (n : Nat) :
    sum (cheap z) n + sum (cheap z) (n+p) ≤ pot (cost z) n p + sum (cheap z) p := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have a := window z v per odd n
    have b := slide (cost z) n p
    simp only [Nat.succ_add,sum]
    omega

theorem cheapLimit (n p : Nat) :
    sum (cheap z) (n+p) ≤ sum (cheap z) n + p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← Nat.add_assoc,sum,cheap]
    split <;> omega

theorem oddCount (v : Valid c j i) {p : Nat} (per : Period c p) (odd : p % 2 = 1) (n : Nat) :
    2 * sum (cheap z) (n+p) ≤ p * sum (cost z) (n+p) + 2 * p := by
  have a := counted z v per odd n
  have b := potBound (cost z) n p
  have d := cheapLimit z n p
  have e := cheapLimit z 0 p
  simp [sum] at e
  omega

theorem readCount (v : Valid c j i) (n : Nat) :
    14 * n ≤ sum (abReads z) n + 2 * sum (cheap z) n ∧ 12*n ≤ sum (abReads z) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := aSeven v (z.ha n)
    have b := bFive v (z.hb n)
    simp only [sum,abReads,cheap]
    split <;> omega

theorem oddPrice (v : Valid c j i) {p : Nat} (per : Period c p) (odd : p % 2 = 1)
    (n r w : Nat) :
    (12*(p*r)+2*min (p*r) w)*(n+p) ≤
      p * (r * sum (abReads z) (n+p) + w * sum (cost z) (n+p)) + 2*p*min (p*r) w := by
  let m := min (p*r) w
  have a := Nat.mul_le_mul_left m (readCount z v (n+p)).1
  have b := Nat.mul_le_mul_left m (oddCount z v per odd n)
  have d := Nat.mul_le_mul_left (p*r-m) (readCount z v (n+p)).2
  have e := Nat.mul_le_mul_right (p * sum (cost z) (n+p)) (show m ≤ w from Nat.min_le_right _ _)
  have h : p*r - m + m = p*r := Nat.sub_add_cancel (Nat.min_le_left _ _)
  have g := congrArg (fun a => a * (n+p)) h
  have q := congrArg (fun a => a * sum (abReads z) (n+p)) h
  change (12*(p*r)+2*m)*(n+p) ≤ _ + 2*p*m
  clear h
  grind


theorem forced {p q r a b : Fin 4} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (pa : p ≠ a) (qa : q ≠ a) (ra : r ≠ a) (pb : p ≠ b) (qb : q ≠ b) (rb : r ≠ b) : a = b := by
  apply Classical.byContradiction
  intro h
  have nd : [p,q,r,a,b].Nodup := by simp [pq,pr,qr,pa,qa,ra,pb,qb,rb,h]
  have := capacity nd
  simp at this

variable {f : Policy 4} {o : Fin 4} (l : Tracks f j o)

theorem four (v : Valid f j o) (t u : Nat) (eq : f (t+3) = f (u+3)) :
    l.d t = l.b t ∧ l.d t = l.u t ∧ l.d t = l.d u := by
  obtain ⟨p,hp⟩ : Has f j o (t+3) 95 := ((wait f j o (t+1)).go (d:=8) (by decide)).go (d:=32) (by decide)
  obtain ⟨q,hq⟩ : Has f j o (t+3) 223 := ((wait f j o (t+1)).go (d:=32) (by decide)).go (d:=16) (by decide)
  obtain ⟨r,hr⟩ : Has f j o (t+3) 351 := ((wait f j o (t+1)).go (d:=32) (by decide)).go (d:=4) (by decide)
  obtain ⟨x,hx⟩ : Has f j o (t+3) 94 := (((wait f j o t).go (d:=64) (by decide)).go (d:=32) (by decide)).go (d:=1) (by decide)
  obtain ⟨y,hy⟩ : Has f j o (t+3) 222 := (((wait f j o t).go (d:=32) (by decide)).go (d:=2) (by decide)).go (d:=1) (by decide)
  obtain ⟨z,hz⟩ : Has f j o (t+3) 350 := (((wait f j o t).go (d:=32) (by decide)).go (d:=1) (by decide)).go (d:=4) (by decide)
  obtain ⟨h,hh⟩ : Has f j o (t+3) 463 := ((wait f j o (t+1)).go (d:=32) (by decide)).go (d:=2) (by decide)
  have pq := cross v hp hq rfl (d:=0) (e:=0) (by cases j <;> decide +kernel)
  have pr := cross v hp hr rfl (d:=0) (e:=0) (by cases j <;> decide +kernel)
  have ph := cross v hp hh rfl (d:=16) (e:=0) (by cases j <;> decide +kernel)
  have pd := cross v hp (l.hd t) rfl (d:=0) (e:=32) (by cases j <;> decide +kernel)
  have pu := cross v hp (l.hu t) rfl (d:=0) (e:=0) (by cases j <;> decide +kernel)
  have pw := cross v hp (l.hd u) eq (d:=0) (e:=32) (by cases j <;> decide +kernel)
  have qr := cross v hq hr rfl (d:=0) (e:=0) (by cases j <;> decide +kernel)
  have qh := cross v hq hh rfl (d:=16) (e:=0) (by cases j <;> decide +kernel)
  have qd := cross v hq (l.hd t) rfl (d:=0) (e:=32) (by cases j <;> decide +kernel)
  have qu := cross v hq (l.hu t) rfl (d:=0) (e:=0) (by cases j <;> decide +kernel)
  have qw := cross v hq (l.hd u) eq (d:=0) (e:=32) (by cases j <;> decide +kernel)
  have rh := cross v hr hh rfl (d:=16) (e:=0) (by cases j <;> decide +kernel)
  have rd := cross v hr (l.hd t) rfl (d:=0) (e:=32) (by cases j <;> decide +kernel)
  have ru := cross v hr (l.hu t) rfl (d:=0) (e:=0) (by cases j <;> decide +kernel)
  have rw := cross v hr (l.hd u) eq (d:=0) (e:=32) (by cases j <;> decide +kernel)
  have xy := cross v hx hy rfl (d:=0) (e:=0) (by cases j <;> decide +kernel)
  have xz := cross v hx hz rfl (d:=0) (e:=0) (by cases j <;> decide +kernel)
  have xh := cross v hx hh rfl (d:=16) (e:=1) (by cases j <;> decide +kernel)
  have xb := cross v hx (l.hb t) rfl (d:=4) (e:=32) (by cases j <;> decide +kernel)
  have yz := cross v hy hz rfl (d:=0) (e:=0) (by cases j <;> decide +kernel)
  have yh := cross v hy hh rfl (d:=16) (e:=1) (by cases j <;> decide +kernel)
  have yb := cross v hy (l.hb t) rfl (d:=4) (e:=32) (by cases j <;> decide +kernel)
  have zh := cross v hz hh rfl (d:=16) (e:=1) (by cases j <;> decide +kernel)
  have zb := cross v hz (l.hb t) rfl (d:=4) (e:=32) (by cases j <;> decide +kernel)
  have dh := forced pq pr qr pd qd rd ph qh rh
  have hb := forced xy xz yz xh yh zh xb yb zb
  exact ⟨dh.trans hb,forced pq pr qr pd qd rd pu qu ru,forced pq pr qr pd qd rd pw qw rw⟩


theorem fourDay (v : Valid f j o) (t : Nat) :
    7 ≤ cReads l t ∧ 13 ≤ abReads l t ∧ 2 ≤ cost l t + 2 * cw l t := by
  obtain ⟨db,du,_⟩ := four l v t t rfl
  obtain ⟨db',du',_⟩ := four l v (t+1) (t+1) rfl
  have hb : 6 ≤ reads f (t+3) B (l.b t) := by
    apply Nat.le_of_not_gt
    intro low
    exact bOutside v (l.hb t) (by omega) ⟨511,by decide, db ▸ l.hd t⟩
  have hu : 7 ≤ reads f (t+3) C (l.u t) := by
    apply Nat.le_of_not_gt
    intro low
    exact cOutside v (l.hu t) (by omega) ⟨511,by decide, du ▸ l.hd t⟩
  have ha := aSeven v (l.ha t)
  refine ⟨hu, by unfold abReads; omega, ?_⟩
  have a := anchor_diff v (by decide) (by decide) (by decide) (l.ha t) (l.hd t)
  have b := anchor_diff v (by decide) (by decide) (by decide) (l.ha (t+1)) (l.hd (t+1))
  unfold cost cw sw
  grind

theorem fourCounts (v : Valid f j o) (n : Nat) :
    7*n ≤ sum (cReads l) n ∧ 13*n ≤ sum (abReads l) n ∧
    2*n ≤ sum (cost l) n + 2*sum (cw l) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := fourDay l v n
    simp only [sum]
    omega

def H (p r w q : Nat) := max (14*r*p+2*w*q) (13*r*p+2*w*(p-q))

theorem fourPrice (v : Valid f j o) (n r w V : Nat)
    (hc : r*sum (cReads l) n+w*sum (cw l) n ≤ V)
    (hab : r*sum (abReads l) n+w*sum (cost l) n ≤ 2*V) :
    H n r w (sum (cw l) n) ≤ 2*V ∧ max (28*r*n) (27*r*n+2*w*n) ≤ 4*V := by
  obtain ⟨a,b,d⟩ := fourCounts l v n
  have x := Nat.mul_le_mul_left r a
  have y := Nat.mul_le_mul_left r b
  have e := Nat.mul_le_mul_left w d
  have g : 2*(n-sum (cw l) n) ≤ sum (cost l) n := by omega
  have u := Nat.mul_le_mul_left w g
  unfold H
  simp only [Nat.max_le]
  grind

theorem changes (n : Nat) :
    sum (cw z) n ≤ n ∧
    (sum (cw z) n = 0 → z.u n = z.u 0) ∧
    (sum (cw z) n = 1 → z.u n ≠ z.u 0) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,cw,sw]
    grind

def allowedCount (p q : Nat) : Prop :=
  q = 0 ∨ (2 ≤ q ∧ q ≤ p ∧ (q % 2 = 0 ∨ q+3 ≤ p))

theorem rounding (p q r w : Nat) (le : q ≤ p) (ne : q ≠ 1) :
    ∃ a, allowedCount p a ∧ H p r w a ≤ H p r w q := by
  by_cases ok : allowedCount p q
  · exact ⟨q,ok,Nat.le_refl _⟩
  unfold allowedCount at ok
  refine ⟨q-1,by unfold allowedCount; omega,?_⟩
  have h := Nat.mul_le_mul_left (2*w) (show p-(q-1) ≤ q from by omega)
  have e := Nat.mul_le_mul_left (2*w) (show q-1 ≤ q from by omega)
  unfold H
  apply Nat.le_trans _ (Nat.le_max_left _ _)
  have a := Nat.mul_le_mul_right p (show 13*r ≤ 14*r from by omega)
  exact Nat.max_le.mpr ⟨by omega,by omega⟩

theorem fourPeriod (v : Valid f j o) {p : Nat} (per : Period f p) (r w V : Nat)
    (hc : r*sum (cReads l) p+w*sum (cw l) p ≤ V)
    (hab : r*sum (abReads l) p+w*sum (cost l) p ≤ 2*V) :
    ∃ a, allowedCount p a ∧ H p r w a ≤ 2*V := by
  have h := four l v p 0 (by rw [Nat.add_comm p]; exact per _)
  have e := four l v 0 0 rfl
  have eq : l.u p = l.u 0 := h.2.1.symm.trans (h.2.2.trans e.2.1)
  have a := changes l p
  obtain ⟨q,b,d⟩ := rounding p _ r w a.1 (fun u => a.2.2 u eq)
  exact ⟨q,b,Nat.le_trans d (fourPrice l v p r w V hc hab).1⟩

end Window92

#print axioms Window92.common
#print axioms Window92.tight
#print axioms Window92.capacity
#print axioms Window92.advance
#print axioms Window92.separate
#print axioms Window92.mustRead
#print axioms Window92.singleTests
#print axioms Window92.aSeven
#print axioms Window92.bMask
#print axioms Window92.cMask
#print axioms Window92.bFive
#print axioms Window92.anchor_diff
#print axioms Window92.bOutside
#print axioms Window92.cOutside
#print axioms Window92.dSix
#print axioms Window92.cSix
#print axioms Window92.wait
#print axioms Window92.Has.go
#print axioms Window92.synced
#print axioms Window92.clash_ne
#print axioms Window92.tracks
#print axioms Window92.cross
#print axioms Window92.seven
#print axioms Window92.tri
#print axioms Window92.span
#print axioms Window92.cheapEdge
#print axioms Window92.window
#print axioms Window92.slide
#print axioms Window92.mono
#print axioms Window92.potBound
#print axioms Window92.counted
#print axioms Window92.cheapLimit
#print axioms Window92.oddCount
#print axioms Window92.readCount
#print axioms Window92.oddPrice
#print axioms Window92.forced
#print axioms Window92.four
#print axioms Window92.fourDay
#print axioms Window92.fourCounts
#print axioms Window92.fourPrice
#print axioms Window92.changes
#print axioms Window92.rounding
#print axioms Window92.fourPeriod
