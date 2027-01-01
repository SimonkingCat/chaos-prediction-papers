import Std

/- Adaptive lower bound for time-dependent policies. The adversary may start
   from 511 and stop shocking the four selected histories after day four. -/
namespace Clock92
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

theorem bShare (v : Valid c j i) (h : R c j i t B m) (g : R c j i t x m)
    (hx : x ∈ [127,255,A]) :
    7 ≤ reads c t B m := by
  have cert : ∀ u ∈ [127,255,A], (sig B 0 ≠ sig u 4 ∧
      ∀ z : I, z ≠ 0 → val (view B 0) z = val (view u 4) z) ∧
      (sig B 0 ≠ sig u 1 ∧ ∀ z : I, z ≠ 2 → val (view B 0) z = val (view u 1) z) := by
    decide +kernel
  obtain ⟨⟨p,q⟩,r,s⟩ := cert x hx
  have i := mustRead v h g (e:=4) (by decide) 0 p q
  have j := mustRead v h g (e:=1) (by decide) 2 r s
  have l := bMask v h
  have s : IA ⊆ seqs c t B m 0 := by
    intro q hq
    have split : ∀ u : I, u ∈ IA → u = 0 ∨ u = 2 ∨ u ∈ IB := by decide
    rcases split q hq with rfl|rfl|r
    · exact i
    · exact j
    · exact l r
  exact List.Nodup.length_le_of_subset (by decide) s

theorem bcSeparate (v : Valid c j i) (h : R c j i t B m) (g : R c j i t C m)
    (hb : reads c t B m ≤ 5) (hc : reads c t C m ≤ 6) : False := by
  have b := tight (by decide) (bMask v h) hb
  have d := tight (by decide) (cMask v g) hc
  have same : ∀ i : I, i ∈ IB → i ∈ IC → val (view B 0) i = val (view C 0) i := by decide
  have ne : sig B 0 ≠ sig C 0 := by decide +kernel
  exact ne (separate v h g (by decide) (by decide) (fun i hi hj => same i (b hi) (d hj)))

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

structure Day (j : Bool) where
  a : Fin 5
  b : Fin 5
  h : Fin 5
  d : Fin 5
  ra : Nat
  rb : Nat
  rh : Nat
  rd : Nat
  ar : 7 ≤ ra
  br : 5 ≤ rb
  hr : 6 ≤ rh
  dr : 6 ≤ rd
  ah : a ≠ h
  ad : a ≠ d
  spare : rh ≤ 6 → 6 ≤ rb
  block : rh ≤ 6 → (j = true ∨ rb ≤ 6) → b = h ∨ b = d

theorem saturated {l : List (Fin 5)} (hl : l.length = 5) (h : l.Nodup) (b : Fin 5) : b ∈ l := by
  apply Classical.byContradiction
  intro e
  have z := capacity (List.nodup_cons.mpr ⟨e,h⟩)
  simp [hl] at z

variable {p : Policy 5} {o a b h d : Fin 5}

def day (v : Valid p j o) (ha : R p j o (t+3) A a) (hb : R p j o (t+3) B b)
    (hc : R p j o (t+3) C h) (hd : R p j o (t+3) 511 d) : Day j := by
  have ad := anchor_diff v (by decide) (by decide) (by decide) ha hd
  have ah := clash_ne v ha hc (d:=32) (e:=0) (by cases j <;> decide +kernel)
  refine ⟨a,b,h,d,_,_,_,_,aSeven v ha,bFive v hb,cSix v hc,dSix v hd,ah,ad,?_,?_⟩
  all_goals
    obtain ⟨⟨l,hl⟩,⟨m,hm⟩,⟨q,hq⟩,_⟩ := synced p j o t
    intro low
    have lm := anchor_diff v (by decide) (by decide) (by decide) hl hm
    have la := anchor_diff v (by decide) (by decide) (by decide) hl ha
    have ld := anchor_diff v (by decide) (by decide) (by decide) hl hd
    have ma := anchor_diff v (by decide) (by decide) (by decide) hm ha
    have md := anchor_diff v (by decide) (by decide) (by decide) hm hd
    have lh := clash_ne v hl hc (d:=32) (e:=0) (by cases j <;> decide +kernel)
    have mh := clash_ne v hm hc (d:=32) (e:=0) (by cases j <;> decide +kernel)
    have dh : d ≠ h := by
      rintro rfl
      exact cOutside v hc low ⟨511,by decide,hd⟩
    have all := saturated (l:=[l,m,a,d,h]) rfl (by simp [lm,la,ld,lh,ma,md,mh,ad,ah,dh])
  · by_cases z : reads p (t+3) B b ≤ 5
    · exfalso
      have g := all b
      simp only [List.mem_cons,List.not_mem_nil,or_false] at g
      rcases g with rfl|rfl|rfl|rfl|rfl
      · exact bOutside v hb z ⟨127,by decide,hl⟩
      · exact bOutside v hb z ⟨255,by decide,hm⟩
      · exact bOutside v hb z ⟨A,by decide,ha⟩
      · exact bOutside v hb z ⟨511,by decide,hd⟩
      · exact bcSeparate v hb hc z low
    · omega
  · intro u
    have g := all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl|rfl|rfl
    · rcases u with rfl|u
      · exact False.elim (clash_ne v hl hb (d:=39) (e:=34) (by decide +kernel) rfl)
      · have z := bShare v hb hl (by decide)
        omega
    · rcases u with rfl|u
      · exact False.elim (clash_ne v hm hb (d:=39) (e:=34) (by decide +kernel) rfl)
      · have z := bShare v hb hm (by decide)
        omega
    · rcases u with rfl|u
      · have ql := clash_ne v hq hl (d:=0) (e:=9) (by decide +kernel)
        have qm := clash_ne v hq hm (d:=0) (e:=9) (by decide +kernel)
        have qb := clash_ne v hq hb (d:=4) (e:=8) (by decide +kernel)
        have qd := clash_ne v hq hd (d:=0) (e:=9) (by decide +kernel)
        have qh := clash_ne v hq hc (d:=98) (e:=75) (by decide +kernel)
        have z := all q
        simp [ql,qm,qb,qd,qh] at z
      · have z := bShare v hb ha (by decide)
        omega
    · exact Or.inr rfl
    · exact Or.inl rfl


theorem allDays (v : Valid p j o) : ∃ f : Nat → Day j, ∀ t,
    (f (t+1)).b = takeStep p (t+3) A (f t).a 0 ∧
    (f (t+1)).a = takeStep p (t+3) B (f t).b 0 ∧
    (f (t+1)).h = takeStep p (t+3) C (f t).h 0 ∧
    (f (t+1)).d = takeStep p (t+3) 511 (f t).d 0 ∧
    (f t).ra = reads p (t+3) A (f t).a ∧
    (f t).rb = reads p (t+3) B (f t).b ∧
    (f t).rh = reads p (t+3) C (f t).h ∧
    (f t).rd = reads p (t+3) 511 (f t).d ∧
    R p j o (t+3) A (f t).a ∧ R p j o (t+3) B (f t).b ∧
    R p j o (t+3) C (f t).h ∧ R p j o (t+3) 511 (f t).d := by
  obtain ⟨_,_,_,⟨a,ha⟩,⟨b,hb⟩,⟨u,hu⟩⟩ := synced p j o 0
  obtain ⟨d,hd⟩ := wait p j o 3
  let F (t : Nat) := {q : Fin 5 × Fin 5 × Fin 5 × Fin 5 //
     R p j o (t+3) A q.1 ∧ R p j o (t+3) B q.2.1 ∧
     R p j o (t+3) C q.2.2.1 ∧ R p j o (t+3) 511 q.2.2.2}
  let step : ∀ t, F t → F (t+1) := fun _ q =>
    ⟨(_,_,_,_),advance q.2.2.1 (d:=0) (by decide),advance q.2.1 (d:=0) (by decide),
      advance q.2.2.2.1 (d:=0) (by decide),advance q.2.2.2.2 (d:=0) (by decide)⟩
  let z : ∀ t, F t := Nat.rec (motive:=F) ⟨(a,b,u,d),ha,hb,hu,hd⟩ step
  refine ⟨fun t => day v (z t).2.1 (z t).2.2.1 (z t).2.2.2.1 (z t).2.2.2.2,fun t => ?_⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,(z t).2⟩

def sw (a b : Fin 5) := if a = b then 0 else 1
def X (u : Day j) := if 7 ≤ u.rh then 1 else 0
def Y (u : Day j) := if u.rh ≤ 6 ∧ (j = true ∨ u.rb ≤ 6) then 1 else 0

theorem day_counts (u : Day j) :
    X u + Y u ≤ 1 ∧ (j = true → X u + Y u = 1) ∧
    6 + X u ≤ u.rh ∧ 14 ≤ u.ra + u.rb + 2 * X u + Y u := by
  have h := u.hr
  have a := u.ar
  have b := u.br
  have s := u.spare
  unfold X Y
  split <;> split <;> grind


def AB (u v : Day j) := sw u.a v.b + sw u.b v.a
def H (u v : Day j) := sw u.h v.h
def Dd (u v : Day j) := sw u.d v.d

theorem oneSide (u v : Day j) :
    Y u ≤ sw u.b v.a + H u v + Dd u v := by
  have ah := v.ah
  have ad := v.ad
  unfold Y H Dd sw
  split
  · rename_i g
    rcases u.block g.1 g.2 with e|e <;> split <;> split <;> split <;> omega
  · omega

theorem bothSides (u v : Day j) :
    Y u + Y v ≤ AB u v + 2 * H u v + 2 * Dd u v := by
  have p := oneSide u v
  have q := oneSide v u
  have e (a b : Fin 5) : sw a b = sw b a := by simp only [sw,eq_comm]
  rw [show H v u = H u v from e _ _,show Dd v u = Dd u v from e _ _,e v.b u.a] at q
  unfold AB
  omega

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

variable (f : Nat → Day j)

def nx := total (fun t => X (f t))
def ny := total (fun t => Y (f t))
def wab := total (fun t => AB (f t) (f (t+1)))
def wh := total (fun t => H (f t) (f (t+1)))
def wd := total (fun t => Dd (f t) (f (t+1)))
def rab := total (fun t => (f t).ra+(f t).rb)
def rh := total (fun t => (f t).rh)
def rd := total (fun t => (f t).rd)

theorem ledger (N : Nat) :
    nx f N + ny f N ≤ N ∧ (j = true → nx f N + ny f N = N) ∧
    6*N + nx f N ≤ rh f N ∧ 6*N ≤ rd f N ∧
    14*N ≤ rab f N + 2*nx f N + ny f N ∧
    2*ny f N + Y (f N) ≤ wab f N + 2*wh f N + 2*wd f N + 1 := by
  unfold nx ny rh rd rab wab wh wd
  induction N with
  | zero =>
    have g := day_counts (f 0)
    simp only [total]
    exact ⟨by omega, fun _ => trivial, by omega, by omega, by omega, by omega⟩
  | succ N ih =>
    have g := day_counts (f N)
    have d := (f N).dr
    have z := bothSides (f N) (f (N+1))
    simp only [total]
    refine ⟨by omega, fun q => ?_, by omega, by omega, by omega, by omega⟩
    have a := ih.2.1 q
    have b := g.2.1 q
    omega


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def Cover (r n N W : Nat) :=
  r * rab f N + n * wab f N ≤ 2*W ∧
  r * rh f N + n * wh f N ≤ W ∧ r * rd f N + n * wd f N ≤ W

theorem dual {r n N W : Nat} (h : Cover f r n N W) :
    ∃ T, W = 6*r*N + T ∧ r*N ≤ 3*T ∧
    2*r*N + 2*n*ny f N ≤ 6*T+r*ny f N+2*n ∧
    2*r*N ≤ 4*T+r*ny f N ∧ (j = true → r*N ≤ T+r*ny f N) := by
  obtain ⟨l,g,hr,dr,ar,z⟩ := ledger f N
  obtain ⟨w1,w2,w3⟩ := h
  have x := Nat.mul_le_mul_left r hr
  have d := Nat.mul_le_mul_left r dr
  have a := Nat.mul_le_mul_left r ar
  have b := Nat.mul_le_mul_left n z
  have e := Nat.mul_le_mul_left r l
  have u : r*(6*N) ≤ W := Nat.le_trans d (by omega)
  refine ⟨W-r*(6*N),?_,?_,?_,?_,?_⟩
  all_goals
    try intro eq
        have eg := congrArg (fun v=>r*v) (g eq)
        rw [Nat.mul_add] at eg
  all_goals
    simp only [show 14=(7:Nat)+7 by decide, show 7=(6:Nat)+1 by decide,
      show 6=(2:Nat)+2+2 by decide, show 4=(2:Nat)+2 by decide, show 3=(2:Nat)+1 by decide,
      show 2=(1:Nat)+1 by decide,Nat.mul_one,Nat.one_mul,Nat.add_mul,Nat.mul_add,
      Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at x d a b e u ⊢
    omega

theorem singleBound {r n N Y T : Nat} (h : 2*r*N+2*n*Y≤6*T+r*Y+2*n) (g : 2*r*N ≤4*T+r*Y) (hbig : r≤2*n) :
    2*n*r*N ≤ (4*n+r)*T+n*r := by
  have ha := Nat.mul_le_mul_left r h
  have hb := Nat.mul_le_mul_left (2*n-r) g
  have e : r+(2*n-r) = 2*n := by omega
  generalize 2*n-r=z at hb e
  have he := congrArg (fun a=>a*(2*r*N)) e
  have he' := congrArg (fun a=>a*(r*Y)) e
  have he'' := congrArg (fun a=>a*T) e
  simp only [show 6=(2:Nat)+2+2 by decide,show 4=(2:Nat)+2 by decide,show 2=(1:Nat)+1 by decide,Nat.mul_one,Nat.one_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at ha hb he he' he'' ⊢
  omega

theorem jointBound {r n N Y T : Nat} (h : 2*r*N+2*n*Y≤6*T+r*Y+2*n)
    (g : r*N ≤ T+r*Y) (hbig : r≤2*n) :
    (r+2*n)*r*N ≤ (5*r+2*n)*T+2*n*r := by
  have ha := Nat.mul_le_mul_left r h
  have hb := Nat.mul_le_mul_left (2*n-r) g
  have e : r+(2*n-r) = 2*n := by omega
  generalize 2*n-r=z at hb e
  have he := congrArg (fun a=>a*(r*N)) e
  have he' := congrArg (fun a=>a*(r*Y)) e
  have he'' := congrArg (fun a=>a*T) e
  simp only [show 6=(2:Nat)+2+2 by decide,show 5=(2:Nat)+2+1 by decide,
    show 2=(1:Nat)+1 by decide,Nat.mul_one,Nat.one_mul,Nat.add_mul,Nat.mul_add,
    Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at ha hb he he' he'' ⊢
  omega

def num (j : Bool) (r n : Nat) := if 2*n ≤ r then 1 else if j then r+2*n else 2*n
def den (j : Bool) (r n : Nat) := if 2*n ≤ r then 3 else if j then 5*r+2*n else 4*n+r

theorem fiveLower {r n N W : Nat} (h : Cover f r n N W) :
    (6*den j r n + num j r n)*r*N ≤ den j r n*W + 2*n*r := by
  obtain ⟨T,hT,small,z,g,g'⟩ := dual f h
  have a : num j r n*r*N ≤ den j r n*T + 2*n*r := by
    unfold num den
    split
    · rw [Nat.one_mul]; omega
    · rename_i big
      cases j
      · have v := singleBound z g (by omega)
        simp only [Bool.false_eq_true,↓reduceIte]
        have u : n*r ≤ 2*n*r := Nat.mul_le_mul_right _ (by omega)
        omega
      · exact jointBound z (g' rfl) (by omega)
  rw [hT,Nat.mul_add,Nat.add_mul,Nat.add_mul]
  have e : 6*den j r n*r*N = den j r n*(6*r*N) := by ac_rfl
  omega

theorem fiveLimit {r n : Nat} {W : Nat → Nat} (h : ∀ N, Cover f r n N (W N)) (q : Nat) :
    ∃ N, ∀ T ≥ N, q*((6*den j r n + num j r n)*r*T) ≤ q*(den j r n*W T)+T := by
  refine ⟨q*(2*n*r),fun T ht=>?_⟩
  have le := Nat.mul_le_mul_left q (fiveLower f (h T))
  rw [Nat.mul_add] at le
  omega


-- All schedule lengths are integral. The last template is W on joint and Z on single.
structure Mix where
  u : Nat
  l : Nat
  s : Nat

def Mix.len (q : Mix) := q.u + q.l + q.s
def Mix.ab (q : Mix) (j : Bool) (r n : Nat) :=
  r*q.l + (if j then r+2*n else 2*r)*q.s
def Opt (q : Mix) (j : Bool) (r n : Nat) :=
  0 < q.len ∧ 0 < den j r n ∧ q.u*den j r n = num j r n*q.len ∧
  n*q.l ≤ r*q.u ∧ q.ab j r n ≤ 2*r*q.u

def mix (j : Bool) (r n : Nat) : Mix :=
  if 2*n ≤ r then ⟨1,2,0⟩
  else if j then ⟨n*(r+2*n),r*(r+2*n),r*(2*n-r)⟩
  else ⟨2*n,2*r,2*n-r⟩

theorem optimal (m : Bool) {r n : Nat} (hr : 0 < r) :
    Opt (mix m r n) m r n := by
  unfold Opt mix den num Mix.len Mix.ab
  split
  · rename_i h
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.one_mul]
    simp <;> omega
  · rename_i h
    have h' : r ≤ 2*n := by omega
    have e := Nat.sub_add_cancel h'
    have p : 0 < n := by omega
    have q := Nat.mul_pos p (show 0 < r+2*n by omega)
    generalize 2*n-r=z at e ⊢
    cases m
    · simp only [Bool.false_eq_true,↓reduceIte]
      refine ⟨by omega,by omega,?_,?_,?_⟩
      · grind
      · exact Nat.le_of_eq (by ac_rfl)
      · apply Nat.le_of_eq
        grind
    · simp only [↓reduceIte]
      refine ⟨by omega,by omega,?_,?_,?_⟩
      · grind
      · exact Nat.le_of_eq (by ac_rfl)
      · apply Nat.le_of_eq
        grind

inductive Phase where | u | l | last
def Mix.block (q : Mix) (k : Nat) :=
  List.replicate (q.u*k) Phase.u ++ List.replicate (q.l*k) Phase.l ++
  List.replicate (q.s*k) Phase.last

def Mix.plan (q : Mix) : Nat → List Phase
  | 0 => []
  | k+1 => q.plan k ++ q.block (k+1)

def Mix.duration (q : Mix) (k : Nat) := (q.plan k).length

theorem extend (q : Mix) (k : Nat) : q.plan k <+: q.plan (k+1) :=
  List.prefix_append _ _

theorem tick (q : Mix) (k : Nat) :
    q.duration (k+1) = q.duration k + q.len*(k+1) := by
  simp only [Mix.duration,Mix.plan,Mix.block,List.length_append,List.length_replicate,
    Mix.len,Nat.add_mul]

theorem square (q : Mix) (k : Nat) :
    2 * q.duration k = q.len*k*(k+1) := by
  induction k with
  | zero => simp [Mix.duration,Mix.plan]
  | succ k ih =>
    rw [tick]
    grind

theorem quadratic (q : Mix) (g : 0 < q.len) (k : Nat) :
    k*k ≤ 2*q.duration k := by
  rw [square]
  have l := Nat.mul_le_mul_right k g
  have a : k ≤ q.len*k := by omega
  exact Nat.mul_le_mul a (Nat.le_succ _)

theorem epoch (q : Mix) (g : 0 < q.len) (N : Nat) :
    ∃ k, q.duration k ≤ N ∧ N < q.duration (k+1) := by
  induction N with
  | zero =>
    refine ⟨0,by simp [Mix.duration,Mix.plan],?_⟩
    rw [tick]
    simp [Mix.duration,Mix.plan,g]
  | succ N ih =>
    obtain ⟨k,h1,h2⟩ := ih
    by_cases z : N+1 < q.duration (k+1)
    · exact ⟨k,by omega,z⟩
    · refine ⟨k+1,by omega,?_⟩
      have p : 0 < q.len*(k+1+1) := Nat.mul_pos g (by omega)
      rw [tick q (k+1)]
      omega


-- W is twice the cumulative charge, Ht is height at consecutive block boundaries.
-- The three ordinary terms are, respectively, AB, C/E and D. A block containing
-- a drop may be charged at the unrestricted single-step cap.
structure Blocks (q : Mix) (m : Bool) (r n K : Nat) (W Ht : Nat → Nat) : Prop where
  init : W 0 = 0
  mono : ∀ a b, a ≤ b → W a ≤ W b
  dec : ∀ k, Ht (k+1) ≤ Ht k
  cap : ∀ k, W (q.duration (k+1)) ≤ W (q.duration k) + (14*r+2*n)*q.len*(k+1)
  steady : ∀ k, Ht (k+1) = Ht k →
    ∃ e, (e = q.ab m r n ∨ e = 2*r*q.u ∨ e = 2*n*q.l ∨ e = 0) ∧
    W (q.duration (k+1)) ≤ W (q.duration k) + (12*r*q.len + e)*(k+1)+K

variable {q : Mix} {r n K : Nat} {W Ht : Nat → Nat}

def drift (q : Mix) (r : Nat) := 12*r*q.len + 2*r*q.u
def gross (q : Mix) (r n : Nat) := (14*r+2*n)*q.len

theorem prefix_bound (opt : Opt q j r n) (run : Blocks q j r n K W Ht) (k : Nat) :
    W (q.duration k) ≤ drift q r * (k*(k+1)/2) +
      (K + gross q r n * (Ht 0 - Ht k))*k := by
  induction k with
  | zero => simp [Mix.duration,Mix.plan,run.init]
  | succ k ih =>
    have e : (k+1)*(k+1+1)/2 = k*(k+1)/2+(k+1) := by
      rw [show (k+1)*(k+1+1) = k*(k+1) + 2*(k+1) by grind]
      omega
    rw [e,Nat.mul_add (drift q r)]
    have drop := run.dec k
    by_cases he : Ht (k+1) = Ht k
    · obtain ⟨b,hb,inc⟩ := run.steady k he
      have cap : 12*r*q.len + b ≤ drift q r := by
        unfold drift
        have u := opt.2.2.2.1
        have a := opt.2.2.2.2
        rcases hb with rfl|rfl|rfl|rfl <;> simp only [Nat.mul_assoc] at a u ⊢ <;> omega
      have m := Nat.mul_le_mul_right (k+1) cap
      rw [he,Nat.mul_succ (K + _)]
      omega
    · have lim : Ht k ≤ Ht 0 := by
        clear ih drop he e
        induction k with
        | zero => exact Nat.le_refl _
        | succ k ih => exact Nat.le_trans (run.dec k) ih
      have grow : Ht 0 - Ht k + 1 ≤ Ht 0 - Ht (k+1) := by omega
      have u := Nat.mul_le_mul_right (k+1) (Nat.add_le_add_left
        (Nat.mul_le_mul_left (gross q r n) grow) K)
      rw [Nat.mul_succ (gross q r n),← Nat.add_assoc K,Nat.add_mul,
        Nat.mul_succ (K+_)] at u
      have v : W (q.duration (k+1)) ≤ W (q.duration k) + gross q r n*(k+1) := run.cap k
      omega


def target (m : Bool) (r n : Nat) := 2*(6*den m r n + num m r n)*r
def loss (q : Mix) (m : Bool) (r n K h : Nat) :=
  target m r n*q.len + den m r n*(K+gross q r n*h)

theorem uniform (opt : Opt q j r n) (run : Blocks q j r n K W Ht) (N : Nat) :
    ∃ k, k*k ≤ 2*N ∧
       den j r n * W N ≤ target j r n*N + loss q j r n K (Ht 0)*(k+1) := by
  obtain ⟨k,h1,h2⟩ := epoch q opt.1 N
  refine ⟨k, Nat.le_trans (quadratic q opt.1 k) (by omega),?_⟩
  have a := Nat.le_trans (run.mono _ _ (Nat.le_of_lt h2)) (prefix_bound opt run (k+1))
  have u := Nat.mul_le_mul_right (k+1) (Nat.add_le_add_left
    (Nat.mul_le_mul_left (gross q r n) (Nat.sub_le (Ht 0) (Ht (k+1)))) K)
  have aa : W N ≤ drift q r * ((k+1)*(k+1+1)/2) +
      (K+gross q r n*Ht 0)*(k+1) := by omega
  have e : den j r n * drift q r = target j r n * q.len := by
    have y := opt.2.2.1
    unfold target drift
    grind
  have g := Nat.mul_le_mul_left q.len (show 2*((k+1)*(k+1+1)/2) ≤ (k+1)*(k+1+1) by omega)
  rw [← Nat.mul_assoc q.len (k+1), ← square q (k+1),Nat.mul_left_comm] at g
  have u1 : q.len*((k+1)*(k+1+1)/2) ≤ N + q.len*(k+1) := by
    rw [tick] at g
    omega
  have b := Nat.mul_le_mul_left (den j r n) aa
  rw [Nat.mul_add,← Nat.mul_assoc,e,Nat.mul_assoc (target j r n)] at b
  have h := Nat.mul_le_mul_left (target j r n) u1
  rw [Nat.mul_add (target j r n) N] at h
  unfold loss
  rw [Nat.add_mul,Nat.mul_assoc (target j r n),Nat.mul_assoc (den j r n)]
  omega

theorem smallError (k N m : Nat) (a : k*k ≤ 2*N) (b : m*(4*m+1) ≤ N) :
    m*(k+1) ≤ N := by
  by_cases h : k ≤ 4*m
  · exact Nat.le_trans (Nat.mul_le_mul_left m (by omega)) b
  · have u := Nat.mul_le_mul_left m (show k+1 ≤ 2*k by omega)
    have v := Nat.mul_le_mul_right k (show 4*m ≤ k by omega)
    rw [Nat.mul_left_comm] at u
    rw [Nat.mul_assoc] at v
    omega

theorem asymptotic (opt : Opt q j r n) (B Hmax : Nat) :
    ∃ N, ∀ T ≥ N, ∀ W Ht, Blocks q j r n K W Ht → Ht 0 ≤ Hmax →
      B*(den j r n*W T) ≤ B*(target j r n*T)+T := by
  let m := B * loss q j r n K Hmax
  refine ⟨m*(4*m+1),?_⟩
  intro T h W Ht run lim
  obtain ⟨k,a,b⟩ := uniform opt run T
  have h' : loss q j r n K (Ht 0) ≤ loss q j r n K Hmax :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ lim) _)) _
  have z := Nat.le_trans (Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul_left B h'))
    (smallError k T m a h)
  have v := Nat.mul_le_mul_left B b
  rw [Nat.mul_add,← Nat.mul_assoc B (loss _ _ _ _ _ _)] at v
  omega

end Clock92

#print axioms Clock92.common
#print axioms Clock92.tight
#print axioms Clock92.capacity
#print axioms Clock92.advance
#print axioms Clock92.separate
#print axioms Clock92.mustRead
#print axioms Clock92.singleTests
#print axioms Clock92.aSeven
#print axioms Clock92.bMask
#print axioms Clock92.cMask
#print axioms Clock92.bFive
#print axioms Clock92.bShare
#print axioms Clock92.bcSeparate
#print axioms Clock92.anchor_diff
#print axioms Clock92.bOutside
#print axioms Clock92.cOutside
#print axioms Clock92.dSix
#print axioms Clock92.cSix
#print axioms Clock92.wait
#print axioms Clock92.Has.go
#print axioms Clock92.synced
#print axioms Clock92.clash_ne
#print axioms Clock92.saturated
#print axioms Clock92.allDays
#print axioms Clock92.day_counts
#print axioms Clock92.oneSide
#print axioms Clock92.bothSides
#print axioms Clock92.ledger
#print axioms Clock92.dual
#print axioms Clock92.singleBound
#print axioms Clock92.jointBound
#print axioms Clock92.fiveLower
#print axioms Clock92.fiveLimit
#print axioms Clock92.optimal
#print axioms Clock92.extend
#print axioms Clock92.tick
#print axioms Clock92.square
#print axioms Clock92.quadratic
#print axioms Clock92.epoch
#print axioms Clock92.prefix_bound
#print axioms Clock92.uniform
#print axioms Clock92.smallError
#print axioms Clock92.asymptotic
