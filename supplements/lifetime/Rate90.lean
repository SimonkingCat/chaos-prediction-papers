import Std

/-!
Finite potentials, the bounded-write rule, and the long quiet interval obstruction
in a ten-state transducer. In the obstruction index 0 represents physical date 1.
-/
namespace Rate90

variable {V : Type} {E : V → V → Nat → Prop}

inductive Walk (E : V → V → Nat → Prop) : V → V → Nat → Nat → Prop
| nil (x) : Walk E x x 0 0
| step {x y z k n w} : E x y k → Walk E y z n w → Walk E x z (n+1) (k+w)

def Feasible (E : V → V → Nat → Prop) (p q : Nat) (h : V → Nat) :=
  ∀ x y k, E x y k → q*k+h y ≤ p+h x

theorem telescope {p q : Nat} {h : V → Nat} (feas : Feasible E p q h)
    {x y : V} {n w : Nat} (path : Walk E x y n w) :
    q*w+h y ≤ p*n+h x := by
  induction path with
  | nil => simp
  | @step x y z k n w edge tail ih =>
    have hh := feas x y k edge
    rw [Nat.mul_add,Nat.mul_succ]
    omega

theorem upper_cycle {p q : Nat} {h : V → Nat} (feas : Feasible E p q h)
    {x : V} {n w : Nat} (path : Walk E x x n w) :
    q*w ≤ p*n := by
  have hh := telescope feas path
  omega

theorem bounded {h : V → Nat} (feas : Feasible E 0 1 h)
    {x y : V} {n w : Nat} (path : Walk E x y n w) :
    w ≤ h x := by
  have hh := telescope feas path
  simp only [Nat.one_mul,Nat.zero_mul,Nat.zero_add] at hh
  omega

theorem append {x y z : V} {n w m u : Nat} (l : Walk E x y n w)
    (r : Walk E y z m u) : Walk E x z (n+m) (w+u) := by
  induction l with
  | nil => simpa
  | step e _ ih =>
    rw [Nat.succ_add,Nat.add_assoc]
    exact .step e (ih r)

theorem repeat_cycle {x : V} {n w : Nat} (l : Walk E x x n w) (j : Nat) :
    Walk E x x (j*n) (j*w) := by
  induction j with
  | zero => simp; exact .nil x
  | succ j ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact append ih l

/-- Reaching a costly cycle contradicts any finite write cap. -/
theorem unbounded {x y : V} {t k n w : Nat} (reach : Walk E x y t k)
    (l : Walk E y y n w) (hw : 0 < w) (cap : Nat) :
    ∃ m u, Walk E x y m u ∧ cap < u := by
  refine ⟨_,_,append reach (repeat_cycle l (cap+1)),?_⟩
  have h := Nat.mul_le_mul_left (cap+1) hw
  rw [Nat.mul_one] at h
  omega

/-- Counts may exceed one because up to five reference trajectories change. -/
def total (f : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f t + total f (t+1) n

def Quiet (f : Nat → Nat) (t n : Nat) := ∀ j, t ≤ j → j < t+n → f j = 0

theorem gap_bound {f : Nat → Nat} {T C : Nat}
    (short : ∀ s l, s+l ≤ T → Quiet f s l → l ≤ C)
    (n s k : Nat) (endAt : s+k+n ≤ T) (q : Quiet f s k) :
    n+k ≤ total f (s+k) n * (C+1) + C := by
  induction n generalizing s k with
  | zero =>
    have h := short s k (by omega) q
    simp [total,h]
  | succ n ih =>
    rw [total, Nat.add_mul]
    by_cases hz : f (s+k) = 0
    · have q' : Quiet f s (k+1) := by
        intro j jl ju
        by_cases e : j = s+k
        · rw [e,hz]
        · exact q _ jl (by omega)
      have h := ih s (k+1) (by omega) q'
      rw [← Nat.add_assoc s k 1] at h
      omega
    · have h := ih (s+k+1) 0 (by omega) (by intro j hl hu; omega)
      have h1 := short s k (by omega) q
      have h2 := Nat.mul_le_mul_right (C+1) (show 1 ≤ f (s+k) by omega)
      rw [Nat.one_mul] at h2
      simp only [Nat.add_zero] at h
      omega

/-- The time bound budgets five reference trajectories separately at C. -/
theorem root_bound {f : Nat → Nat} {T C : Nat}
    (short : ∀ s l, s+l ≤ T → Quiet f s l → l ≤ C)
    (budget : total f 0 T ≤ 5*C) : T ≤ 5*C*(C+1)+C := by
  have r := gap_bound short T 0 0 (by omega) (by intro j hl hu; omega)
  have w := Nat.mul_le_mul_right (C+1) budget
  simp only [Nat.add_zero] at r
  omega

abbrev Label := Fin 3

theorem other {a b c x : Label} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xb : x ≠ b) (xc : x ≠ c) : x = a := by
  apply Fin.ext
  have nab : a.val ≠ b.val := fun h => ab (Fin.ext h)
  have nac : a.val ≠ c.val := fun h => ac (Fin.ext h)
  have nbc : b.val ≠ c.val := fun h => bc (Fin.ext h)
  have nxb : x.val ≠ b.val := fun h => xb (Fin.ext h)
  have nxc : x.val ≠ c.val := fun h => xc (Fin.ext h)
  omega

/-- Consequences of the visible test edges, the common stay key and the shared d key.
    A t none names the third anchor. B s t i tracks a path entering at s and in i at t. -/
structure Tracks where
  A : Nat → Option Bool → Label
  P : Nat → Bool → Label
  J : Nat → Bool → Label
  B : Nat → Nat → Bool → Label
  f : Nat → Nat
  anchors : ∀ t i j, i ≠ j → A t i ≠ A t j
  forbidP : ∀ t i, P t i ≠ A t (some (!i))
  forbidJ : ∀ t i, J t i ≠ A t (some (!i))
  clash : ∀ t i, P t i ≠ J t i
  stableA : ∀ t, f t = 0 → ∀ j, A t j = A (t+1) j
  stableP : ∀ t, f t = 0 → ∀ i, P t i = P (t+1) (!i)
  entry : ∀ t i, B t t i = A t (some i)
  follow : ∀ s t i, s ≤ t → B s t i = A t (some i) →
    B s (t+1) (!i) = J (t+1) (!i)

variable (g : Tracks)

theorem forcedP (t : Nat) (h : g.f t = 0) (i : Bool) :
    g.P (t+1) (!i) = g.A (t+1) none := by
  apply other (b:=g.A (t+1) (some i)) (c:=g.A (t+1) (some (!i)))
  · exact g.anchors _ _ _ (by simp)
  · exact g.anchors _ _ _ (by simp)
  · exact g.anchors _ _ _ (by cases i <;> decide)
  · simpa using g.forbidP (t+1) (!i)
  · rw [← g.stableP t h i,← g.stableA t h]
    exact g.forbidP _ _

theorem forcedJ (t : Nat) (h : g.f t = 0) (i : Bool) :
    g.J (t+1) (!i) = g.A (t+1) (some (!i)) := by
  apply other (b:=g.A (t+1) (some i)) (c:=g.A (t+1) none)
  · exact g.anchors _ _ _ (by cases i <;> decide)
  · exact g.anchors _ _ _ (by simp)
  · exact g.anchors _ _ _ (by simp)
  · simpa using g.forbidJ (t+1) (!i)
  · rw [← forcedP g t h i]
    exact Ne.symm (g.clash _ _)

def charge (s t : Nat) (i : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => (if g.B s t i = g.B s (t+1) (!i) then 0 else 1) +
    charge s (t+1) (!i) n

theorem paid (s t : Nat) (i : Bool) (n : Nat) (le : s ≤ t)
    (atA : g.B s t i = g.A t (some i)) (quiet : Quiet g.f t n) :
    charge g s t i n = n := by
  induction n generalizing t i with
  | zero => rfl
  | succ n ih =>
    have h := quiet t (by omega) (by omega)
    have k := (g.follow s t i le atA).trans (forcedJ g t h i)
    have ne : g.B s t i ≠ g.B s (t+1) (!i) := by
      rw [atA,k,g.stableA t h]
      exact g.anchors _ _ _ (by cases i <;> decide)
    rw [charge,if_neg ne,ih (t+1) (!i) (by omega) k (by
      intro j l u; exact quiet j (by omega) (by omega))]
    omega

theorem obstruction (T C : Nat) (budget : total g.f 0 T ≤ 5*C)
    (cap : ∀ s n, s+n ≤ T → charge g s s false n ≤ C) :
    T ≤ 5*C*(C+1)+C := by
  apply root_bound _ budget
  intro s n le q
  have h := cap s n le
  rw [paid g s s false n (Nat.le_refl _) (g.entry s false) q] at h
  exact h


/-- Without a positive closed walk one can select a fresh vertex per unit of charge,
    in addition to one endpoint. No simplicity assumption on the walk is needed. -/
theorem select {x y : V} {n w : Nat} (path : Walk E x y n w)
    (unit : ∀ a b k, E a b k → k ≤ 1)
    (zero : ∀ a t u, Walk E a a t u → u = 0) :
    ∃ l : List V, l.Nodup ∧ l.length = w+1 ∧
      ∀ v ∈ l, ∃ t u, Walk E x v t u := by
  induction path with
  | nil x =>
    refine ⟨[x],by simp,rfl,?_⟩
    intro v hv
    have : v = x := by simpa using hv
    subst v
    exact ⟨0,0,.nil _⟩
  | @step x y z k n w edge tail ih =>
    obtain ⟨l,nd,sz,reach⟩ := ih
    have more : ∀ v ∈ l, ∃ t u, Walk E x v t u := by
      intro v hv
      obtain ⟨t,u,r⟩ := reach v hv
      exact ⟨_,_,.step edge r⟩
    by_cases hk : k = 0
    · exact ⟨l,nd,by omega,more⟩
    · have hx : x ∉ l := by
        intro here
        obtain ⟨t,u,r⟩ := reach x here
        have bad := zero x _ _ (.step edge r)
        omega
      have ku := unit _ _ _ edge
      refine ⟨x::l,List.nodup_cons.mpr ⟨hx,nd⟩,by rw [List.length_cons]; omega,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with head|rest
      · subst v; exact ⟨0,0,.nil _⟩
      · exact more _ rest

theorem finite_bound (vertices : List V) (covers : ∀ v : V, v ∈ vertices)
    (unit : ∀ a b k, E a b k → k ≤ 1)
    (zero : ∀ a t u, Walk E a a t u → u = 0)
    {x y : V} {n w : Nat} (path : Walk E x y n w) :
    w < vertices.length := by
  obtain ⟨l,nd,sz,_⟩ := select path unit zero
  have bound := nd.length_le_of_subset (l₂:=vertices) (fun {v} _ => covers v)
  omega

theorem uniform_iff (vertices : List V) (covers : ∀ v : V, v ∈ vertices)
    (unit : ∀ a b k, E a b k → k ≤ 1) :
    (∃ C, ∀ x y n w, Walk E x y n w → w ≤ C) ↔
      (∀ a t u, Walk E a a t u → u = 0) := by
  constructor
  · rintro ⟨C,cap⟩ a t u path
    by_cases eq : u = 0
    · exact eq
    · obtain ⟨m,z,w,big⟩ := unbounded (.nil a) path (by omega) C
      have le := cap _ _ _ _ w
      omega
  · intro h
    exact ⟨vertices.length,fun _ _ _ _ w => Nat.le_of_lt (finite_bound vertices covers unit h w)⟩

end Rate90
#print axioms Rate90.telescope
#print axioms Rate90.upper_cycle
#print axioms Rate90.bounded
#print axioms Rate90.append
#print axioms Rate90.repeat_cycle
#print axioms Rate90.unbounded
#print axioms Rate90.gap_bound
#print axioms Rate90.root_bound
#print axioms Rate90.other
#print axioms Rate90.forcedP
#print axioms Rate90.forcedJ
#print axioms Rate90.paid
#print axioms Rate90.obstruction
#print axioms Rate90.select
#print axioms Rate90.finite_bound
#print axioms Rate90.uniform_iff
