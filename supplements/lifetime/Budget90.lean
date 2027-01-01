import Std

namespace Budget90
variable {X O M D : Type} [DecidableEq M]

def fee (m n : M) : Nat := if m = n then 0 else 1

theorem fee_bound (m n : M) : fee m n ≤ 1 := by
  unfold fee
  split <;> omega

theorem attained (P : Nat → Prop) (h : ∃ t, P t)
    (B : Nat) (b : ∀ t, P t → t ≤ B) :
    ∃ t, P t ∧ ∀ u, P u → u ≤ t := by
  classical
  induction B with
  | zero =>
      obtain ⟨t, ht⟩ := h
      exact ⟨t, ht, fun u hu => Nat.le_trans (b u hu) (Nat.zero_le _)⟩
  | succ B ih =>
      by_cases h' : P (B+1)
      · exact ⟨_, h', b⟩
      apply ih
      intro u hu
      have hu' := b u hu
      have : u ≠ B + 1 := fun e => h' (e ▸ hu)
      omega

-- Require a consistent (answer, successor) pair per key.
-- R records reachable triples of state, label and number of past writes.
structure Valid (E : X → O → D → X → Prop) (B : Nat) (R : X → M → Nat → Prop) : Prop where
  live : ∀ x, ∃ m t, R x m t
  bound : ∀ x m t, R x m t → t ≤ B
  key : ∀ m o, ∃ a y n, ∀ x t b z, R x m t → E x o b z → (b,z) = (a,y) ∧ R z n (t + fee m n)

-- A is the budget already consumed, the dual of remaining budget h.
structure Cert (E : X → O → D → X → Prop) (B : Nat) (L : X → M → Prop) (A : X → Nat) : Prop where
  live : ∀ x, ∃ m, L x m
  bound : ∀ x, A x ≤ B
  agree : ∀ x w m o a b y z, L x m → L w m → E x o a y → E w o b z → (a,y) = (b,z)
  rise : ∀ x o a y, E x o a y → A x ≤ A y
  carry : ∀ x o a y m, E x o a y → A x = A y → L x m → L y m

variable {E : X → O → D → X → Prop} {B : Nat}

theorem compress {R : X → M → Nat → Prop} (v : Valid E B R) :
    ∃ (L : X → M → Prop) (A : X → Nat), Cert E B L A := by
  classical
  have maxima (x : X) := attained (fun t => ∃ m, R x m t)
    (by obtain ⟨m,t,h⟩ := v.live x; exact ⟨t,m,h⟩)
    B (by rintro t ⟨m,h⟩; exact v.bound x m t h)
  let A x := Classical.choose (maxima x)
  have spec (x : X) : (∃ m, R x m (A x)) ∧ ∀ u, (∃ m, R x m u) → u ≤ A x :=
    Classical.choose_spec (maxima x)
  refine ⟨fun x m => R x m (A x), A, fun x => (spec x).1, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨m,h⟩ := (spec x).1
    exact v.bound x m _ h
  · intro x w m o a b y z hx hw hy hz
    obtain ⟨_,_,_,k⟩ := v.key m o
    exact (k x _ a y hx hy).1.trans (k w _ b z hw hz).1.symm
  · intro x o a y e
    obtain ⟨m,h⟩ := (spec x).1
    obtain ⟨_,_,n,k⟩ := v.key m o
    exact Nat.le_trans (Nat.le_add_right _ _) ((spec y).2 _ ⟨n,(k x _ a y h e).2⟩)
  · intro x o a y m e eq h
    obtain ⟨_,_,n,k⟩ := v.key m o
    have t := (k x _ a y h e).2
    have ub := (spec y).2 _ ⟨n,t⟩
    by_cases he : m = n
    · subst n
      simpa [fee, eq] using t
    · simp [fee,he] at ub
      omega


inductive Path (edge : X → O → D → X → Prop) (x : X) : X → Prop where
  | refl : Path edge x x
  | step {y z : X} {o : O} {a : D} : Path edge x y → edge y o a z → Path edge x z

variable {L : X → M → Prop} {A : X → Nat} {x y z : X}

omit [DecidableEq M] in
theorem path_effect (c : Cert E B L A) (p : Path E x y) :
    A x ≤ A y ∧ (A x = A y → ∀ m, L x m → L y m) := by
  induction p with
  | refl => exact ⟨Nat.le_refl _, fun _ _ h => h⟩
  | @step u v o a _ e ih =>
    have h := c.rise u o a v e
    obtain ⟨h1,h2⟩ := ih
    exact ⟨Nat.le_trans h1 h,fun eq m hm =>
      c.carry u o a v m e (by omega) (h2 (by omega) m hm)⟩

omit [DecidableEq M] in
theorem fork_cost (c : Cert E B L A) (p : Path E x y) (q : Path E x z)
    {o : O} {u v : X} {a b : D} (e : E y o a u) (f : E z o b v) (ne : (a,u) ≠ (b,v)) :
    1 + min (B - A y) (B - A z) ≤ B - A x := by
  obtain ⟨h1,h2⟩ := path_effect c p
  obtain ⟨h3,h4⟩ := path_effect c q
  obtain ⟨m,hm⟩ := c.live x
  have by' := c.bound y
  have bz := c.bound z
  by_cases hy : A x = A y
  · by_cases hz : A x = A z
    · exact (ne (c.agree y z m o a b u v (h2 hy m hm) (h4 hz m hm) e f)).elim
    · omega
  · omega
variable [Nonempty X] [Nonempty D]

theorem expand {L : X → M → Prop} {A : X → Nat} (c : Cert E B L A) :
    Valid E B (fun x m t => L x m ∧ t ≤ A x) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨m,h⟩ := c.live x
    exact ⟨m,0,h,Nat.zero_le _⟩
  · exact fun x _ _ h => Nat.le_trans h.2 (c.bound x)
  · intro m o
    by_cases avail : ∃ x a y, L x m ∧ E x o a y
    · obtain ⟨w,a,y,hw,ew⟩ := avail
      have dest : ∃ n, L y n ∧ (L y m → n = m) := by
        by_cases hy : L y m
        · exact ⟨m,hy,fun _ => rfl⟩
        obtain ⟨n,hn⟩ := c.live y
        exact ⟨n,hn,fun h => (hy h).elim⟩
      obtain ⟨n,hn,hkeep⟩ := dest
      refine ⟨a,y,n,?_⟩
      rintro x t b z ⟨hx,ht⟩ e
      have eq := c.agree x w m o b a z y hx hw e ew
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq.symm
      refine ⟨rfl,hn,?_⟩
      have rise := c.rise x o a y e
      by_cases he : A x = A y
      · have hnm := hkeep (c.carry x o a y m e he hx)
        simp [hnm,fee]
        omega
      · have := fee_bound m n
        omega
    · exact ⟨Classical.choice (inferInstance : Nonempty D),
        Classical.choice (inferInstance : Nonempty X),m,
        fun x _ b z h e => (avail ⟨x,b,z,h.1,e⟩).elim⟩

theorem equivalence :
    (∃ R : X → M → Nat → Prop, Valid E B R) ↔
    (∃ (L : X → M → Prop) (A : X → Nat), Cert E B L A) := by
  constructor
  · rintro ⟨R,v⟩
    exact compress v
  · rintro ⟨L,A,c⟩
    exact ⟨_,expand c⟩

end Budget90

#print axioms Budget90.fee_bound
#print axioms Budget90.attained
#print axioms Budget90.compress
#print axioms Budget90.path_effect
#print axioms Budget90.fork_cost
#print axioms Budget90.expand
#print axioms Budget90.equivalence
