import Std

/-!
P0, round 81. A policy is one admissible nonanticipating contingent
programme, not a separately chosen plan for each hidden history.
Feasibility is primitive. No finiteness, positivity or attainment is
assumed except where explicitly stated. Numeric corollaries use Nat.
-/
namespace Core81

variable {S P Q O B : Type}

/-- A single controller must work on every live history. -/
def Can (K : S → Prop) (A : S → P → Prop) : Prop :=
  ∃ p, ∀ s, K s → A s p

/-- The same complete protocol must pass both tests. -/
def Joint (A F : S → P → Prop) (s : S) (p : P) : Prop :=
  A s p ∧ F s p

theorem joint_projects {K : S → Prop} {A F : S → P → Prop}
    (h : Can K (Joint A F)) : Can K A ∧ Can K F := by
  obtain ⟨p, hp⟩ := h
  exact ⟨⟨p, fun s hs => (hp s hs).1⟩, ⟨p, fun s hs => (hp s hs).2⟩⟩

/-- A later/worse protocol can be simulated by a single earlier/better
    one on the entire new cell, never one protocol per hidden scenario. -/
theorem simulate {K L : S → Prop} {A : S → P → Prop} {D : S → Q → Prop}
    (sub : ∀ s, L s → K s)
    (lift : ∀ p, ∃ q, ∀ s, L s → A s p → D s q)
    (h : Can K A) : Can L D := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := lift p
  exact ⟨q, fun s hs => hq s hs (hp s (sub s hs))⟩

theorem refine_cell {K L : S → Prop} {A : S → P → Prop}
    (sub : ∀ s, L s → K s) (h : Can K A) : Can L A :=
  simulate sub (fun p => ⟨p, fun _ _ a => a⟩) h

/-- One step can include filtering, interventions, adverse outcomes and
    bookkeeping. X must retain every label or constraint a suffix needs. -/
def update {X : Type} (K : S → Prop) (step : S → O → X → Prop)
    (o : O) (x : X) : Prop :=
  ∃ s, K s ∧ step s o x

/-- Controller chooses first move before nature and a suffix per observation.
    Use an inhabited suffix type so impossible observations have a dummy.
    Charge any costs or time in the successor or suffix test. -/
theorem branch_iff {X M : Type} (K : S → Prop)
    (legal : S → M → Prop) (step : M → S → O → X → Prop)
    (A : O → X → P → Prop) :
    Can K (fun s (w : M × (O → P)) =>
        legal s w.1 ∧ ∀ o x, step w.1 s o x → A o x (w.2 o)) ↔
    ∃ m, (∀ s, K s → legal s m) ∧ ∀ o, Can (update K (step m) o) (A o) := by
  constructor
  · rintro ⟨⟨m,f⟩, h⟩
    refine ⟨m, fun s hs => (h s hs).1, fun o => ⟨f o, ?_⟩⟩
    rintro x ⟨s,hs,hx⟩
    exact (h s hs).2 o x hx
  · rintro ⟨m, hm, h⟩
    have ex : ∀ o, ∃ p, ∀ x, update K (step m) o x → A o x p := h
    let f := fun o => Classical.choose (ex o)
    exact ⟨(m,f), fun s hs => ⟨hm s hs,
      fun o x hx => Classical.choose_spec (ex o) x ⟨s, hs, hx⟩⟩⟩

/-- Mandatory wait is more restrictive when it can be emulated.
    Changing the physical lag parameter is not a mandatory wait. -/
theorem wait_mono (K : S → Prop) (D : Nat → B → S → P → Prop)
    (imitate : ∀ t u b, t ≤ u → ∀ p, ∃ q, ∀ s, K s → D u b s p → D t b s q)
    {t u : Nat} {b : B} (le : t ≤ u) (h : Can K (D u b)) : Can K (D t b) :=
  simulate (fun _ h => h) (imitate t u b le) h

/-- An attained, monotone numeric upper budget cut. Missing cuts remain
    predicates instead of being assigned a fictitious finite optimum. -/
def Cut (R : Nat → Prop) (c : Nat) : Prop := ∀ b, R b ↔ c ≤ b

theorem joint_floor {K : S → Prop} {A F : Nat → S → P → Prop} {a f c : Nat}
    (ha : Cut (fun b => Can K (A b)) a)
    (hf : Cut (fun b => Can K (F b)) f)
    (hc : Cut (fun b => Can K (Joint (A b) (F b))) c) :
    max a f ≤ c := by
  have h := joint_projects ((hc c).2 (Nat.le_refl _))
  exact Nat.max_le.mpr ⟨(ha c).1 h.1, (hf c).1 h.2⟩

theorem joint_equality_iff {K : S → Prop} {A F : Nat → S → P → Prop} {a f c : Nat}
    (ha : Cut (fun b => Can K (A b)) a)
    (hf : Cut (fun b => Can K (F b)) f)
    (hc : Cut (fun b => Can K (Joint (A b) (F b))) c) :
    c = max a f ↔ Can K (Joint (A (max a f)) (F (max a f))) := by
  have ht := hc (max a f)
  dsimp only at ht
  rw [ht]
  have := joint_floor ha hf hc
  omega

theorem joint_strict_iff {K : S → Prop} {A F : Nat → S → P → Prop} {a f c : Nat}
    (ha : Cut (fun b => Can K (A b)) a)
    (hf : Cut (fun b => Can K (F b)) f)
    (hc : Cut (fun b => Can K (Joint (A b) (F b))) c) :
    max a f < c ↔ ¬ Can K (Joint (A (max a f)) (F (max a f))) := by
  have ht := hc (max a f)
  dsimp only at ht
  rw [ht]
  have := joint_floor ha hf hc
  omega

/-- The full-information floor M leaves a distinct spare amount M-v(s)
    on every branch. The robust premium is the least *extra* common
    allowance beyond those spare amounts, not raw worst regret. -/
theorem premium_cut (K : S → Prop) (ok : S → P → Prop)
    (cost : S → P → Nat) (v : S → Nat) (M c : Nat)
    (cap : ∀ s, K s → v s ≤ M)
    (hc : Cut (fun b => Can K (fun s p => ok s p ∧ cost s p ≤ b)) c) :
    Cut (fun e => Can K (fun s p => ok s p ∧ cost s p - v s ≤ M - v s + e))
      (c - M) := by
  intro e
  have eq : Can K (fun s p => ok s p ∧ cost s p - v s ≤ M - v s + e) ↔
      Can K (fun s p => ok s p ∧ cost s p ≤ M + e) := by
    constructor
    · rintro ⟨p,hp⟩
      refine ⟨p, fun s hs => ⟨(hp s hs).1, ?_⟩⟩
      have := (hp s hs).2
      have := cap s hs
      omega
    · rintro ⟨p,hp⟩
      refine ⟨p, fun s hs => ⟨(hp s hs).1, ?_⟩⟩
      have := (hp s hs).2
      have := cap s hs
      omega
  have ht := hc (M+e)
  dsimp only at ht ⊢
  rw [eq, ht]
  omega

/-- Sharp comparison with the minimum worst regret. -/
theorem premium_bounds (K : S → Prop) (ok : S → P → Prop)
    (cost : S → P → Nat) (v : S → Nat) (m M c r : Nat)
    (range : ∀ s, K s → m ≤ v s ∧ v s ≤ M)
    (peak : ∃ s, K s ∧ v s = M)
    (lower : ∀ s, K s → ∀ p, ok s p → v s ≤ cost s p)
    (hc : Cut (fun b => Can K (fun s p => ok s p ∧ cost s p ≤ b)) c)
    (hr : Cut (fun b => Can K (fun s p => ok s p ∧ cost s p - v s ≤ b)) r) :
    M ≤ c ∧ c - M ≤ r ∧ r ≤ c - m := by
  obtain ⟨p,hp⟩ := (hc c).2 (Nat.le_refl _)
  obtain ⟨s,hs,eq⟩ := peak
  have lo := lower s hs p (hp s hs).1
  have hi := (hp s hs).2
  refine ⟨by omega, ?_, ?_⟩
  · obtain ⟨q,hq⟩ := (hr r).2 (Nat.le_refl _)
    have h : c ≤ M + r := by
      apply (hc _).1
      refine ⟨q, fun x hx => ⟨(hq x hx).1, ?_⟩⟩
      have hx1 := (hq x hx).2
      have hx2 := (range x hx).2
      omega
    omega
  · apply (hr _).1
    refine ⟨p, fun x hx => ⟨(hp x hx).1, ?_⟩⟩
    have hx1 := (hp x hx).2
    have hx2 := (range x hx).1
    omega

/- Counterexample. Each cheap protocol guarantees one goal and guesses
   the hidden bit for the other. A combined protocol pays an arbitrary n. -/
inductive Mode where
  | report (guess : Bool)
  | rescue (guess : Bool)
  | both

def acts (n b : Nat) (s : Bool) : Mode → Prop
  | .report g => s = g
  | .rescue _ => True
  | .both => n ≤ b

def reports (n b : Nat) (s : Bool) : Mode → Prop
  | .report _ => True
  | .rescue g => s = g
  | .both => n ≤ b

theorem arbitrary_gap (n : Nat) :
    Cut (fun b => Can (fun _ => True) (acts n b)) 0 ∧
    Cut (fun b => Can (fun _ => True) (reports n b)) 0 ∧
    (∀ x, Cut (fun b => Can (fun s => s = x) (Joint (acts n b) (reports n b))) 0) ∧
    Cut (fun b => Can (fun _ => True) (Joint (acts n b) (reports n b))) n := by
  refine ⟨fun b => ⟨fun _ => Nat.zero_le b, fun _ =>
      ⟨.rescue false, fun _ _ => trivial⟩⟩,
    fun b => ⟨fun _ => Nat.zero_le b, fun _ =>
      ⟨.report false, fun _ _ => trivial⟩⟩,
    fun x b => ⟨fun _ => Nat.zero_le b, fun _ =>
      ⟨.report x, fun _ hs => ⟨hs, trivial⟩⟩⟩, ?_⟩
  intro b
  constructor
  · rintro ⟨p,h⟩
    cases p with
    | report g =>
      have h1 : false = g := (h false trivial).1
      have h2 : true = g := (h true trivial).1
      cases (h1.trans h2.symm)
    | rescue g =>
      have h1 : false = g := (h false trivial).2
      have h2 : true = g := (h true trivial).2
      cases (h1.trans h2.symm)
    | both => exact (h true trivial).1
  · intro h
    exact ⟨.both, fun s _ => ⟨h,h⟩⟩

/-- All proper subcells have a common solution. The full cell does not.
    Taking X = Fin n gives an obstruction of arbitrary size n. -/
theorem all_proper_subcells (X : Type) :
    (∀ K : X → Prop, (∃ x, ¬K x) → Can K (fun x p => x ≠ p)) ∧
    ¬ Can (fun _ : X => True) (fun x p => x ≠ p) := by
  constructor
  · rintro K ⟨p,h⟩
    exact ⟨p, fun x hx e => h (e ▸ hx)⟩
  · rintro ⟨p,h⟩
    exact h p trivial rfl

/- Discrete resource-time duality. N and M count grid levels; samples run
   from 0 through N-1 and 0 through M-1. Feasibility need not be decidable. -/
def acc : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => acc n f + f n

noncomputable def mark (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

theorem mark_yes {p : Prop} (h : p) : mark p = 1 := by simp [mark,h]
theorem mark_no {p : Prop} (h : ¬ p) : mark p = 0 := by simp [mark,h]

noncomputable def count (n : Nat) (p : Nat → Prop) : Nat :=
  acc n (fun i => mark (p i))

theorem count_le (n : Nat) (p : Nat → Prop) : count n p ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h : mark (p n) ≤ 1 := by
      by_cases hn : p n
      · rw [mark_yes hn]; exact Nat.le_refl _
      · rw [mark_no hn]; exact Nat.zero_le _
    exact Nat.add_le_add ih h

theorem count_mono {p q : Nat → Prop} (n : Nat) (sub : ∀ i, p i → q i) :
    count n p ≤ count n q := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change count n p + mark (p n) ≤ count n q + mark (q n)
    apply Nat.add_le_add ih
    by_cases h : p n
    · rw [mark_yes h, mark_yes (sub n h)]; exact Nat.le_refl _
    · rw [mark_no h]; exact Nat.zero_le _

theorem count_full {p : Nat → Prop} {n : Nat} (h : ∀ i, i < n → p i) :
    count n p = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count n p + mark (p n) = n + 1
    rw [ih (fun i hi => h i (by omega)), mark_yes (h n (by omega))]

/-- A downward closed Boolean column is recovered from its count. -/
theorem before_cut {p : Nat → Prop} {n i : Nat}
    (down : ∀ t u, t ≤ u → p u → p t) (hi : i < n) :
    p i ↔ i < count n p := by
  induction n with
  | zero => omega
  | succ n ih =>
    change p i ↔ i < count n p + mark (p n)
    by_cases hn : p n
    · rw [mark_yes hn, count_full (p := p) (n := n)
          (fun t ht => down t n (Nat.le_of_lt ht) hn)]
      exact ⟨fun _ => hi, fun _ => down i n (by omega) hn⟩
    · rw [mark_no hn, Nat.add_zero]
      by_cases h : i < n
      · exact ih h
      · have e : i = n := by omega
        subst i
        exact ⟨fun t => False.elim (hn t), fun t =>
          False.elim (Nat.not_lt_of_ge (count_le n p) t)⟩

/-- Earliest feasible budget, capped at m when no sampled level suffices. -/
noncomputable def fee (m : Nat) (R : Nat → Nat → Prop) (t : Nat) : Nat :=
  count m (fun b => ¬ R t b)

/-- Number of allowed waiting dates (including date zero if feasible). -/
noncomputable def window (n : Nat) (R : Nat → Nat → Prop) (b : Nat) : Nat :=
  count n (fun t => R t b)

theorem fee_cut {m b t : Nat} {R : Nat → Nat → Prop}
    (up : ∀ t i j, i ≤ j → R t i → R t j) (hb : b < m) :
    R t b ↔ fee m R t ≤ b := by
  have h : ¬ R t b ↔ b < fee m R t :=
    before_cut (p := fun i => ¬ R t i) (fun i j le hj hi => hj (up t i j le hi)) hb
  constructor
  · intro ht
    exact Nat.le_of_not_lt (fun q => (h.mpr q) ht)
  · intro le
    exact Classical.byContradiction (fun hn => Nat.not_lt_of_ge le (h.mp hn))

theorem window_cut {n t b : Nat} {R : Nat → Nat → Prop}
    (down : ∀ i j b, i ≤ j → R j b → R i b) (ht : t < n) :
    R t b ↔ t < window n R b :=
  before_cut (p := fun i => R i b) (fun i j => down i j b) ht

theorem fee_window_duality {n m t b : Nat} {R : Nat → Nat → Prop}
    (up : ∀ t i j, i ≤ j → R t i → R t j)
    (down : ∀ i j b, i ≤ j → R j b → R i b) (ht : t < n) (hb : b < m) :
    fee m R t ≤ b ↔ t < window n R b :=
  (fee_cut up hb).symm.trans (window_cut down ht)

theorem acc_add (n : Nat) (f g : Nat → Nat) :
    acc n (fun i => f i + g i) = acc n f + acc n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [acc, ih]; omega

theorem acc_zero (n : Nat) : acc n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [acc, ih]

theorem acc_swap (n m : Nat) (f : Nat → Nat → Nat) :
    acc n (fun i => acc m (fun j => f i j)) =
    acc m (fun j => acc n (fun i => f i j)) := by
  induction n with
  | zero => exact (acc_zero m).symm
  | succ n ih =>
    change acc n (fun i => acc m (fun j => f i j)) + acc m (fun j => f n j) =
      acc m (fun j => acc n (fun i => f i j) + f n j)
    rw [ih, acc_add m (fun j => acc n (fun i => f i j)) (fun j => f n j)]

theorem count_difference {p q : Nat → Prop} (n : Nat)
    (sub : ∀ i, p i → q i) :
    count n q - count n p = count n (fun i => q i ∧ ¬p i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (count n q + mark (q n)) - (count n p + mark (p n)) =
      count n (fun i => q i ∧ ¬p i) + mark (q n ∧ ¬p n)
    have le := count_mono n sub
    by_cases hp : p n
    · rw [mark_yes hp, mark_yes (sub n hp),
          mark_no (show ¬ (q n ∧ ¬p n) from fun h => h.2 hp)]
      omega
    · rw [mark_no hp]
      by_cases hq : q n
      · rw [mark_yes hq, mark_yes (And.intro hq hp)]
        omega
      · rw [mark_no hq, mark_no (show ¬ (q n ∧ ¬p n) from fun h => hq h.1)]
        omega

/-- The cost of the stricter requirement summed over forced waits equals
    the lost decision opportunities summed over sampled budgets. No
    monotonicity is needed for counting; fee_cut and window_cut supply
    the threshold interpretation under the corresponding hypotheses. -/
theorem area_identity (n m : Nat) (hard easy : Nat → Nat → Prop)
    (sub : ∀ t b, hard t b → easy t b) :
    acc n (fun t => fee m hard t - fee m easy t) =
    acc m (fun b => window n easy b - window n hard b) := by
  have row : (fun t => fee m hard t - fee m easy t) =
      (fun t => count m (fun b => easy t b ∧ ¬hard t b)) := by
    funext t
    unfold fee
    rw [count_difference (p := fun b => ¬easy t b) (q := fun b => ¬hard t b)
          m (fun b h h' => h (sub t b h'))]
    congr 1
    funext b
    exact propext ⟨fun h => ⟨Classical.byContradiction h.2,h.1⟩,
      fun h => ⟨h.2,fun z => z h.1⟩⟩
  have col : (fun b => window n easy b - window n hard b) =
      (fun b => count n (fun t => easy t b ∧ ¬hard t b)) := by
    funext b
    exact count_difference n (p := fun t => hard t b) (q := fun t => easy t b)
      (fun t => sub t b)
  rw [row, col]
  exact acc_swap n m (fun t b => mark (easy t b ∧ ¬hard t b))

/-- Pointwise unlimited physical viability, shared rescue without a cost
    cap, shared rescue with a cap, and capped joint rescue + report. -/
def Physical (K : S → Prop) (A : Nat → B → S → P → Prop) (t : Nat) : Prop :=
  ∀ s, K s → ∃ b p, A t b s p

def Shared (K : S → Prop) (A : Nat → B → S → P → Prop) (t : Nat) : Prop :=
  ∃ b, Can K (A t b)

/-- This decomposition works on any finite sample of dates. For nested
    prefixes the differences count lost dates up to the respective cuts.
    On infinite cells the first term can include missing uniform bounds. -/
theorem lost_windows (n : Nat) (K : S → Prop) (A F : Nat → B → S → P → Prop)
    (b : B) :
    let phys := count n (Physical K A)
    let shared := count n (Shared K A)
    let paid := count n (fun t => Can K (A t b))
    let joint := count n (fun t => Can K (Joint (A t b) (F t b)))
    joint ≤ paid ∧ paid ≤ shared ∧ shared ≤ phys ∧
    phys - joint = (phys - shared) + (shared - paid) + (paid - joint) := by
  have h1 : count n (fun t => Can K (Joint (A t b) (F t b))) ≤
      count n (fun t => Can K (A t b)) :=
    count_mono n (fun _ h => (joint_projects h).1)
  have h2 : count n (fun t => Can K (A t b)) ≤ count n (Shared K A) :=
    count_mono n (fun _ h => ⟨b,h⟩)
  have h3 : count n (Shared K A) ≤ count n (Physical K A) := by
    apply count_mono
    rintro t ⟨b',p,h⟩ s hs
    exact ⟨b',p,h s hs⟩
  exact ⟨h1,h2,h3,by omega⟩

/-- Any physical failure forbids a joint programme at the same date.
    Its converse fails even with perfect prediction and unlimited funds. -/
theorem physical_barrier {K : S → Prop} {A : Nat → B → S → P → Prop}
    {t : Nat} {b : B} {F : S → P → Prop} (h : ¬ Physical K A t) :
    ¬Can K (Joint (A t b) F) := by
  rintro ⟨p,hp⟩
  exact h (fun s hs => ⟨b,p,(hp s hs).1⟩)

/-- A conflict cell hits the failure set of every policy. -/
theorem blocked_iff (C : S → Prop) (A : S → P → Prop) :
    ¬ Can C A ↔ ∀ p, ∃ s, C s ∧ ¬ A s p := by
  constructor
  · intro h p
    exact Classical.byContradiction (fun no =>
      h ⟨p, fun s hs => Classical.byContradiction (fun ha => no ⟨s,hs,ha⟩)⟩)
  · rintro h ⟨p,hp⟩
    obtain ⟨s,hs,bad⟩ := h p
    exact bad (hp s hs)

/-- A complete family of forbidden subcells. No minimality assumption.
    On a finite universe one can retain the inclusion-minimal failures.
    On an infinite universe such a reduction needs a separate proof. -/
structure Basis (K : S → Prop) (A : S → P → Prop)
    (bad : (S → Prop) → Prop) : Prop where
  sound : ∀ C, bad C → (∀ s, C s → K s) ∧ ¬ Can C A
  cover : ∀ D, (∀ s, D s → K s) → ¬ Can D A →
    ∃ C, bad C ∧ ∀ s, C s → D s

/-- One observation may itself be a vector with correlated errors.
    Evaluate the complete observation relation, not separate coordinates. -/
theorem observation_iff {K : S → Prop} {A : S → P → Prop}
    {bad : (S → Prop) → Prop} (hb : Basis K A bad) (R : S → O → Prop) :
    (∀ o, Can (fun s => K s ∧ R s o) A) ↔
    ∀ C, bad C → ∀ o, ∃ s, C s ∧ ¬R s o := by
  constructor
  · intro h C hc o
    obtain ⟨sub,block⟩ := hb.sound C hc
    apply Classical.byContradiction
    intro no
    apply block
    apply refine_cell _ (h o)
    intro s hs
    exact ⟨sub s hs, Classical.byContradiction (fun hr => no ⟨s,hs,hr⟩)⟩
  · intro sep o
    apply Classical.byContradiction
    intro fail
    obtain ⟨C,hc,sub⟩ :=
      hb.cover (fun s => K s ∧ R s o) (fun _ h => h.1) fail
    obtain ⟨s,hs,no⟩ := sep C hc o
    exact no (sub s hs).2

/-- Exact hitting criterion for a fixed set of noiseless sensors.
    The suffix policy may depend on the entire observed vector. -/
theorem sensors_iff {I : Type} [Nonempty P] {K : S → Prop} {A : S → P → Prop}
    {bad : (S → Prop) → Prop} (hb : Basis K A bad)
    (use : I → Prop) (q : S → I → O) :
    (∀ y : I → O, Can (fun s => K s ∧ ∀ i, use i → q s i = y i) A) ↔
    ∀ C, bad C → ∃ i, use i ∧ ∃ s t, C s ∧ C t ∧ q s i ≠ q t i := by
  constructor
  · intro pass C hc
    obtain ⟨sub,block⟩ := hb.sound C hc
    have e : ∃ s, C s := by
      obtain ⟨p⟩ := (inferInstance : Nonempty P)
      obtain ⟨s,hs,_⟩ := (blocked_iff C A).mp block p
      exact ⟨s,hs⟩
    obtain ⟨x,hx⟩ := e
    apply Classical.byContradiction
    intro no
    apply block
    apply refine_cell _ (pass (q x))
    intro s hs
    exact ⟨sub s hs, fun i hi => Classical.byContradiction
      (fun ne => no ⟨i,hi,s,x,hs,hx,ne⟩)⟩
  · intro hit
    apply (observation_iff hb (fun s (y : I → O) => ∀ i, use i → q s i = y i)).mpr
    intro C hc y
    obtain ⟨i,hi,s,t,hs,ht,ne⟩ := hit C hc
    by_cases eq : q s i = y i
    · exact ⟨t,ht,fun h => ne (eq.trans (h i hi).symm)⟩
    · exact ⟨s,hs,fun h => eq (h i hi)⟩

/-- For a snapshot, the reported label and the rescue word can be chosen
    independently after observation when there are no later constraints
    coupling them. Within a nonempty cell, answer compatibility and rescue
    compatibility then suffice. -/
theorem snapshot_iff (K : S → Prop) (A : S → P → Prop) (label : S → O)
    (live : ∃ s, K s) :
    Can K (fun s (w : P × O) => A s w.1 ∧ label s = w.2) ↔
    Can K A ∧ ∀ s t, K s → K t → label s = label t := by
  constructor
  · rintro ⟨⟨p,o⟩, h⟩
    exact ⟨⟨p,fun s hs => (h s hs).1⟩, fun s t hs ht =>
      (h s hs).2.trans (h t ht).2.symm⟩
  · rintro ⟨⟨p,hp⟩, same⟩
    obtain ⟨x,hx⟩ := live
    exact ⟨(p,label x), fun s hs => ⟨hp s hs, same s x hs hx⟩⟩

/- Sustained protection (paper 45). The public state X may itself encode
   a belief and the move an observation tree. This block never assumes a
   sum of all future bills is finite. -/
structure Game (X M : Type) where
  safe : X → Prop
  legal : X → M → Prop
  step : X → M → Nat → X → Prop

namespace Game
variable {X M : Type} (g : Game X M)

def Valid (x : X) (a : M) : Prop :=
  g.safe x ∧ g.legal x a ∧ ∃ c y, g.step x a c y

def Potential (R : Nat) (D : X → Prop) (h : X → Nat) (f : X → M) : Prop :=
  ∀ x, D x → g.Valid x (f x) ∧
    ∀ c y, g.step x (f x) c y → D y ∧ c + h y ≤ R + h x

/-- If winning credit has an attained lower cut and a winning first step
    can be continued after every outcome, its least levels give a potential. -/
theorem least_potential [Nonempty M] (R : Nat) (D : X → Prop) (h : X → Nat)
    (win : X → Nat → Prop)
    (attain : ∀ x, D x → win x (h x))
    (floor : ∀ x b, win x b → D x ∧ h x ≤ b)
    (cont : ∀ x b, win x b → ∃ a, g.Valid x a ∧
      ∀ c y, g.step x a c y → c ≤ R + b ∧ win y (R + b - c)) :
    ∃ f, g.Potential R D h f := by
  have ex : ∀ x, ∃ a, D x → g.Valid x a ∧
      ∀ c y, g.step x a c y → D y ∧ c + h y ≤ R + h x := by
    intro x
    by_cases hx : D x
    · obtain ⟨a,ok,next⟩ := cont x (h x) (attain x hx)
      refine ⟨a,fun _ => ⟨ok, ?_⟩⟩
      intro c y step
      obtain ⟨pay, w⟩ := next c y step
      obtain ⟨dy,low⟩ := floor _ _ w
      exact ⟨dy, by omega⟩
    · obtain ⟨a⟩ := (inferInstance : Nonempty M)
      exact ⟨a,fun dx => False.elim (hx dx)⟩
  exact ⟨fun x => Classical.choose (ex x), fun x => Classical.choose_spec (ex x)⟩

/-- One fixed stationary controller and a visible credit cap L. -/
def Holds (R L : Nat) (f : X → M) : Nat → X → Nat → Prop
  | 0, x, _ => g.safe x
  | n+1, x, b => g.Valid x (f x) ∧ ∀ c y, g.step x (f x) c y →
      c ≤ R + b ∧ Holds R L f n y (min L (R + b - c))

theorem potential_safe {R L : Nat} {D : X → Prop} {h : X → Nat} {f : X → M}
    (cert : g.Potential R D h f) (cap : ∀ x, D x → h x ≤ L)
    (n : Nat) (x : X) (b : Nat) (dx : D x) (hb : h x ≤ b) :
    g.Holds R L f n x (min L b) := by
  induction n generalizing x b with
  | zero => exact (cert x dx).1.1
  | succ n ih =>
    obtain ⟨ok,next⟩ := cert x dx
    refine ⟨ok, ?_⟩
    intro c y step
    obtain ⟨dy,le⟩ := next c y step
    have hx := cap x dx
    exact ⟨by omega, ih y _ dy (by omega)⟩

end Game

#print axioms joint_projects
#print axioms simulate
#print axioms refine_cell
#print axioms branch_iff
#print axioms wait_mono
#print axioms joint_floor
#print axioms joint_equality_iff
#print axioms joint_strict_iff
#print axioms premium_cut
#print axioms premium_bounds
#print axioms arbitrary_gap
#print axioms all_proper_subcells
#print axioms mark_yes
#print axioms mark_no
#print axioms count_le
#print axioms count_mono
#print axioms count_full
#print axioms before_cut
#print axioms fee_cut
#print axioms window_cut
#print axioms fee_window_duality
#print axioms acc_add
#print axioms acc_zero
#print axioms acc_swap
#print axioms count_difference
#print axioms area_identity
#print axioms lost_windows
#print axioms physical_barrier
#print axioms blocked_iff
#print axioms observation_iff
#print axioms sensors_iff
#print axioms snapshot_iff
#print axioms Game.least_potential
#print axioms Game.potential_safe

end Core81
