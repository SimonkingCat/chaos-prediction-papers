import Std

/-!
Round 82. X denotes any type of admissible worlds, including a continuum.
O is an arbitrary space of complete records. R is a joint relation, not a
distribution. All policies here choose one integer action after reading.
-/
namespace Core82

variable {X O T : Type}

def Total (R : X → O → Prop) : Prop := ∀ x, ∃ o, R x o

def Co (R : X → O → Prop) (x y : X) : Prop := ∃ o, R x o ∧ R y o

def Common (A : X → Nat → Prop) (b : Nat) : Prop :=
  ∃ j, j ≤ b ∧ ∀ x, A x j

def After (R : X → O → Prop) (A : X → Nat → Prop) (b : Nat) : Prop :=
  ∃ p : O → Nat, ∀ x o, R x o → p o ≤ b ∧ A x (p o)

/-- A cap b can be the smaller of a spending limit and a hardware limit.
    No monotonicity beyond the allowed range is needed. -/
theorem cap_iff {R : X → O → Prop} {A : X → Nat → Prop} {b : Nat}
    (tot : Total R) (up : ∀ x j, j ≤ b → A x j → A x b) :
    After R A b ↔ ∀ x, A x b := by
  constructor
  · rintro ⟨p,hp⟩ x
    obtain ⟨o,ho⟩ := tot x
    exact up x (p o) (hp x o ho).1 (hp x o ho).2
  · exact fun h => ⟨fun _ => b, fun x _ _ => ⟨Nat.le_refl _,h x⟩⟩

theorem information_invariance {R : X → O → Prop} {A : X → Nat → Prop} {b : Nat}
    (tot : Total R) (up : ∀ x j, j ≤ b → A x j → A x b) :
    (After R A b ↔ Common A b) ∧ (Common A b ↔ ∀ x, ∃ j, j ≤ b ∧ A x j) := by
  have eq : Common A b ↔ ∀ x, A x b := by
    constructor
    · rintro ⟨j,hj,h⟩ x
      exact up x j hj (h x)
    · exact fun h => ⟨b,Nat.le_refl _,h⟩
  refine ⟨(cap_iff tot up).trans eq.symm, eq.trans ?_⟩
  constructor
  · exact fun h x => ⟨b,Nat.le_refl _,h x⟩
  · rintro h x
    obtain ⟨j,hj,ok⟩ := h x
    exact up x j hj ok

/-- The premise compares only the capped action, at this date. -/
theorem endpoint_iff {R : X → O → Prop} {A : X → Nat → Prop} {b : Nat}
    (tot : Total R) (up : ∀ x j, j ≤ b → A x j → A x b)
    (worst : X) (dom : ∀ x, A worst b → A x b) :
    After R A b ↔ A worst b :=
  (cap_iff tot up).trans ⟨fun h => h worst, fun h x => dom x h⟩

/-- With arbitrary date type T, transfer *the whole feasible date set*,
    including open endpoints or an empty set. -/
theorem window_iff {R : T → X → O → Prop} {A : T → X → Nat → Prop} {b : Nat}
    (tot : ∀ t, Total (R t)) (up : ∀ t x j, j ≤ b → A t x j → A t x b)
    (worst : X) (dom : ∀ t x, A t worst b → A t x b)
    (window : T → Prop) (cut : ∀ t, A t worst b ↔ window t) (t : T) :
    After (R t) (A t) b ↔ window t :=
  (endpoint_iff (tot t) (up t) worst (dom t)).trans (cut t)

/-- A required level exceeding the hardware limit is allowed as a marker
    of failure. Only the equivalence within the allowed range matters. -/
theorem price_iff {R : X → O → Prop} {A : X → Nat → Prop} {limit : Nat}
    (tot : Total R) (v : X → Nat)
    (cut : ∀ x j, j ≤ limit → (A x j ↔ v x ≤ j))
    (worst : X) (peak : ∀ x, v x ≤ v worst) (budget : Nat) :
    After R A (min budget limit) ↔ v worst ≤ budget ∧ v worst ≤ limit := by
  let b := min budget limit
  have hb : b ≤ limit := by unfold b; omega
  have up : ∀ x j, j ≤ b → A x j → A x b := by
    intro x j hj ok
    exact (cut x b hb).2 (Nat.le_trans ((cut x j (Nat.le_trans hj hb)).1 ok) hj)
  have dom : ∀ x, A worst b → A x b := by
    intro x ok
    exact (cut x b hb).2 (Nat.le_trans (peak x) ((cut worst b hb).1 ok))
  exact (endpoint_iff tot up worst dom).trans ((cut worst b hb).trans Nat.le_min)

/-- Even for an infinite world space, an integer upper bound yields a
    least integer upper bound. Empty cells use zero. -/
theorem least_upper (P : X → Prop) (v : X → Nat) (n : Nat)
    (bound : ∀ x, P x → v x ≤ n) :
    ∃ k, (∀ x, P x → v x ≤ k) ∧ ∀ j, (∀ x, P x → v x ≤ j) → k ≤ j := by
  induction n with
  | zero => exact ⟨0,bound,fun j _ => Nat.zero_le j⟩
  | succ n ih =>
    by_cases h : ∀ x, P x → v x ≤ n
    · exact ih h
    · refine ⟨n+1,bound,?_⟩
      intro j hj
      apply Classical.byContradiction
      intro no
      exact h (fun x hx => Nat.le_trans (hj x hx) (by omega))

def Regret (R : X → O → Prop) (v : X → Nat) (b r : Nat) : Prop :=
  ∃ p : O → Nat, ∀ x o, R x o → v x ≤ p o ∧ p o ≤ b ∧ p o ≤ v x + r

/-- The exact price of indistinguishability is the largest within-record
    gap. One and the same least-upper-bound rule works for every r. -/
theorem regret_iff {R : X → O → Prop} (tot : Total R) (v : X → Nat) (b r : Nat) :
    Regret R v b r ↔ (∀ x, v x ≤ b) ∧ ∀ x y, Co R x y → v x ≤ v y + r := by
  constructor
  · rintro ⟨p,h⟩
    constructor
    · intro x
      obtain ⟨o,ho⟩ := tot x
      exact Nat.le_trans (h x o ho).1 (h x o ho).2.1
    · rintro x y ⟨o,hx,hy⟩
      exact Nat.le_trans (h x o hx).1 (h y o hy).2.2
  · rintro ⟨cap,gap⟩
    have ex := fun o => least_upper (fun x => R x o) v b (fun x _ => cap x)
    refine ⟨fun o => Classical.choose (ex o), ?_⟩
    intro x o hx
    obtain ⟨ok,least⟩ := Classical.choose_spec (ex o)
    exact ⟨ok x hx,least b (fun y _ => cap y),
           least (v x + r) (fun y hy => gap y x ⟨o,hy,hx⟩)⟩

/-- r=0: it suffices to identify the required action label. -/
theorem exact_iff {R : X → O → Prop} (tot : Total R) (v : X → Nat) (b : Nat) :
    Regret R v b 0 ↔ (∀ x, v x ≤ b) ∧ ∀ x y, Co R x y → v x = v y := by
  rw [regret_iff tot]
  constructor
  · rintro ⟨cap,gap⟩
    refine ⟨cap,?_⟩
    rintro x y ⟨o,hx,hy⟩
    have := gap x y ⟨o,hx,hy⟩
    have := gap y x ⟨o,hy,hx⟩
    omega
  · rintro ⟨cap,same⟩
    exact ⟨cap,fun x y h => by rw [same x y h, Nat.add_zero]; exact Nat.le_refl _⟩

def Forecast (R : X → O → Prop) (f : X → Nat) (e : Nat) : Prop :=
  ∃ p : O → Nat, ∀ x o, R x o → f x ≤ p o + e ∧ p o ≤ f x + e

/-- Integer targets and integer reports, in a fixed common unit. -/
theorem forecast_iff {R : X → O → Prop} (tot : Total R)
    (f : X → Nat) (M : Nat) (bound : ∀ x, f x ≤ M) (e : Nat) :
    Forecast R f e ↔ ∀ x y, Co R x y → f x ≤ f y + 2*e := by
  constructor
  · rintro ⟨p,h⟩ x y ⟨o,hx,hy⟩
    have := (h x o hx).1
    have := (h y o hy).2
    omega
  · intro gap
    obtain ⟨p,h⟩ := (regret_iff tot f M (2*e)).2 ⟨bound,gap⟩
    refine ⟨fun o => p o - e,?_⟩
    intro x o hx
    have h1 := (h x o hx).1
    have h2 := (h x o hx).2.2
    dsimp only
    omega

/-- Jointly report and act after one record, when reporting has no
    influence on the action and no extra cost. -/
theorem joint_iff {R : X → O → Prop} (tot : Total R)
    (v f : X → Nat) (b r M e : Nat) (bound : ∀ x, f x ≤ M) :
    (Regret R v b r ∧ Forecast R f e) ↔
    (∀ x, v x ≤ b) ∧ ∀ x y, Co R x y → v x ≤ v y + r ∧ f x ≤ f y + 2*e := by
  rw [regret_iff tot,forecast_iff tot f M bound]
  constructor
  · exact fun ⟨⟨h,p⟩,q⟩ => ⟨h,fun x y a => ⟨p x y a,q x y a⟩⟩
  · exact fun ⟨h,g⟩ => ⟨⟨h,fun x y a => (g x y a).1⟩, fun x y a => (g x y a).2⟩

/-- A closed, symmetric integer noise interval. -/
def Band (s : X → Int) (d : Nat) (x : X) (o : Int) : Prop :=
  s x ≤ o + (d : Int) ∧ o ≤ s x + (d : Int)

theorem band_total (s : X → Int) (d : Nat) : Total (Band s d) := by
  intro x
  exact ⟨s x,by unfold Band; omega⟩

theorem band_overlap (s : X → Int) (d : Nat) (x y : X) :
    Co (Band s d) x y ↔
    s x ≤ s y + 2*(d : Int) ∧ s y ≤ s x + 2*(d : Int) := by
  unfold Co Band
  constructor
  · rintro ⟨o,hx,hy⟩
    omega
  · intro h
    refine ⟨min (s x) (s y) + (d : Int),?_⟩
    omega

theorem noise_cut (s : X → Int) (d : Nat) (v : X → Nat) (b r : Nat) :
    Regret (Band s d) v b r ↔
    (∀ x, v x ≤ b) ∧ ∀ x y, v y + r < v x →
    s x + 2*(d : Int) < s y ∨ s y + 2*(d : Int) < s x := by
  rw [regret_iff (band_total s d)]
  constructor
  · rintro ⟨cap,gap⟩
    refine ⟨cap,?_⟩
    intro x y bad
    apply Classical.byContradiction
    intro no
    have := gap x y ((band_overlap s d x y).2 (by omega))
    omega
  · rintro ⟨cap,sep⟩
    refine ⟨cap,?_⟩
    intro x y h
    have := (band_overlap s d x y).1 h
    have := sep x y
    omega

/-- A coarse record can never improve the best regret. Only inclusion
    of the confusable-pair relations is required. -/
theorem refine_regret {O' : Type} {R : X → O → Prop} {S : X → O' → Prop}
    (tr : Total R) (ts : Total S) (sub : ∀ x y, Co S x y → Co R x y)
    {v : X → Nat} {b r : Nat} (h : Regret R v b r) : Regret S v b r := by
  obtain ⟨cap,gap⟩ := (regret_iff tr v b r).1 h
  exact (regret_iff ts v b r).2 ⟨cap,fun x y h => gap x y (sub x y h)⟩

/-- Two levels a and a+n. One noiseless bit removes an arbitrary regret
    n. The maximum required action is unchanged. -/
theorem bit_value (a n b r : Nat) :
    let v := fun x : Bool => if x then a+n else a
    (Regret (fun _ (_ : Unit) => True) v b r ↔ a+n ≤ b ∧ n ≤ r) ∧
    (Regret (fun x o => x = o) v b r ↔ a+n ≤ b) := by
  intro v
  have tr : Total (fun (_ : Bool) (_ : Unit) => True) := fun _ => ⟨(),trivial⟩
  have ts : Total (fun x o : Bool => x = o) := fun x => ⟨x,rfl⟩
  rw [regret_iff tr,regret_iff ts]
  have eq1 : v true = a+n := rfl
  have eq0 : v false = a := rfl
  have high : ∀ x, v x ≤ a+n := by
    intro x
    cases x <;> omega
  have low : ∀ x, a ≤ v x := by
    intro x
    cases x <;> omega
  constructor
  · constructor
    · rintro ⟨cap,gap⟩
      have := gap true false ⟨(),trivial,trivial⟩
      exact ⟨by simpa only [eq1] using cap true,by omega⟩
    · rintro ⟨cap,hr⟩
      refine ⟨fun x => Nat.le_trans (high x) cap,?_⟩
      intro x y _
      have := high x
      have := low y
      omega
  · constructor
    · exact fun h => by simpa only [eq1] using h.1 true
    · intro cap
      refine ⟨fun x => Nat.le_trans (high x) cap,?_⟩
      rintro x y ⟨o,hx,hy⟩
      have : x = y := hx.trans hy.symm
      rw [this]
      omega

/-- The encoder may assign each required action its own choice of label.
    No constraints on the content of a question are assumed here. -/
def Menu (levels : Nat → Prop) (b r n : Nat) : Prop :=
  ∃ L : List Nat, L.length ≤ n ∧ ∀ v, levels v →
    ∃ j, j ∈ L ∧ v ≤ j ∧ j ≤ b ∧ j ≤ v + r

/-- Greedy deletion is exact even for holes in the set of attained levels. -/
theorem greedy_iff {levels : Nat → Prop} {b r n m : Nat}
    (first : levels m) (least : ∀ v, levels v → m ≤ v)
    (cap : ∀ v, levels v → v ≤ b) :
    Menu levels b r (n+1) ↔ Menu (fun v => levels v ∧ m+r < v) b r n := by
  constructor
  · rintro ⟨L,len,h⟩
    obtain ⟨j,mem,_,_,high⟩ := h m first
    refine ⟨L.erase j,by rw [List.length_erase_of_mem mem]; omega,?_⟩
    rintro v ⟨hv,gt⟩
    obtain ⟨k,hk,lo,ok⟩ := h v hv
    exact ⟨k,(List.mem_erase_of_ne (show k ≠ j by omega)).2 hk,lo,ok⟩
  · rintro ⟨L,len,h⟩
    refine ⟨min b (m+r) :: L,by rw [List.length_cons]; omega,?_⟩
    intro v hv
    by_cases gt : m+r < v
    · obtain ⟨k,hk,ok⟩ := h v ⟨hv,gt⟩
      exact ⟨k,List.mem_cons.mpr (.inr hk),ok⟩
    · have := least v hv
      have := cap v hv
      exact ⟨min b (m+r),List.mem_cons.mpr (.inl rfl),by omega⟩

theorem empty_menu {levels : Nat → Prop} (b r n : Nat)
    (none : ∀ v, ¬levels v) : Menu levels b r n :=
  ⟨[],Nat.zero_le _,fun v h => False.elim (none v h)⟩

/-- For a filled inclusive interval, n labels suffice exactly when the
    total capacity n*(r+1) covers the width. Includes n=0 and lo>hi. -/
theorem interval_menu (lo hi b r n : Nat) (cap : hi ≤ b) :
    Menu (fun v => lo ≤ v ∧ v ≤ hi) b r n ↔ hi+1 ≤ lo + n*(r+1) := by
  induction n generalizing lo with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    constructor
    · rintro ⟨L,len,h⟩
      cases L with
      | nil =>
        by_cases e : lo ≤ hi
        · obtain ⟨j,hj,_⟩ := h lo ⟨Nat.le_refl _,e⟩
          simp at hj
        · omega
      | cons j L => rw [List.length_cons] at len; omega
    · intro h
      exact empty_menu b r 0 (fun v hv => by omega)
  | succ n ih =>
    by_cases e : lo ≤ hi
    · rw [greedy_iff (levels := fun v => lo ≤ v ∧ v ≤ hi)
          (m := lo) ⟨Nat.le_refl _,e⟩ (fun _ h => h.1)
          (fun _ h => Nat.le_trans h.2 cap)]
      have eq : (fun v => (lo ≤ v ∧ v ≤ hi) ∧ lo+r < v) =
          (fun v => lo+r+1 ≤ v ∧ v ≤ hi) := by
        funext v
        apply propext
        omega
      rw [eq,ih,Nat.succ_mul]
      omega
    · exact ⟨fun _ => by omega, fun _ => empty_menu b r (n+1) (fun v hv => by omega)⟩

#print axioms cap_iff
#print axioms information_invariance
#print axioms endpoint_iff
#print axioms window_iff
#print axioms price_iff
#print axioms least_upper
#print axioms regret_iff
#print axioms exact_iff
#print axioms forecast_iff
#print axioms joint_iff
#print axioms band_total
#print axioms band_overlap
#print axioms noise_cut
#print axioms refine_regret
#print axioms bit_value
#print axioms greedy_iff
#print axioms empty_menu
#print axioms interval_menu
end Core82
