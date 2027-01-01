import Std

/-!
Round 86. Joint feasibility and a capped minimum of worst cell thresholds.
Fix the global design before selecting a local report and continuation.
X can contain complete histories, including any side information hidden
from the receiver. P can contain entire causal continuation strategies.
-/
namespace Unified86

variable {X M P T : Type}

/-- A common continuation must work throughout a candidate set. -/
def Common (ok : X → P → Prop) (s : X → Prop) : Prop :=
  ∃ p, ∀ x, s x → ok x p

def Cell (e : X → M) (m : M) : X → Prop := fun x => e x = m

def Works (e : X → M) (ok : X → P → Prop) : Prop :=
  ∃ d : M → P, ∀ x, ok x (d (e x))

def Split (e : X → M) (s : X → Prop) : Prop :=
  ∃ x y, s x ∧ s y ∧ e x ≠ e y

def Sub (s t : X → Prop) : Prop := ∀ x, s x → t x

def Minimal (ok : X → P → Prop) (s : X → Prop) : Prop :=
  ¬ Common ok s ∧ ∀ t, Sub t s → ¬ Common ok t → Sub s t

theorem common_mono {ok : X → P → Prop} {s t : X → Prop}
    (h : Sub s t) (p : Common ok t) : Common ok s := by
  obtain ⟨a,ha⟩ := p
  exact ⟨a, fun x hx => ha x (h x hx)⟩

theorem split_mono {e : X → M} {s t : X → Prop}
    (h : Sub s t) (p : Split e s) : Split e t := by
  obtain ⟨x,y,hx,hy,hne⟩ := p
  exact ⟨x,y,h x hx,h y hy,hne⟩

theorem works_iff_cells (e : X → M) (ok : X → P → Prop) :
    Works e ok ↔ ∀ m, Common ok (Cell e m) := by
  constructor
  · rintro ⟨d,h⟩ m
    refine ⟨d m, ?_⟩
    intro x hx
    exact (show e x = m from hx) ▸ h x
  · intro h
    unfold Common at h
    obtain ⟨d,hd⟩ := Classical.skolem.mp h
    exact ⟨d, fun x => hd (e x) x rfl⟩

theorem works_iff_split [Nonempty P] (e : X → M) (ok : X → P → Prop) :
    Works e ok ↔ ∀ s, ¬ Common ok s → Split e s := by
  rw [works_iff_cells]
  constructor
  · intro h s bad
    have witness : ∃ x, s x := by
      obtain ⟨p⟩ := (inferInstance : Nonempty P)
      exact Classical.byContradiction fun no =>
        bad ⟨p,fun x hx => (no ⟨x,hx⟩).elim⟩
    obtain ⟨x,hx⟩ := witness
    apply Classical.byContradiction
    intro no
    apply bad
    apply common_mono _ (h (e x))
    exact fun y hy => Classical.byContradiction fun ne => no ⟨y,x,hy,hx,ne⟩
  · intro h m
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,y,hx,hy,ne⟩ := h _ bad
    exact ne (Eq.trans hx (Eq.symm hy))

/-- Strong induction suffices to choose a smallest natural witness. -/
theorem least_witness (r : Nat → Prop) (h : ∃ b, r b) :
    ∃ a, r a ∧ ∀ b, r b → a ≤ b := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lower : ∃ i, i < n ∧ r i
    · obtain ⟨i,lt,hi⟩ := lower
      exact ih i lt hi
    · exact ⟨n,hn,fun i hi => Nat.le_of_not_lt fun lt => lower ⟨i,lt,hi⟩⟩

/-- No assumed list of minimal obstructions. The list may contain duplicates. -/
theorem minimal_exists (xs : List X) (all : ∀ x, x ∈ xs)
    (ok : X → P → Prop) (s : X → Prop) (bad : ¬ Common ok s) :
    ∃ t, Sub t s ∧ Minimal ok t := by
  classical
  let count := fun t : X → Prop => (xs.filter (fun x => decide (t x))).length
  let r := fun n => ∃ t, Sub t s ∧ ¬ Common ok t ∧ count t = n
  obtain ⟨n,⟨t,subt,failt,eq⟩,least⟩ :=
    least_witness r ⟨count s,s,fun _ h => h,bad,rfl⟩
  refine ⟨t,subt,failt,?_⟩
  intro u subu failu x hx
  have ht : count t ≤ count u := eq ▸ least (count u)
    ⟨u,fun y hy => subt y (subu y hy),failu,rfl⟩
  let ys := xs.filter (fun y => decide (t y))
  have same : ys.filter (fun y => decide (u y)) = xs.filter (fun y => decide (u y)) := by
    unfold ys
    rw [List.filter_filter]
    apply List.filter_congr
    intro y _
    by_cases hu : u y
    · simp [hu,subu y hu]
    · simp [hu]
  have hlen : (ys.filter (fun y => decide (u y))).length = ys.length := by
    apply Nat.le_antisymm (List.length_filter_le _ _)
    rw [same]
    exact ht
  have mem : x ∈ ys := List.mem_filter.mpr ⟨all x,decide_eq_true hx⟩
  exact of_decide_eq_true (List.length_filter_eq_length_iff.mp hlen x mem)

theorem works_iff_minimal [Nonempty P] (xs : List X) (all : ∀ x, x ∈ xs)
    (e : X → M) (ok : X → P → Prop) :
    Works e ok ↔ ∀ s, Minimal ok s → Split e s := by
  rw [works_iff_split]
  constructor
  · exact fun h s hs => h s hs.1
  · intro h s bad
    obtain ⟨t,subt,ht⟩ := minimal_exists xs all ok s bad
    exact split_mono subt (h t ht)

/-- Templates include any shared decoder state machine or codebook. -/
def Feasible (admitDesign : T → Prop) (enc : T → X → M)
    (ok : T → X → P → Prop) : Prop :=
  ∃ t, admitDesign t ∧ Works (enc t) (ok t)

theorem design_iff_minimal [Nonempty P] (xs : List X) (all : ∀ x, x ∈ xs)
    (A : T → Prop) (enc : T → X → M) (ok : T → X → P → Prop) :
    Feasible A enc ok ↔ ∃ t, A t ∧ ∀ s, Minimal (ok t) s → Split (enc t) s := by
  simp only [Feasible,works_iff_minimal xs all]

/-- Finer observations help if the continuation constraints stay valid. -/
theorem refine_works {N : Type} {e : X → M} {f : X → N}
    {ok : X → P → Prop} (refine : ∀ x y, f x = f y → e x = e y)
    (h : Works e ok) [Nonempty P] : Works f ok := by
  rw [works_iff_split] at h ⊢
  intro s bad
  obtain ⟨x,y,hx,hy,ne⟩ := h s bad
  exact ⟨x,y,hx,hy,fun eq => ne (refine x y eq)⟩

theorem resource_mono {A B : T → Prop} {enc : T → X → M}
    {ok relaxed : T → X → P → Prop} (extend : ∀ t, A t → B t)
    (weaken : ∀ t x p, ok t x p → relaxed t x p)
    (h : Feasible A enc ok) : Feasible B enc relaxed := by
  obtain ⟨t,ht,d,hd⟩ := h
  exact ⟨t,extend t ht,d,fun x => weaken t x _ (hd x)⟩

/-- Capped threshold. The value L+1 means failure through L. -/
def Cut (L : Nat) (r : Nat → Prop) (v : Nat) : Prop :=
  v ≤ L+1 ∧ ∀ b, b ≤ L → (v ≤ b ↔ r b)

theorem capped_exists (L : Nat) (r : Nat → Prop)
    (up : ∀ a b, a ≤ b → r a → r b) : ∃ v, Cut L r v := by
  by_cases h : r L
  · obtain ⟨v,hv,least⟩ := least_witness r ⟨L,h⟩
    exact ⟨v,Nat.le_succ_of_le (least L h),fun b _ => ⟨fun le => up v b le hv,least b⟩⟩
  · refine ⟨L+1,Nat.le_refl _,?_⟩
    intro b bl
    exact ⟨fun le => by omega,fun hb => (h (up b L bl hb)).elim⟩

/-- Least affordable amount in 0,...,L. No decidability assumption on r. -/
noncomputable def cutoff (L : Nat) (r : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ v, Cut L r v then Classical.choose h else L+1

theorem cutoff_spec (L : Nat) (r : Nat → Prop)
    (up : ∀ a b, a ≤ b → r a → r b) : Cut L r (cutoff L r) := by
  have h := capped_exists L r up
  unfold cutoff
  rw [dif_pos h]
  exact Classical.choose_spec h

def peak (xs : List X) (v : X → Nat) : Nat :=
  xs.foldr (fun x b => max (v x) b) 0

def valley (L : Nat) (ts : List T) (v : T → Nat) : Nat :=
  ts.foldr (fun t b => min (v t) b) (L+1)

theorem peak_le (xs : List X) (v : X → Nat) (b : Nat) :
    peak xs v ≤ b ↔ ∀ x ∈ xs, v x ≤ b := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih =>
    change max (v x) (peak xs v) ≤ b ↔ _
    rw [Nat.max_le,ih]
    simp

theorem valley_le (L : Nat) (ts : List T) (v : T → Nat) (b : Nat) (bl : b ≤ L) :
    valley L ts v ≤ b ↔ ∃ t ∈ ts, v t ≤ b := by
  induction ts with
  | nil =>
    simp [valley]
    omega
  | cons t ts ih =>
    change min (v t) (valley L ts v) ≤ b ↔ _
    have left : min (v t) (valley L ts v) ≤ b ↔ v t ≤ b ∨ valley L ts v ≤ b := by
      omega
    rw [left,ih]
    simp

def Up (ok : T → Nat → X → P → Prop) : Prop :=
  ∀ t a b x p, a ≤ b → ok t a x p → ok t b x p

noncomputable def cellPrice (L : Nat) (enc : T → X → M)
    (ok : T → Nat → X → P → Prop) (t : T) (x : X) : Nat :=
  cutoff L (fun b => Common (ok t b) (Cell (enc t) (enc t x)))

/-- The extra amount for an inadmissible design must apply even on empty X. -/
noncomputable def designPrice (L : Nat) (xs : List X)
    (A : T → Prop) (enc : T → X → M) (ok : T → Nat → X → P → Prop) (t : T) : Nat := by
  classical
  exact if A t then peak xs (cellPrice L enc ok t) else L+1

noncomputable def frontier (L : Nat) (ts : List T) (xs : List X)
    (A : T → Prop) (enc : T → X → M) (ok : T → Nat → X → P → Prop) : Nat :=
  valley L ts (designPrice L xs A enc ok)

theorem cell_price_spec {enc : T → X → M} {ok : T → Nat → X → P → Prop}
    (up : Up ok) (L : Nat) (t : T) (x : X) :
    Cut L (fun b => Common (ok t b) (Cell (enc t) (enc t x)))
      (cellPrice L enc ok t x) := by
  apply cutoff_spec
  rintro a b le ⟨p,hp⟩
  exact ⟨p,fun y hy => up t a b y p le (hp y hy)⟩

theorem design_price_spec [Nonempty P] (L : Nat) (xs : List X)
    (all : ∀ x, x ∈ xs) (A : T → Prop) (enc : T → X → M)
    {ok : T → Nat → X → P → Prop} (up : Up ok) (t : T)
    (b : Nat) (bl : b ≤ L) :
    designPrice L xs A enc ok t ≤ b ↔ A t ∧ Works (enc t) (ok t b) := by
  rw [works_iff_cells]
  by_cases ht : A t
  · simp [designPrice,ht,peak_le]
    constructor
    · intro h m
      by_cases used : ∃ x, enc t x = m
      · obtain ⟨x,rfl⟩ := used
        exact ((cell_price_spec (enc:=enc) up L t x).2 b bl).mp (h x (all x))
      · obtain ⟨p⟩ := (inferInstance : Nonempty P)
        exact ⟨p,fun x hx => (used ⟨x,hx⟩).elim⟩
    · intro h x _
      exact ((cell_price_spec (enc:=enc) up L t x).2 b bl).mpr (h (enc t x))
  · simp [designPrice,ht]
    omega

theorem frontier_spec [Nonempty P] (L : Nat) (ts : List T) (xs : List X)
    (allT : ∀ t, t ∈ ts) (allX : ∀ x, x ∈ xs)
    (A : T → Prop) (enc : T → X → M)
    {ok : T → Nat → X → P → Prop} (up : Up ok) :
    Cut L (fun b => Feasible A enc (fun t => ok t b)) (frontier L ts xs A enc ok) := by
  constructor
  · clear allT
    unfold frontier valley
    induction ts with
    | nil => exact Nat.le_refl _
    | cons t ts ih => exact Nat.le_trans (Nat.min_le_right _ _) ih
  · intro b bl
    rw [frontier,valley_le L ts _ b bl]
    constructor
    · rintro ⟨t,_,ht⟩
      exact ⟨t,(design_price_spec L xs allX A enc up t b bl).mp ht⟩
    · rintro ⟨t,ad,h⟩
      exact ⟨t,allT t,(design_price_spec L xs allX A enc up t b bl).mpr ⟨ad,h⟩⟩

theorem blocked_at [Nonempty P] (xs : List X) (all : ∀ x, x ∈ xs)
    (A : T → Prop) (enc : T → X → M) (ok : T → X → P → Prop) :
    ¬ Feasible A enc ok ↔
      ∀ t, A t → ∃ s, Minimal (ok t) s ∧ ¬ Split (enc t) s := by
  rw [design_iff_minimal xs all]
  constructor
  · intro h t ht
    apply Classical.byContradiction
    intro none
    apply h
    refine ⟨t,ht,?_⟩
    intro s hs
    exact Classical.byContradiction fun no => none ⟨s,hs,no⟩
  · rintro h ⟨t,ht,sep⟩
    obtain ⟨s,hs,fail⟩ := h t ht
    exact fail (sep s hs)

/-- At a positive exact optimum, one global design and all its decoders give
    the upper certificate. At the preceding integer each admissible design
    admits its own obstruction. -/
theorem exact_certificate [Nonempty P] (L : Nat) (ts : List T) (xs : List X)
    (allT : ∀ t, t ∈ ts) (allX : ∀ x, x ∈ xs)
    (A : T → Prop) (enc : T → X → M)
    {ok : T → Nat → X → P → Prop} (up : Up ok)
    (k : Nat) (kl : k+1 ≤ L) :
    frontier L ts xs A enc ok = k+1 ↔
      Feasible A enc (fun t => ok t (k+1)) ∧
      ∀ t, A t → ∃ s, Minimal (ok t k) s ∧ ¬ Split (enc t) s := by
  have spec := (frontier_spec L ts xs allT allX A enc up).2
  dsimp only at spec
  rw [← blocked_at xs allX A enc (fun t => ok t k),
      ← spec (k+1) kl, ← spec k (by omega)]
  omega

theorem no_design_through_cap [Nonempty P] (L : Nat) (ts : List T) (xs : List X)
    (allT : ∀ t, t ∈ ts) (allX : ∀ x, x ∈ xs)
    (A : T → Prop) (enc : T → X → M)
    {ok : T → Nat → X → P → Prop} (up : Up ok) :
    frontier L ts xs A enc ok = L+1 ↔
      ∀ t, A t → ∃ s, Minimal (ok t L) s ∧ ¬ Split (enc t) s := by
  obtain ⟨bound,spec⟩ := frontier_spec L ts xs allT allX A enc up
  dsimp only at spec
  rw [← blocked_at xs allX A enc (fun t => ok t L), ← spec L (Nat.le_refl _)]
  omega

/-- Independent continuations can be paired if the very same design works. -/
theorem product_iff {Q : Type} (e : X → M)
    (a : X → P → Prop) (b : X → Q → Prop) :
    Works e (fun x (p : P × Q) => a x p.1 ∧ b x p.2) ↔ Works e a ∧ Works e b := by
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨⟨fun m => (d m).1,fun x => (hd x).1⟩,
      ⟨fun m => (d m).2,fun x => (hd x).2⟩⟩
  · rintro ⟨⟨d,hd⟩,⟨f,hf⟩⟩
    exact ⟨fun m => (d m, f m),fun x => ⟨hd x,hf x⟩⟩

def oneRead (t : Bool) (x : Bool × Bool) : Bool := if t then x.1 else x.2

theorem two_tasks_different_readers :
    Feasible (fun _ => True) oneRead (fun _ x p => p = x.1) ∧
    Feasible (fun _ => True) oneRead (fun _ x p => p = x.2) ∧
    ¬ Feasible (fun _ => True) oneRead (fun _ x (p : Bool × Bool) =>
      p.1 = x.1 ∧ p.2 = x.2) := by
  refine ⟨⟨true,trivial,id,fun _ => rfl⟩,⟨false,trivial,id,fun _ => rfl⟩,?_⟩
  rintro ⟨t,_,d,hd⟩
  have base := hd (false,false)
  cases t with
  | false =>
    have eq : (false : Bool) = true := base.1.symm.trans (hd (true,false)).1
    contradiction
  | true =>
    have eq : (false : Bool) = true := base.2.symm.trans (hd (false,true)).2
    contradiction

/- Truncate a run on first success. An explicit failure is represented as a
   non-goal sink. A non-goal with successors is still running. -/
section Paths
variable {V : Type} (goal : V → Prop) (edge : V → V → Prop)

def Sink (v : V) : Prop := ¬ goal v ∧ ¬ ∃ w, edge v w
def Live (v : V) : Prop := ¬ goal v ∧ ∃ w, edge v w

def Hits (mark : V → Prop) : Nat → V → Prop
  | 0, v => mark v
  | n+1, v => ¬ goal v ∧ ∃ w, edge v w ∧ Hits mark n w

def Within : Nat → V → Prop
  | 0, v => goal v
  | n+1, v => goal v ∨ ((∃ w, edge v w) ∧ ∀ w, edge v w → Within n w)

theorem goal_no_sink (v : V) (hv : goal v) (n : Nat) :
    ¬ Hits goal edge (Sink goal edge) n v := by
  cases n with
  | zero => exact fun hit => hit.1 hv
  | succ n => exact fun hit => hit.1 hv

theorem goal_not_live (v : V) (hv : goal v) (n : Nat) :
    ¬ Hits goal edge (Live goal edge) n v := by
  cases n with
  | zero => exact fun hit => hit.1 hv
  | succ n => exact fun hit => hit.1 hv

/-- Deadline condition on paths, before any determinant representation. -/
theorem within_iff (h : Nat) (v : V) :
    Within goal edge h v ↔
      (∀ j, j ≤ h → ¬ Hits goal edge (Sink goal edge) j v) ∧
      ¬ Hits goal edge (Live goal edge) h v := by
  induction h generalizing v with
  | zero =>
    constructor
    · intro hv
      exact ⟨fun j _ => goal_no_sink goal edge v hv j,goal_not_live goal edge v hv 0⟩
    · rintro ⟨none,last⟩
      change goal v
      apply Classical.byContradiction
      intro ng
      by_cases has : ∃ w, edge v w
      · exact last ⟨ng,has⟩
      · exact none 0 (Nat.le_refl _) ⟨ng,has⟩
  | succ h ih =>
    rw [Within]
    constructor
    · rintro (good|⟨has,children⟩)
      · exact ⟨fun j _ => goal_no_sink goal edge v good j,goal_not_live goal edge v good _⟩
      · constructor
        · intro j le hit
          cases j with
          | zero => exact hit.2 has
          | succ j =>
            obtain ⟨_,w,ew,hw⟩ := hit
            exact ((ih w).mp (children w ew)).1 j (by omega) hw
        · rintro ⟨_,w,ew,hw⟩
          exact ((ih w).mp (children w ew)).2 hw
    · rintro ⟨none,last⟩
      by_cases good : goal v
      · exact Or.inl good
      right
      constructor
      · exact Classical.byContradiction fun dead => none 0 (Nat.zero_le _) ⟨good,dead⟩
      · intro w ew
        apply (ih w).mpr
        refine ⟨?_,fun hw => last ⟨good,w,ew,hw⟩⟩
        intro j le hw
        exact none (j+1) (Nat.succ_le_succ le) ⟨good,w,ew,hw⟩

end Paths

/-- Same continuation at a message for every trajectory and every branch.
    The state here already includes the fixed decoder and all monitors. -/
theorem path_decoder_iff {V : Type} (goal : V → Prop) (edge : V → V → Prop)
    (e : X → M) (start : X → P → V) (h : Nat) :
    Works e (fun x p => Within goal edge h (start x p)) ↔
    ∀ m, ∃ p, ∀ x, e x = m →
      (∀ j, j ≤ h → ¬ Hits goal edge (Sink goal edge) j (start x p)) ∧
      ¬ Hits goal edge (Live goal edge) h (start x p) := by
  simp only [works_iff_cells,Common,Cell,within_iff]

section Counts
variable {V : Type} (goal : V → Prop) (out : V → List V)

def Step (v w : V) : Prop := w ∈ out v

/-- Repetitions in out v count parallel edges. -/
noncomputable def walks (mark : V → Prop) : Nat → V → Nat := by
  classical
  exact Nat.rec (motive := fun _ => V → Nat)
    (fun v => if mark v then 1 else 0)
    (fun _ prev v => if goal v then 0 else ((out v).map prev).sum)

theorem sum_zero (vs : List V) (f : V → Nat) :
    (vs.map f).sum = 0 ↔ ∀ w ∈ vs, f w = 0 := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp [ih]

theorem walks_zero (mark : V → Prop) (n : Nat) (v : V) :
    walks goal out mark n v = 0 ↔ ¬ Hits goal (Step out) mark n v := by
  classical
  induction n generalizing v with
  | zero =>
    change (if mark v then 1 else 0) = (0 : Nat) ↔ ¬ mark v
    simp
  | succ n ih =>
    change (if goal v then 0 else ((out v).map (walks goal out mark n)).sum) = 0 ↔ _
    by_cases g : goal v
    · simp [g,Hits]
    · simp [g,Hits,sum_zero,ih,Step]

theorem deadline_counts (h : Nat) (v : V) :
    Within goal (Step out) h v ↔
      (∀ j, j ≤ h → walks goal out (Sink goal (Step out)) j v = 0) ∧
      walks goal out (Live goal (Step out)) h v = 0 := by
  simp only [walks_zero,within_iff]

theorem joint_counts [Nonempty P] (xs : List X) (all : ∀ x, x ∈ xs)
    (e : X → M) (start : X → P → V) (h : Nat) :
    (∀ s, Minimal (fun x p => Within goal (Step out) h (start x p)) s → Split e s) ↔
    ∀ m, ∃ p, ∀ x, e x = m →
      (∀ j, j ≤ h → walks goal out (Sink goal (Step out)) j (start x p) = 0) ∧
      walks goal out (Live goal (Step out)) h (start x p) = 0 := by
  rw [← works_iff_minimal xs all]
  simp only [works_iff_cells,Common,Cell,deadline_counts]

end Counts
end Unified86

#print axioms Unified86.common_mono
#print axioms Unified86.split_mono
#print axioms Unified86.works_iff_cells
#print axioms Unified86.works_iff_split
#print axioms Unified86.least_witness
#print axioms Unified86.minimal_exists
#print axioms Unified86.works_iff_minimal
#print axioms Unified86.design_iff_minimal
#print axioms Unified86.refine_works
#print axioms Unified86.resource_mono
#print axioms Unified86.capped_exists
#print axioms Unified86.cutoff_spec
#print axioms Unified86.peak_le
#print axioms Unified86.valley_le
#print axioms Unified86.cell_price_spec
#print axioms Unified86.design_price_spec
#print axioms Unified86.frontier_spec
#print axioms Unified86.blocked_at
#print axioms Unified86.exact_certificate
#print axioms Unified86.no_design_through_cap
#print axioms Unified86.product_iff
#print axioms Unified86.two_tasks_different_readers
#print axioms Unified86.goal_no_sink
#print axioms Unified86.goal_not_live
#print axioms Unified86.within_iff
#print axioms Unified86.path_decoder_iff
#print axioms Unified86.sum_zero
#print axioms Unified86.walks_zero
#print axioms Unified86.deadline_counts
#print axioms Unified86.joint_counts
