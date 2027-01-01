import Std

/-!
Round 85. Binary Kraft from actual lists of bits. Two linear inequalities
bound every degree profile at once, given an integer table of local area
bounds. No geometric or analytic facts are encoded as axioms.
-/
namespace Prefix85

abbrev Word := List Bool
abbrev Code := List Word
def Apart (a b : Word) : Prop := ¬ a <+: b ∧ ¬ b <+: a
def PrefixCode (c : Code) : Prop := c.Pairwise Apart

def peel (b : Bool) : Word → Option Word
  | [] => none
  | a :: x => if a = b then some x else none

def child (b : Bool) (c : Code) : Code := c.filterMap (peel b)
def slots (n : Nat) (w : Word) := 2^(n-w.length)
def used (n : Nat) (c : Code) : Nat := (c.map (slots n)).sum

theorem peel_eq (b : Bool) (w u : Word) : peel b w = some u ↔ w = b :: u := by
  cases w with
  | nil => simp [peel]
  | cons d t =>
    by_cases h : d = b <;> simp [peel,h]

theorem child_free (c : Code) (b : Bool) (hc : PrefixCode c) :
    PrefixCode (child b c) := by
  apply List.Pairwise.filterMap (peel b) _ hc
  intro a a' h v hv v' hv'
  rw [(peel_eq _ _ _).mp hv, (peel_eq _ _ _).mp hv'] at h
  simpa only [Apart,List.prefix_cons_inj] using h

theorem child_bound (c : Code) (b : Bool) (n : Nat)
    (hl : ∀ w ∈ c, w.length ≤ n+1) :
    ∀ u ∈ child b c, u.length ≤ n := by
  intro u hu
  obtain ⟨w,hw,eq⟩ := List.mem_filterMap.mp hu
  rw [(peel_eq _ _ _).mp eq] at hw
  simpa using hl _ hw

theorem empty_only (c : Code) (hc : PrefixCode c) (he : [] ∈ c) :
    c = [[]] := by
  cases c with
  | nil => contradiction
  | cons a c =>
    have h := (List.pairwise_cons.mp hc).1
    rcases List.mem_cons.mp he with eq | mem
    · subst a
      cases c with
      | nil => rfl
      | cons b t => exact False.elim ((h b (by simp)).1 List.nil_prefix)
    · exact False.elim ((h [] mem).2 List.nil_prefix)

theorem split (n : Nat) (c : Code) (hne : [] ∉ c) :
    used (n+1) c = used n (child false c) + used n (child true c) := by
  induction c with
  | nil => rfl
  | cons w c ih =>
    have h := ih (fun h => hne (List.mem_cons_of_mem _ h))
    cases w with
    | nil => exact False.elim (hne (by simp))
    | cons b w =>
      unfold used child at *
      cases b <;> simp [peel,slots] at h ⊢ <;> omega

theorem kraft (n : Nat) (c : Code) (hc : PrefixCode c)
    (hl : ∀ w ∈ c, w.length ≤ n) : used n c ≤ 2^n := by
  induction n generalizing c with
  | zero =>
    by_cases he : [] ∈ c
    · rw [empty_only c hc he]
      decide
    cases c with
    | nil => decide
    | cons w c =>
      have hw := hl w (by simp)
      simp at hw
      exact False.elim (he (by simp [hw]))
  | succ n ih =>
    by_cases he : [] ∈ c
    · rw [empty_only c hc he]
      simp [used, slots]
    rw [split n c he, Nat.pow_succ]
    have hf := ih _ (child_free c false hc) (child_bound c false n hl)
    have ht := ih _ (child_free c true hc) (child_bound c true n hl)
    omega

theorem length_bound (n : Nat) (c : Code) : c.length ≤ used n c := by
  induction c with
  | nil => simp
  | cons w c ih =>
    have h : 0 < slots n w := Nat.two_pow_pos _
    simp only [used,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

theorem exhaust (n : Nat) (c sub : Code) (hc : PrefixCode c)
    (hl : ∀ w ∈ c, w.length ≤ n) (hs : sub.Sublist c)
    (full : used n sub = 2^n) : sub = c := by
  have upper := kraft n c hc hl
  have h : used n sub + c.length ≤ used n c + sub.length := by
    clear full upper hc hl
    induction hs with
    | slnil => simp
    | cons w t ih =>
      have h : 0 < slots n w := Nat.two_pow_pos _
      simp only [used,List.length_cons,List.map_cons,List.sum_cons] at *
      omega
    | cons_cons w t ih =>
      simp only [used,List.length_cons,List.map_cons,List.sum_cons] at *
      omega
  exact hs.eq_of_length_le (by omega)

/-- Upper bounds in units of 1/100000 steradian, indexed by degree.
Only the entries at degrees 3 through 31 have geometric content. -/
def row : Nat → List Nat
  | 1 => [0, 0, 0, 106547, 148491, 167214, 177096, 182942, 186690, 189237, 191048, 192382, 193393, 194178, 194799, 195299, 195708, 196047, 196330, 196570, 196774, 196950, 197103, 197236, 197352, 197455, 197546, 197627, 197700, 197765, 197824, 197877]
  | 2 => [0, 0, 0, 86870, 123245, 140002, 148981, 154339, 157791, 160145, 161822, 163060, 163999, 164729, 165307, 165773, 166154, 166469, 166734, 166957, 167148, 167312, 167454, 167578, 167687, 167783, 167868, 167944, 168012, 168073, 168127, 168177]
  | 3 => [0, 0, 0, 66126, 95625, 109695, 117369, 121993, 124990, 127042, 128509, 129593, 130417, 131058, 131566, 131976, 132312, 132590, 132822, 133019, 133188, 133332, 133458, 133567, 133663, 133748, 133823, 133890, 133950, 134004, 134052, 134096]
  | 4 => [0, 0, 0, 44284, 65362, 75809, 81623, 85169, 87484, 89077, 90219, 91065, 91710, 92212, 92610, 92932, 93196, 93414, 93597, 93752, 93884, 93998, 94097, 94183, 94259, 94326, 94385, 94438, 94485, 94527, 94565, 94600]
  | 5 => [0, 0, 0, 21339, 32189, 37799, 40995, 42972, 44274, 45175, 45825, 46307, 46675, 46963, 47191, 47376, 47527, 47653, 47758, 47847, 47924, 47989, 48046, 48096, 48139, 48178, 48212, 48242, 48270, 48294, 48316, 48336]
  | _ => []

def bound (d k : Nat) : Nat := (row d)[k]?.getD 0

def check (d k : Nat) : Bool :=
  decide (bound d k + 19200 + (if d < 4 then 45000 else 0) ≤
      41000 * 2^(5-d) + 3200*k ∧
    bound d k + 33600 + (if d = 4 then 5170 else 0) ≤
      43400 * 2^(5-d) + 5600*k)

set_option maxRecDepth 8192 in
theorem dual_table :
    (List.range 6).all (fun d => (List.range 32).all (check d)) = true := by
  decide +kernel

theorem dual_row (d k : Nat) (hd : d ≤ 5) (hk : k ≤ 31) :
    bound d k + 19200 + (if d < 4 then 45000 else 0) ≤
      41000 * 2^(5-d) + 3200*k ∧
    bound d k + 33600 + (if d = 4 then 5170 else 0) ≤
      43400 * 2^(5-d) + 5600*k := by
  have h := List.all_eq_true.mp dual_table d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))

def below (c : Code) := c.countP (fun w => decide (w.length < 4))
def num (c : Code) (d : Nat) := c.countP (fun w => decide (w.length = d))
def edges (c : Code) (k : Word → Nat) := (c.map k).sum
def area (c : Code) (k : Word → Nat) := (c.map (fun w => bound w.length (k w))).sum

theorem dual_total (c : Code) (k : Word → Nat)
    (hl : ∀ w ∈ c, w.length ≤ 5) (hk : ∀ w ∈ c, k w ≤ 31) :
    area c k + 19200 * c.length + 45000 * below c ≤
      41000 * used 5 c + 3200 * edges c k ∧
    area c k + 33600 * c.length + 5170 * num c 4 ≤
      43400 * used 5 c + 5600 * edges c k := by
  induction c with
  | nil => simp [area,edges,used,below,num]
  | cons w c ih =>
    have ⟨x,y⟩ := ih (fun a h => hl _ (by simp [h])) (fun a h => hk _ (by simp [h]))
    have ⟨a,b⟩ := dual_row w.length (k w) (hl _ (by simp)) (hk _ (by simp))
    simp only [area,below,edges,num,used,slots,List.countP_cons,List.length_cons,List.map_cons,
      List.sum_cons, decide_eq_true_eq] at *
    by_cases ht : w.length < 4 <;> by_cases hf : w.length = 4 <;> simp only [ht,hf, if_true, if_false, Nat.lt_irrefl] at a b ⊢ <;> omega

/-- Integer consequences of the active cells. Degree means number of sides.
The surface hypothesis uses the upward area table; no exact cell areas are needed. -/
structure Cells (c : Code) (k : Word → Nat) : Prop where
  cap : ∀ w ∈ c, k w + 1 ≤ c.length
  euler : edges c k + 12 ≤ 6 * c.length
  surface : 1256637 < area c k

theorem dual_screen (c : Code) (k : Word → Nat)
    (hc : PrefixCode c) (hl : ∀ w ∈ c, w.length ≤ 5) (geom : Cells c k) :
    used 5 c = 32 ∧ below c = 0 ∧ num c 4 ≤ 12 := by
  have hu : used 5 c ≤ 32 := kraft 5 c hc hl
  have hn := length_bound 5 c
  have hk : ∀ w ∈ c, k w ≤ 31 := by
    intro w hw
    have := geom.cap w hw
    omega
  have ⟨x,y⟩ := dual_total c k hl hk
  have := geom.surface
  have := geom.euler
  omega

theorem count_mixed (c : Code) (h : ∀ w ∈ c, w.length = 4 ∨ w.length = 5) :
    2 * num c 4 + num c 5 = used 5 c := by
  induction c with
  | nil => rfl
  | cons w c ih =>
    have hp := ih (fun a ha => h _ (List.mem_cons_of_mem _ ha))
    simp only [num,used,List.countP_cons,List.map_cons,List.sum_cons] at hp ⊢
    rcases h w (by simp) with hw|hw <;> simp [slots,hw] <;> omega

structure Profile (c : Code) : Prop where
  depths : ∀ w ∈ c, w.length = 4 ∨ w.length = 5
  full : 2 * num c 4 + num c 5 = 32
  max : num c 4 ≤ 12

theorem active_forces_all (c active : Code) (k : Word → Nat)
    (hc : PrefixCode c) (hl : ∀ w ∈ c, w.length ≤ 5)
    (sub : active.Sublist c) (geom : Cells active k) :
    active = c ∧ Profile c := by
  have ha : PrefixCode active := List.Pairwise.sublist sub hc
  have la : ∀ w ∈ active, w.length ≤ 5 := fun w hw => hl _ (sub.subset hw)
  obtain ⟨hu, hb, hm⟩ := dual_screen active k ha la geom
  have he : active = c := exhaust 5 c active hc hl sub hu
  subst active
  have hd : ∀ w ∈ c, w.length = 4 ∨ w.length = 5 := by
    intro w hw
    have hn := List.countP_eq_zero.mp hb w hw
    simp only [decide_eq_true_eq] at hn
    have := hl w hw
    omega
  exact ⟨rfl, hd, (count_mixed c hd).trans hu, hm⟩

theorem scale (c : Code) (h n : Nat) (hl : ∀ w ∈ c, w.length ≤ h) :
    used (h+n) c = used h c * 2^n := by
  induction c with
  | nil => simp [used]
  | cons w c ih =>
    have hx := ih (fun a ha => hl _ (List.mem_cons_of_mem _ ha))
    have hn := hl w (by simp)
    have hw : slots (h+n) w = slots h w * 2^n := by
      unfold slots
      rw [show h+n-w.length = h-w.length+n by omega, Nat.pow_add]
    simp only [used, List.map_cons,List.sum_cons] at hx ⊢
    rw [hx, hw, Nat.add_mul]

theorem filled_has_no_extra_words (c sub : Code) (hc : PrefixCode c)
    (hs : sub.Sublist c) (hl : ∀ w ∈ sub, w.length ≤ 5) (hu : used 5 sub = 32) :
    sub = c := by
  let n := (c.map List.length).sum
  have hn : ∀ w ∈ c, w.length ≤ n := by
    unfold n
    clear hs hu hl hc
    induction c with
    | nil => simp
    | cons a c ih =>
      intro v hv
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hv with rfl|h
      · omega
      · have := ih v h
        omega
  apply exhaust (5+n) c sub hc (fun w hw => Nat.le_add_left_of_le (hn w hw)) hs
  rw [scale sub 5 n hl, hu,Nat.pow_add]

section Timing
open Lean Grind

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
variable {X : Type}

/-- The threshold is a function of bit count and time per bit.
An impossible request may be represented by any threshold above 1. -/
def Covers (c : Code) (p : X → Word → K) (q : Nat → K → K) (t : K) : Prop :=
  ∀ x, ∃ w ∈ c, q w.length t ≤ p x w

/-- A single positive expansion works for the entire sphere. -/
def Larger (c : Code) (p : X → Word → K) (q : Nat → K → K) (s : K) : Prop :=
  ∃ δ : K, 0 < δ ∧ ∀ x, ∃ w ∈ c, (1 + δ) * q w.length s ≤ p x w

structure Timing (q : Nat → K → K) (s deadline : K) : Prop where
  positive : 0 < s
  window : deadline < 6*s
  blocked : ∀ d t, s < t → 6 ≤ d → deadline < 6*t → 1 < q d t
  monotone : ∀ d u t, s ≤ u → u ≤ t → q d u ≤ q d t
  range : ∀ d, d = 4 ∨ d = 5 → 0 < q d s ∧ q d s ≤ 1
  strict : ∀ d t, d = 4 ∨ d = 5 → s < t → q d s < q d t
  nearby : ∀ d, d = 4 ∨ d = 5 → ∀ ε : K, 0 < ε → ∃ t, s < t ∧ q d t ≤ q d s + ε

theorem active_cut (c : Code) (p : X → Word → K) (q : Nat → K → K) (s deadline t : K)
    (tm : Timing q s deadline) (unit : ∀ x w, p x w ≤ 1) (later : s < t)
    (ok : Covers c p q t) :
    ∃ sub : Code, sub.Sublist c ∧ (∀ w ∈ sub, w.length ≤ 5) ∧ Covers sub p q s := by
  refine ⟨c.filter (fun w => decide (w.length ≤ 5)), List.filter_sublist, ?_, ?_⟩
  · intro w hw
    exact of_decide_eq_true (List.mem_filter.mp hw).2
  · intro x
    obtain ⟨w,hw,hit⟩ := ok x
    have h6 : deadline < 6*t := by have := tm.window; grind
    have h5 : w.length ≤ 5 := by
      by_cases hn : 6 ≤ w.length
      · have := tm.blocked _ _ later hn h6
        exact False.elim (Std.not_lt_of_ge (Std.le_trans hit (unit x w)) this)
      · omega
    refine ⟨w, List.mem_filter.mpr ⟨hw,decide_eq_true h5⟩, ?_⟩
    exact Std.le_trans (tm.monotone _ _ _ (Std.le_refl _) (Std.le_of_lt later)) hit

/-- The analytic input is only required at s. Geometry may discard redundant
words when it constructs the normal cells. -/
structure Geometry (c : Code) (p : X → Word → K) (q : Nat → K → K) (s : K) : Prop where
  cells : ∀ sub : Code, sub.Sublist c → (∀ w ∈ sub, w.length ≤ 5) → Covers sub p q s →
    ∃ a : Code, a.Sublist sub ∧ ∃ k, Cells a k
  fixed : (∀ w ∈ c, w.length = 5) → ¬ Larger c p q s
  single : Profile c → num c 4 = 1 → ¬ Covers c p q s

theorem necessary_profile (c : Code) (p : X → Word → K) (q : Nat → K → K) (s deadline t : K)
    (tm : Timing q s deadline) (unit : ∀ x w, p x w ≤ 1) (later : s < t)
    (ok : Covers c p q t) (hc : PrefixCode c) (g : Geometry c p q s) :
    Profile c ∧ Covers c p q s := by
  obtain ⟨sub,hs,hl,base⟩ := active_cut c p q s deadline t tm unit later ok
  obtain ⟨a,ha,k,hk⟩ := g.cells sub hs hl base
  obtain ⟨eq,hp⟩ := active_forces_all sub a k (List.Pairwise.sublist hs hc) hl ha hk
  have hu : used 5 sub = 32 := (count_mixed sub hp.depths).symm.trans hp.full
  rw [filled_has_no_extra_words c sub hc hs hl hu] at hp base
  exact ⟨hp,base⟩

theorem strict_expansion (c : Code) (p : X → Word → K) (q : Nat → K → K) (s deadline t : K)
    (tm : Timing q s deadline) (later : s < t) (ok : Covers c p q t)
    (hp : Profile c) : Larger c p q s := by
  have h4 := tm.strict 4 t (Or.inl rfl) later
  have h5 := tm.strict 5 t (Or.inr rfl) later
  have common : ∃ δ : K, 0 < δ ∧ q 4 s + δ ≤ q 4 t ∧ q 5 s + δ ≤ q 5 t := by
    rcases Std.le_total (a := q 4 t - q 4 s) (b := q 5 t - q 5 s) with h|h
    · exact ⟨q 4 t - q 4 s, by grind⟩
    · exact ⟨q 5 t - q 5 s, by grind⟩
  obtain ⟨δ,positive,u,v⟩ := common
  refine ⟨δ,positive,?_⟩
  intro x
  obtain ⟨w,hw,hit⟩ := ok x
  refine ⟨w,hw,Std.le_trans ?_ hit⟩
  have wd := hp.depths w hw
  have margin : q w.length s + δ ≤ q w.length t := by
    rcases wd with h|h <;> rw [h] <;> assumption
  have := OrderedRing.mul_le_mul_of_nonneg_left (tm.range _ wd).2 (Std.le_of_lt positive)
  grind

theorem expansion_suffices (c : Code) (p : X → Word → K) (q : Nat → K → K) (s deadline : K)
    (tm : Timing q s deadline) (hp : Profile c) (large : Larger c p q s) :
    ∃ t, s < t ∧ Covers c p q t := by
  obtain ⟨δ,good,cover⟩ := large
  have step : ∀ d, d = 4 ∨ d = 5 → ∃ t, s < t ∧ q d t ≤ (1+δ)*q d s := by
    intro d hd
    have pos := OrderedRing.mul_pos good (tm.range d hd).1
    obtain ⟨t,hte,qual⟩ := tm.nearby d hd _ pos
    exact ⟨t,hte, by grind⟩
  obtain ⟨t4,h4,k4⟩ := step 4 (Or.inl rfl)
  obtain ⟨t5,h5,k5⟩ := step 5 (Or.inr rfl)
  have common : ∃ t, s < t ∧ t ≤ t4 ∧ t ≤ t5 := by
    rcases Std.le_total (a := t4) (b := t5) with h|h
    · exact ⟨t4,h4,Std.le_refl _,h⟩
    · exact ⟨t5,h5,h,Std.le_refl _⟩
  obtain ⟨t,ht,h4',h5'⟩ := common
  refine ⟨t,ht,?_⟩
  intro x
  obtain ⟨w,hw,hit⟩ := cover x
  refine ⟨w,hw,Std.le_trans ?_ hit⟩
  rcases hp.depths w hw with hd|hd
  · rw [hd]
    exact Std.le_trans (tm.monotone _ _ _ (Std.le_of_lt ht) h4') k4
  · rw [hd]
    exact Std.le_trans (tm.monotone _ _ _ (Std.le_of_lt ht) h5') k5

/-- Precise reduction. Used and unused words may initially be arbitrarily long.
Static solvability at equality is not sufficient; a positive margin is needed. -/
theorem breakthrough_iff (c : Code) (p : X → Word → K) (q : Nat → K → K) (s deadline : K)
    (hc : PrefixCode c) (tm : Timing q s deadline)
    (unit : ∀ x w, p x w ≤ 1) (g : Geometry c p q s) :
    (∃ t, s < t ∧ Covers c p q t) ↔
    Profile c ∧ 2 ≤ num c 4 ∧ Larger c p q s := by
  constructor
  · rintro ⟨t,later,ok⟩
    obtain ⟨hp,base⟩ := necessary_profile c p q s deadline t tm unit later ok hc g
    have big := strict_expansion c p q s deadline t tm later ok hp
    refine ⟨hp, ?_,big⟩
    have hz : num c 4 ≠ 0 := by
      intro hz
      apply g.fixed _ big
      intro w hw
      have hn := List.countP_eq_zero.mp hz w hw
      simp only [decide_eq_true_eq] at hn
      exact (hp.depths w hw).resolve_left hn
    have ho : num c 4 ≠ 1 := fun ho => g.single hp ho base
    omega
  · rintro ⟨hp,_,big⟩
    exact expansion_suffices c p q s deadline tm hp big

/-- The four geometric exclusions are explicit external inputs. -/
theorem remaining_iff (c : Code) (p : X → Word → K) (q : Nat → K → K) (s deadline : K)
    (hc : PrefixCode c) (tm : Timing q s deadline)
    (unit : ∀ x w, p x w ≤ 1) (g : Geometry c p q s)
    (excluded : Profile c → Covers c p q s →
      num c 4 ≠ 2 ∧ num c 4 ≠ 3 ∧ num c 4 ≠ 11 ∧ num c 4 ≠ 12) :
    (∃ t, s < t ∧ Covers c p q t) ↔
    Profile c ∧ 4 ≤ num c 4 ∧ num c 4 ≤ 10 ∧ Larger c p q s := by
  constructor
  · intro ok
    obtain ⟨hp,lo,big⟩ := (breakthrough_iff c p q s deadline hc tm unit g).mp ok
    obtain ⟨t,later,cover⟩ := ok
    have h := (necessary_profile c p q s deadline t tm unit later cover hc g).2
    have := excluded hp h
    have := hp.max
    exact ⟨hp, by omega, by omega, big⟩
  · rintro ⟨hp,_,_,big⟩
    exact expansion_suffices c p q s deadline tm hp big

def val (xs : List K) : K := xs.foldr (· + ·) 0

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem regroup {xs ys : List K} (h : xs.Perm ys) : val xs = val ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [val, List.foldr_cons] at *; rw [ih]
  | swap => simp only [val, List.foldr_cons]; grind
  | trans _ _ i j => exact i.trans j

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shared (coeff dot : X → K) (es : List X) :
    val (es.flatMap fun e => [coeff e * dot e, -coeff e * dot e]) = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      val, List.foldr_cons] at *; grind

/-- The same dot product occurs twice. Regrouping by faces is a permutation. -/
theorem face_sum (area cap : X → K) (fees : X → List K) (fs : List X)
    (localCap : ∀ f, area f ≤ cap f + val (fees f)) :
    val (fs.map area) ≤ val (fs.map cap) + val (fs.flatMap fees) := by
  induction fs with
  | nil => simp [val]; grind
  | cons f fs ih =>
    have step (u v : List K) : val (u ++ v) = val u + val v := by
      induction u with
      | nil => simp [val]; grind
      | cons a u j => simp only [List.cons_append,val,List.foldr_cons] at *; grind
    have := localCap f
    rw [List.flatMap_cons,step]
    simp only [List.map_cons,val,List.foldr_cons] at *
    grind

theorem exclude_table {E : Type} (area cap : X → K) (fees : X → List K) (fs : List X)
    (coeff dot : E → K) (es : List E)
    (localCap : ∀ f, area f ≤ cap f + val (fees f))
    (pairs : (fs.flatMap fees).Perm
      (es.flatMap fun e => [coeff e * dot e, -coeff e * dot e]))
    (gap : val (fs.map cap) < val (fs.map area)) : False := by
  have t := face_sum area cap fees fs localCap
  rw [regroup pairs,shared] at t
  grind

/-- Test axes may be assigned to any one of their successful small caps. -/
theorem assigned_limit (groups : List (List Nat))
    (short : ∀ g ∈ groups, g.length ≤ 2) :
    groups.flatten.length ≤ 2 * groups.length := by
  induction groups with
  | nil => simp
  | cons g gs ih =>
    have hg := short g (by simp)
    have ht := ih (fun h m => short h (by simp [m]))
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

theorem test_axes (groups : List (List Nat)) (available : groups.length ≤ 13)
    (short : ∀ g ∈ groups, g.length ≤ 2)
    (full : groups.flatten.length = 28) : False := by
  have h := assigned_limit groups short
  omega

/-- The projection of the weighted sum cannot fit inside its norm bound. -/
theorem triple_obstruction (s x y z norm : K)
    (px : s ≤ x) (py : s ≤ y) (pz : s ≤ z) (pos : 0 < s)
    (projection : 5*x + 5*y + 8*z ≤ norm)
    (small : norm * norm < (18*s)*(18*s)) : False := by
  have lower : 18*s ≤ norm := by grind
  have p : 0 ≤ 18*s := by grind
  have l := OrderedRing.mul_le_mul_of_nonneg_left lower p
  have r := OrderedRing.mul_le_mul_of_nonneg_right lower (Std.le_trans p lower)
  grind

end Timing

instance (a b : Word) : Decidable (Apart a b) := by unfold Apart; infer_instance
instance (c : Code) : Decidable (PrefixCode c) := by unfold PrefixCode; infer_instance

def tree : Nat → Code
  | 0 => [[]]
  | n+1 => (tree n).map (false :: ·) ++ (tree n).map (true :: ·)

def mixed (m : Nat) : Code :=
  ((tree 4).take m) ++ ((tree 4).drop m).flatMap (fun w => [w ++ [false], w ++ [true]])

def codeCheck (m : Nat) : Bool :=
  let c := mixed m
  decide (PrefixCode c ∧ num c 4 = m ∧ num c 5 + 2*m = 32 ∧
    ∀ w ∈ c, w.length = 4 ∨ w.length = 5)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem code_tests : (List.range 13).all codeCheck = true := by
  decide +kernel

/-- The canonical labels 0,...,m-1 (four bits), 2m,...,31 (five bits). -/
theorem all_lengths_attained (m : Nat) (hm : m ≤ 12) :
    PrefixCode (mixed m) ∧ num (mixed m) 4 = m ∧ num (mixed m) 5 + 2*m = 32 ∧
      ∀ w ∈ mixed m, w.length = 4 ∨ w.length = 5 := by
  have h := List.all_eq_true.mp code_tests m (List.mem_range.mpr (by omega))
  unfold codeCheck at h
  exact of_decide_eq_true h

end Prefix85

#print axioms Prefix85.peel_eq
#print axioms Prefix85.child_free
#print axioms Prefix85.child_bound
#print axioms Prefix85.empty_only
#print axioms Prefix85.split
#print axioms Prefix85.kraft
#print axioms Prefix85.length_bound
#print axioms Prefix85.exhaust
#print axioms Prefix85.dual_table
#print axioms Prefix85.dual_row
#print axioms Prefix85.dual_total
#print axioms Prefix85.dual_screen
#print axioms Prefix85.count_mixed
#print axioms Prefix85.active_forces_all
#print axioms Prefix85.scale
#print axioms Prefix85.filled_has_no_extra_words
#print axioms Prefix85.active_cut
#print axioms Prefix85.necessary_profile
#print axioms Prefix85.strict_expansion
#print axioms Prefix85.expansion_suffices
#print axioms Prefix85.breakthrough_iff
#print axioms Prefix85.remaining_iff
#print axioms Prefix85.regroup
#print axioms Prefix85.shared
#print axioms Prefix85.face_sum
#print axioms Prefix85.exclude_table
#print axioms Prefix85.assigned_limit
#print axioms Prefix85.test_axes
#print axioms Prefix85.triple_obstruction
#print axioms Prefix85.code_tests
#print axioms Prefix85.all_lengths_attained
