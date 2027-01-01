import Std
namespace Response93
open Lean.Grind

-- A causal update with strict triangular dependence.
variable {V : Type}
def sweep (A : V → V) (v : V) : Nat → V
 | 0 => v
 | n+1 => A (sweep A v n)

theorem from_solution (A : V → V) (v : V) (h : A v = v) (n : Nat) :
    sweep A v n = v := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg A ih).trans h

theorem unique (A : V → V) (x y : V) (hx : A x = x) (hy : A y = y)
    (k : Nat) (forget : ∀ a b, sweep A a k = sweep A b k) : x = y := by
  exact ((from_solution A x hx k).symm.trans (forget x y)).trans
    (from_solution A y hy k)

theorem triangular {X : Type} (A : (Nat → X) → Nat → X)
    (past : ∀ x y i, (∀ j, j < i → x j = y j) → A x i = A y i)
    (x y : Nat → X) (n : Nat) :
    ∀ j, j < n → sweep A x n j = sweep A y n j := by
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    intro j hj
    exact past _ _ j (fun i hi => ih i (by omega))

variable {R : Type} [CommRing R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

variable {X : Type}
def LeastOn (f : X → R) (a : R) :=
  (∀ x, a ≤ f x) ∧ ∃ x, f x = a

theorem corrected (y g : X → R) (m r k : R)
    (eff : LeastOn (fun x => y x - (m-r) + g x) k) :
    LeastOn (fun x => y x + g x) (m-r+k) := by
  obtain ⟨h, x, eq⟩ := eff
  exact ⟨fun a => by have := h a; grind, x, by grind⟩

theorem exact_test (y g : X → R) (m r k d : R)
    (eff : LeastOn (fun x => y x - (m-r) + g x) k) :
    (∀ x, d ≤ y x + g x) ↔ d-m+r ≤ k := by
  obtain ⟨h, x, eq⟩ := corrected _ _ _ _ _ eff
  constructor
  · intro ok
    have := ok x
    grind
  · intro ok a
    have := h a
    grind

theorem sandwich (y g : X → R) (l k a b : R)
    (base : LeastOn y l)
    (eff : LeastOn (fun x => y x - l + g x) k)
    (lower : ∀ x, a ≤ g x) (upper : ∀ x, g x ≤ b) : a ≤ k ∧ k ≤ b := by
  obtain ⟨h,z,hz⟩ := base
  obtain ⟨f,x,hx⟩ := eff
  have := lower x
  have := upper z
  have := h x
  have := f z
  grind

variable {S : Type}
theorem all_dates (y g : S → X → R) (m r k d : S → R)
    (eff : ∀ s, LeastOn (fun x => y s x - (m s-r s) + g s x) (k s)) :
    (∀ s x, d s ≤ y s x + g s x) ↔ ∀ s, d s-m s+r s ≤ k s := by
  constructor
  · intro h s
    exact (exact_test _ _ _ _ _ _ (eff s)).mp (h s)
  · intro h s
    exact (exact_test _ _ _ _ _ _ (eff s)).mpr (h s)

theorem tube (z f e : R) (nonneg : 0 ≤ f) (bounded : z ≤ f + e)
    (op : 4096*e ≤ 35*z) : 4061*z ≤ 4096*f ∧ 1000*e ≤ 9*f := by
  grind

theorem projection (y f err : R)
    (lower : 999*f-1000*err ≤ 1000*y)
    (upper : y ≤ f + err) (tail : 1000*err ≤ 9*f) :
    990*f ≤ 1000*y ∧ 1000*y ≤ 1009*f := by
  grind

end Response93
#print axioms Response93.from_solution
#print axioms Response93.unique
#print axioms Response93.triangular
#print axioms Response93.corrected
#print axioms Response93.exact_test
#print axioms Response93.sandwich
#print axioms Response93.all_dates
#print axioms Response93.tube
#print axioms Response93.projection
