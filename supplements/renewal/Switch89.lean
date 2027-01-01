import Std
/-! A fresh last display can be arbitrary on both branches. -/
namespace Switch89

variable {X M : Type} {n w : Nat}

def Full (n : Nat) (p : X → Bool) (ask : M → X → Nat)
    (out : M → X → Bool) :=
  ∀ m, (∀ x, out m x = p x) → ∀ x, n ≤ ask m x

/-- A label occupied by the fresh branch blocks the other branch with two labels. -/
theorem collision (p : X → Bool) (ask : Bool → X → Nat) (out : Bool → X → Bool)
    (hard : Full n p ask out) (a : Bool) (old : X → Bool)
    (active : ∀ x, out a x = p x) (right : ∀ x, out (old x) x = p x) (z : X) :
    ∃ x, n ≤ ask (old x) x := by
  by_cases h : ∃ x, old x = a
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,by rw [hx]; exact hard a active x⟩
  · have same : ∀ x, old x = !a := by
      intro x
      have ne : old x ≠ a := fun e => h ⟨x,e⟩
      cases a <;> cases e : old x <;> simp_all
    have allx : ∀ x, out (!a) x = p x := by
      intro x
      rw [← same x]
      exact right x
    exact ⟨z,by rw [same]; exact hard _ allx z⟩

theorem one_bit (p : X → Bool) (z : X) (old : X → Bool)
    (m a : Bool) (first : Nat) (lo : n ≤ first)
    (read1 read2 : Bool → X → Nat) (out1 out2 : Bool → X → Bool)
    (h1 : Full n p read1 out1) (h2 : Full n p read2 out2)
    (now : ∀ x, out1 m x = p x)
    (fresh : ∀ x, out2 a x = p x) (rep : ∀ x, out2 (old x) x = p x) :
    ∃ x, 3*n ≤ first + read1 m x + read2 (old x) x := by
  obtain ⟨x,h⟩ := collision p read2 out2 h2 a old fresh rep z
  have hn := h1 m now x
  exact ⟨x,by omega⟩

inductive Label where
  | a | b0 | b1
open Label

def put (b : Bool) : Label := if b then b1 else b0

def middle (m : Label) (q : Bool) : Bool × Label :=
  match m with
  | a => (false,a)
  | _ => (q,put q)

def last (m : Label) (q : Bool) : Bool :=
  match m with
  | a => q
  | b0 => false
  | b1 => true

theorem three_labels (p q : Bool) :
    let first := if p then b0 else a
    let s := middle first (if p then q else p)
    s.1 = (if p then q else p) ∧ last s.2 q = q := by
  cases p <;> cases q <;> decide

theorem adaptive_cost (n w : Nat) :
    min (3*n) (2*n+w) = 2*n + min n w := by omega

theorem fixed_cost (n w : Nat) :
    min (3*n) (min (3*n+w) (2*n+2*w)) = 2*n + min n (2*w) := by omega

theorem strict (h : 0 < w) (lt : w < n) :
    2*n + min n w < 2*n + min n (2*w) := by omega

end Switch89
#print axioms Switch89.collision
#print axioms Switch89.one_bit
#print axioms Switch89.three_labels
#print axioms Switch89.adaptive_cost
#print axioms Switch89.fixed_cost
#print axioms Switch89.strict
