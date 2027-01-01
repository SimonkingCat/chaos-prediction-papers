import Std

/-! Integer polynomial identities after clearing denominators.
The specialization to Newtonian derivatives and all estimates over the reals
are in Tidal.md. -/
namespace Tidal

/-- U = |x|³ r⁷ D₂', V = |x|³ r⁹ D₃', R = r².
    Parameters a = μ₂ p r⁷, b = μ₃ |x|³, z = x·b_velocity. -/
def quad (a b R s c q z : Int) :=
  -6*a + b*(6*c*R*z + 3*s*q*R - 15*c*c*q)

def oct (a b R s c q z : Int) :=
  -24*a*R + b*((45*c*c*R - 9*s*R*R)*z - 105*c*c*c*q + 45*s*c*q*R)

def radial (a b R s c q : Int) :=
  a*(48*R - 90*c) - 15*b*c*q*(3*s*R + c*c)

theorem eliminate (a b R s c q z : Int) :
    15*c*quad a b R s c q z - 2*oct a b R s c q z =
    18*b*s*R*R*z + radial a b R s c q := by
  unfold quad oct radial
  grind

theorem quadBlind (a b R s q z z' : Int) :
    quad a b R s 0 q z = quad a b R s 0 q z' := by
  simp [quad]

theorem gain (b s R : Int) (hb : 0 < b) (hs : 0 < s) (hr : 0 < R) :
    0 < 18*b*s*R*R :=
  Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) hb) hs) hr) hr

theorem injective (a b R s c q z z' : Int)
    (hb : 0 < b) (hs : 0 < s) (hr : 0 < R)
    (h : 15*c*quad a b R s c q z - 2*oct a b R s c q z =
         15*c*quad a b R s c q z' - 2*oct a b R s c q z') :
    z = z' := by
  rw [eliminate, eliminate] at h
  have hp := gain b s R hb hs hr
  have hn : 18*b*s*R*R ≠ 0 := by omega
  exact Int.eq_of_mul_eq_mul_left hn (by omega)

/-- Two real closed error intervals overlap iff their widths cover the gap.
Here we certify the doubled integer midpoint construction in scaled units. -/
theorem commonRead (x y e : Int) (hxy : x ≤ y) (he : 0 ≤ e) :
    (∃ u : Int, 2*(x-e) ≤ u ∧ u ≤ 2*(x+e) ∧
                2*(y-e) ≤ u ∧ u ≤ 2*(y+e)) ↔ y-x ≤ 2*e := by
  constructor
  · rintro ⟨u,h₁,h₂,h₃,h₄⟩
    omega
  · intro h
    exact ⟨x+y, by omega, by omega, by omega, by omega⟩

#print axioms eliminate
#print axioms quadBlind
#print axioms gain
#print axioms injective
#print axioms commonRead

end Tidal
