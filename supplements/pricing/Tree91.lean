import Std

/-! Finite local certificates for the common error argument.
    Spectra and expectations in inequalities are cleared of denominators. -/
namespace Tree91

theorem squarePos (x : Int) (h : x ≠ 0) : 0 < x*x := by
  by_cases hx : 0 < x
  · exact Int.mul_pos hx hx
  · have hn : 0 < -x := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_pos hn hn

theorem squareNonneg (x : Int) : 0 ≤ x*x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact Int.le_of_lt (squarePos x hx)

theorem pairSaturation (n a both : Nat) (hc : n ≤ 4*a)
    (hs : a ≤ both) (hd : 4*both = n) : a = both ∧ 4*a = n := by omega

theorem tripleCount (n a p q r : Nat) (ha : 4*a = n)
    (hp : 2*(a+p) = n) (hq : 2*(a+q) = n) (hr : 2*(a+r) = n) :
    a+p+q+r = n := by omega

theorem tripleProduct (a b c : Bool)
    (h : (a && b && c) || (a && !b && !c) || (!a && b && !c) || (!a && !b && c)) :
    (a == b) = c := by
  revert a b c
  decide +kernel

-- A matching, an independent triple, or an isolated point.
theorem graphCases (ab ac ad bc bd cd : Bool) :
    (ab && cd) || (ac && bd) || (ad && bc) ||
    (!ab && !ac && !bc) || (!ab && !ad && !bd) ||
    (!ac && !ad && !cd) || (!bc && !bd && !cd) ||
    (!ab && !ac && !ad) || (!ab && !bc && !bd) ||
    (!ac && !bc && !cd) || (!ad && !bd && !cd) := by
  revert ab ac ad bc bd cd
  decide +kernel

theorem triangleOverlap (p q r h : Int)
    (hs : 2*h = r+q) (hc : p ≠ 0 → r = 0 ∧ q = 0) :
    h ≠ 0 → p = 0 := by omega

theorem triangleSquare (a b c h : Int)
    (hab : a = 0 ∨ b = 0) (hac : a = 0 ∨ c = 0) (hbc : b = 0 ∨ c = 0) :
    4*h*(a+b+c) ≤ 4*(h*h)+a*a+b*b+c*c := by
  have hu : (a+b+c)*(a+b+c) = a*a+b*b+c*c := by
    rcases hab with ha | hb
    · rcases hbc with hb | hc
      · simp [ha,hb]
      · simp [ha,hc]
    · rcases hac with ha | hc
      · simp [ha,hb]
      · simp [hb,hc]
  have hs := squareNonneg (2*h-(a+b+c))
  have he : (2*h-(a+b+c))*(2*h-(a+b+c)) =
      4*(h*h)+(a+b+c)*(a+b+c)-4*h*(a+b+c) := by grind
  omega

theorem triangleGap (n inner norm energy : Int) (hn : 0 < n)
    (hi : 2*inner = 3*n) (hm : 2*norm = n) (he : energy ≤ 3*n)
    (hb : 4*inner ≤ 4*norm + energy) : False := by omega

-- The group sum forces two missing signs. Their joint negative cell is empty.
theorem missingPair (n allPlus u v : Int)
    (ha : n ≤ 4*allPlus) (hs : 8*allPlus = n + u + v)
    (hu : u < n) (hv : v < n) (hj : u+v ≤ n) :
    0 < u ∧ 0 < v ∧ u+v = n ∧ 4*allPlus = n := by omega

theorem rectangleCoeffs (a b c d : Int) (he : a+d = b+c)
    (hs : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0) ∨
          (b = 0 ∧ c = 0) ∨ (b = 0 ∧ d = 0) ∨ (c = 0 ∧ d = 0)) :
    (a = 0 ∨ d = 0 ∨ a = -d) ∧ (b = 0 ∨ c = 0 ∨ b = -c) := by omega

theorem oppositeNegative (a d : Int) (ha : a ≠ 0) (hd : d ≠ 0)
    (hs : a = 0 ∨ d = 0 ∨ a = -d) : a*d < 0 := by
  have he : a = -d := by omega
  rw [he, Int.neg_mul]
  have := squarePos d hd
  omega

theorem rectangleParts (a b c d : Int) (he : a+d = b+c)
    (had : a = 0 ∨ d = 0) (hbc : b = 0 ∨ c = 0) :
    (a = b ∧ c = 0 ∧ d = 0) ∨ (a = c ∧ b = 0 ∧ d = 0) ∨
    (b = d ∧ a = 0 ∧ c = 0) ∨ (c = d ∧ a = 0 ∧ b = 0) := by omega

theorem positiveRectangle (p q r s : Int)
    (had : p+q = r+s) (hbc : p+r = q+s) (ha : p+q ≠ 0) :
    0 < p*s+q*r := by
  have hps : p = s := by omega
  have hqr : q = r := by omega
  rw [← hps, ← hqr]
  by_cases hp : p = 0
  · have hn := squarePos q (by omega)
    simpa [hp] using hn
  · have hn := squarePos p hp
    have hm := squareNonneg q
    omega

theorem fiveValues (u : Int) (hu : u = 5 ∨ u = 1 ∨ u = -3) :
    u*u+2*u-3 = (if u = 5 then 32 else 0) := by
  rcases hu with h | h | h <;> rw [h] <;> decide

theorem fiveGap (n outside insideEnergy totalEnergy common : Int) (hn : 0 < n)
    (ha : n ≤ 4*common) (hm : 25*n ≤ 3*insideEnergy)
    (hi : insideEnergy ≤ 2*(5*n-outside))
    (ho : totalEnergy ≤ insideEnergy + 3*outside)
    (hl : 32*common ≤ totalEnergy - 3*n) : False := by omega

theorem fourValues (v : Int) (hv : v = 4 ∨ v = 0 ∨ v = -4) :
    v*v+4*v = (if v = 4 then 32 else 0) := by
  rcases hv with h | h | h <;> rw [h] <;> decide

theorem fourEqual (a b : Int) (h : (a+b)*(a+b) = 2*(a*a+b*b)) :
    a = b := by
  by_cases he : a = b
  · exact he
  · have hp := squarePos (a-b) (by omega)
    grind

theorem rankBarrier (points rank ker relations : Nat) (ha : 128 ≤ points)
    (hn : rank+ker = 130) (hr : rank+relations = points) (hk : 3 < ker) :
    rank ≤ 126 ∧ 2 ≤ relations := by omega

theorem supportUnion (a b c : Nat) (h1 : 16 ≤ a+b) (h2 : 16 ≤ b+c)
    (h3 : 16 ≤ c+a) : 24 ≤ a+b+c := by omega

theorem rankGain (r r' k k' d : Nat)
    (h : r+k = 130) (h' : r'+k' = 130) (hker : d+k' = k) :
    r' = r+d := by omega

theorem offPath (s y y' t t' : Bool) (hy : (y ^^ y') = s) (ht : t = t') :
    ((y ^^ t) ^^ (y' ^^ t')) = s := by
  revert s y y' t t'
  decide +kernel

end Tree91

#print axioms Tree91.squarePos
#print axioms Tree91.squareNonneg
#print axioms Tree91.pairSaturation
#print axioms Tree91.tripleCount
#print axioms Tree91.tripleProduct
#print axioms Tree91.graphCases
#print axioms Tree91.triangleOverlap
#print axioms Tree91.triangleSquare
#print axioms Tree91.triangleGap
#print axioms Tree91.missingPair
#print axioms Tree91.rectangleCoeffs
#print axioms Tree91.oppositeNegative
#print axioms Tree91.rectangleParts
#print axioms Tree91.positiveRectangle
#print axioms Tree91.fiveValues
#print axioms Tree91.fiveGap
#print axioms Tree91.fourValues
#print axioms Tree91.fourEqual
#print axioms Tree91.rankBarrier
#print axioms Tree91.supportUnion
#print axioms Tree91.rankGain
#print axioms Tree91.offPath
