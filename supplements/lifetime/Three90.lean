import Std

/-! Local certificates for the three-bit depth-two theorem. -/
namespace Three90

-- Eight times the inner product in the rank-five single intersection case.
theorem thirdBound (x y : Nat) (hx : x ≤ 3) (hy : x + y ≤ 4)
    (hz : x = 3 → y = 0) : 2*x + y ≤ 6 := by omega

-- Simplex has 5/16 of the mass. A nonzero external linear term costs 1/32.
theorem simplexGap (n a loss : Nat) (ha : 9*n < 32*a)
    (hl : n ≤ 32*loss) (ht : 16*(a+loss) ≤ 5*n) : False := by omega

theorem firstSlice (n a b : Nat) (ha : 3*n < 16*a)
    (hb : 3*a ≤ 4*b) : 9*n < 64*b := by omega

theorem fiveDimensional (a b : Nat) (ha : 6 < a)
    (hb : 3*a ≤ 4*b) (hs : b ≤ 5) : False := by omega

theorem biasBound (n a b : Nat) (ha : n ≤ 8*a)
    (hb : 32*b ≤ 3*n) : 4*b ≤ 3*a := by omega

-- Signed sums instead of normalized biases.
theorem saturated (n p q r s : Int) (hp : 2*p ≤ n) (hq : 2*q ≤ n)
    (hr : 2*r ≤ n) (hs : 2*s ≤ n) (h : p+q+r+s = 2*n) :
    2*p = n ∧ 2*q = n ∧ 2*r = n ∧ 2*s = n := by omega

theorem secondSlice (n a b c : Nat) (ha : n ≤ 8*a)
    (hb : 3*a = 4*b) (hc : 3*b < 4*c) : 9*n < 128*c := by omega

theorem productBias (a b c : Int) (hb : 3*a = 4*b)
    (hc : 3*b < 4*c) : a < 4*(4*c-2*a) := by omega

theorem overlap (a b c : Nat) (ha : 0 < a) (hb : 3*a = 4*b)
    (hc : c+a = 2*b) : 4*c < 3*b := by omega

theorem fourMoments (n n0 n1 n2 n3 n4 : Nat)
    (h0 : n0+n1+n2+n3+n4 = n)
    (h1 : n1+2*n2+3*n3+4*n4 = 2*n)
    (h2 : 2*n2+6*n3+12*n4 = 3*n) : 6*n4 ≤ n := by omega

theorem fourImpossible (n a b k : Nat) (hn : 0 < n)
    (ha : n ≤ 8*a) (hb : 3*a = 4*b) (hk : b ≤ k)
    (hm : 12*k ≤ n) : False := by omega

def unitOrZero (c : Nat) : Prop := c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 4

theorem complementary (c : Fin 8) :
    unitOrZero c.val ∨ unitOrZero (7-c.val) := by
  unfold unitOrZero
  omega

theorem tenInputs (n : Nat) (h : 4 ≤ (n-2)/2) : 10 ≤ n := by omega

-- A three-bit color can be corrected with at most two units, except 111.
theorem smallColors (c : Fin 8) :
    c.val = 7 ∨ ∃ a b : Fin 8, (a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 4) ∧
      (b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 4) ∧ a.val ^^^ b.val = c.val := by
  revert c
  decide +kernel

-- For each request use the same columns add q0 (q i). Here u is a linear row.
theorem zeroPath {V I : Type} (add : V → V → V) (u : V → Bool)
    (hu : ∀ x y, u (add x y) = (u x ^^ u y))
    (q0 : V) (q : I → V) (f read : I → Bool)
    (stable : ∀ i, read i = false → (u (q i) ^^ f i) = u q0) :
    ∀ i, read i = false → (u (add q0 (q i)) ^^ f i) = false := by
  intro i h
  rw [hu, Bool.xor_assoc, stable i h, Bool.xor_self]

end Three90

#print axioms Three90.thirdBound
#print axioms Three90.simplexGap
#print axioms Three90.firstSlice
#print axioms Three90.fiveDimensional
#print axioms Three90.biasBound
#print axioms Three90.saturated
#print axioms Three90.secondSlice
#print axioms Three90.productBias
#print axioms Three90.overlap
#print axioms Three90.fourMoments
#print axioms Three90.fourImpossible
#print axioms Three90.complementary
#print axioms Three90.tenInputs
#print axioms Three90.smallColors
#print axioms Three90.zeroPath
