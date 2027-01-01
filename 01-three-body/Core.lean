import Std

namespace ThreeBodyAudit
variable {R : Type} [Lean.Grind.CommRing R]

/-- Matrix entries of det(S) (C - Q S⁻¹ Q) for S=[a b;b c],
    Q=[p q;q r], B=Q+wJ, J=[0 -1;1 0], C=BᵀS⁻¹B. -/
def d11 (a b c p q w : R) : R :=
  (c*p*p - 2*b*p*(q+w) + a*(q+w)^2) - (c*p*p - 2*b*p*q + a*q^2)
def d12 (a b c p q r w : R) : R :=
  c*p*(q-w) - b*p*r - b*(q+w)*(q-w) + a*(q+w)*r -
  (c*p*q - b*p*r - b*q*q + a*q*r)
def d22 (a b c q r w : R) : R :=
  c*(q-w)^2 - 2*b*(q-w)*r + a*r*r - (c*q^2 - 2*b*q*r + a*r*r)

/-- Entries of -sym(det(S)(C-QS⁻¹Q)JS), off-diagonal scaled by 2. -/
theorem schur11 (a b c p q r w : R) :
    b*d11 a b c p q w - a*d12 a b c p q r w =
    w * (2*(a*c-b^2)*p - (c*p-2*b*q+a*r)*a) := by
  unfold d11 d12
  grind
theorem schur12 (a b c p q r w : R) :
    c*d11 a b c p q w - a*d22 a b c q r w =
    2*w * (2*(a*c-b^2)*q - (c*p-2*b*q+a*r)*b) := by
  unfold d11 d22
  grind
theorem schur22 (a b c p q r w : R) :
    c*d12 a b c p q r w - b*d22 a b c q r w =
    w * (2*(a*c-b^2)*r - (c*p-2*b*q+a*r)*c) := by
  unfold d12 d22
  grind

#print axioms schur11
#print axioms schur12
#print axioms schur22
end ThreeBodyAudit
