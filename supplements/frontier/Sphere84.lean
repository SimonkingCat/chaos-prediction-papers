import Std

/-!
Round 84. A conditional upper-bound proof for the 32 point problem.
P denotes pi, l the angle penalty, b the incidence penalty, J the baseline.
All geometry, transcendental function bounds and numerical margins enter
as explicit hypotheses. The finite tables may have arbitrary index types.
-/
namespace Sphere84
open Lean Grind

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
variable {X Y : Type}

section Sums
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def total (xs : List X) (f : X → K) : K :=
  xs.foldr (fun i t => f i + t) 0

def count (K : Type) [Field K] (xs : List X) : K := total xs (fun _ => 1)

theorem total_cons (x : X) (xs : List X) (f : X → K) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_add (xs : List X) (f g : X → K) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih => simp only [total_cons,ih]; grind

theorem total_lin (xs : List X) (a b c : K) (f g : X → K) :
    total xs (fun x => a + b * f x + c * g x) =
      a * count K xs + b * total xs f + c * total xs g := by
  unfold count
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih => simp only [total_cons,ih]; grind

theorem total_swap (xs : List X) (ys : List Y) (f : X → Y → K) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => (0 : K))
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [total_cons,← ih]; grind
  | cons x xs ih => simp only [total_cons,ih,total_add]

def keep (mark : X → Bool) (f : X → K) (x : X) : K :=
  if mark x then f x else 0

def flag (K : Type) [Field K] (mark : X → Bool) (x : X) : K :=
  if mark x then 1 else 0

def col (xs : List X) (f : X → Y → K) (y : Y) := total xs (fun x => f x y)

theorem marked_swap (xs : List X) (ys : List Y) (f : X → Y → K) (m : Y → Bool) :
    total xs (fun x => total ys (keep m (f x))) =
    total ys (keep m (col xs f)) := by
  rw [total_swap xs ys (fun x => keep m (f x))]
  congr 1
  funext y
  by_cases h : m y = true
  · simp [keep,h,col]
  · simp only [keep,h]
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [total_cons,ih]; grind

end Sums

theorem total_mono (xs : List X) (f g : X → K) (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    have := h x
    simp only [total_cons]
    grind

theorem total_strict (xs : List X) (f g : X → K)
    (ne : count K xs = 60) (h : ∀ x, f x < g x) : total xs f < total xs g := by
  cases xs with
  | nil =>
    change (0 : K) = 60 at ne
    grind
  | cons x xs =>
    have := h x
    have := total_mono xs f g (fun i => Std.le_of_lt (h i))
    simp only [total_cons]
    grind

theorem degree_bounds (ys : List Y) (m : Y → Bool) (d : Y → K)
    (n : count K ys = 32) (sum : total ys d = 180)
    (high : ∀ y, m y = true → 6 ≤ d y) (low : ∀ y, m y = false → d y ≤ 5) :
    6 * total ys (flag K m) ≤ total ys (keep m d) ∧
    5 * total ys (flag K m) + 20 ≤ total ys (keep m d) := by
  have u := total_mono ys (fun y => 0 + 6 * flag K m y + 0 * d y) (keep m d) (by
    intro y
    cases h : m y with
    | true => have := high y h; simp only [flag,keep,h]; grind
    | false => simp only [flag,keep,h]; grind)
  have v := total_mono ys (fun y => -5 + 5 * flag K m y + 1 * d y) (keep m d) (by
    intro y
    cases h : m y with
    | true => simp only [flag,keep,h]; grind
    | false => have := low y h; simp only [flag,keep,h]; grind)
  rw [total_lin,n,sum] at u v
  grind

theorem degree_dual (k d w b : K) (pos : 0 ≤ b)
    (lo : 5*b < w) (hi : w < 6*b)
    (marked : 6*k ≤ d) (unmarked : 5*k+20 ≤ d) :
    w*(k-20) ≤ b*(d-120) := by
  by_cases h : 20 ≤ k
  · have := OrderedRing.mul_le_mul_of_nonneg_left marked pos
    have := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt hi)
      (show 0 ≤ k-20 by grind)
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left unmarked pos
    have := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt lo)
      (show 0 ≤ 20-k by grind)
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem row_sum (xs : List X) (ys : List Y) (f : X → Y → K)
    (n : count K xs = 60) (row : ∀ x, total ys (f x) = 3) :
    total ys (col xs f) = 180 := by
  unfold col
  rw [← total_swap]
  have eq : (fun x => total ys (f x)) = (fun _ : X => (3 : K)+0*0+0*0) := by
    funext x
    rw [row x]
    grind
  rw [eq,total_lin xs 3 0 0 (fun _ => 0) (fun _ => 0),n]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem angle_sum (xs : List X) (ys : List Y) (f : X → Y → K)
    (m : Y → Bool) (P : K) (ang : ∀ y, col xs f y = 2*P) :
    total xs (fun x => total ys (keep m (f x))) = 2*P*total ys (flag K m) := by
  rw [marked_swap]
  have eq : keep m (col xs f) =
      (fun y => 0 + (2*P)*flag K m y + 0*flag K m y) := by
    funext y
    cases h : m y <;> simp only [flag,keep,h,ang] <;> grind
  rw [eq,total_lin]
  grind

theorem contradiction_table
    (xs : List X) (ys : List Y) (inc angle : X → Y → K) (area : X → K)
    (m : Y → Bool) (P l b J : K)
    (faces : count K xs = 60) (vertices : count K ys = 32)
    (row : ∀ f, total ys (inc f) = 3)
    (ang : ∀ y, col xs angle y = 2*P) (surf : total xs area = 4*P)
    (high : ∀ y, m y = true → 6 ≤ col xs inc y)
    (low : ∀ y, m y = false → col xs inc y ≤ 5)
    (pos : 0 ≤ b) (lo : 5*b < 2*P*l) (hi : 2*P*l < 6*b)
    (base : 60*J = 4*P-40*P*l)
    (localBound : ∀ x, area x-l*total ys (keep m (angle x)) <
        J-b*(total ys (keep m (inc x))-2)) : False := by
  obtain ⟨h1,h2⟩ := degree_bounds ys m (col xs inc)
    vertices (row_sum xs ys inc faces row) high low
  have hd := degree_dual _ _ _ _ pos lo hi h1 h2
  let a := fun x => total ys (keep m (angle x))
  let k := fun x => total ys (keep m (inc x))
  have ha : total xs a = 2*P*total ys (flag K m) := angle_sum xs ys angle m P ang
  have hk : total xs k = total ys (keep m (col xs inc)) := marked_swap xs ys inc m
  have step : ∀ x, 0+1*area x+(-l)*a x < J+2*b+(-b)*k x+0*k x := by
    intro x
    have t : area x-l*a x < J-b*(k x-2) := localBound x
    grind
  have s := total_strict xs _ _ faces step
  rw [total_lin,total_lin,ha,hk,surf,faces] at s
  grind

/-- Third edge receives the exceptional coefficient. The other two
    equality tangency points are identical. Algebra is division-free. -/
theorem tangent_equal (P l J u v G H a b x y z X₁ Y₁ Z₁ : K)
    (cut : l*(2*b-a)=2*(b-a)) (sum : 2*u+v=P) (args : x+y+z=P)
    (values : 5*G=P) (values' : 15*H=2*P) (base : 60*J=4*P-40*P*l)
    (tx : X₁ ≤ (2-l)*(G+a*(x-u)))
    (ty : Y₁ ≤ (2-l)*(G+a*(y-u)))
    (tz : Z₁ ≤ (2-2*l)*(H+b*(z-v)))
    (strict : X₁ < (2-l)*(G+a*(x-u)) ∨ Y₁ < (2-l)*(G+a*(y-u)) ∨
      Z₁ < (2-2*l)*(H+b*(z-v))) :
    X₁+Y₁+Z₁-P < J := by
  have eq : (2-l)*a=(2-2*l)*b := by grind
  have q : (2-l)*a*(x-u)+(2-l)*a*(y-u)+(2-2*l)*b*(z-v)=0 := by
    rw [eq]
    have h : x-u+(y-u)+(z-v)=0 := by grind
    have := congrArg (fun t => (2-2*l)*b*t) h
    grind
  have gg := congrArg (fun t => l*t) values
  have hh := congrArg (fun t => l*t) values'
  grind

theorem bounded_product (d e r P : K) (hr : 0 ≤ r)
    (lo : -r ≤ d) (hi : d ≤ r) (u : -P ≤ e) (v : e ≤ P) : d*e ≤ P*r := by
  by_cases h : 0 ≤ e
  · have := OrderedRing.mul_le_mul_of_nonneg_left hi h
    have := OrderedRing.mul_le_mul_of_nonneg_left v hr
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left lo (show 0 ≤ -e by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left u hr
    grind

theorem tangent_unequal (P J l β G H a b r s x y z W e : K)
    (he : 0 ≤ e)
    (sum : 2*r+s=P) (args : x+y+z=P) (zlo : -P ≤ z-s) (zhi : z-s ≤ P)
    (err1 : -e ≤ (2-l)*a-2*b) (err2 : (2-l)*a-2*b ≤ e)
    (tan : W ≤ (2-l)*(G+a*(x-r))+(2-l)*(G+a*(y-r))+2*(H+b*(z-s))-P)
    (bound : 2*(2-l)*G+2*H-P+P*e < J+β) : W < J+β := by
  have hh := bounded_product _ _ _ _ he err1 err2
    (show -P ≤ -(z-s) by grind) (show -(z-s) ≤ P by grind)
  have e0 : x-r+(y-r)+(z-s)=0 := by grind
  have := congrArg (fun t => (2-l)*a*t) e0
  grind

theorem negative_edge (P Q W A B m G H a b r s x y z e f : K)
    (he : 0 ≤ e) (hf : 0 ≤ f) (args : x+y+z=P)
    (xlo : -P ≤ x-r) (xhi : x-r ≤ P) (ylo : -P ≤ y-s) (yhi : y-s ≤ P)
    (e1 : -e ≤ A*a-m) (e2 : A*a-m ≤ e)
    (f1 : -f ≤ B*b-m) (f2 : B*b-m ≤ f)
    (tan : W ≤ A*(G+a*(x-r))+B*(H+b*(y-s))+m*z-P)
    (bound : A*G+B*H+m*(P-r-s)-P+P*(e+f) < Q) : W < Q := by
  have := bounded_product _ _ _ _ he e1 e2 xlo xhi
  have := bounded_product _ _ _ _ hf f1 f2 ylo yhi
  have := congrArg (fun t => m*t) args
  grind

theorem reassign (m M z x : K) (ord : m ≤ M) (sign : z ≤ x) :
    M*z+m*x ≤ m*z+M*x := by
  have := OrderedRing.mul_le_mul_of_nonneg_left sign (show 0 ≤ M-m by grind)
  grind

/-- E = area, S = sum of marked angles, k = marked incidences.
    Each constructor lists its own geometric and analytic obligations.
    In the last branch m denotes HALF the lightest edge weight. -/
inductive Face (P l β J M E S k : K) : Prop where
  | none (n : k=0) (empty : S=0) (area : E ≤ M)
  | full (n : k=3) (allAngles : S=E+P) (area : E ≤ M)
  | two (u v G H a b x y z t₁ t₂ t₃ : K)
      (n : k=2) (weight : E-l*S=t₁+t₂+t₃-P)
      (cut : l*(2*b-a)=2*(b-a)) (sum : 2*u+v=P) (args : x+y+z=P)
      (g₁ : 5*G=P) (g₂ : 15*H=2*P)
      (tx : t₁ ≤ (2-l)*(G+a*(x-u))) (ty : t₂ ≤ (2-l)*(G+a*(y-u)))
      (tz : t₃ ≤ (2-2*l)*(H+b*(z-v)))
      (strict : t₁ < (2-l)*(G+a*(x-u)) ∨ t₂ < (2-l)*(G+a*(y-u)) ∨
        t₃ < (2-2*l)*(H+b*(z-v)))
  | one (G H a b r s x y z e : K) (n : k=1) (he : 0 ≤ e)
      (sum : 2*r+s=P) (args : x+y+z=P) (zlo : -P ≤ z-s) (zhi : z-s ≤ P)
      (err1 : -e ≤ (2-l)*a-2*b) (err2 : (2-l)*a-2*b ≤ e)
      (tan : E-l*S ≤ (2-l)*(G+a*(x-r))+(2-l)*(G+a*(y-r))+2*(H+b*(z-s))-P)
      (bound : 2*(2-l)*G+2*H-P+P*e < J+β)
  | negative (A B m G H a b r s x y z e f : K) (caseK : k=1 ∨ k=2)
      (he : 0 ≤ e) (hf : 0 ≤ f) (args : x+y+z=P)
      (xlo : -P ≤ x-r) (xhi : x-r ≤ P) (ylo : -P ≤ y-s) (yhi : y-s ≤ P)
      (e1 : -e ≤ A*a-m) (e2 : A*a-m ≤ e)
      (f1 : -f ≤ B*b-m) (f2 : B*b-m ≤ f)
      (tan : E-l*S ≤ A*(G+a*(x-r))+B*(H+b*(y-s))+m*z-P)
      (bound : A*G+B*H+m*(P-r-s)-P+P*(e+f) < J-β*(k-2))

theorem face_bound (P l β J M E S k : K)
    (base : 60*J = 4*P-40*P*l) (small : l ≤ 1)
    (plain : M < J+2*β) (full : (1-l)*M-l*P < J-β)
    (h : Face P l β J M E S k) : E-l*S < J-β*(k-2) := by
  cases h with
  | none n empty area => rw [n,empty]; grind
  | full n allAngles area =>
    rw [n,allAngles]
    have := OrderedRing.mul_le_mul_of_nonneg_left area (show 0 ≤ 1-l by grind)
    grind
  | two u v G H a b x y z t₁ t₂ t₃ n weight cut sum args g₁ g₂ tx ty tz strict =>
    have h := tangent_equal P l J u v G H a b x y z t₁ t₂ t₃
      cut sum args g₁ g₂ base tx ty tz strict
    rw [weight,n]
    grind
  | one G H a b r s x y z e n he sum args zlo zhi err1 err2 tan bound =>
    rw [n]
    have h := tangent_unequal P J l β G H a b r s x y z (E-l*S) e
      he sum args zlo zhi err1 err2 tan bound
    grind
  | negative A B m G H a b r s x y z e f _ he hf args xlo xhi ylo yhi e1 e2 f1 f2 tan bound =>
    exact negative_edge P _ _ A B m G H a b r s x y z e f
      he hf args xlo xhi ylo yhi e1 e2 f1 f2 tan bound

/-- A putative strictly better covering cannot furnish these data. -/
theorem exclude_better
    (xs : List X) (ys : List Y) (inc angle : X → Y → K) (area : X → K)
    (m : Y → Bool) (P l b J M : K)
    (faces : count K xs = 60) (vertices : count K ys = 32)
    (row : ∀ f, total ys (inc f) = 3)
    (ang : ∀ y, col xs angle y = 2*P) (surf : total xs area = 4*P)
    (high : ∀ y, m y = true → 6 ≤ col xs inc y)
    (low : ∀ y, m y = false → col xs inc y ≤ 5)
    (pos : 0 ≤ b) (lo : 5*b < 2*P*l) (hi : 2*P*l < 6*b)
    (base : 60*J = 4*P-40*P*l) (small : l ≤ 1)
    (plain : M < J+2*b) (full : (1-l)*M-l*P < J-b)
    (localData : ∀ x, Face P l b J M (area x)
      (total ys (keep m (angle x))) (total ys (keep m (inc x)))) : False :=
  contradiction_table xs ys inc angle area m P l b J faces vertices row ang surf
    high low pos lo hi base (fun x => face_bound P l b J M _ _ _
      base small plain full (localData x))

/-- The candidate normal is evaluated from inner products, without any
    assumptions on square roots or division. -/
def score (s t u v w : K) : K := (1+t-2*s)*u+(1-s)*(v+w)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem normal_equal (s t : K) :
    score s t 1 s s = score s t s 1 t ∧ score s t 1 s s = score s t s t 1 := by
  unfold score
  grind

theorem normal_strict (s t u v w : K)
    (smax : 5*s < 4) (tmin : 7 < 10*t) (tmax : t < 1)
    (other : (u < 1 ∧ v ≤ s ∧ w ≤ s) ∨ (u ≤ s ∧ v ≤ t ∧ w ≤ t)) :
    score s t u v w < score s t 1 s s := by
  have A : 0 < 1+t-2*s := by grind
  have B : 0 < 1-s := by grind
  unfold score
  rcases other with ⟨a,b,c⟩|⟨a,b,c⟩
  · have := OrderedRing.mul_lt_mul_of_pos_left a A
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (show v+w ≤ s+s by grind) (Std.le_of_lt B)
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left a (Std.le_of_lt A)
    have := OrderedRing.mul_lt_mul_of_pos_left (show v+w < 1+t by grind) B
    grind

theorem candidate_angles (P x y z : K)
    (p : 5*(x+y)=2*P) (q : 3*(x+z)=P) (r : 3*(y+z)=P) :
    5*x=P ∧ 5*y=P ∧ 15*z=2*P := by
  grind
#print axioms total_cons
#print axioms total_add
#print axioms total_lin
#print axioms total_swap
#print axioms marked_swap
#print axioms total_mono
#print axioms total_strict
#print axioms degree_bounds
#print axioms degree_dual
#print axioms row_sum
#print axioms angle_sum
#print axioms contradiction_table
#print axioms tangent_equal
#print axioms bounded_product
#print axioms tangent_unequal
#print axioms negative_edge
#print axioms reassign
#print axioms face_bound
#print axioms exclude_better
#print axioms normal_equal
#print axioms normal_strict
#print axioms candidate_angles
end Sphere84
