import Std

namespace Fold93
open Lean.Grind

variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] [DecidableLE R]

def Q (x : R) := 2 * x * x - 1
def P (x : R) := Q (Q x)
def Box (x : R) := -1 ≤ x ∧ x ≤ 1
def Branch (x : R) := 0 ≤ x ∧ 0 ≤ Q x
def Preimages (R : Type) [CommRing R] [LE R] :=
  ∀ y : R, Box y → ∃ x : R, Box x ∧ Branch x ∧ P x = y

def step (x : R) := if 0 ≤ x ∧ 0 ≤ Q x then P x else -1
def orbit (x : R) : Nat → R
  | 0 => x
  | n+1 => P (orbit x n)
def low (x : R) : Nat → R
  | 0 => x
  | n+1 => step (low x n)

omit [DecidableLE R] in
theorem square_pos (x : R) : 0 ≤ x * x := by
  have := OrderedRing.sq_nonneg (a:=x)
  grind

omit [DecidableLE R] in
theorem Q_box {x : R} (h : Box x) : Box (Q x) := by
  unfold Box at *
  have s := square_pos x
  have up := OrderedRing.mul_nonneg (show 0 ≤ 1 - x by grind) (show 0 ≤ 1 + x by grind)
  unfold Q
  grind

omit [DecidableLE R] in
theorem P_box {x : R} (h : Box x) : Box (P x) :=
  Q_box (Q_box h)

theorem step_box {x : R} (h : Box x) : Box (step x) := by
  have := P_box h
  unfold step
  split
  · assumption
  · unfold Box
    grind

theorem low_box {x : R} (h : Box x) (n : Nat) : Box (low x n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_box ih

omit [DecidableLE R] in
theorem Q_strict {x y : R} (a : 0 ≤ x) (b : x < y) : Q x < Q y := by
  have u := OrderedRing.mul_le_mul_of_nonneg_right (show x ≤ y by grind) a
  have v := OrderedRing.mul_lt_mul_of_pos_left b (show 0 < y by grind)
  unfold Q
  grind

omit [DecidableLE R] in
theorem branch_right {x y : R} (h : Branch x) (b : x < y) : Branch y := by
  have := Q_strict h.1 b
  unfold Branch at *
  grind

omit [DecidableLE R] in
theorem P_strict {x y : R} (h : Branch x) (b : x < y) : P x < P y :=
  Q_strict h.2 (Q_strict h.1 b)

omit [DecidableLE R] in
theorem Q_down {x : R} (h : 0 ≤ x) (e : x ≤ 1) : Q x ≤ x := by
  have := OrderedRing.mul_le_mul_of_nonneg_right e h
  unfold Q
  grind

theorem step_down {x : R} (h : Box x) : step x ≤ x := by
  unfold step
  split
  next v =>
    have hx := Q_down v.1 h.2
    have := Q_down v.2 (Q_box h).2
    unfold P
    grind
  next => exact h.1

theorem floor_le {x : R} (h : Box x) {i j : Nat} (t : i ≤ j) :
    low x j ≤ low x i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    grind
  | succ j ih =>
    by_cases k : i = j+1
    · subst i
      grind
    have a := ih (by omega)
    have := step_down (low_box h j)
    rw [low]
    grind

theorem step_image (inv : Preimages R) {x : R} (h : Box x) (y : R) :
    (∃ z, x ≤ z ∧ z ≤ 1 ∧ P z = y) ↔ step x ≤ y ∧ y ≤ 1 := by
  constructor
  · rintro ⟨z,a,b,rfl⟩
    have hz : Box z := ⟨by have := h.1; grind,b⟩
    have hy := P_box hz
    refine ⟨?_,hy.2⟩
    unfold step
    split
    next hx =>
      by_cases e : x = z
      · subst x
        grind
      have := P_strict (show Branch x from hx) (show x < z by grind)
      grind
    next => exact hy.1
  · rintro ⟨a,b⟩
    have hy : Box y := ⟨by have := (step_box h).1; grind,b⟩
    obtain ⟨z,hz,c,d⟩ := inv y hy
    refine ⟨z,?_,hz.2,d⟩
    by_cases lt : z < x
    · have up := P_strict c lt
      have e : step x = P x := if_pos (branch_right c lt)
      grind
    · grind

theorem image (inv : Preimages R) {x : R} (h : Box x) (n : Nat) (y : R) :
    (∃ z, x ≤ z ∧ z ≤ 1 ∧ orbit z n = y) ↔ low x n ≤ y ∧ y ≤ 1 := by
  induction n generalizing y with
  | zero => simp [orbit,low]
  | succ n ih =>
    rw [low, ← step_image inv (low_box h n)]
    constructor
    · rintro ⟨z,a,b,rfl⟩
      exact ⟨orbit z n, ((ih _).mp ⟨z,a,b,rfl⟩).1, ((ih _).mp ⟨z,a,b,rfl⟩).2,rfl⟩
    · rintro ⟨v,a,b,rfl⟩
      obtain ⟨z,c,d,rfl⟩ := (ih v).mpr ⟨a,b⟩
      exact ⟨z,c,d,rfl⟩

def Safe (x s : R) (n : Nat) :=
  ∀ j ≤ n, ∀ z, x ≤ z → z ≤ 1 → s ≤ orbit z j

def Forecast (x ε : R) (n : Nat) :=
  ∀ j ≤ n, ∃ r : R, ∀ z, x ≤ z → z ≤ 1 → r - ε ≤ orbit z j ∧ orbit z j ≤ r + ε

theorem safe_iff (inv : Preimages R) {x : R} (h : Box x) (s : R) (n : Nat) :
    Safe x s n ↔ s ≤ low x n := by
  constructor
  · intro hs
    have ht := low_box h n
    obtain ⟨z,a,b,e⟩ := (image inv h n (low x n)).mpr ⟨by grind, ht.2⟩
    rw [← e]
    exact hs n (by omega) z a b
  · intro hs j hj z a b
    have hz := ((image inv h j _).mp ⟨z,a,b,rfl⟩).1
    have := floor_le h hj
    grind

theorem forecast_iff (inv : Preimages R) (half : ∀ a : R, ∃ r, r+r = a)
    {x : R} (h : Box x) (ε : R) (n : Nat) :
    Forecast x ε n ↔ 1 - low x n ≤ ε + ε := by
  constructor
  · intro hp
    obtain ⟨r,hr⟩ := hp n (by omega)
    have ht := (low_box h n).2
    obtain ⟨z,a,b,e⟩ := (image inv h n (low x n)).mpr ⟨by grind, ht⟩
    obtain ⟨w,c,d,v⟩ := (image inv h n 1).mpr ⟨ht,by grind⟩
    have hz := (hr z a b).1
    have hw := (hr w c d).2
    grind
  · intro hh j hj
    obtain ⟨r,hr⟩ := half (1+low x j)
    refine ⟨r,?_⟩
    intro z a b
    have hz := (image inv h j _).mp ⟨z,a,b,rfl⟩
    have := floor_le h hj
    grind

structure Chain (s : R) (w : Nat → R) : Prop where
  init : w 0 = s
  limit : ∀ i, -1 < w i ∧ w i < 1
  right : ∀ i, Branch (w (i+1))
  link : ∀ i, P (w (i+1)) = w i

theorem inverse_step {s : R} {w : Nat → R} (hw : Chain s w) (i : Nat) (v : R) :
    w i ≤ step v ↔ w (i+1) ≤ v := by
  have h := (hw.limit i).1
  have r := hw.right i
  have e := hw.link i
  unfold step
  split
  next hb =>
    have d : Branch v := hb
    by_cases u : w (i+1) < v
    · have := P_strict r u
      grind
    by_cases u' : v < w (i+1)
    · have := P_strict d u'
      grind
    have : v = w (i+1) := by grind
    grind
  next hb =>
    by_cases u : w (i+1) < v
    · have y := branch_right r u
      unfold Branch at y
      grind
    unfold Branch at r
    grind

theorem backward {s : R} {w : Nat → R} (hw : Chain s w) (i n : Nat) (v : R) :
    w i ≤ low v n ↔ w (i+n) ≤ v := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [low,inverse_step hw,ih,show i+1+n=i+(n+1) by omega]

def jump (x c : R) := if x+c ≤ 1 then x+c else 1

theorem jump_box {x c : R} (h : Box x) (a : 0 ≤ c) : Box (jump x c) := by
  unfold Box at *
  unfold jump
  split <;> grind

theorem jump_image (x c y : R) (h : x ≤ 1) (a : 0 ≤ c) :
    (∃ z, x ≤ z ∧ z ≤ 1 ∧ jump z c = y) ↔ jump x c ≤ y ∧ y ≤ 1 := by
  constructor
  · rintro ⟨z,hz,hy,rfl⟩
    unfold jump
    split <;> split <;> grind
  · rintro ⟨b,d⟩
    unfold jump at b
    split at b
    · refine ⟨y-c,by grind,by grind,?_⟩
      unfold jump
      split <;> grind
    · refine ⟨x,by grind,h,?_⟩
      unfold jump
      split <;> grind

def Post (x s c : R) (k m : Nat) :=
  ∀ j ≤ m, ∀ z, x ≤ z → z ≤ 1 → s ≤ orbit (jump (orbit z k) c) j

theorem post_iff (inv : Preimages R) {s x c : R} (h : Box x) (a : 0 ≤ c)
    {w : Nat → R} (hw : Chain s w) (k m : Nat) :
    Post x s c k m ↔ w m ≤ low x k + c := by
  have eq : Post x s c k m ↔ Safe (jump (low x k) c) s m := by
    constructor
    · intro hp j hj y b d
      obtain ⟨v,p,q,rfl⟩ := (jump_image _ _ y (low_box h k).2 a).mpr ⟨b,d⟩
      obtain ⟨z,e,f,rfl⟩ := (image inv h k v).mpr ⟨p,q⟩
      exact hp j hj z e f
    · intro hp j hj z b d
      have u := (image inv h k (orbit z k)).mp ⟨z,b,d,rfl⟩
      have v := (jump_image _ _ _ (low_box h k).2 a).mp ⟨orbit z k,u.1,u.2,rfl⟩
      exact hp j hj _ v.1 v.2
  rw [eq,safe_iff inv (jump_box (low_box h k) a),← hw.init,backward hw,Nat.zero_add]
  have := (hw.limit m).2
  unfold jump
  split <;> grind

def Act (x s budget : R) (k m : Nat) :=
  ∃ c : R, 0 ≤ c ∧ c ≤ budget ∧ Safe x s k ∧ Post x s c k m

def price (z w : R) := if w ≤ z then 0 else w-z

theorem act_cost (inv : Preimages R) {s x B : R} (h : Box x)
    {w : Nat → R} (hw : Chain s w) (k m : Nat) :
    Act x s B k m ↔ s ≤ low x k ∧ price (low x k) (w m) ≤ B := by
  constructor
  · rintro ⟨c,a,b,u,v⟩
    refine ⟨(safe_iff inv h s k).mp u,?_⟩
    have := (post_iff inv h a hw k m).mp v
    unfold price
    split <;> grind
  · rintro ⟨u,v⟩
    have nz : 0 ≤ price (low x k) (w m) := by unfold price; split <;> grind
    refine ⟨_,nz,v,(safe_iff inv h s k).mpr u,(post_iff inv h nz hw k m).mpr ?_⟩
    unfold price
    split <;> grind

theorem act_iff (inv : Preimages R) (half : ∀ a : R, ∃ r, r+r = a)
    {s x ε B : R} (h : Box x) {w : Nat → R} (hw : Chain s w)
    (tol : ε+ε = 1-s) (k m : Nat) :
    Act x s B k m ↔ Forecast x ε k ∧ price (low x k) (w m) ≤ B := by
  rw [forecast_iff inv half h, act_cost inv h hw]
  grind

def factor (z w : R) := 4*(w+z)*(Q w+Q z)

omit [DecidableLE R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] [LE R] [LT R] in
theorem secant (z w : R) : P w - P z = factor z w * (w-z) := by
  unfold factor P Q
  grind

omit [DecidableLE R] in
theorem seven {x : R} (h : Branch x) : 7 < 10*x := by
  unfold Branch Q at h
  by_cases t : 0 ≤ 7-10*x
  · have := OrderedRing.mul_nonneg t (show 0 ≤ 7+10*x by grind)
    grind
  · grind

omit [DecidableLE R] in
theorem ninety_seven {w : R} (h : Branch w) (e : Branch (P w)) :
    9 < 10*Q w ∧ 97 < 100*w := by
  have hx := seven e
  have hh := h.2
  have n : 9 < 10*Q w := by
    by_cases t : 0 ≤ 9-10*Q w
    · have := OrderedRing.mul_nonneg t (show 0 ≤ 9+10*Q w by grind)
      change 7 < 10*(2*Q w*Q w-1) at hx
      grind
    · grind
  refine ⟨n,?_⟩
  by_cases t : 0 ≤ 97-100*w
  · have := OrderedRing.mul_nonneg t (show 0 ≤ 97+100*w by have := h.1; grind)
    unfold Q at n
    grind
  · grind

omit [DecidableLE R] in
theorem sharp_window {w z : R} (hz : Branch z) (uz : z ≤ 1)
    (hw : Branch w) (uw : w < 1) (e : Branch (P w)) :
    6 < factor z w ∧ factor z w < 16 := by
  obtain ⟨l,k⟩ := ninety_seven hw e
  have a := seven hz
  have b := hz.2
  have d := Q_down hw.1 (show w ≤ 1 by grind)
  have t := Q_down hz.1 uz
  have p := OrderedRing.mul_nonneg (show 0 ≤ 100*(w+z)-167 by grind)
    (show 0 ≤ Q w+Q z by grind)
  have q := OrderedRing.mul_nonneg (show 0 ≤ 2-(w+z) by grind)
    (show 0 ≤ Q w+Q z by grind)
  unfold factor
  grind

theorem clamped_gap (z w : R) (v : 0 < factor z w) :
    price (P z) (P w) = factor z w * price z w := by
  have h := secant z w
  by_cases e : w ≤ z
  · have a := OrderedRing.mul_le_mul_of_nonneg_left e (show 0 ≤ factor z w by grind)
    have b : P w ≤ P z := by grind
    unfold price
    rw [if_pos e, if_pos b]
    grind
  · have a := OrderedRing.mul_lt_mul_of_pos_left (show z < w by grind) v
    have b : ¬ P w ≤ P z := by grind
    unfold price
    rw [if_neg e, if_neg b]
    exact h

theorem advance {s x : R} (h : Box x) {w : Nat → R} (hw : Chain s w)
    (k m : Nat) (hs : s ≤ low x (k+1)) :
    let r := factor (low x k) (w (m+2))
    6 < r ∧ r < 16 ∧ price (low x (k+1)) (w (m+1)) = r * price (low x k) (w (m+2)) := by
  have s0 := (hw.limit 0).1
  rw [hw.init] at s0
  rw [low] at hs
  have right : Branch (low x k) := by
    unfold step at hs
    split at hs
    · assumption
    · grind
  have prev : Branch (P (w (m+2))) := by rw [hw.link]; exact hw.right m
  obtain ⟨r,u⟩ := sharp_window right (low_box h k).2 (hw.right (m+1))
    (hw.limit (m+2)).2 prev
  refine ⟨r,u,?_⟩
  have eq : low x (k+1) = P (low x k) := if_pos right
  rw [eq,← hw.link (m+1)]
  exact clamped_gap _ _ (by grind)

theorem cost_order {s x : R} (h : Box x) {w : Nat → R} (hw : Chain s w)
    (k m : Nat) (hs : s ≤ low x (k+1)) :
    price (low x k) (w (m+1)) ≤ price (low x (k+1)) (w m) := by
  cases m with
  | zero =>
    have e := (inverse_step hw 0 (low x k)).mp (by rw [hw.init]; exact hs)
    unfold price
    rw [hw.init,if_pos hs,if_pos e]
    grind
  | succ n =>
    obtain ⟨r,_,eq⟩ := advance h hw k n hs
    have nz : 0 ≤ price (low x k) (w (n+2)) := by unfold price; split <;> grind
    have := OrderedRing.mul_le_mul_of_nonneg_right
       (show 1 ≤ factor (low x k) (w (n+2)) by grind) nz
    rw [eq]
    grind

theorem earlier (inv : Preimages R) {s x B : R} (h : Box x)
    {w : Nat → R} (hw : Chain s w) (k m : Nat)
    (a : Act x s B (k+1) m) : Act x s B k (m+1) := by
  rw [act_cost inv h hw] at a ⊢
  have d := cost_order h hw k m a.1
  have u := floor_le h (show k ≤ k+1 by omega)
  grind

def Root (R : Type) [LE R] [CommRing R] :=
  ∀ u : R, 0 ≤ u → ∃ v : R, 0 ≤ v ∧ 2 * v * v = u

omit [DecidableLE R] in
theorem half_exists (root : Root R) (x : R) : ∃ m : R, m+m = x := by
  obtain ⟨r,_,a⟩ := root 1 (by grind)
  refine ⟨r*r*x,?_⟩
  have : (2*r*r)*x = 1*x := by rw [a]
  grind

omit [DecidableLE R] in
theorem quadratic_root (root : Root R) {y : R} (h : Box y) :
    ∃ z : R, Box z ∧ 0 ≤ z ∧ Q z = y := by
  unfold Box at *
  obtain ⟨z,a,b⟩ := root (1+y) (by grind)
  have q : Q z = y := by unfold Q; grind
  refine ⟨z,⟨by grind,?_⟩,a,q⟩
  by_cases u : 1 < z
  · have := Q_strict (show (0:R) ≤ 1 by grind) u
    unfold Q at *
    grind
  · grind

omit [DecidableLE R] in
theorem preimages (root : Root R) : Preimages R := by
  intro y h
  obtain ⟨v,b,c,d⟩ := quadratic_root root h
  obtain ⟨z,e,f,r⟩ := quadratic_root root b
  refine ⟨z,e,⟨f,by rw [r]; exact c⟩,?_⟩
  unfold P
  rw [r,d]

def Last (x s B : R) (N k : Nat) :=
  k ≤ N ∧ Act x s B k (N-k) ∧ ∀ j ≤ N, Act x s B j (N-j) → j ≤ k

theorem acts_before (inv : Preimages R) {s x B : R} (h : Box x)
    {w : Nat → R} (hw : Chain s w) {i j N : Nat} (le : i ≤ j) (hj : j ≤ N)
    (a : Act x s B j (N-j)) : Act x s B i (N-i) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact a
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; exact a
    apply ih (by omega) (by omega)
    have t := earlier inv h hw j _ a
    rw [show N-(j+1)+1=N-j by omega] at t
    exact t

theorem last_iff (root : Root R) {s x ε B : R} (h : Box x)
    {w : Nat → R} (hw : Chain s w) (tol : ε+ε = 1-s) (N k : Nat) :
    Last x s B N k ↔
    k ≤ N ∧ Forecast x ε k ∧ price (low x k) (w (N-k)) ≤ B ∧
      (k = N ∨ ¬ Forecast x ε (k+1) ∨ B < price (low x (k+1)) (w (N-(k+1)))) := by
  have inv := preimages root
  have half := half_exists root
  constructor
  · rintro ⟨hk,a,last⟩
    obtain ⟨f,c⟩ := (act_iff inv half h hw tol _ _).mp a
    refine ⟨hk,f,c,?_⟩
    by_cases e : k = N
    · exact .inl e
    have no : ¬ Act x s B (k+1) (N-(k+1)) := fun b => by
      have := last (k+1) (by omega) b
      omega
    rw [act_iff inv half h hw tol] at no
    grind
  · rintro ⟨hk,f,c,d⟩
    refine ⟨hk,(act_iff inv half h hw tol _ _).mpr ⟨f,c⟩,?_⟩
    intro j hj a
    by_cases e : k+1 ≤ j
    · have u := acts_before inv h hw e hj a
      rw [act_iff inv half h hw tol] at u
      have ne : k ≠ N := by omega
      grind
    · omega

end Fold93
#print axioms Fold93.square_pos
#print axioms Fold93.Q_box
#print axioms Fold93.P_box
#print axioms Fold93.step_box
#print axioms Fold93.low_box
#print axioms Fold93.Q_strict
#print axioms Fold93.branch_right
#print axioms Fold93.P_strict
#print axioms Fold93.Q_down
#print axioms Fold93.step_down
#print axioms Fold93.floor_le
#print axioms Fold93.step_image
#print axioms Fold93.image
#print axioms Fold93.safe_iff
#print axioms Fold93.forecast_iff
#print axioms Fold93.inverse_step
#print axioms Fold93.backward
#print axioms Fold93.jump_box
#print axioms Fold93.jump_image
#print axioms Fold93.post_iff
#print axioms Fold93.act_cost
#print axioms Fold93.act_iff
#print axioms Fold93.secant
#print axioms Fold93.seven
#print axioms Fold93.ninety_seven
#print axioms Fold93.sharp_window
#print axioms Fold93.clamped_gap
#print axioms Fold93.advance
#print axioms Fold93.cost_order
#print axioms Fold93.earlier
#print axioms Fold93.half_exists
#print axioms Fold93.quadratic_root
#print axioms Fold93.preimages
#print axioms Fold93.acts_before
#print axioms Fold93.last_iff
