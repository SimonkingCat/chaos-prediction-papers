import Std

/-!
Round 83. The geometric calculation uses only ordered field operations.
An attainable nearest point is an explicit hypothesis. No completeness,
topological compactness or dynamical approximation is imported.
-/
namespace Core83
open Lean Grind
structure Vec (K : Type) where
  x : K
  y : K
  z : K

section Geometry
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

def dot (a b : Vec K) := a.x*b.x + a.y*b.y + a.z*b.z
def sq (a : Vec K) := dot a a
def scale (c : K) (a : Vec K) : Vec K := ⟨c*a.x,c*a.y,c*a.z⟩
def diff (a b : Vec K) : Vec K := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def mix (s : K) (a b : Vec K) : Vec K :=
  ⟨(1-s)*a.x+s*b.x, (1-s)*a.y+s*b.y, (1-s)*a.z+s*b.z⟩

inductive Hull (P : Vec K → Prop) : Vec K → Prop
  | pt (x) : P x → Hull P x
  | seg {x y} (s : K) : 0 ≤ s → s ≤ 1 → Hull P x → Hull P y → Hull P (mix s x y)

def Nearest (P : Vec K → Prop) (z : Vec K) : Prop :=
  Hull P z ∧ ∀ p, Hull P p → sq z ≤ sq p

def Common (P : Vec K → Prop) : Prop :=
  ∃ v, sq v ≤ 1 ∧ ∀ p, P p → 1 ≤ dot v p

theorem sq_nonneg (a : Vec K) : 0 ≤ sq a := by
  have hx := OrderedRing.sq_nonneg (a := a.x)
  have hy := OrderedRing.sq_nonneg (a := a.y)
  have hz := OrderedRing.sq_nonneg (a := a.z)
  unfold sq dot
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scale_dot (s : K) (a b : Vec K) : dot (scale s a) b = s * dot a b := by
  simp only [scale,dot]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scale_sq (s : K) (a : Vec K) : sq (scale s a) = s * (s * sq a) := by
  simp only [scale,sq,dot]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mix_dot (s : K) (v a b : Vec K) :
    dot v (mix s a b) = (1-s)*dot v a+s*dot v b := by
  simp only [dot,mix]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mix_sq (s : K) (z p : Vec K) :
    sq (mix s z p) = sq z + s*(s*sq (diff p z)-2*(sq z-dot z p)) := by
  simp only [sq,dot,mix,diff]
  grind

theorem gap (p v : Vec K) : 2*dot v p ≤ sq v + sq p := by
  have h := sq_nonneg (diff p v)
  simp only [sq,dot,diff] at *
  grind

theorem inverse_pos {a : K} (pos : 0 < a) : 0 < a⁻¹ := by
  have he := Field.mul_inv_cancel (show a ≠ 0 by grind)
  apply Classical.byContradiction
  intro no
  have h := OrderedRing.mul_le_mul_of_nonneg_left (Std.not_lt.mp no) (Std.le_of_lt pos)
  grind

/-- For c>0 a cap can be normalized by n ↦ n/c. -/
theorem normalize (v n : Vec K) {c : K} (hc : 0 < c) :
    1 ≤ dot v (scale c⁻¹ n) ↔ c ≤ dot v n := by
  have e : dot v (scale c⁻¹ n) = c⁻¹ * dot v n := by
    simp only [dot,scale]
    grind
  rw [e]
  have inv := Field.inv_mul_cancel (show c ≠ 0 by grind)
  have pos := inverse_pos hc
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_lt_mul_of_pos_left (Std.not_le.mp bad) pos
    grind
  · intro h
    have := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt pos)
    grind

variable {P : Vec K → Prop} {z : Vec K}

theorem hull_transfer {v : Vec K} (h : ∀ p, P p → 1 ≤ dot v p) (hz : Hull P z) :
    1 ≤ dot v z := by
  induction hz with
  | pt x hx => exact h x hx
  | seg s hs hb _ _ a b =>
    rw [mix_dot]
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left a (show 0 ≤ 1-s by grind)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left b hs
    grind

theorem dual_bound (h : Common P) (hz : Hull P z) : 1 ≤ sq z := by
  obtain ⟨v,b,hv⟩ := h
  have := hull_transfer hv hz
  have := gap z v
  grind

theorem reject (hz : Hull P z) (h : sq z < 1) : ¬Common P :=
  fun a => (Std.not_le.mpr h) (dual_bound a hz)

/-- Strict descent on a segment, with explicit step d/(d+m). -/
theorem descent {d m : K} (hd : 0 < d) (hm : 0 ≤ m) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ s*(s*m-2*d) < 0 := by
  have pos : 0 < d+m := by grind
  let s := (d+m)⁻¹*d
  have hs : 0 < s := OrderedRing.mul_pos (inverse_pos pos) hd
  have hs1 : s*(d+m)=d := by
    have inv := Field.inv_mul_cancel (show d+m ≠ 0 by grind)
    unfold s
    grind
  have hm1 := OrderedRing.mul_le_mul_of_nonneg_left
    (show m ≤ d+m by grind) (Std.le_of_lt hs)
  have hb : s ≤ 1 := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right (Std.not_le.mp bad) pos
    grind
  have h := OrderedRing.mul_lt_mul_of_pos_left (show s*m-2*d < 0 by grind) hs
  exact ⟨s, Std.le_of_lt hs, hb, by grind⟩

theorem projection (near : Nearest P z) (p : Vec K) (hp : Hull P p) : sq z ≤ dot z p := by
  apply Classical.byContradiction
  intro bad
  have h := Std.not_le.mp bad
  obtain ⟨s,lo,hi,neg⟩ := descent (show 0 < sq z - dot z p by grind) (sq_nonneg (diff p z))
  have ge := near.2 _ (.seg s lo hi near.1 hp)
  rw [mix_sq] at ge
  grind

theorem accept (h : 1 ≤ sq z) (support : ∀ p, P p → sq z ≤ dot z p) : Common P := by
  have pos : 0 < sq z := by grind
  have ni := Std.le_of_lt (inverse_pos pos)
  have eq := Field.inv_mul_cancel (show sq z ≠ 0 by grind)
  refine ⟨scale (sq z)⁻¹ z,?_,?_⟩
  · rw [scale_sq,eq]
    have := OrderedRing.mul_le_mul_of_nonneg_left h ni
    grind
  · intro p hp
    rw [scale_dot]
    have := OrderedRing.mul_le_mul_of_nonneg_left (support p hp) ni
    grind

theorem nearest_iff (near : Nearest P z) : Common P ↔ 1 ≤ sq z :=
  ⟨fun ok => dual_bound ok near.1,
   fun h => accept h (fun p hp => projection near p (.pt p hp))⟩

/-- Exact unit direction rather than an action in the closed unit ball.
    To instantiate this statement at z, provide its positive length r. -/
theorem unit_iff (near : Nearest P z) {r : K} (pos : 0 < r) (len : r*r = sq z) :
    (∃ v, sq v = 1 ∧ ∀ p, P p → 1 ≤ dot v p) ↔ 1 ≤ sq z := by
  constructor
  · rintro ⟨v,e,h⟩
    exact (nearest_iff near).mp ⟨v,by grind,h⟩
  · intro h
    have lb : 1 ≤ r := by
      apply Classical.byContradiction
      intro bad
      have := OrderedRing.mul_lt_mul_of_pos_left (Std.not_le.mp bad) pos
      grind
    have inv := Field.inv_mul_cancel (show r ≠ 0 by grind)
    have invsq : r⁻¹*sq z = r := by grind
    refine ⟨scale r⁻¹ z,?_,?_⟩
    · rw [scale_sq,invsq,inv]
    · intro p hp
      rw [scale_dot]
      have h1 := projection near p (.pt p hp)
      have := OrderedRing.mul_le_mul_of_nonneg_left h1 (Std.le_of_lt (inverse_pos pos))
      grind

def Attained (P : Vec K → Prop) : Prop := (∃ p, P p) → ∃ z, Nearest P z

/-- Alternative valid also for an empty set of constraints. -/
theorem alternative (att : Attained P) :
    Common P ↔ ∀ p, Hull P p → 1 ≤ sq p := by
  refine ⟨fun h _ hz => dual_bound h hz, ?_⟩
  intro h
  by_cases ex : ∃ p, P p
  · obtain ⟨u,near⟩ := att ex
    exact (nearest_iff near).mpr (h u near.1)
  · refine ⟨⟨0,0,0⟩,?_,fun p hp => False.elim (ex ⟨p,hp⟩)⟩
    simp only [sq,dot]
    grind

/- X can contain arbitrary correlated hidden variables, O complete records.
    A list of exactly m entries permits unused or repeated directions. -/
variable {X O : Type}

def Image (R : X → O → Prop) (a : X → Vec K) {m : Nat} (f : O → Fin m)
    (i : Fin m) (p : Vec K) : Prop :=
  ∃ x o, R x o ∧ f o = i ∧ a x = p

def Coded (R : X → O → Prop) (a : X → Vec K) (m : Nat) : Prop :=
  ∃ (f : O → Fin m) (v : Fin m → Vec K),
    (∀ i, sq (v i) ≤ 1) ∧ ∀ x o, R x o → 1 ≤ dot (v (f o)) (a x)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem partition_iff (R : X → O → Prop) (a : X → Vec K) (m : Nat) :
    Coded R a m ↔ ∃ f : O → Fin m, ∀ i, Common (Image R a f i) := by
  constructor
  · rintro ⟨f,v,ball,h⟩
    refine ⟨f,fun i => ⟨v i, ball i,?_⟩⟩
    rintro _ ⟨x,o,ok,rfl,rfl⟩
    exact h x o ok
  · rintro ⟨f,h⟩
    refine ⟨f,fun i => Classical.choose (h i),
      fun i => (Classical.choose_spec (h i)).1,?_⟩
    intro x o ok
    exact (Classical.choose_spec (h (f o))).2 (a x) ⟨x,o,ok,rfl,rfl⟩

/-- The sharp obstruction can involve more than two worlds. -/
theorem partition_hull (R : X → O → Prop) (a : X → Vec K) (m : Nat)
    (att : ∀ (f : O → Fin m) i, Attained (Image R a f i)) :
    Coded R a m ↔ ∃ f : O → Fin m, ∀ i p, Hull (Image R a f i) p → 1 ≤ sq p := by
  rw [partition_iff]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,fun i => (alternative (att f i)).mp (h i)⟩
  · rintro ⟨f,h⟩
    exact ⟨f,fun i => (alternative (att f i)).mpr (h i)⟩

theorem cap_code_iff (R : X → O → Prop) (n : X → Vec K) (c : X → K) (m : Nat)
    (pos : ∀ x, 0 < c x) :
    (∃ (f : O → Fin m) (v : Fin m → Vec K),
      (∀ i, sq (v i) ≤ 1) ∧ ∀ x o, R x o → c x ≤ dot (v (f o)) (n x)) ↔
    Coded R (fun x => scale (c x)⁻¹ (n x)) m := by
  constructor
  · rintro ⟨f,v,b,h⟩
    exact ⟨f,v,b,fun x o ok => (normalize _ _ (pos x)).mpr (h x o ok)⟩
  · rintro ⟨f,v,b,h⟩
    exact ⟨f,v,b,fun x o ok => (normalize _ _ (pos x)).mp (h x o ok)⟩

/-- A closed halfspace envelope. For a nonempty P in Euclidean space
    the nearest-point hypothesis below follows by compact truncation.
    A message fiber itself need not be closed. -/
def Envelope (P : Vec K → Prop) (p : Vec K) : Prop :=
  ∀ v b, (∀ x, P x → b ≤ dot v x) → b ≤ dot v p

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem envelope_pt (hp : P z) : Envelope P z := fun _ _ h => h z hp

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem envelope_iff (P : Vec K → Prop) : Common P ↔ Common (Envelope P) := by
  constructor
  · rintro ⟨v,b,h⟩
    exact ⟨v,b,fun _ hp => hp v 1 h⟩
  · rintro ⟨v,b,h⟩
    exact ⟨v,b,fun _ hp => h _ (envelope_pt hp)⟩

theorem envelope_convex (hz : Hull (Envelope P) z) : Envelope P z := by
  induction hz with
  | pt _ h => exact h
  | seg s hs hb _ _ a b =>
    intro v c ok
    rw [mix_dot]
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left (a v c ok) (show 0 ≤ 1-s by grind)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left (b v c ok) hs
    grind

theorem closed_test (att : Attained (Envelope P)) :
    Common P ↔ ∀ z, Envelope P z → 1 ≤ sq z := by
  rw [envelope_iff,alternative att]
  exact ⟨fun h p hp => h p (.pt p hp),fun h p hp => h p (envelope_convex hp)⟩

theorem closed_code_iff (R : X → O → Prop) (n : X → Vec K) (c : X → K) (m : Nat)
    (pos : ∀ x, 0 < c x)
    (att : ∀ (f : O → Fin m) i,
      Attained (Envelope (Image R (fun x => scale (c x)⁻¹ (n x)) f i))) :
    (∃ (f : O → Fin m) (v : Fin m → Vec K),
      (∀ i, sq (v i) ≤ 1) ∧ ∀ x o, R x o → c x ≤ dot (v (f o)) (n x)) ↔
    ∃ f : O → Fin m, ∀ i z,
      Envelope (Image R (fun x => scale (c x)⁻¹ (n x)) f i) z → 1 ≤ sq z := by
  rw [cap_code_iff R n c m pos,partition_iff]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,fun i => (closed_test (att f i)).mp (h i)⟩
  · rintro ⟨f,h⟩
    exact ⟨f,fun i => (closed_test (att f i)).mpr (h i)⟩

end Geometry

section Delay
variable {X O V T : Type}

def Policy (R : X → O → Prop) (A : X → Nat → V → Prop) (m : Nat) : Prop :=
  ∃ (enc : O → Fin m) (grade : Fin m → Nat) (dir : Fin m → V),
    ∀ x o, R x o → A x (grade (enc o)) (dir (enc o))

/-- A price cap per grade and a fixed observation fee. The command may
    choose a later time, but every successful later action can be moved
    to arrival and upgraded to the cap without changing its direction. -/
theorem arrival_iff (R : X → O → Prop) (A : T → X → Nat → V → Prop)
    (available : T → Prop) (now : T) (m fee budget limit : Nat)
    (here : available now) (pay : fee ≤ budget)
    (dom : ∀ t, available t → ∀ x j v, fee+j ≤ budget → j ≤ limit →
      A t x j v → A now x (min (budget-fee) limit) v) :
    Policy R (fun x j cmd => fee+j ≤ budget ∧ j ≤ limit ∧ available cmd.1 ∧
      A cmd.1 x j cmd.2 : X → Nat → T × V → Prop) m ↔
    ∃ (enc : O → Fin m) (dir : Fin m → V),
      ∀ x o, R x o → A now x (min (budget-fee) limit) (dir (enc o)) := by
  constructor
  · rintro ⟨enc,g,cmd,ok⟩
    refine ⟨enc,fun i => (cmd i).2,?_⟩
    intro x o seen
    obtain ⟨feeok,limok,whenok,safe⟩ := ok x o seen
    exact dom _ whenok _ _ _ feeok limok safe
  · rintro ⟨enc,dir,ok⟩
    refine ⟨enc,fun _ => min (budget-fee) limit,fun i => (now,dir i),?_⟩
    intro x o seen
    dsimp only
    exact ⟨by omega,by omega,here,ok x o seen⟩

end Delay

section Extremal
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

/-- A common threshold with closed noise intervals. The left branch must
    cover all true inputs through split + e; the right starts at split - e. -/
theorem split_iff (L U e : K) :
    (∃ split : K, split + e ≤ U ∧ L ≤ split - e) ↔ 2*e ≤ U-L := by
  constructor
  · rintro ⟨s,h,k⟩
    grind
  · intro h
    exact ⟨L+e, by grind, by grind⟩

/-- A collision of observations across the two forced regions.
    The two true radii here are supplied by the caller. -/
theorem collision (a b e : K) (hab : a ≤ b) (touch : b-a ≤ 2*e) :
    ∃ y : K, a-e ≤ y ∧ y ≤ a+e ∧ b-e ≤ y ∧ y ≤ b+e := by
  exact ⟨a+e, by grind, by grind, by grind, by grind⟩

/-- Final weighted contradiction for 60 faces on 32 vertices.
    k is the count and d the degree sum of marked vertices;
    w represents twice pi times the angle weight. -/
theorem weighted_degree (k d w b : K) (pos : 0 ≤ b)
    (lo : 5*b < w) (hi : w < 6*b)
    (marked : 6*k ≤ d) (unmarked : 5*k+20 ≤ d) :
    w*(k-20) ≤ b*(d-120) := by
  by_cases h : 20 ≤ k
  · have a := OrderedRing.mul_le_mul_of_nonneg_left marked pos
    have m := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt hi)
      (show 0 ≤ k-20 by grind)
    grind
  · have a := OrderedRing.mul_le_mul_of_nonneg_left unmarked pos
    have m := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt lo)
      (show 0 ≤ 20-k by grind)
    grind
end Extremal

#print axioms sq_nonneg
#print axioms scale_dot
#print axioms scale_sq
#print axioms mix_dot
#print axioms mix_sq
#print axioms gap
#print axioms inverse_pos
#print axioms normalize
#print axioms hull_transfer
#print axioms dual_bound
#print axioms reject
#print axioms descent
#print axioms projection
#print axioms accept
#print axioms nearest_iff
#print axioms unit_iff
#print axioms alternative
#print axioms partition_iff
#print axioms partition_hull
#print axioms cap_code_iff
#print axioms envelope_pt
#print axioms envelope_iff
#print axioms envelope_convex
#print axioms closed_test
#print axioms closed_code_iff
#print axioms arrival_iff
#print axioms split_iff
#print axioms collision
#print axioms weighted_degree
end Core83
