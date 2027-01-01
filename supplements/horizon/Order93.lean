import Std

/- One fixed record. X may contain an entire history of disturbances.
   T covers the time interval of the safety specification.
   A report refers to the natural trajectory, even if a command is planned. -/
namespace Order93
open Std

structure Model (X T U Y Z R B : Type) where
  possible : X → Prop
  natural : X → T → Y
  fits : T → Y → R → Prop
  allowed : X → T → U → Prop
  controlled : X → T → U → T → Z
  safe : X → T → Z → Prop
  charge : X → T → U → B

variable {X T U Y Z R B : Type} [LE T] [LE B]
variable (m : Model X T U Y Z R B)

def Forecast (h : T) : Prop :=
  ∃ r : T → R, ∀ s, s ≤ h → ∀ x, m.possible x → m.fits s (m.natural x s) (r s)

def Good (t : T) (u : U) (b : B) : Prop :=
  ∀ x, m.possible x → m.allowed x t u ∧ m.charge x t u ≤ b ∧
    ∀ s, m.safe x s (m.controlled x t u s)

def At (t : T) (b : B) : Prop := ∃ u, Good m t u b

def Remains (t : T) (b : B) : Prop := ∃ d, t ≤ d ∧ At m d b

def Joint (t : T) (b : B) : Prop :=
  ∃ (r : T → R) (d : T) (u : U), t ≤ d ∧ ∀ x, m.possible x →
    (∀ s, s ≤ t → m.fits s (m.natural x s) (r s)) ∧
    m.allowed x d u ∧ m.charge x d u ≤ b ∧
    ∀ s, m.safe x s (m.controlled x d u s)

def Least {A : Type} [LE A] (P : A → Prop) (a : A) : Prop := P a ∧ ∀ z, P z → a ≤ z

def Last {A : Type} [LE A] (P : A → Prop) (a : A) : Prop := P a ∧ ∀ z, P z → z ≤ a

theorem simultaneous (t : T) (b : B) :
    Joint m t b ↔ Forecast m t ∧ Remains m t b := by
  constructor
  · rintro ⟨r,d,u,td,h⟩
    exact ⟨⟨r,fun s st x hx => (h x hx).1 s st⟩,d,td,u,fun x hx => (h x hx).2⟩
  · rintro ⟨⟨r,f⟩,d,td,u,g⟩
    exact ⟨r,d,u,td,fun x hx => ⟨fun s st => f s st x hx,g x hx⟩⟩

-- The report is unrestricted across dates. A trajectory-constrained report
-- does not satisfy this argument merely by fitting each date separately.
omit [LE B] in
theorem pointwise [Nonempty R] (h : T) :
    Forecast m h ↔ ∀ s, s ≤ h → ∃ a, ∀ x, m.possible x → m.fits s (m.natural x s) a := by
  constructor
  · rintro ⟨r,f⟩ s sh
    exact ⟨r s,f s sh⟩
  · intro f
    have e (s : T) : ∃ a, s ≤ h → ∀ x, m.possible x → m.fits s (m.natural x s) a := by
      by_cases sh : s ≤ h
      · obtain ⟨a,g⟩ := f s sh
        exact ⟨a,fun _ => g⟩
      · exact ⟨Classical.ofNonempty,fun h' => (sh h').elim⟩
    exact ⟨fun s => Classical.choose (e s),fun s => Classical.choose_spec (e s)⟩

-- If reports are intervals in an ordered space, it suffices to test the
-- lower edge of any one admissible world against the upper edge of another.
omit [LE B] in
theorem band [LE R] [IsPreorder R] [Nonempty R] (h : T)
    (lo hi : T → Y → R)
    (rule : ∀ s y r, m.fits s y r ↔ lo s y ≤ r ∧ r ≤ hi s y)
    (peak : ∀ s, s ≤ h → ∃ w, m.possible w ∧
      ∀ x, m.possible x → lo s (m.natural x s) ≤ lo s (m.natural w s)) :
    Forecast m h ↔ ∀ s, s ≤ h → ∀ x y, m.possible x → m.possible y →
      lo s (m.natural x s) ≤ hi s (m.natural y s) := by
  rw [pointwise]
  constructor
  · intro f s sh x y hx hy
    obtain ⟨r,g⟩ := f s sh
    exact le_trans ((rule _ _ _).mp (g x hx)).1 ((rule _ _ _).mp (g y hy)).2
  · intro f s sh
    obtain ⟨w,hw,top⟩ := peak s sh
    exact ⟨lo s (m.natural w s),fun x hx => (rule _ _ _).mpr ⟨top x hx,f s sh w x hw hx⟩⟩

section Time
variable [IsPreorder T]

omit [LE B] in
theorem shorten {t d : T} (td : t ≤ d) (g : Forecast m d) : Forecast m t := by
  obtain ⟨r,f⟩ := g
  exact ⟨r,fun s st => f s (le_trans st td)⟩

theorem earlier {t d : T} {b : B} (td : t ≤ d) (g : Remains m d b) :
    Remains m t b := by
  obtain ⟨w,dw,f⟩ := g
  exact ⟨w,le_trans td dw,f⟩

theorem last_at {b : B} {d : T} (hd : Last (fun s => At m s b) d) (t : T) :
    Remains m t b ↔ t ≤ d := by
  constructor
  · rintro ⟨w,tw,g⟩
    exact le_trans tw (hd.2 w g)
  · exact fun td => ⟨d,td,hd.1⟩

omit [LE B] in
theorem prediction_cut {p : T} (hp : Last (Forecast m) p) (t : T) :
    Forecast m t ↔ t ≤ p :=
  ⟨hp.2 t,fun tp => shorten m tp hp.1⟩

-- Replace a later command by an earlier one only if certified separately.
theorem at_now (advance : ∀ t d b, t ≤ d → At m d b → At m t b) (t : T) (b : B) :
    Remains m t b ↔ At m t b := by
  constructor
  · rintro ⟨d,td,g⟩
    exact advance t d b td g
  · exact fun g => ⟨t,le_refl _,g⟩

theorem joint_cut {p d : T} {b : B} (hp : Last (Forecast m) p)
    (hd : Last (fun s => At m s b) d) (t : T) :
    Joint m t b ↔ t ≤ p ∧ t ≤ d := by
  rw [simultaneous,prediction_cut m hp,last_at m hd]

theorem joint_end [Min T] [LawfulOrderInf T] {p d : T} {b : B}
    (hp : Last (Forecast m) p) (hd : Last (fun s => At m s b) d) :
    Last (fun t => Joint m t b) (min p d) := by
  have cut (t : T) : Joint m t b ↔ t ≤ min p d := by
    rw [joint_cut m hp hd,le_min_iff]
  exact ⟨(cut _).mpr (le_refl _),fun t => (cut t).mp⟩

-- Safety before the command is necessary even for unbounded actuation.
theorem past_barrier {n : X → T → Z} (before : ∀ x d u s, ¬d ≤ s →
    m.controlled x d u s = n x s)
    {t s : T} (late : ¬t ≤ s) {w : X} (hw : m.possible w)
    (lost : ¬m.safe w s (n w s)) (b : B) : ¬Remains m t b := by
  rintro ⟨d,td,u,g⟩
  have ok := (g w hw).2.2 s
  rw [before w d u s (fun ds => late (le_trans td ds))] at ok
  exact lost ok

theorem delay_cost {t d : T} {a b : B} (td : t ≤ d)
    (ea : Least (Remains m t) a) (eb : Least (Remains m d) b) : a ≤ b :=
  ea.2 b (earlier m td eb.1)

section Cost
variable [IsPreorder B]

omit [LE T] [IsPreorder T] in
theorem fund {t : T} {a b : B} (ab : a ≤ b) (e : At m t a) : At m t b := by
  obtain ⟨u,f⟩ := e
  exact ⟨u,fun x hx => ⟨(f x hx).1,le_trans (f x hx).2.1 ab,(f x hx).2.2⟩⟩

omit [IsPreorder T] in
theorem deadline_mono {a b : B} {d e : T} (ab : a ≤ b)
    (hd : Last (fun s => At m s a) d) (he : Last (fun s => At m s b) e) : d ≤ e :=
  he.2 d (fund m ab hd.1)

omit [IsPreorder T] in
theorem budget_cut {t : T} {a : B} (ea : Least (Remains m t) a) (b : B) :
    Remains m t b ↔ a ≤ b := by
  constructor
  · exact ea.2 b
  · intro ab
    obtain ⟨d,td,f⟩ := ea.1
    exact ⟨d,td,fund m ab f⟩

theorem inverse {t d : T} {a b : B} (ea : Least (Remains m t) a)
    (hd : Last (fun s => At m s b) d) : a ≤ b ↔ t ≤ d :=
  (budget_cut m ea b).symm.trans (last_at m hd t)

theorem waiting_to_limit {p d : T} {a b : B} (hp : Last (Forecast m) p)
    (hd : Last (fun s => At m s b) d) (ea : Least (Remains m p) a) :
    (Joint m p b ↔ a ≤ b) ∧ (a ≤ b ↔ p ≤ d) := by
  rw [simultaneous, budget_cut m ea]
  exact ⟨⟨And.right,fun h => ⟨hp.1,h⟩⟩,inverse m ea hd⟩

end Cost
end Time

-- A least upper bound need not be feasible. The cut includes equality
-- precisely when its endpoint belongs to the original set.
def SupOf {A : Type} [LE A] (P : A → Prop) (s : A) : Prop :=
  (∀ a, P a → a ≤ s) ∧ ∀ v, (∀ a, P a → a ≤ v) → s ≤ v

def InfOf {A : Type} [LE A] (P : A → Prop) (s : A) : Prop :=
  (∀ a, P a → s ≤ a) ∧ ∀ v, (∀ a, P a → v ≤ a) → v ≤ s

def Ends {A : Type} [LE A] (P : A → Prop) (s t : A) : Prop :=
  t ≤ s ∧ (t = s → P s)

theorem tail_end {A : Type} [LE A] [IsLinearOrder A]
    {P : A → Prop} {s : A} (bound : SupOf P s) (t : A) :
    (∃ a, t ≤ a ∧ P a) ↔ Ends P s t := by
  constructor
  · rintro ⟨a,ta,pa⟩
    have h := bound.1 a pa
    refine ⟨le_trans ta h,?_⟩
    intro e
    subst t
    exact le_antisymm h ta ▸ pa
  · rintro ⟨ts,e⟩
    apply Classical.byContradiction
    intro no
    have h : s ≤ t := by
      apply bound.2
      intro a pa
      rcases le_total (a:=a) (b:=t) with at'|ta
      · exact at'
      · exact (no ⟨a,ta,pa⟩).elim
    exact no ⟨s,ts,e (le_antisymm ts h)⟩

theorem joint_boundary [IsLinearOrder T] {p d : T} {b : B}
    (hp : SupOf (Forecast m) p) (hd : SupOf (fun s => At m s b) d) (t : T) :
    Joint m t b ↔ Ends (Forecast m) p t ∧ Ends (fun s => At m s b) d t := by
  rw [simultaneous,← tail_end hp,← tail_end hd]
  exact and_congr ⟨fun h => ⟨t,le_refl _,h⟩,fun ⟨_,td,h⟩ => shorten m td h⟩ Iff.rfl

theorem price_boundary [IsLinearOrder B] {t : T} {a : B}
    (ha : InfOf (Remains m t) a) (b : B) :
    Remains m t b ↔ a ≤ b ∧ (a = b → Remains m t a) := by
  constructor
  · intro r
    exact ⟨ha.1 b r,fun e => e.symm ▸ r⟩
  · rintro ⟨ab,e⟩
    apply Classical.byContradiction
    intro no
    have ba : b ≤ a := by
      apply ha.2
      rintro c ⟨d,td,g⟩
      rcases le_total (a:=b) (b:=c) with bc|cb
      · exact bc
      · exact (no ⟨d,td,fund m cb g⟩).elim
    exact no ((le_antisymm ab ba) ▸ e (le_antisymm ab ba))

-- An autonomous counterexample family. The clock is part of the state.
-- Hidden phases first differ in output at p+1. At l+1 a shield must be up.
-- One command of dose j is sent during transition d to d+1.
structure State where
  hiddenPhase : Bool
  tick : Nat
  shield : Bool

def step (q : Nat → Nat) (z : State) (dose : Option Nat) : State :=
  { z with tick := z.tick+1, shield := z.shield ||
    match dose with
    | none => false
    | some j => decide (q z.tick ≤ j) }

def path (q : Nat → Nat) (x : Bool) (plan : Nat → Option Nat) : Nat → State
  | 0 => ⟨x,0,false⟩
  | s+1 => step q (path q x plan s) (plan s)

def send (d j s : Nat) : Option Nat := if s = d then some j else none
-- The forecast and the safety test use the very same scalar observable.
def see (p l : Nat) (z : State) : Int :=
  let mag : Int := if z.tick ≤ p then 1 else if z.hiddenPhase then 4 else 1
  if z.tick ≤ l ∨ z.shield = true then mag else -mag

theorem nonneg_iff (p l : Nat) (z : State) :
    0 ≤ see p l z ↔ z.tick ≤ l ∨ z.shield = true := by
  by_cases ht : z.tick ≤ p <;> by_cases hx : z.hiddenPhase = true <;>
    by_cases hl : z.tick ≤ l <;> by_cases hz : z.shield = true <;>
    simp [see,ht,hx,hl,hz]

def exampleModel (p l : Nat) (q : Nat → Nat) : Model Bool Nat Nat Int Int Int Nat where
  possible := fun _ => True
  natural := fun x s => see p l (path q x (fun _ => none) s)
  fits := fun _ y r => y-1 ≤ r ∧ r ≤ y+1
  allowed := fun _ _ _ => True
  controlled := fun x d j s => see p l (path q x (send d j) s)
  safe := fun _ _ v => 0 ≤ v
  charge := fun _ _ j => j

theorem off (q : Nat → Nat) (x : Bool) (s : Nat) :
    (path q x (fun _ => none) s).shield = false := by
  induction s with
  | zero => rfl
  | succ s ih => simp [path,step,ih]

theorem clock_phase (q : Nat → Nat) (x : Bool) (u : Nat → Option Nat) (s : Nat) :
    (path q x u s).tick = s ∧ (path q x u s).hiddenPhase = x := by
  induction s with
  | zero => exact ⟨rfl,rfl⟩
  | succ s ih => exact ⟨congrArg Nat.succ ih.1,ih.2⟩

theorem shield_iff (q : Nat → Nat) (x : Bool) (d j s : Nat) :
    (path q x (send d j) s).shield = true ↔ d < s ∧ q d ≤ j := by
  induction s with
  | zero => simp [path]
  | succ s ih =>
    simp only [path,step,Bool.or_eq_true,ih]
    by_cases h : s = d
    · subst s
      simp [send,clock_phase]
    · simp [send,h]
      omega

theorem example_forecast (p l : Nat) (q : Nat → Nat) (t : Nat) :
    Forecast (exampleModel p l q) t ↔ t ≤ p := by
  constructor
  · rintro ⟨r,h⟩
    apply Classical.byContradiction
    intro nt
    have g := h t (Nat.le_refl _) true trivial
    have f := h t (Nat.le_refl _) false trivial
    by_cases ht : t ≤ l <;>
      simp [exampleModel,see,clock_phase,off,nt,ht] at g f <;> omega
  · intro ht
    refine ⟨fun s => if s ≤ l then 1 else -1,?_⟩
    intro s st x _
    by_cases hs : s ≤ l <;>
      simp [exampleModel,see,clock_phase,off,Nat.le_trans st ht,hs] <;> omega

theorem example_at (p l : Nat) (q : Nat → Nat) (d b : Nat) :
    At (exampleModel p l q) d b ↔ d ≤ l ∧ q d ≤ b := by
  constructor
  · rintro ⟨j,g⟩
    obtain ⟨_,hj,h⟩ := g true trivial
    have a := h (l+1)
    simp [exampleModel,nonneg_iff,clock_phase,shield_iff] at a
    change j ≤ b at hj
    omega
  · rintro ⟨dl,hq⟩
    refine ⟨q d,fun x _ => ⟨trivial,hq,?_⟩⟩
    intro s
    simp only [exampleModel,nonneg_iff,(clock_phase _ _ _ _).1,shield_iff]
    omega

theorem example_remaining (p l : Nat) (q : Nat → Nat)
    (mono : ∀ i j, i ≤ j → q i ≤ q j) (t b : Nat) :
    Remains (exampleModel p l q) t b ↔ t ≤ l ∧ q t ≤ b := by
  constructor
  · rintro ⟨d,td,h⟩
    obtain ⟨dl,db⟩ := (example_at p l q d b).mp h
    exact ⟨Nat.le_trans td dl,Nat.le_trans (mono t d td) db⟩
  · exact fun h => ⟨t,Nat.le_refl _,(example_at p l q t b).mpr h⟩

theorem separation (p l : Nat) (q : Nat → Nat)
    (mono : ∀ i j, i ≤ j → q i ≤ q j) :
    let e := exampleModel p l q
    Last (Forecast e) p ∧
    Last (fun t => At e t (q l)) l ∧
    (∀ t, t ≤ l → Least (Remains e t) (q t)) ∧
    (∀ t b, Joint e t b ↔ t ≤ min p l ∧ q t ≤ b) := by
  dsimp only
  refine ⟨⟨(example_forecast _ _ _ _).mpr (Nat.le_refl _),
    fun t => (example_forecast _ _ _ t).mp⟩,?_,?_,?_⟩
  · exact ⟨(example_at _ _ _ _ _).mpr ⟨Nat.le_refl _,Nat.le_refl _⟩,
       fun t h => ((example_at _ _ _ t _).mp h).1⟩
  · intro t tl
    exact ⟨(example_remaining _ _ _ mono _ _).mpr ⟨tl,Nat.le_refl _⟩,
      fun b h => ((example_remaining _ _ _ mono t b).mp h).2⟩
  · intro t b
    rw [simultaneous,example_forecast,example_remaining _ _ _ mono, Nat.le_min,and_assoc]

-- At dose one, acting now may fail while the option to act later succeeds.
theorem gap :
    let e := exampleModel 3 2 (fun t => if t = 1 then 2 else 1)
    At e 0 1 ∧ ¬At e 1 1 ∧ At e 2 1 ∧ Remains e 1 1 := by
  dsimp only
  exact ⟨(example_at _ _ _ _ _).mpr (by decide),
    fun h => (by have k := (example_at _ _ _ _ _).mp h; simp at k),
    (example_at _ _ _ _ _).mpr (by decide),2,by decide,
    (example_at _ _ _ _ _).mpr (by decide)⟩

end Order93

#print axioms Order93.simultaneous
#print axioms Order93.pointwise
#print axioms Order93.band
#print axioms Order93.shorten
#print axioms Order93.earlier
#print axioms Order93.last_at
#print axioms Order93.prediction_cut
#print axioms Order93.at_now
#print axioms Order93.joint_cut
#print axioms Order93.joint_end
#print axioms Order93.past_barrier
#print axioms Order93.delay_cost
#print axioms Order93.fund
#print axioms Order93.deadline_mono
#print axioms Order93.budget_cut
#print axioms Order93.inverse
#print axioms Order93.waiting_to_limit
#print axioms Order93.tail_end
#print axioms Order93.joint_boundary
#print axioms Order93.price_boundary
#print axioms Order93.nonneg_iff
#print axioms Order93.off
#print axioms Order93.clock_phase
#print axioms Order93.shield_iff
#print axioms Order93.example_forecast
#print axioms Order93.example_at
#print axioms Order93.example_remaining
#print axioms Order93.separation
#print axioms Order93.gap
