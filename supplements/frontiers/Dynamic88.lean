import Std

/-!
动态决策。单个 π 是一整张可实施策略表，不能按隐藏状态临时挑选。
Reach z c 是“到达 z 的某条前缀已花 c”。压缩后只保留每个状态的
最大值及其以下的所有数，不可达时仍为空。允许无限状态，但时域有限。
-/
namespace Dynamic88

variable {X : Type} {b : Nat}
abbrev Reach (X : Type) := X → Nat → Prop
abbrev Policy (X : Type) := X → X → Nat → Prop
abbrev Stage (X : Type) := Policy X → Prop

def envelope (v : Reach X) : Reach X :=
  fun x c => ∃ a, v x a ∧ c ≤ a

def rowsOK (v : Reach X) (p : Policy X) :=
  ∀ x c, v x c → ∃ y w, p x y w

def next (v : Reach X) (p : Policy X) : Reach X :=
  fun y d => ∃ x a w, v x a ∧ p x y w ∧ d = a+w

def step (v : Reach X) (p : Policy X) := envelope (next v p)

def Below (v w : Reach X) := ∀ x c, v x c → w x c

def Within (v : Reach X) (cap : Nat) := ∀ x c, v x c → c ≤ cap

variable {v w : Reach X} {p : Policy X}

theorem exact_le : Below v (envelope v) :=
  fun _ _ h => ⟨_,h,Nat.le_refl _⟩

theorem envelope_twice : envelope (envelope v) = envelope v := by
  funext x a
  apply propext
  constructor
  · rintro ⟨d,⟨e,h,le⟩,ad⟩
    exact ⟨e,h,Nat.le_trans ad le⟩
  · exact exact_le x a

theorem rows_envelope : rowsOK (envelope v) p ↔ rowsOK v p := by
  constructor
  · exact fun h x a hv => h x a (exact_le x a hv)
  · rintro h x a ⟨d,hv,_⟩
    exact h x d hv

theorem step_envelope : step (envelope v) p = step v p := by
  funext y c
  apply propext
  constructor
  · rintro ⟨d,⟨x,a,k,⟨a',ha,le⟩,e,rfl⟩,bd⟩
    exact ⟨a'+k,⟨x,a',k,ha,e,rfl⟩,by omega⟩
  · rintro ⟨d,⟨x,a,k,h,e,rfl⟩,bd⟩
    exact ⟨a+k,⟨x,a,k,exact_le x a h,e,rfl⟩,bd⟩

theorem bound_envelope : Within (envelope v) b ↔ Within v b := by
  constructor
  · exact fun h x a hv => h x a (exact_le x a hv)
  · rintro h x a ⟨d,hd,le⟩
    exact Nat.le_trans le (h x d hd)

theorem step_mono (h : Below v w) : Below (step v p) (step w p) := by
  rintro y c ⟨d,⟨x,a,k,hv,edge,e⟩,bd⟩
  exact ⟨d,⟨x,a,k,h x a hv,edge,e⟩,bd⟩

/-- 每个状态的峰值真的可达，并且覆盖所有费用。 -/
def Peaks (v m : Reach X) :=
  Below m v ∧ ∀ x a, v x a → ∃ c, m x c ∧ a ≤ c

theorem peaks_equal (hp : Peaks v w) : envelope v = envelope w := by
  funext x a
  apply propext
  constructor
  · rintro ⟨d,h,le⟩
    obtain ⟨c,hc,dc⟩ := hp.2 x d h
    exact ⟨c,hc,Nat.le_trans le dc⟩
  · rintro ⟨d,h,le⟩
    exact ⟨d,hp.1 x d h,le⟩

theorem peaks_step (hp : Peaks v w) : step v p = step w p := by
  rw [← step_envelope (v:=v),peaks_equal hp,step_envelope]

/-- 从某一真实历史费用出发，固定方案序列的每条路都合法且不超预算。 -/
def Safe (cap : Nat) : List (Policy X) → X → Nat → Prop
  | [], _, a => a ≤ cap
  | p'::tail, x, a => (∃ y k, p' x y k) ∧
      ∀ y k, p' x y k → Safe cap tail y (a+k)

def Legit : List (Stage X) → List (Policy X) → Prop
  | [], [] => True
  | s::ss, a::as => s a ∧ Legit ss as
  | _, _ => False

def Feasible (cap : Nat) : List (Stage X) → Reach X → Prop
  | [], r => Within r cap
  | s::ss, r => ∃ a, s a ∧ rowsOK r a ∧ Feasible cap ss (step r a)

theorem dominance (h : Below v w) (ss : List (Stage X))
    (sol : Feasible b ss w) : Feasible b ss v := by
  induction ss generalizing v w with
  | nil => exact fun x a hv => sol x a (h x a hv)
  | cons s ss ih =>
    obtain ⟨p',ok,rows,tail⟩ := sol
    exact ⟨p',ok,fun x a hv => rows x a (h x a hv),ih (step_mono h) tail⟩

/-- 在整个费用向量上先选同一张表，再检查每个隐藏分支。
    递推达标当且仅当存在同一列合法策略覆盖所有实际历史。 -/
theorem exact_schedule (ss : List (Stage X)) :
    Feasible b ss (envelope v) ↔ ∃ ps, Legit ss ps ∧
      ∀ x a, v x a → Safe b ps x a := by
  induction ss generalizing v with
  | nil =>
    rw [Feasible,bound_envelope]
    constructor
    · exact fun h => ⟨[],trivial,h⟩
    · rintro ⟨_|⟨p',ps⟩,ok,h⟩
      · exact h
      · cases ok
  | cons s ss ih =>
    constructor
    · rintro ⟨a,ha,rows,f⟩
      rw [step_envelope] at f
      obtain ⟨ps,hp,tail⟩ := (ih (v:=next v a)).mp f
      refine ⟨a::ps,⟨ha,hp⟩,fun x c hv => ⟨rows_envelope.mp rows x c hv,?_⟩⟩
      exact fun y k edge => tail y (c+k) ⟨x,c,k,hv,edge,rfl⟩
    · rintro ⟨ps,hp,h⟩
      cases ps with
      | nil => cases hp
      | cons a ps =>
        rw [Legit] at hp
        refine ⟨a,hp.1,rows_envelope.mpr (fun x c hv => (h x c hv).1),?_⟩
        rw [step_envelope]
        apply (ih (v:=next v a)).mpr
        refine ⟨ps,hp.2,?_⟩
        rintro y d ⟨x,c,k,hv,e,rfl⟩
        exact (h x c hv).2 y k e

end Dynamic88
#print axioms Dynamic88.exact_le
#print axioms Dynamic88.envelope_twice
#print axioms Dynamic88.rows_envelope
#print axioms Dynamic88.step_envelope
#print axioms Dynamic88.bound_envelope
#print axioms Dynamic88.step_mono
#print axioms Dynamic88.peaks_equal
#print axioms Dynamic88.peaks_step
#print axioms Dynamic88.dominance
#print axioms Dynamic88.exact_schedule
