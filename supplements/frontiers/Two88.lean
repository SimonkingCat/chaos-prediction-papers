import Std

/-!
第 88 轮。两位摘要的局部障碍。
向量的低位是 1 的系数，高位是 ω 的系数，ω² = 1 + ω。
切换组允许每个特殊编号自行选择一条选项链和一个控制偏移。
-/
namespace Two88

abbrev F := BitVec 2
abbrev Map2 := F → F → F

inductive Kind | A | B | C
open Kind

def lo (x : F) := x.getLsbD 0
def hi (x : F) := x.getLsbD 1

def mul (x y : F) : F :=
  (if (lo x && lo y) ^^ (hi x && hi y) then 1 else 0) ^^^
  (if (lo x && hi y) ^^ (hi x && lo y) ^^ (hi x && hi y) then 2 else 0)

def bit (upper : Bool) (x : F) := if upper then hi x else lo x

def dot (u x : F) := (lo u && lo x) ^^ (hi u && hi x)

def control : Kind → Map2
  | A => fun _ y => y
  | B => fun x _ => x
  | C => fun x y => x ^^^ y

def param : Kind → Map2
  | A => fun x _ => x
  | B => fun _ y => y
  | C => fun x _ => x

def target : Kind → F → F → F
  | A => mul
  | B => mul
  | C => fun a t => mul a t ^^^ mul t t

/-- 乘法在三类控制切片上的表达式。 -/
theorem slices (i : Kind) (x y : F) :
    mul x y = target i (control i x y) (param i x y) := by
  revert x y
  cases i <;> decide +kernel

theorem bit_pair (x y : F) (h : bit false x = bit false y)
    (k : bit true x = bit true y) : x = y := by
  revert x y
  decide +kernel

/-- 在平行于控制格的两个基方向上，任一输出位都区分四个选项。 -/
theorem identify (i : Kind) (b : Bool) (a a' : F)
    (h : bit b (target i a 1) = bit b (target i a' 1))
    (k : bit b (target i a 2) = bit b (target i a' 2)) : a = a' := by
  revert b a a'
  cases i <;> decide +kernel

def dir (V : Map2) : Kind → F → F
  | A => fun t => V t 0
  | B => fun t => V 0 t
  | C => fun t => V t t

def Fits (V : Map2) (i : Kind) (b : Bool) (a : F) : Prop :=
  ∀ t, bit b (dir V i t) = bit b (target i a t)

/-- q₁ 和 q₂ 已经固定，允许与相应的局部线性形式相差任一控制偏移。 -/
def OptionFits (V : Map2) (i : Kind) (b : Bool) (a : F) : Prop :=
  ∃ eta : F, ∀ x y, bit b (V x y) =
    (bit b (target i a (param i x y)) ^^ dot eta (control i x y))

/-- 特殊编号 a₀ 处取高位，其余编号处取低位。 -/
def Switch (V : Map2) (i : Kind) : Prop :=
  ∀ a₀ : F, ∃ a : F, OptionFits V i (decide (a = a₀)) a

variable {V : Map2} {i : Kind} {b : Bool} {a a' : F}

theorem normalize (h : OptionFits V i b a) : Fits V i b a := by
  obtain ⟨eta,eq⟩ := h
  intro t
  cases i with
  | A => simpa [dir,param,control,dot,lo,hi] using eq t 0
  | B => simpa [dir,param,control,dot,lo,hi] using eq 0 t
  | C => simpa [dir,param,control,dot,lo,hi] using eq t t

theorem unique (h : Fits V i b a) (k : Fits V i b a') : a = a' :=
  identify i b a a' ((h 1).symm.trans (k 1)) ((h 2).symm.trans (k 2))

theorem selection (h : Switch V i) (a₀ : F) :
    Fits V i true a₀ ∨ ∃ a, a ≠ a₀ ∧ Fits V i false a := by
  obtain ⟨a,ha⟩ := h a₀
  have fit := normalize ha
  by_cases eq : a = a₀
  · left
    simpa [eq] using fit
  · exact .inr ⟨a,eq,by simpa [eq] using fit⟩

theorem common (h : Switch V i) : ∃ a, ∀ t, dir V i t = target i a t := by
  have lower : ∃ a, Fits V i false a := by
    rcases selection h 0 with h0|⟨a,_,ha⟩
    · rcases selection h 1 with h1|⟨a,_,ha⟩
      · exact False.elim ((by decide : (0 : F) ≠ 1) (unique h0 h1))
      · exact ⟨a,ha⟩
    · exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := lower
  rcases selection h a with high|⟨z,ne,hz⟩
  · exact ⟨a,fun t => bit_pair _ _ (ha t) (high t)⟩
  · exact False.elim (ne (unique hz ha))

def Linear (V : Map2) : Prop :=
  ∀ x y x' y', V (x ^^^ x') (y ^^^ y') = V x y ^^^ V x' y'

theorem incompatible (a b c : F)
    (one : target C c 1 = target A a 1 ^^^ target B b 1)
    (omega' : target C c 2 = target A a 2 ^^^ target B b 2) : False := by
  revert a b c
  decide +kernel

theorem no_switch (lin : Linear V) (ha : Switch V A) (hb : Switch V B)
    (hc : Switch V C) : False := by
  obtain ⟨a,fa⟩ := common ha
  obtain ⟨b,fb⟩ := common hb
  obtain ⟨c,fc⟩ := common hc
  have eq (t : F) : target C c t = target A a t ^^^ target B b t := by
    rw [← fa t,← fb t,← fc t]
    simpa [dir] using lin t 0 0 t
  exact incompatible a b c (eq 1) (eq 2)

/- 下面以线性形式和探测个数描述同一个 K 的所有外部分解。 -/

abbrev Form := F → F → Bool
abbrev Reps := Form → Nat → Prop

def successor : Kind → Kind
  | A => B
  | B => C
  | C => A

def translate (q : Form) (i : Kind) (u : F) : Form :=
  fun x y => q x y ^^ dot u (control i x y)

def InCoset (q₀ : Form) (i : Kind) (q : Form) : Prop :=
  ∃ u, q = translate q₀ i u

theorem transverse (i : Kind) (u v : F)
    (h : ∀ x y, dot u (control i x y) = dot v (control (successor i) x y)) :
    u = 0 := by
  have hl (a b : F)
      (h0 : dot a (control i 1 0) = dot b (control (successor i) 1 0))
      (h1 : dot a (control i 2 0) = dot b (control (successor i) 2 0))
      (h2 : dot a (control i 0 1) = dot b (control (successor i) 0 1))
      (h3 : dot a (control i 0 2) = dot b (control (successor i) 0 2)) : a = 0 := by
    revert a b
    cases i <;> decide +kernel
  exact hl u v (h 1 0) (h 2 0) (h 0 1) (h 0 2)

theorem dot_sum (u v w : F) : dot (u ^^^ v) w = (dot u w ^^ dot v w) := by
  revert u v w
  decide +kernel

theorem cancel_bits (p q r s : Bool) (h : ((p ^^ q) ^^ r) = (p ^^ s)) :
    r = (q ^^ s) := by
  revert p q r s
  decide +kernel

theorem force_zero {q₀ q : Form} {eta : F}
    (h : InCoset q₀ (successor i) q)
    (k : InCoset q₀ (successor i) (translate q i eta)) : eta = 0 := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  apply transverse i eta (u ^^^ v)
  intro x y
  rw [dot_sum]
  rw [hu] at hv
  exact cancel_bits _ _ _ _ (congrFun (congrFun hv x) y)

/-- 三段各选 m 个原位置，eta 对应选择翻转的整段。 -/
def cost (m : Nat) (eta : F) :=
  (if lo eta ^^ hi eta then 8-m else m) +
  (if lo eta then 8-m else m) + (if hi eta then 8-m else m)

theorem fixed_cost (eta : F) : cost 7 eta = if eta = 0 then 21 else 9 := by
  revert eta
  decide +kernel

theorem switch_cost (eta : F) : cost 4 eta = 12 := by
  revert eta
  decide +kernel

def LinearForm (q : Form) : Prop :=
  ∀ x y x' y', q (x ^^^ x') (y ^^^ y') = (q x y ^^ q x' y')

def Linearity (P : Reps) : Prop := ∀ q k, P q k → LinearForm q

def Concentrated (P : Reps) : Prop :=
  ∃ i q₀, LinearForm q₀ ∧ ∀ q k, P q k → k ≤ 15 → InCoset q₀ (successor i) q

def Fixed (P : Reps) : Prop :=
  ∀ i q₀, LinearForm q₀ → ∃ q eta k, InCoset q₀ (successor i) q ∧ P (translate q i eta) k ∧
    16 + cost 7 eta + k ≤ 40

def Gap (P : Reps) : Prop :=
  ∀ q k p l, P q k → P p l → q ≠ p → 16 ≤ k+l

theorem squeeze {P : Reps} (con : Concentrated P) (fix : Fixed P) :
    ∃ q k, P q k ∧ k ≤ 3 := by
  obtain ⟨i,q₀,lq₀,all⟩ := con
  obtain ⟨q,eta,k,h,rep,lim⟩ := fix i q₀ lq₀
  rw [fixed_cost] at lim
  have le : k ≤ 15 := by split at lim <;> omega
  have zero := force_zero h (all _ _ rep le)
  rw [if_pos zero] at lim
  exact ⟨_,k,rep,by omega⟩

theorem freeze {P : Reps} (con : Concentrated P) (fix : Fixed P)
    (gap : Gap P) (lin : Linearity P) :
    ∃ q, LinearForm q ∧ ∀ p k, P p k → k ≤ 12 → q = p := by
  obtain ⟨q,k,h,le⟩ := squeeze con fix
  refine ⟨q,lin _ _ h,?_⟩
  intro p l rep bound
  by_cases eq : q = p
  · exact eq
  · have := gap _ _ _ _ h rep eq
    omega

def packBits (a b : Bool) : F :=
  (if a then 1 else 0) ^^^ (if b then 2 else 0)

theorem pack_bits (g : Bool → Bool) (b : Bool) :
    bit b (packBits (g false) (g true)) = g b := by
  cases b <;> cases h : g false <;> cases k : g true <;> rfl

theorem pack_add (p q r s : Bool) :
    packBits (p ^^ q) (r ^^ s) = packBits p r ^^^ packBits q s := by
  revert p q r s
  decide +kernel

def combine (q : Bool → Form) : Map2 :=
  fun x y => packBits (q false x y) (q true x y)

theorem combine_linear {q : Bool → Form} (h : ∀ b, LinearForm (q b)) :
    Linear (combine q) := by
  intro x y x' y'
  unfold combine
  rw [h false,h true,pack_add]

def switched (P : Bool → Reps) : Prop :=
  ∀ (i : Kind) (a₀ : F), ∃ (a eta : F) (k : Nat),
    P (decide (a = a₀))
      (translate (fun x y => bit (decide (a = a₀)) (target i a (param i x y))) i eta) k ∧
    16 + cost 4 eta + k ≤ 40

theorem switching {P : Bool → Reps} {q : Bool → Form} (sw : switched P)
    (frozen : ∀ b p k, P b p k → k ≤ 12 → q b = p) (i : Kind) :
    Switch (combine q) i := by
  intro a₀
  obtain ⟨a,eta,k,rep,lim⟩ := sw i a₀
  rw [switch_cost] at lim
  have eq := frozen _ _ _ rep (by omega)
  refine ⟨a,eta,?_⟩
  intro x y
  have get := pack_bits (fun j => q j x y) (decide (a = a₀))
  exact get.trans (congrFun (congrFun eq x) y)

/-- 三个固定掩码已锁定 K 后，仅使用掩码 1 和 2 的分解。
    浅分解的陪集集中与间距是前提。固定和切换组联合导致矛盾。 -/
theorem no_short_family {P : Bool → Reps}
    (con : ∀ b, Concentrated (P b)) (fix : ∀ b, Fixed (P b))
    (gap : ∀ b, Gap (P b)) (lin : ∀ b, Linearity (P b)) (sw : switched P) :
    False := by
  have exists_q := fun b => freeze (con b) (fix b) (gap b) (lin b)
  obtain ⟨q,hq⟩ := Classical.skolem.mp exists_q
  have combined := combine_linear (q := q) (fun b => (hq b).1)
  have each := switching (q := q) sw (fun b => (hq b).2)
  exact no_switch combined (each A) (each B) (each C)

theorem short_chains (backup options controls : Nat)
    (paired : options = 0 ∨ 2 ≤ options)
    (bound : 41*backup + 16*options + 16*controls ≤ 30) :
    backup = 0 ∧ options = 0 ∧ controls ≤ 1 := by omega

theorem one_option (options backup : Nat) (odd : options % 2 = 1)
    (bound : 16*options + 41*backup ≤ 40) :
    options = 1 ∧ backup = 0 := by omega


theorem own_coset (q : Form) (j : Kind) : InCoset q j q := by
  refine ⟨0,?_⟩
  funext x y
  simp [translate,dot,lo,hi]

/-- 以 q₀ 为参考。move q k g 表示长度 k 的分解与参考相差第 g 组
    一个非空控制掩码。pred 给出该组类型的前驱。
    不同组各贡献 16 个不同位置，所以两次变动至少相距 32。 -/
theorem concentrate {P : Reps} {G : Type} {q₀ : Form}
    (lin : LinearForm q₀) (move : Form → Nat → G → Prop) (pred : G → Kind)
    (single : ∀ q k, P q k → k ≤ 15 → q ≠ q₀ → ∃ g, move q k g)
    (offset : ∀ q k g, move q k g → InCoset q₀ (successor (pred g)) q)
    (apart : ∀ q k g p l f, move q k g → move p l f → g ≠ f → 32 ≤ k+l) :
    Concentrated P := by
  by_cases change : ∃ q k, P q k ∧ k ≤ 15 ∧ q ≠ q₀
  · obtain ⟨p,l,present,le,ne⟩ := change
    obtain ⟨f,hf⟩ := single p l present le ne
    refine ⟨pred f,q₀,lin,?_⟩
    intro q k rep bound
    by_cases same : q = q₀
    · rw [same]
      exact own_coset _ _
    obtain ⟨g,hg⟩ := single q k rep bound same
    by_cases eq : g = f
    · rw [← eq]
      exact offset _ _ _ hg
    · have := apart _ _ _ _ _ _ hg hf eq
      omega
  · refine ⟨A,q₀,lin,?_⟩
    intro q k rep bound
    have eq : q = q₀ := by
      by_cases same : q = q₀
      · exact same
      · exact False.elim (change ⟨q,k,rep,bound,same⟩)
    rw [eq]
    exact own_coset _ _

end Two88

#print axioms Two88.slices
#print axioms Two88.bit_pair
#print axioms Two88.identify
#print axioms Two88.normalize
#print axioms Two88.unique
#print axioms Two88.selection
#print axioms Two88.common
#print axioms Two88.incompatible
#print axioms Two88.no_switch
#print axioms Two88.transverse
#print axioms Two88.dot_sum
#print axioms Two88.cancel_bits
#print axioms Two88.force_zero
#print axioms Two88.fixed_cost
#print axioms Two88.switch_cost
#print axioms Two88.squeeze
#print axioms Two88.freeze
#print axioms Two88.pack_bits
#print axioms Two88.pack_add
#print axioms Two88.combine_linear
#print axioms Two88.switching
#print axioms Two88.no_short_family
#print axioms Two88.short_chains
#print axioms Two88.one_option
#print axioms Two88.own_coset
#print axioms Two88.concentrate
