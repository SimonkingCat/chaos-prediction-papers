import Std

/-!
第 87 轮增补。九行矛盾证书。
数值表示二进制向量，最低位为第一坐标，向量加法为逐位异或。
输入五位，输出四位。只假设 V 保持加法，不对其具体实现加限制。
-/
namespace Clash87

abbrev W := BitVec 4
abbrev U := BitVec 5
abbrev Test := W → W → U → W → W → Prop

/-- 每行依次为 r、v、u、d、a。前两列生成允许偏移，末列给出对偶检验。 -/
def Nine (P : Test) : Prop :=
  P 1 8 2 0 6 ∧ P 1 11 3 1 14 ∧ P 2 11 9 2 9 ∧
  P 2 13 13 0 12 ∧ P 2 14 12 2 13 ∧ P 4 8 16 0 2 ∧
  P 4 14 20 4 10 ∧ P 7 8 26 0 3 ∧ P 7 13 31 5 11

theorem nine_map {P Q : Test} (h : Nine P) (step : ∀ r v u d a, P r v u d a → Q r v u d a) :
    Nine Q := by
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨step _ _ _ _ _ a,step _ _ _ _ _ b,step _ _ _ _ _ c,
    step _ _ _ _ _ d,step _ _ _ _ _ e,step _ _ _ _ _ f,
    step _ _ _ _ _ g,step _ _ _ _ _ i,step _ _ _ _ _ j⟩

theorem nine_apply {P Q : Test} (h : Nine (fun r v u d a => P r v u d a → Q r v u d a))
    (k : Nine P) : Nine Q := by
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  obtain ⟨p,q,r,s,t,u,v,w,x⟩ := k
  exact ⟨a p,b q,c r,d s,e t,f u,g v,i w,j x⟩

def E (x : W) : Prop := x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 7

def Both (r v d z : W) : Prop :=
  ∀ j : Bool, ∃ (b : Bool) (e : W), E e ∧
    z = d ^^^ (if j then r else 0) ^^^ (if b then v else 0) ^^^ e

def Slice (v d z : W) : Prop := E (z ^^^ d) ∨ E (z ^^^ (d ^^^ v))

def Plane (r v d z : W) : Prop :=
  z = d ∨ z = d ^^^ r ∨ z = d ^^^ v ∨ z = d ^^^ r ^^^ v

theorem xor_return (y e : W) : (y ^^^ e) ^^^ y = e := by
  rw [BitVec.xor_comm y e,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

theorem both_slices (r v d z : W) (h : Both r v d z) :
    Slice v d z ∧ Slice v (d ^^^ r) z := by
  have one (j : Bool) : Slice v (d ^^^ if j then r else 0) z := by
    obtain ⟨b,e,he,eq⟩ := h j
    cases b
    · left
      rw [eq]
      simp [xor_return]
      exact he
    · right
      rw [eq]
      simp only [if_true,xor_return]
      exact he
  exact ⟨by simpa using one false,by simpa using one true⟩

instance (x : W) : Decidable (E x) := by unfold E; infer_instance
instance (v d z : W) : Decidable (Slice v d z) := by unfold Slice; infer_instance
instance (r v d z : W) : Decidable (Plane r v d z) := by unfold Plane; infer_instance

/-- 每行只需在十六个可能输出上验证两片的交集。 -/
theorem slice_table : Nine (fun r v _ d _ =>
    ∀ z, (Slice v d z ∧ Slice v (d ^^^ r) z) ↔ Plane r v d z) := by
  unfold Nine
  decide +kernel

def dot (a x : W) : Bool :=
  (a &&& x).getLsbD 0 ^^ (a &&& x).getLsbD 1 ^^
  (a &&& x).getLsbD 2 ^^ (a &&& x).getLsbD 3

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

theorem dot_add (a x y : W) : dot a (x ^^^ y) = (dot a x ^^ dot a y) := by
  simp only [dot,BitVec.getLsbD_and,BitVec.getLsbD_xor,Bool.and_xor_distrib_left]
  ac_rfl

theorem dot_left (a b x : W) : dot (a ^^^ b) x = (dot a x ^^ dot b x) := by
  simp only [dot,BitVec.getLsbD_and,BitVec.getLsbD_xor,Bool.and_xor_distrib_right]
  ac_rfl

theorem dot_zero (x : W) : dot 0 x = false := by
  simp [dot]

theorem annihilators : Nine (fun r v _ _ a => dot a r = false ∧ dot a v = false) := by
  unfold Nine
  decide +kernel

theorem project {r v d z a : W} (h : dot a r = false ∧ dot a v = false)
    (fit : Plane r v d z) : dot a z = dot a d := by
  rcases fit with e | e | e | e <;> rw [e] <;> simp [dot_add,h.1,h.2]

def Linear (V : U → W) : Prop := ∀ x y, V (x ^^^ y) = V x ^^^ V y

def lhs (V : U → W) : Bool :=
  dot 6 (V 2) ^^ dot 14 (V 3) ^^ dot 9 (V 9) ^^ dot 12 (V 13) ^^
  dot 13 (V 12) ^^ dot 2 (V 16) ^^ dot 10 (V 20) ^^ dot 3 (V 26) ^^ dot 11 (V 31)

def rhs : Bool :=
  dot 6 0 ^^ dot 14 1 ^^ dot 9 2 ^^ dot 12 0 ^^ dot 13 2 ^^
  dot 2 0 ^^ dot 10 4 ^^ dot 3 0 ^^ dot 11 5

/-- 五个基向量逐列分组，各列系数的异或均为零。 -/
theorem lhs_zero {V : U → W} (h : Linear V) : lhs V = false := by
  have a : V 3 = V 1 ^^^ V 2 := h 1 2
  have b : V 9 = V 1 ^^^ V 8 := h 1 8
  have c : V 13 = V 1 ^^^ V 12 := h 1 12
  have d : V 12 = V 4 ^^^ V 8 := h 4 8
  have e : V 20 = V 4 ^^^ V 16 := h 4 16
  have f : V 26 = V 2 ^^^ (V 8 ^^^ V 16) :=
    (h 2 24).trans (congrArg (fun z => V 2 ^^^ z) (h 8 16))
  have g : V 31 = V 3 ^^^ (V 12 ^^^ V 16) :=
    (h 3 28).trans (congrArg (fun z => V 3 ^^^ z) (h 12 16))
  unfold lhs
  rw [g,f,e,c,d,b,a]
  simp only [dot_add]
  refine Eq.trans (b := (dot 14 (V 1) ^^ dot 9 (V 1) ^^ dot 12 (V 1) ^^ dot 11 (V 1)) ^^
        (dot 6 (V 2) ^^ dot 14 (V 2) ^^ dot 3 (V 2) ^^ dot 11 (V 2)) ^^
        (dot 12 (V 4) ^^ dot 13 (V 4) ^^ dot 10 (V 4) ^^ dot 11 (V 4)) ^^
        (dot 9 (V 8) ^^ dot 12 (V 8) ^^ dot 13 (V 8) ^^ dot 3 (V 8) ^^ dot 11 (V 8)) ^^
        (dot 2 (V 16) ^^ dot 10 (V 16) ^^ dot 3 (V 16) ^^ dot 11 (V 16))) ?_ ?_
  · ac_rfl
  · simp only [← dot_left]
    change (dot 0 (V 1) ^^ dot 0 (V 2) ^^ dot 0 (V 4) ^^ dot 0 (V 8) ^^ dot 0 (V 16)) = false
    simp only [dot_zero]
    rfl

theorem rhs_one : rhs = true := by decide +kernel

theorem local_planes (V : U → W)
    (fit : Nine (fun r v u d _ => Both r v d (V u))) :
    Nine (fun r v u d _ => Plane r v d (V u)) := by
  have go : Nine (fun r v u d _ => Both r v d (V u) → Plane r v d (V u)) :=
    nine_map slice_table (fun r v u d _ entry h => (entry (V u)).mp (both_slices r v d _ h))
  exact nine_apply go fit

theorem sum_equal (V : U → W)
    (fit : Nine (fun r v u d _ => Plane r v d (V u))) : lhs V = rhs := by
  have proj : Nine (fun r v u d a => Plane r v d (V u) → dot a (V u) = dot a d) :=
    nine_map annihilators (fun _ _ _ _ _ pair h => project pair h)
  have eqs : Nine (fun _ _ u d a => dot a (V u) = dot a d) := nine_apply proj fit
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := eqs
  unfold lhs rhs
  rw [a,b,c,d,e,f,g,i,j]

theorem no_linear : ¬∃ V : U → W, Linear V ∧ Nine (fun r v u d _ => Plane r v d (V u)) := by
  rintro ⟨V,lin,fit⟩
  have contradiction := (lhs_zero lin).symm.trans ((sum_equal V fit).trans rhs_one)
  cases contradiction

theorem no_linear_local : ¬∃ V : U → W, Linear V ∧ Nine (fun r v u d _ => Both r v d (V u)) := by
  rintro ⟨V,lin,fit⟩
  exact no_linear ⟨V,lin,local_planes V fit⟩

end Clash87

#print axioms Clash87.nine_map
#print axioms Clash87.nine_apply
#print axioms Clash87.xor_return
#print axioms Clash87.both_slices
#print axioms Clash87.slice_table
#print axioms Clash87.dot_add
#print axioms Clash87.dot_left
#print axioms Clash87.dot_zero
#print axioms Clash87.annihilators
#print axioms Clash87.project
#print axioms Clash87.lhs_zero
#print axioms Clash87.rhs_one
#print axioms Clash87.local_planes
#print axioms Clash87.sum_equal
#print axioms Clash87.no_linear
#print axioms Clash87.no_linear_local
