import Std

/-!
第 88 轮的独立坐标证书。八位掩码从低到高依次为 A、B、C、D 各两位。
在线预算扣除 W 的开销后，前四行至多三读，后三行至多四读。
只假设给定的七行投影来自同一线性映射，不在这里假设任意非线性缓存线性化。
-/
namespace Lift88
abbrev X := BitVec 8
abbrev V := BitVec 7
abbrev U := BitVec 3

def weight (x : X) : Nat :=
  (x.getLsbD 0).toNat + (x.getLsbD 1).toNat +
  (x.getLsbD 2).toNat + (x.getLsbD 3).toNat +
  (x.getLsbD 4).toNat + (x.getLsbD 5).toNat +
  (x.getLsbD 6).toNat + (x.getLsbD 7).toNat

def fits (n : Nat) (z : V) (xs ys : List X) (j : X) : Bool :=
  xs.all (fun i => ys.all fun t =>
    let x := z.zeroExtend 8 ^^^ i ^^^ t ^^^ j
    decide (weight x ≤ n ∨ weight (x ^^^ 207) ≤ n))

def phi (u : U) (z : V) : Bool :=
  (u.getLsbD 0 && (z.getLsbD 0 ^^ z.getLsbD 6)) ^^
  (u.getLsbD 1 && (z.getLsbD 2 ^^ z.getLsbD 6)) ^^
  (u.getLsbD 2 && z.getLsbD 4)

def fit1 (z : V) := fits 3 z [0,16,32,48] [4,8] 0
def fit2 (z : V) := fits 3 z [0,16,32,48] [1,2] 0
def fit3 (z : V) := fits 3 z [0,16,32,48] [64,128] 0
def fit4 (z : V) := fits 3 z [0,1,2,3] [4,8] 0
def fit5 (z : V) := fits 4 z [0,4,8,12] [3,17,18,33,34,48] 0
def fit6 (z : V) := fits 4 z [0,1,2,3] [12,20,24,36,40,48] 0
def fit7 (z : V) := fits 4 z [0,64,128,192] [3,17,18,33,34,48] 3

set_option maxHeartbeats 5000000 in
theorem row1 : ∀ v, fit1 v = true → phi 1 v = false := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem row2 : ∀ v, fit2 v = true → phi 2 v = false := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem row3 : ∀ v, fit3 v = true → phi 3 v = false := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem row4 : ∀ v, fit4 v = true → phi 4 v = false := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem row5 : ∀ v, fit5 v = true → phi 5 v = false := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem row6 : ∀ v, fit6 v = true → phi 6 v = false := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem row7 : ∀ v, fit7 v = true → phi 7 v = true := by decide +kernel

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

theorem phi_left (a b : U) (v : V) : phi (a ^^^ b) v = (phi a v ^^ phi b v) := by
  simp only [phi,BitVec.getLsbD_xor,Bool.and_xor_distrib_right]
  ac_rfl

theorem phi_right (u : U) (a b : V) :
    phi u (a ^^^ b) = (phi u a ^^ phi u b) := by
  simp only [phi,BitVec.getLsbD_xor,Bool.and_xor_distrib_left]
  ac_rfl

def Linear (f : U → V) : Prop := ∀ u v, f (u ^^^ v) = f u ^^^ f v

def traceSum (f : U → V) : Bool :=
  phi 1 (f 1) ^^ phi 2 (f 2) ^^ phi 3 (f 3) ^^ phi 4 (f 4) ^^
  phi 5 (f 5) ^^ phi 6 (f 6) ^^ phi 7 (f 7)

theorem linear_zero {f : U → V} (h : Linear f) : traceSum f = false := by
  have a : f 3 = f 1 ^^^ f 2 := h 1 2
  have b : f 5 = f 1 ^^^ f 4 := h 1 4
  have c : f 6 = f 2 ^^^ f 4 := h 2 4
  have d : f 7 = f 3 ^^^ f 4 := h 3 4
  unfold traceSum
  rw [d,c,b,a]
  simp only [phi_right]
  refine Eq.trans (b := (phi 1 (f 1) ^^ phi 3 (f 1) ^^ phi 5 (f 1) ^^ phi 7 (f 1)) ^^
    (phi 2 (f 2) ^^ phi 3 (f 2) ^^ phi 6 (f 2) ^^ phi 7 (f 2)) ^^
    (phi 4 (f 4) ^^ phi 5 (f 4) ^^ phi 6 (f 4) ^^ phi 7 (f 4))) ?_ ?_
  · ac_rfl
  · simp only [← phi_left]
    change (phi 0 (f 1) ^^ phi 0 (f 2) ^^ phi 0 (f 4)) = false
    simp [phi]

def Local (f : U → V) : Prop :=
  fit1 (f 1) = true ∧ fit2 (f 2) = true ∧ fit3 (f 3) = true ∧ fit4 (f 4) = true ∧
  fit5 (f 5) = true ∧ fit6 (f 6) = true ∧ fit7 (f 7) = true

theorem local_one {f : U → V} (h : Local f) : traceSum f = true := by
  obtain ⟨a,b,c,d,e,g,k⟩ := h
  unfold traceSum
  rw [row1 _ a,row2 _ b,row3 _ c,row4 _ d,row5 _ e,row6 _ g,row7 _ k]
  rfl

theorem no_linear : ¬∃ f, Linear f ∧ Local f := by
  rintro ⟨f,l,h⟩
  have clash := (linear_zero l).symm.trans (local_one h)
  cases clash

/-- 每个投影下标先消去 D 的第二个坐标，选出唯一的七位代表。 -/
def rep (x : X) : V :=
  if x.getLsbD 7 then (x ^^^ 207).setWidth 7 else x.setWidth 7

theorem rep_mod : ∀ x, rep (x ^^^ 207) = rep x := by decide +kernel

theorem rep_linear (x y : X) : rep (x ^^^ y) = rep x ^^^ rep y := by
  simp only [rep,BitVec.getLsbD_xor]
  cases hx : x.getLsbD 7 <;> cases hy : y.getLsbD 7 <;>
    simp [BitVec.xor_assoc,BitVec.xor_comm]
  · ac_rfl
  · refine Eq.trans (b := y.setWidth 7 ^^^ (79#7 ^^^ 79#7)) ?_ ?_
    · simp
    · ac_rfl

theorem rep_lift : ∀ x, (rep x).zeroExtend 8 = x ∨ (rep x).zeroExtend 8 = x ^^^ 207 := by
  decide +kernel

/-- 允许每个关系独立选择是否加 207，不要求给出的八位代表本身线性。 -/
theorem no_quotient (g : U → X)
    (add : ∀ u v, g (u ^^^ v) = g u ^^^ g v ∨
      g (u ^^^ v) = g u ^^^ g v ^^^ 207)
    (fit : Local (fun u => rep (g u))) : False := by
  refine no_linear ⟨_,?_,fit⟩
  intro u v
  dsimp only
  rcases add u v with h | h
  · rw [h,rep_linear]
  · rw [h,rep_mod,rep_linear]

def raw (x m : X) : Bool :=
  (x &&& m).getLsbD 0 ^^ (x &&& m).getLsbD 1 ^^ (x &&& m).getLsbD 2 ^^
  (x &&& m).getLsbD 3 ^^ (x &&& m).getLsbD 4 ^^ (x &&& m).getLsbD 5 ^^
  (x &&& m).getLsbD 6 ^^ (x &&& m).getLsbD 7

def repaired (x : X) : X := if raw x 207 then x ^^^ 128 else x

theorem repair_ok : ∀ x, raw (repaired x) 207 = false := by decide +kernel

theorem raw_left (a b m : X) : raw (a ^^^ b) m = (raw a m ^^ raw b m) := by
  simp only [raw,BitVec.getLsbD_and,BitVec.getLsbD_xor,Bool.and_xor_distrib_right]
  ac_rfl

theorem raw_right (x a b : X) : raw x (a ^^^ b) = (raw x a ^^ raw x b) := by
  simp only [raw,BitVec.getLsbD_and,BitVec.getLsbD_xor,Bool.and_xor_distrib_left]
  ac_rfl

theorem repair_formula (x m : X) :
    raw (repaired x) m = (raw x m ^^ (raw x 207 && raw 128 m)) := by
  unfold repaired
  cases h : raw x 207 <;> simp [raw_left]

def q (x : X) (u : U) : Bool :=
  (u.getLsbD 0 && raw x 12 && raw x 48) ^^
  (u.getLsbD 1 && raw x 3 && raw x 48) ^^
  (u.getLsbD 2 && raw x 3 && raw x 12)

def Seven (P : U → X → X → X → Prop) : Prop :=
  P 1 48 12 0 ∧ P 2 48 3 0 ∧ P 3 48 192 0 ∧ P 4 3 12 0 ∧
  P 5 12 51 0 ∧ P 6 3 60 0 ∧ P 7 192 51 3

set_option maxHeartbeats 5000000 in
theorem products : Seven (fun u r s j =>
    ∀ x, raw x 207 = false → q x u = ((raw x r && raw x s) ^^ raw x j)) := by
  unfold Seven
  decide +kernel

def pick (x r s t : X) := if raw x r then s ^^^ t else t

theorem picked (x r s t : X) :
    raw x (pick x r s t) = ((raw x r && raw x s) ^^ raw x t) := by
  unfold pick
  cases h : raw x r <;> simp [raw_right]

theorem cancel : ∀ y w b r j i t a jj ii tt aa : Bool,
    (a ^^ (r && aa)) = (b ^^ (t ^^ (r && tt))) →
    (y ^^ (b ^^ (j ^^ (r && jj))) ^^ (i ^^ (r && ii)) ^^ a ^^ w ^^
       (r && (jj ^^ ii ^^ tt ^^ aa))) = (y ^^ (j ^^ i ^^ t) ^^ w) := by
  decide +kernel

theorem answer {u : U} {r s j : X}
    (h : ∀ z, raw z 207 = false → q z u = ((raw z r && raw z s) ^^ raw z j))
    (x i t : X) (y w : Bool) :
    let z := repaired x
    let a := pick z r s t
    let goal := j ^^^ i ^^^ t
    let fixbit := raw x 207 && raw 128 (goal ^^^ a)
    ((y ^^ q z u) ^^ raw z i ^^ raw x a ^^ w ^^ fixbit) = (y ^^ raw x goal ^^ w) := by
  dsimp only
  have p := picked (repaired x) r s t
  rw [repair_formula] at p
  rw [h _ (repair_ok x)]
  generalize (raw (repaired x) r && raw (repaired x) s) = b at *
  generalize pick (repaired x) r s t = a at *
  simp only [repair_formula,raw_right] at p ⊢
  exact cancel _ _ _ _ _ _ _ _ _ _ _ _ p

end Lift88

#print axioms Lift88.row1
#print axioms Lift88.row2
#print axioms Lift88.row3
#print axioms Lift88.row4
#print axioms Lift88.row5
#print axioms Lift88.row6
#print axioms Lift88.row7
#print axioms Lift88.phi_left
#print axioms Lift88.phi_right
#print axioms Lift88.linear_zero
#print axioms Lift88.local_one
#print axioms Lift88.no_linear
#print axioms Lift88.rep_mod
#print axioms Lift88.rep_linear
#print axioms Lift88.rep_lift
#print axioms Lift88.no_quotient
#print axioms Lift88.repair_ok
#print axioms Lift88.raw_left
#print axioms Lift88.raw_right
#print axioms Lift88.repair_formula
#print axioms Lift88.products
#print axioms Lift88.picked
#print axioms Lift88.cancel
#print axioms Lift88.answer
