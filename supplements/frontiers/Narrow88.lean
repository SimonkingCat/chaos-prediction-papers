import Std

/-!
第 88 轮。七行证书与任意多个外部块的消去。
每个块只用前五个位置和末位，长度五时末位也在前五个位置中。
假设各行投影可由同一线性映射给出，且相关行只读取空集或单点。
-/
namespace Narrow88

abbrev W := BitVec 3
abbrev Mask := Nat → Bool

def dot (a x : W) : Bool :=
  (a &&& x).getLsbD 0 ^^ (a &&& x).getLsbD 1 ^^ (a &&& x).getLsbD 2

def total (f : W → Bool) : Bool :=
  f 1 ^^ f 2 ^^ f 3 ^^ f 4 ^^ f 5 ^^ f 6 ^^ f 7

def Seven (P : W → W → W → Prop) : Prop :=
  P 1 2 4 ∧ P 2 1 4 ∧ P 3 3 4 ∧ P 4 1 2 ∧ P 5 5 2 ∧ P 6 6 1 ∧ P 7 3 5

def quadForm (z : W) : W :=
  (if z.getLsbD 1 && z.getLsbD 2 then 1 else 0) ^^^
  (if z.getLsbD 2 && z.getLsbD 0 then 2 else 0) ^^^
  (if z.getLsbD 0 && z.getLsbD 1 then 4 else 0)

theorem table : Seven (fun u r v =>
    dot u r = false ∧ dot u v = false ∧
    ∀ z, dot u (quadForm z) = ((dot r z && dot v z) ^^ dot (r &&& v) z)) := by
  unfold Seven
  decide +kernel

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

theorem dot_add (a x y : W) : dot a (x ^^^ y) = (dot a x ^^ dot a y) := by
  simp only [dot,BitVec.getLsbD_and,BitVec.getLsbD_xor,Bool.and_xor_distrib_left]
  ac_rfl

theorem dot_left (a b x : W) : dot (a ^^^ b) x = (dot a x ^^ dot b x) := by
  simp only [dot,BitVec.getLsbD_and,BitVec.getLsbD_xor,Bool.and_xor_distrib_right]
  ac_rfl

theorem total_add (f g : W → Bool) :
    total (fun u => f u ^^ g u) = (total f ^^ total g) := by
  simp only [total]
  ac_rfl

def Linear (V : W → W) : Prop := ∀ x y, V (x ^^^ y) = V x ^^^ V y

theorem linear_zero {V : W → W} (h : Linear V) :
    total (fun u => dot u (V u)) = false := by
  have a : V 3 = V 1 ^^^ V 2 := h 1 2
  have b : V 5 = V 1 ^^^ V 4 := h 1 4
  have c : V 6 = V 2 ^^^ V 4 := h 2 4
  have d : V 7 = V 3 ^^^ V 4 := h 3 4
  simp only [total]
  rw [d,c,b,a]
  simp only [dot_add]
  refine Eq.trans (b := (dot 1 (V 1) ^^ dot 3 (V 1) ^^ dot 5 (V 1) ^^ dot 7 (V 1)) ^^
        (dot 2 (V 2) ^^ dot 3 (V 2) ^^ dot 6 (V 2) ^^ dot 7 (V 2)) ^^
        (dot 4 (V 4) ^^ dot 5 (V 4) ^^ dot 6 (V 4) ^^ dot 7 (V 4))) ?_ ?_
  · ac_rfl
  · simp only [← dot_left]
    change (dot 0 (V 1) ^^ dot 0 (V 2) ^^ dot 0 (V 4)) = false
    simp [dot]

def weight (x : Mask) :=
  (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat + (x 4).toNat

def four (a b c d : Mask) (i : Nat) := a i ^^ b i ^^ c i ^^ d i

theorem pos_of_xor (a b c d : Bool) (h : (a ^^ b ^^ c ^^ d) = true) :
    1 ≤ a.toNat + b.toNat + c.toNat + d.toNat := by
  revert a b c d
  decide +kernel

theorem short_lifts {a b c d : Mask} {k : Nat}
    (ha : weight a ≤ 1) (hb : weight b ≤ 1)
    (hc : weight c ≤ 1) (hd : weight d ≤ 1)
    (eq : ∀ i, i < 5 → four a b c d i = four a b c d k) :
    four a b c d k = false := by
  cases e : four a b c d k with
  | false => rfl
  | true =>
    have each (i : Nat) (hi : i < 5) :
        1 ≤ (a i).toNat + (b i).toNat + (c i).toNat + (d i).toNat :=
      pos_of_xor _ _ _ _ ((eq i hi).trans e)
    have h0 := each 0 (by decide)
    have h1 := each 1 (by decide)
    have h2 := each 2 (by decide)
    have h3 := each 3 (by decide)
    have h4 := each 4 (by decide)
    unfold weight at *
    omega

structure Block where
  s : W
  last : Nat
  pick : W → Mask
  proj : W → Mask

def Good (B : Block) : Prop :=
  (∀ x y i, B.proj (x ^^^ y) i = (B.proj x i ^^ B.proj y i)) ∧
  (∀ u, dot B.s u = true → weight (B.pick u) ≤ 1) ∧
  (∀ u, dot B.s u = true → ∀ i, i < 5 →
    B.proj u i = (B.pick u i ^^ B.pick u B.last))

def effect (B : Block) (u : W) := dot B.s u && B.pick u B.last

theorem four_equal (x a y b z c t d : Bool)
    (h : ((x ^^ a) ^^ (y ^^ b)) = ((z ^^ c) ^^ (t ^^ d))) :
    (x ^^ y ^^ z ^^ t) = (a ^^ b ^^ c ^^ d) := by
  revert x a y b z c t d
  decide +kernel

theorem four_rows {B : Block} (h : Good B) (x y z t : W)
    (hx : dot B.s x = true) (hy : dot B.s y = true)
    (hz : dot B.s z = true) (ht : dot B.s t = true)
    (rel : x ^^^ y = z ^^^ t) :
    four (B.pick x) (B.pick y) (B.pick z) (B.pick t) B.last = false := by
  obtain ⟨linear,short,lift⟩ := h
  apply short_lifts (short x hx) (short y hy) (short z hz) (short t ht)
  intro i hi
  have eq := congrArg (fun w => B.proj w i) rel
  change B.proj (x ^^^ y) i = B.proj (z ^^^ t) i at eq
  rw [linear,linear,lift x hx i hi,lift y hy i hi,lift z hz i hi,lift t ht i hi] at eq
  unfold four
  exact four_equal _ _ _ _ _ _ _ _ eq


theorem block_zero {B : Block} (h : Good B) : total (effect B) = false := by
  have cases_s : B.s = 0 ∨ B.s = 1 ∨ B.s = 2 ∨ B.s = 3 ∨ B.s = 4 ∨
      B.s = 5 ∨ B.s = 6 ∨ B.s = 7 := by
    have all : ∀ s : W, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by
      decide +kernel
    exact all B.s
  rcases cases_s with hs|hs|hs|hs|hs|hs|hs|hs
  · simp [total,effect,hs,dot]
  · have finish := four_rows h 1 3 5 7
      (by rw [hs]; decide) (by rw [hs]; decide)
      (by rw [hs]; decide) (by rw [hs]; decide) (by decide)
    simpa [total,effect,hs,dot,four] using finish
  · have finish := four_rows h 2 3 6 7
      (by rw [hs]; decide) (by rw [hs]; decide)
      (by rw [hs]; decide) (by rw [hs]; decide) (by decide)
    simpa [total,effect,hs,dot,four] using finish
  · have finish := four_rows h 1 2 5 6
      (by rw [hs]; decide) (by rw [hs]; decide)
      (by rw [hs]; decide) (by rw [hs]; decide) (by decide)
    simpa [total,effect,hs,dot,four] using finish
  · have finish := four_rows h 4 5 6 7
      (by rw [hs]; decide) (by rw [hs]; decide)
      (by rw [hs]; decide) (by rw [hs]; decide) (by decide)
    simpa [total,effect,hs,dot,four] using finish
  · have finish := four_rows h 1 3 4 6
      (by rw [hs]; decide) (by rw [hs]; decide)
      (by rw [hs]; decide) (by rw [hs]; decide) (by decide)
    simpa [total,effect,hs,dot,four] using finish
  · have finish := four_rows h 2 3 4 5
      (by rw [hs]; decide) (by rw [hs]; decide)
      (by rw [hs]; decide) (by rw [hs]; decide) (by decide)
    simpa [total,effect,hs,dot,four] using finish
  · have finish := four_rows h 1 2 4 7
      (by rw [hs]; decide) (by rw [hs]; decide)
      (by rw [hs]; decide) (by rw [hs]; decide) (by decide)
    simpa [total,effect,hs,dot,four] using finish

def correction : List Block → W → Bool
  | [], _ => false
  | B :: bs, u => effect B u ^^ correction bs u

theorem correction_zero {bs : List Block} (h : ∀ B ∈ bs, Good B) :
    total (correction bs) = false := by
  induction bs with
  | nil => rfl
  | cons B bs ih =>
    change total (fun u => effect B u ^^ correction bs u) = false
    rw [total_add,block_zero (h B (List.Mem.head _)),ih (fun C hc =>
      h C (List.mem_cons_of_mem _ hc))]
    rfl

theorem seven_values {f : W → Bool}
    (h : Seven (fun u r v => f u = dot u (r &&& v))) : total f = true := by
  obtain ⟨a,b,c,d,e,g,i⟩ := h
  unfold total
  rw [a,b,c,d,e,g,i]
  rfl

/-- 已经得到对应的投影与行方程之后，任意个外部块均不能消掉矛盾。 -/
theorem no_affine_certificate {V : W → W} {bs : List Block}
    (lin : Linear V) (good : ∀ B ∈ bs, Good B)
    (eq : Seven (fun u r v =>
      (dot u (V u) ^^ correction bs u) = dot u (r &&& v))) : False := by
  have bad := seven_values (f := fun u => dot u (V u) ^^ correction bs u) eq
  change total (fun u => dot u (V u) ^^ correction bs u) = true at bad
  rw [total_add,linear_zero lin,correction_zero good] at bad
  cases bad

/-- w 为七个副本的商重量之和，a 为最小商重量。 -/
theorem untouched (w a : Nat) (small : 7*a ≤ w) (fits : w+4 ≤ 8+2*a) :
    a = 0 := by omega

/-- 切换若发生，两个外部表示在该块至少合用五个位置。 -/
theorem switched (a b common : Nat) (cost : 5 ≤ a+b)
    (left : a+common ≤ 4) (right : b+common ≤ 4) : common ≤ 1 := by omega

end Narrow88

#print axioms Narrow88.table
#print axioms Narrow88.dot_add
#print axioms Narrow88.dot_left
#print axioms Narrow88.total_add
#print axioms Narrow88.linear_zero
#print axioms Narrow88.pos_of_xor
#print axioms Narrow88.short_lifts
#print axioms Narrow88.four_equal
#print axioms Narrow88.four_rows
#print axioms Narrow88.block_zero
#print axioms Narrow88.correction_zero
#print axioms Narrow88.seven_values
#print axioms Narrow88.no_affine_certificate
#print axioms Narrow88.untouched
#print axioms Narrow88.switched
