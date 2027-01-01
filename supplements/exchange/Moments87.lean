import Std

/-!
第 87 轮增补。固定消息后，第 i 个测试在历史 x 上返回 true 表示第 i 项预测正确。
每个非空测试子列的符号乘积总和为零是本文件的前提。
本文件从该前提推出全体正确的精确行数和存储位数下界。
不预设各测试相互独立，也不在此证明给定探测树满足混合矩条件。
-/
namespace Moments87

variable {X I : Type} {xs : List X} {ts : List (X → Bool)}
    {q : X → Bool} {b m : Nat}

/-- 正确计为正一，错误计为负一。历史表可以有重复，以行数计。 -/
def productSign (x : X) : List (X → Bool) → Int
  | [] => 1
  | f :: rest => if f x then productSign x rest else -productSign x rest

def moment (t : List (X → Bool)) : List X → Int
  | [] => 0
  | x :: more => productSign x t + moment t more

/-- 子列相当于选择一组下标。只对非空组要求矩消失。 -/
def Mixed (xs : List X) (ts : List (X → Bool)) : Prop :=
  ∀ u, u.Sublist ts → u ≠ [] → moment u xs = 0

theorem empty_moment (xs : List X) : moment [] xs = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [moment,productSign,ih,Int.add_comm]

/-- 若按第一项是否正确切片，新的矩可由原来的两个矩精确还原。 -/
theorem split_identity (xs : List X) (q : X → Bool) (ts : List (X → Bool)) (o : Bool) :
    2 * moment ts (xs.filter (fun x => q x == o)) =
      moment ts xs + if o then moment (q::ts) xs else -moment (q::ts) xs := by
  induction xs with
  | nil => simp [moment]
  | cons x xs ih =>
    cases o <;> cases e : q x <;>
      simp [e,moment,productSign] at ih ⊢ <;> omega

theorem first_balanced (h : Mixed xs (q::ts)) (o : Bool) :
    2 * (xs.filter (fun x => q x == o)).length = xs.length := by
  have z := h [q] (.cons_cons _ (List.nil_sublist _)) (by simp)
  have split := split_identity xs q [] o
  simp only [empty_moment,z] at split
  cases o <;> simp at split ⊢ <;> omega

theorem mixed_slice (h : Mixed xs (q::ts)) (o : Bool) :
    Mixed (xs.filter (fun x => q x == o)) ts := by
  intro u sub ne
  have tail := h u (.cons _ sub) ne
  have head := h (q::u) (.cons_cons _ sub) (by simp)
  have split := split_identity xs q u o
  simp [tail,head] at split
  omega

/-- 保留测试结果恰好匹配给定模式的历史。下面只对等长模式计数。 -/
def pattern (xs : List X) : List (X → Bool) → List Bool → List X
  | [], _ => xs
  | _::_, [] => []
  | f::more, o::os => pattern (xs.filter (fun x => f x == o)) more os

theorem uniform (h : Mixed xs ts) (os : List Bool) (size : os.length = ts.length) :
    2^ts.length * (pattern xs ts os).length = xs.length := by
  induction ts generalizing xs os with
  | nil => simp [pattern]
  | cons f ts ih =>
    cases os with
    | nil => simp at size
    | cons o os =>
      have good := ih (mixed_slice h o) os (Nat.succ.inj size)
      rw [pattern,List.length_cons,Nat.pow_succ,Nat.mul_comm (2^ts.length),Nat.mul_assoc,good]
      exact first_balanced h o

def correct (ts : List (X → Bool)) (x : X) : Bool := ts.all (fun f => f x)

theorem true_pattern (xs : List X) (ts : List (X → Bool)) :
    pattern xs ts (List.replicate ts.length true) = xs.filter (correct ts) := by
  induction ts generalizing xs with
  | nil =>
    change xs = xs.filter (fun _ => true)
    exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons t ts ih =>
    rw [List.length_cons,List.replicate_succ,pattern,ih,List.filter_filter]
    apply List.filter_congr
    intro x _
    simp [correct,Bool.and_comm]

theorem all_success (h : Mixed xs ts) :
    2^ts.length * (xs.filter (correct ts)).length = xs.length := by
  have exactCount := uniform h (List.replicate ts.length true) (by simp)
  rwa [true_pattern] at exactCount

theorem union_bound (xs : List X) (p q : X → Bool) :
    (xs.filter (fun x => p x || q x)).length ≤
      (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases a : p x <;> cases b : q x <;>
      simp only [List.filter_cons,a,b,Bool.false_or,Bool.true_or,
        Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega

variable {tests : I → List (X → Bool)} {labels : List I}

/-- 这里允许全部标签都尝试一遍，即使这样也只能覆盖有限比例的行。 -/
def covered (tests : I → List (X → Bool)) (labels : List I) (x : X) : Bool :=
  labels.any (fun i => correct (tests i) x)

theorem covered_bound (valid : ∀ i ∈ labels, Mixed xs (tests i))
    (width : ∀ i ∈ labels, (tests i).length = m) :
    2^m * (xs.filter (covered tests labels)).length ≤ labels.length * xs.length := by
  induction labels with
  | nil =>
    change 2^m * (xs.filter (fun _ => false)).length ≤ 0 * xs.length
    rw [Nat.zero_mul]
    induction xs with
    | nil => simp
    | cons x tail ih =>
      simp only [List.filter_cons,Bool.false_eq_true,if_false]
      exact ih (fun i h => (List.not_mem_nil h).elim)
  | cons i more ih =>
    have tail := ih (fun j hj => valid j (List.mem_cons_of_mem _ hj))
      (fun j hj => width j (List.mem_cons_of_mem _ hj))
    have hd := all_success (valid i (List.Mem.head _))
    rw [width i (List.Mem.head _)] at hd
    have total := Nat.mul_le_mul_left (2^m)
      (union_bound xs (correct (tests i)) (covered tests more))
    rw [Nat.mul_add,hd] at total
    rw [List.length_cons,Nat.succ_mul]
    change 2^m * (xs.filter (fun x => correct (tests i) x || covered tests more x)).length ≤ _
    omega

theorem labels_needed (valid : ∀ i ∈ labels, Mixed xs (tests i))
    (width : ∀ i ∈ labels, (tests i).length = m) (positive : 0 < xs.length)
    (cover : ∀ x ∈ xs, ∃ i ∈ labels, correct (tests i) x = true) : 2^m ≤ labels.length := by
  have full : xs.filter (covered tests labels) = xs := by
    apply List.filter_eq_self.mpr
    exact fun x hx => List.any_eq_true.mpr (cover x hx)
  have bound := covered_bound valid width
  rw [full] at bound
  exact Nat.le_of_mul_le_mul_right bound positive

theorem storage_needed (valid : ∀ i ∈ labels, Mixed xs (tests i))
    (width : ∀ i ∈ labels, (tests i).length = m) (positive : 0 < xs.length)
    (cover : ∀ x ∈ xs, ∃ i ∈ labels, correct (tests i) x = true)
    (capacity : labels.length ≤ 2^b) : m ≤ b :=
  (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
    (Nat.le_trans (labels_needed valid width positive cover) capacity)

/-- 具体的任意 b 位编码器。固定消息的正确性向量在整个历史表上作检验，
    不只在编码器实际选择该消息的那些历史上检验。 -/
theorem encoder_bound {jobs : Fin (2^b) → List (X → Bool)}
    (valid : ∀ i, Mixed xs (jobs i)) (width : ∀ i, (jobs i).length = m)
    (positive : 0 < xs.length) (h : X → Fin (2^b))
    (solves : ∀ x ∈ xs, ∀ t ∈ jobs (h x), t x = true) : m ≤ b := by
  apply storage_needed (labels:=List.finRange (2^b)) (tests:=jobs)
    (fun i _ => valid i) (fun i _ => width i) positive _ (by simp)
  intro x hx
  exact ⟨h x,List.mem_finRange _,List.all_eq_true.mpr (solves x hx)⟩

end Moments87

#print axioms Moments87.empty_moment
#print axioms Moments87.split_identity
#print axioms Moments87.first_balanced
#print axioms Moments87.mixed_slice
#print axioms Moments87.uniform
#print axioms Moments87.true_pattern
#print axioms Moments87.all_success
#print axioms Moments87.union_bound
#print axioms Moments87.covered_bound
#print axioms Moments87.labels_needed
#print axioms Moments87.storage_needed
#print axioms Moments87.encoder_bound
