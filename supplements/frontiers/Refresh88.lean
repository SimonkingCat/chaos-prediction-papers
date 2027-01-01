import Std

/-!
第 88 轮。把固定计划的毛收益写成离散凹函数 G 的分段和。
任意两段只差至多 1 的计划最优。这里只按已得的单段定价优化。
-/
namespace Refresh88

def gain (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | a+1 => gain d a + d a

def Decreasing (d : Nat → Nat) := ∀ i j, i ≤ j → d j ≤ d i
def marginal (n r i : Nat) := n - r*(i+1)

variable {d : Nat → Nat} {h u v k w : Nat}

theorem declining (n r : Nat) : Decreasing (marginal n r) := by
  intro i j le
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left r (Nat.succ_le_succ le)) _

theorem core_positive (n r i : Nat) : 0 < marginal n r i ↔ r*(i+1) < n := by
  unfold marginal
  omega

theorem gain_mono (d : Nat → Nat) (le : h ≤ u) : gain d h ≤ gain d u := by
  induction u with
  | zero => have : h = 0 := by omega
            subst h; exact Nat.le_refl _
  | succ u ih =>
    by_cases eq : h = u+1
    · rw [eq]; exact Nat.le_refl _
    · have := ih (by omega)
      rw [gain]
      omega

theorem support (mono : Decreasing d) (u t : Nat) :
    gain d t + u*d u ≤ gain d u + t*d u := by
  by_cases le : u ≤ t
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
    induction a with
    | zero => exact Nat.le_refl _
    | succ a ih =>
      have := mono u (u+a) (by omega)
      rw [Nat.add_succ,gain,Nat.succ_mul]
      omega
  · suffices aux : ∀ k, t+k ≤ u → gain d t + (t+k)*d u ≤ gain d (t+k) + t*d u by
      have := aux (u-t) (by omega)
      rwa [Nat.add_sub_of_le (show t ≤ u by omega)] at this
    intro i
    induction i with
    | zero => exact fun _ => Nat.le_refl _
    | succ i ih =>
      intro upper
      have step := ih (by omega)
      have := mono (t+i) u (by omega)
      rw [Nat.add_succ,gain,Nat.succ_mul]
      omega

theorem rep_sum (n t : Nat) : (List.replicate n t).sum = n*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]

def value (d : Nat → Nat) (gaps : List Nat) := (gaps.map (gain d)).sum

theorem support_sum (mono : Decreasing d) (u : Nat) (xs : List Nat) :
    value d xs + xs.length*(u*d u) ≤ xs.length*gain d u + xs.sum*d u := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    have := support mono u x
    unfold value at *
    rw [List.length_cons,List.sum_cons,List.map_cons,List.sum_cons,
        Nat.succ_mul,Nat.succ_mul,Nat.add_mul]
    omega

theorem fixed_upper (mono : Decreasing d) (xs : List Nat)
    (count : xs.length = k) (size : xs.sum = k*u+v) :
    value d xs ≤ k*gain d u + v*d u := by
  have := support_sum mono u xs
  rw [count,size,Nat.add_mul,Nat.mul_assoc] at this
  omega

def plan (k u v : Nat) :=
  List.replicate (k-v) u ++ List.replicate v (u+1)

theorem plan_count (le : v ≤ k) : (plan k u v).length = k := by
  simp [plan]; omega

theorem plan_size (le : v ≤ k) : (plan k u v).sum = k*u+v := by
  have eq : (k-v)*u + v*u = k*u := by rw [← Nat.add_mul,Nat.sub_add_cancel le]
  simp only [plan,List.sum_append,rep_sum,Nat.mul_succ]
  omega

theorem plan_value (le : v ≤ k) :
    value d (plan k u v) = k*gain d u + v*d u := by
  have eq : (k-v)*gain d u + v*gain d u = k*gain d u := by
    rw [← Nat.add_mul,Nat.sub_add_cancel le]
  simp only [value,plan,List.map_append,List.map_replicate,List.sum_append,
    rep_sum,gain,Nat.mul_add]
  omega

theorem fixed_optimum (mono : Decreasing d) (le : v ≤ k) (xs : List Nat)
    (count : xs.length = k) (size : xs.sum = k*u+v) :
    value d xs ≤ value d (plan k u v) := by
  rw [plan_value le]
  exact fixed_upper mono xs count size

theorem write_test :
    (∀ xs : List Nat, xs.sum ≤ h → value d xs ≤ xs.length*w) ↔ gain d h ≤ w := by
  constructor
  · intro a
    simpa [value] using a [h] (by simp)
  · intro le xs
    induction xs with
    | nil => simp [value]
    | cons x xs ih =>
      rw [List.sum_cons]
      intro bound
      have l := ih (by omega)
      have r : gain d x ≤ gain d h := gain_mono d (by omega)
      unfold value at *
      rw [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
      omega

end Refresh88
#print axioms Refresh88.declining
#print axioms Refresh88.core_positive
#print axioms Refresh88.gain_mono
#print axioms Refresh88.support
#print axioms Refresh88.rep_sum
#print axioms Refresh88.support_sum
#print axioms Refresh88.fixed_upper
#print axioms Refresh88.plan_count
#print axioms Refresh88.plan_size
#print axioms Refresh88.plan_value
#print axioms Refresh88.fixed_optimum
#print axioms Refresh88.write_test
