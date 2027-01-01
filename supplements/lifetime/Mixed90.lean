import Std
namespace Mixed90

theorem total_lb (xs : List Nat) (b : Nat) (h : ∀ x ∈ xs, b < x) :
    xs.length * (b+1) ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

theorem support (n s t : Nat) (_hn : 0 < n)
    (h : n * t + 2 ≤ n * s + 2 * n) : t ≤ s + 1 := by
  apply Classical.byContradiction
  intro h'
  have le : s + 2 ≤ t := by omega
  have q := Nat.mul_le_mul_left n le
  rw [Nat.mul_add] at q
  omega

theorem correction (xs : List Nat) (b : Nat) (hne : 0 < xs.length)
    (h : 2*xs.sum ≤ xs.length*(2*b+1)) :
    ∃ x ∈ xs, x ≤ b := by
  apply Classical.byContradiction
  intro h'
  have ht := total_lb xs b (fun x hx =>
    Nat.lt_of_not_ge (fun hle => h' ⟨x,hx,hle⟩))
  rw [Nat.mul_add] at ht h
  rw [← Nat.mul_assoc, Nat.mul_comm xs.length 2, Nat.mul_assoc] at h
  omega

end Mixed90

#print axioms Mixed90.total_lb
#print axioms Mixed90.support
#print axioms Mixed90.correction
