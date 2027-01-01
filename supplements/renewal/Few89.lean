import Std

/-! Third moment obstruction and the three distances from a Hamming median. -/
namespace Few89

def poly (N x : Int) := 4*x*x*x - 3*N*N*x + N*N*N

theorem factored (N x : Int) : poly N x = (x+N)*((2*x-N)*(2*x-N)) := by
  unfold poly
  grind

theorem nonnegative (N x : Int) (h : -N ≤ x) : 0 ≤ poly N x := by
  rw [factored]
  apply Int.mul_nonneg (by omega)
  by_cases v : 0 ≤ 2*x-N
  · exact Int.mul_nonneg v v
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem large (N x : Int) (p : 0 < N) (h : 3*N ≤ x) :
    100 * (N*N*N) ≤ poly N x := by
  rw [factored]
  have a : 4*N ≤ x+N := by omega
  have b : 5*N ≤ 2*x-N := by omega
  have c := Int.mul_le_mul_of_nonneg_left b (show 0 ≤ 5*N by omega)
  have d := Int.mul_le_mul_of_nonneg_right b (show 0 ≤ 2*x-N by omega)
  have e := Int.mul_le_mul_of_nonneg_left (Int.le_trans c d) (show 0 ≤ 4*N by omega)
  have f := Int.mul_le_mul_of_nonneg_right a
    (Int.mul_nonneg (show 0 ≤ 2*x-N by omega) (show 0 ≤ 2*x-N by omega))
  have eq : 100*(N*N*N) = (4*N)*((5*N)*(5*N)) := by grind
  rw [eq]
  exact Int.le_trans e f

def cubes (xs : List Int) := (xs.map fun x => x*x*x).sum

theorem sum_identity (N : Int) (xs : List Int) :
    (xs.map (poly N)).sum = 4*cubes xs - 3*N*N*xs.sum + xs.length*(N*N*N) := by
  induction xs with
  | nil => simp [cubes]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,ih]
    unfold cubes poly at *
    simp only [List.map_cons,List.sum_cons]
    grind

theorem mass (N : Int) (xs : List Int) (lb : ∀ x ∈ xs, -N ≤ x) :
    0 ≤ (xs.map (poly N)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Int.add_nonneg (nonnegative N x (lb x (by simp)))
      (ih (fun y h => lb y (by simp [h])))

theorem third_nonzero (N x : Int) (xs : List Int)
    (p : 0 < N) (h : 3*N ≤ x) (lb : ∀ y ∈ xs, -N ≤ y)
    (mean : (x::xs).sum = 0) (dim : (x::xs).length < 100) :
    cubes (x::xs) ≠ 0 := by
  intro zero
  have a := sum_identity N (x::xs)
  rw [mean,zero] at a
  have small := Int.mul_lt_mul_of_pos_right
    (show ((x::xs).length : Int) < 100 by omega) (Int.mul_pos (Int.mul_pos p p) p)
  have b := large N x p h
  have c := mass N xs lb
  rw [List.map_cons,List.sum_cons] at a
  omega

theorem median (a b c i j k : Nat)
    (ab : a+b ≤ i+j) (ac : a+c ≤ i+k) (bc : b+c ≤ j+k) :
    ∃ x y z : Nat, x ≤ a ∧ y ≤ b ∧ z ≤ c ∧ x*y+x*z+y*z = 0 ∧
       a-x+y+z ≤ i ∧ b-y+x+z ≤ j ∧ c-z+x+y ≤ k := by
  by_cases a0 : i < a
  · exact ⟨a-i,0,0,by simp; omega⟩
  by_cases b0 : j < b
  · exact ⟨0,b-j,0,by simp; omega⟩
  exact ⟨0,0,c-k,by simp; omega⟩

end Few89
#print axioms Few89.factored
#print axioms Few89.nonnegative
#print axioms Few89.large
#print axioms Few89.sum_identity
#print axioms Few89.mass
#print axioms Few89.third_nonzero
#print axioms Few89.median
