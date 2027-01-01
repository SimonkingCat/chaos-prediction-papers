import Std

/- 第 87 轮。紧容量的拼接障碍与图分量排序。X 只含合法历史。-/
namespace Rigidity87

variable {X : Type} {m : Nat}

/-- 恰能恢复满射目标的同容量消息无法区分同一目标的两个原像。 -/
theorem tight {F e : X → Fin m} {dec : Fin m → Fin m}
    (onto : ∀ y, ∃ x, F x = y) (recover : ∀ x, dec (e x) = F x)
    (x y : X) (h : F x = F y) : e x = e y := by
  let rep := fun y => Classical.choose (onto y)
  have hr : ∀ y, F (rep y) = y := fun y => Classical.choose_spec (onto y)
  let a := fun v => e (rep v)
  have left : ∀ v, dec (a v) = v := fun v => (recover _).trans (hr v)
  have inj : ∀ u v, a u = a v → u = v := by
    intro u v eq
    exact (left u).symm.trans ((congrArg dec eq).trans (left v))
  have nd : ((List.finRange m).map a).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange m).imp (fun s eq => s (inj _ _ eq))
  have right (v : Fin m) : a (dec v) = v := by
    have mem : v ∈ (List.finRange m).map a := by
      apply Classical.byContradiction
      intro no
      have hd := List.nodup_cons.mpr (And.intro no nd)
      have ss : v :: (List.finRange m).map a ⊆ List.finRange m :=
        fun _ _ => List.mem_finRange _
      have le := hd.length_le_of_subset ss
      simp at le
      omega
    obtain ⟨u,_,hu⟩ := List.mem_map.mp mem
    rw [← hu, left]
  exact (right _).symm.trans ((congrArg a ((recover x).trans
    (h.trans (recover y).symm))).trans (right _))

def Local {I : Type} (bits : Fin m → I → Bool) (e : X → Fin m) (x y z : X) :=
  ∀ i, bits (e z) i = bits (e x) i ∨ bits (e z) i = bits (e y) i

theorem splice {F e : X → Fin m} {dec : Fin m → Fin m}
    (onto : ∀ v, ∃ x, F x = v) (recover : ∀ x, dec (e x) = F x)
    {I : Type} (bits : Fin m → I → Bool)
    (sep : ∀ u v, (∀ i, bits u i = bits v i) → u = v)
    {x y z : X} (same : F x = F y) (diff : F z ≠ F x) :
    ¬ Local bits e x y z := by
  intro loc
  have h := tight onto recover x y same
  have eq : e z = e x := by
    apply sep
    intro i
    rcases loc i with hi | hi
    · exact hi
    · rw [hi,h]
  exact diff ((recover z).symm.trans ((congrArg dec eq).trans (recover x)))

theorem connected_cost {F e : X → Fin m} {dec : Fin m → Fin m}
    (onto : ∀ v, ∃ x, F x = v) (recover : ∀ x, dec (e x) = F x)
    {I : Type} (bits : Fin m → I → Bool)
    (sep : ∀ u v, (∀ i, bits u i = bits v i) → u = v)
    {n g c : Nat} (edges : n ≤ g+c)
    (cut : 1 < c → ∃ x y z, F x = F y ∧ F z ≠ F x ∧ Local bits e x y z) :
    n - 1 ≤ g := by
  by_cases h : 1 < c
  · obtain ⟨_,_,_,s,d,l⟩ := cut h
    exact False.elim (splice onto recover bits sep s d l)
  · omega

def bonus (r : List Nat) (k : Nat) := ((r.take k).map (· - 1)).sum
def gain (r : List Nat) (k : Nat) := k + bonus r k

theorem bonus_step (a : Nat) (r : List Nat) (k : Nat) :
    bonus (a::r) (k+1) = a - 1 + bonus r k := by simp [bonus]

theorem bonus_cons {r : List Nat} {a : Nat} (sort : r.Pairwise (· ≥ ·))
    (h : ∀ v ∈ r, a ≥ v) (k : Nat) : bonus r k ≤ bonus (a::r) k := by
  induction r generalizing a k with
  | nil => simp [bonus]
  | cons b l ih =>
    cases k with
    | zero => simp [bonus]
    | succ k =>
      rw [bonus_step, bonus_step]
      have hb := h b (by simp)
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp sort
      have le := ih tail head k
      omega

theorem prefix_optimal {s r : List Nat} (sub : s.Sublist r)
    (sorted : r.Pairwise (· ≥ ·)) {k : Nat} (size : s.length ≤ k) :
    s.sum + k ≤ gain r k + s.length := by
  unfold gain
  induction sub generalizing k with
  | slnil => simp [bonus]
  | @cons s r a _ ih =>
    obtain ⟨lead,tail⟩ := List.pairwise_cons.mp sorted
    have le := bonus_cons tail lead k
    have hh := ih tail size
    omega
  | @cons_cons s r a _ ih =>
    obtain ⟨_,tail⟩ := List.pairwise_cons.mp sorted
    cases k with
    | zero => simp at size
    | succ k =>
      simp only [List.length_cons, List.sum_cons] at size ⊢
      rw [bonus_step]
      have hh := ih tail (Nat.le_of_succ_le_succ size)
      omega

/-- ρ 是独立边数。s 是被电路拆开的图分量的秩子列。
    p 是横截上具有正秩的电路分量数。局部宽度、连通性不等式为外部前提。 -/
theorem graph_bound {r s : List Nat} (sub : s.Sublist r)
    (sorted : r.Pairwise (· ≥ ·))
    {n ρ c p g R : Nat} (connect : n ≤ g+c) (paid : p ≤ c)
    (width : ρ+s.length+c ≤ R+p) (active : p ≤ r.length+s.sum) :
    ρ ≤ R ∧ n ≤ g+r.length+gain r (R-ρ) := by
  have h := prefix_optimal sub sorted (k:=R-ρ) (by omega)
  omega

theorem star_jump {n r : Nat} (hn : r+1 ≤ n) :
    (n-1) - (n-(r+1)) = r := by omega

end Rigidity87
#print axioms Rigidity87.tight
#print axioms Rigidity87.splice
#print axioms Rigidity87.connected_cost
#print axioms Rigidity87.bonus_step
#print axioms Rigidity87.bonus_cons
#print axioms Rigidity87.prefix_optimal
#print axioms Rigidity87.graph_bound
#print axioms Rigidity87.star_jump
