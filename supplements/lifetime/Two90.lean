import Std
/-! R90. Three fixed raw reads on one large message.
The proof works with an abstract local coloring extracted from translated cells. -/
namespace Two90

abbrev C := Fin 4

def lin (j x : C) : Bool := decide (j ≠ 0 ∧ x ≠ 0 ∧ x ≠ j)

theorem additivity (j x y : C) :
    lin j (x ^^^ y) = (lin j x ^^ lin j y) := by
  revert j x y
  decide +kernel

theorem complement (a b c : C) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    if c = a ∨ c = b then lin a c ≠ lin b c else lin a c = lin b c := by
  revert a b c
  decide +kernel

theorem four_packing (n m : Nat) (size : 4*m ≥ n) (disjoint : 4*m ≤ n) :
    n = 4*m := by omega

theorem three_neighbors (u v w r s : C)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (ru : r ≠ u) (rv : r ≠ v) (rw : r ≠ w)
    (su : s ≠ u) (sv : s ≠ v) (sw : s ≠ w) : r = s := by
  revert u v w r s; decide +kernel

/-- If three even words had distinct colors, a positive and a zero flip
would supply two distinct remaining colors. -/
theorem negative_same (z x y p q : C)
    (zx : z ≠ x) (zy : z ≠ y) (pq : p ≠ q)
    (pz : p ≠ z) (px : p ≠ x) (py : p ≠ y)
    (qz : q ≠ z) (qx : q ≠ x) (qy : q ≠ y) : x = y := by
  apply Classical.byContradiction; intro h
  exact pq (three_neighbors z x y p q zx zy h pz px py qz qx qy)

variable {V R : Type}
def Fits (read out : V → Bool) (color : V → C) :=
  ∃ l, ∀ v, read v = false → lin l (color v) = out v

def AllThree (read out : V → Bool) (color : V → C) :=
  ∀ a : C, a ≠ 0 → ∃ v, read v = false ∧ out v = true ∧ color v = a

def Separated (read out : V → Bool) (color : V → C) :=
  (∀ x, read x = false → out x = true → color x ≠ 0) ∧
  (∀ x y, read x = false → read y = false → out x = true → out y = false →
    color x ≠ color y) ∧
  (∀ x y z, read x = false → read y = false → read z = false →
    out x = true → out y = false → out z = false →
    color y ≠ 0 → color z ≠ 0 → color y = color z)

theorem partition {read out : V → Bool} {color : V → C}
    (h : Separated read out color) (bad : ¬ Fits read out color) :
    AllThree read out color ∧ (∀ j, color j ≠ 0 → read j = false → out j = true) := by
  obtain ⟨hp,hd,hn⟩ := h
  have positive : ∃ v, read v = false ∧ out v = true := by
    apply Classical.byContradiction; intro no
    apply bad
    refine ⟨0,fun v hv => ?_⟩
    have hf : out v ≠ true := fun e => no ⟨v,hv,e⟩
    simp [lin,Bool.eq_false_iff.mpr hf]
  obtain ⟨u,ru,pu⟩ := positive
  have only : ∀ j, color j ≠ 0 → read j = false → out j = true := by
    intro j nz rj
    cases ej : out j with
    | true => rfl
    | false =>
      apply False.elim
      apply bad
      refine ⟨color j,fun v rv => ?_⟩
      cases ev : out v with
      | true => simp [lin,nz,hp v rv ev,hd v j rv rj ev ej]
      | false =>
        by_cases e : color v = 0
        · simp [lin,e]
        · simp [lin,hn u v j ru rv rj pu ev ej e nz]
  refine ⟨?_,only⟩
  intro a na
  apply Classical.byContradiction; intro no
  apply bad
  refine ⟨a,fun v rv => ?_⟩
  cases ev : out v with
  | false =>
    have e : color v = 0 := by
      apply Classical.byContradiction; intro ne
      exact Bool.false_ne_true (ev.symm.trans (only v ne rv))
    simp [lin,e]
  | true =>
    have ne : color v ≠ a := fun e => no ⟨v,rv,ev,e⟩
    simp [lin,na,hp v rv ev,ne]

def tally (data : List V) (f : V → Bool) : Nat := (data.filter f).length
def err (out : V → Bool) (color : V → C) (a : C) (v : V) : Bool :=
  decide (lin a (color v) ≠ out v)

def pair (a b : C) (color : V → C) (x : V) : Bool :=
  decide (color x = a ∨ color x = b)

theorem small_fit {data : List V} {read out : V → Bool} {color : V → C}
    (h : Fits read out color) :
    ∃ l, tally data (err out color l) ≤ tally data read := by
  obtain ⟨l,h⟩ := h
  refine ⟨l,?_⟩
  induction data with
  | nil => simp [tally]
  | cons v data ih =>
    cases e : read v with
    | false => simpa [tally,err,e,h v e] using ih
    | true =>
      unfold tally at *
      by_cases ne : lin l (color v) = out v
      · simp [err,e,ne]; omega
      · simpa [err,e,ne] using ih

theorem budget_ineq {data : List V} {read out : V → Bool} {color : V → C}
    {a b : C} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : Separated read out color) (bad : ¬Fits read out color) :
    tally data (err out color a) + tally data (err out color b) +
      2*tally data (fun x => pair a b color x && read x) ≤
    tally data (pair a b color) + 2*tally data read := by
  have only := (partition h bad).2
  have localStep : ∀ x, pair a b color x = false → read x = false →
      err out color a x = false ∧ err out color b x = false := by
    intro x notpair hx
    simp [pair] at notpair
    by_cases z : color x = 0
    · have ox : out x = false := by
        cases e : out x with
        | false => rfl
        | true => exact (h.1 x hx e z).elim
      simp [err,lin,z,ox]
    · simp [err,lin,only x z hx,ha,hb,z,notpair.1,notpair.2]
  induction data with
  | nil => simp [tally]
  | cons x data ih =>
    generalize ea : err out color a = fa at *
    generalize eb : err out color b = fb at *
    have step : (if fa x then 1 else 0) + (if fb x then 1 else 0) +
       2*(if pair a b color x && read x then 1 else 0) ≤
       (if pair a b color x then 1 else 0) + 2*(if read x then 1 else 0) := by
      cases px : pair a b color x with
      | true =>
        have m := complement a b (color x) ha hb hab
        simp only [pair,decide_eq_true_eq] at px
        rw [if_pos px] at m
        rw [←ea,←eb]
        unfold err
        cases r : read x <;> cases oa : out x <;> cases sa : lin a (color x) <;>
          cases sb : lin b (color x) <;> simp_all
      | false =>
        cases hx : read x with
        | true => cases fa x <;> cases fb x <;> decide
        | false => obtain ⟨p,q⟩ := localStep x px hx; simp [p,q]
    unfold tally at *
    have incr (p : Prop) [Decidable p] (u : Nat) : (if p then u+1 else u) = u+(if p then 1 else 0) := by split <;> simp
    simp only [List.filter_cons,apply_ite List.length,List.length_cons]
    rw [incr (fa x = true),incr (fb x = true),incr ((pair a b color x && read x) = true),incr (pair a b color x = true),incr (read x = true)]
    omega

theorem repair {data : List V} {read out : V → Bool} {color : V → C}
    {a b : C} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : Separated read out color)
    (budget : tally data (pair a b color) ≤ 3)
    (blocker : ¬ Fits read out color →
      1 ≤ tally data (fun x => pair a b color x && read x)) :
    ∃ l, tally data (err out color l) ≤ tally data read := by
  by_cases ok : Fits read out color
  · exact small_fit ok
  have u := budget_ineq (data:=data) ha hb hab h ok
  have v := blocker ok
  by_cases low : tally data (err out color a) ≤ tally data read
  · exact ⟨a,low⟩
  · exact ⟨b,by omega⟩

theorem positive_count {data : List V} {f : V → Bool} {x : V}
    (mem : x ∈ data) (on : f x = true) : 1 ≤ tally data f := by
  have h := List.mem_filter.mpr (And.intro mem on)
  exact List.length_pos_of_mem h

theorem block_row {data : List V} {read out : V → Bool} {color : V → C}
    {a b : C} {x y : V} (hx : x ∈ data) (hy : y ∈ data)
    (ca : color x = a) (cb : color y = b)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (edge : ¬(read x = false ∧ read y = false ∧ out x = true ∧ out y = true))
    (h : Separated read out color) (bad : ¬ Fits read out color) :
    1 ≤ tally data (fun z => pair a b color z && read z) := by
  have only := (partition h bad).2
  cases rx : read x with
  | true => exact positive_count hx (by simp [pair,rx,ca])
  | false =>
    cases ry : read y with
    | true => exact positive_count hy (by simp [pair,ry,cb])
    | false =>
      exact (edge ⟨rx,ry,only x (ca ▸ ha) rx,only y (cb ▸ hb) ry⟩).elim

/-- The final step uses a single recoloring shared by all rows. -/
theorem common {data : List V} {read out : R → V → Bool} {color : V → C}
    {a b : C} {x y : V} (hx : x ∈ data) (hy : y ∈ data)
    (ca : color x = a) (cb : color y = b)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (budget : tally data (pair a b color) ≤ 3)
    (edge : ∀ i, ¬(read i x = false ∧ read i y = false ∧ out i x = true ∧ out i y = true))
    (sep : ∀ i, Separated (read i) (out i) color) :
    ∀ i, ∃ l, tally data (err (out i) color l) ≤ tally data (read i) :=
  fun i => repair ha hb hab (sep i) budget (block_row hx hy ca cb ha hb (edge i) (sep i))

end Two90
#print axioms Two90.additivity
#print axioms Two90.complement
#print axioms Two90.four_packing
#print axioms Two90.three_neighbors
#print axioms Two90.negative_same
#print axioms Two90.partition
#print axioms Two90.small_fit
#print axioms Two90.budget_ineq
#print axioms Two90.repair
#print axioms Two90.positive_count
#print axioms Two90.block_row
#print axioms Two90.common
