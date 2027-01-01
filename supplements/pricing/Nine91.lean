import Std

namespace Nine91

-- With at least one probe, shorter branches may be padded by ignored reads.
inductive Tree (I : Type) : Nat → Type where
  | leaf (answer : Bool) : Tree I 0
  | ask {d : Nat} (i : I) (next : Bool → Tree I d) : Tree I (d + 1)

variable {X I : Type} (probe : I → X → Bool) (target : X → Bool)

def run {d : Nat} (tree : Tree I d) (x : X) : Bool :=
  match tree with
  | .leaf a => a
  | .ask i k => run (k (probe i x)) x

def good : Nat → (X → Prop) → Prop
  | 0, A => ∃ a : Bool, ∀ x, A x → a = target x
  | d + 1, A => ∃ i, ∀ b : Bool, good d (fun x => A x ∧ probe i x = b)

theorem correct {d : Nat} (tree : Tree I d) (A : X → Prop)
    (h : ∀ x, A x → run probe tree x = target x) : good probe target d A := by
  induction tree generalizing A with
  | leaf answer => exact ⟨answer, h⟩
  | ask i k ih =>
    refine ⟨i, fun b => ih b _ ?_⟩
    intro x hx
    have ht := h x hx.1
    simp only [run, hx.2] at ht
    exact ht

theorem complete (d : Nat) (A : X → Prop) (h : good probe target d A) :
    ∃ tree : Tree I d, ∀ x, A x → run probe tree x = target x := by
  induction d generalizing A with
  | zero =>
    obtain ⟨a, ha⟩ := h
    exact ⟨.leaf a, ha⟩
  | succ d ih =>
    obtain ⟨i, hi⟩ := h
    have sub := fun b => ih _ (hi b)
    let k := fun b => Classical.choose (sub b)
    have hk := fun b => Classical.choose_spec (sub b)
    exact ⟨.ask i k, fun x hx => hk (probe i x) x ⟨hx, rfl⟩⟩

-- For a fixed partition, take the entire family accepted on every cell.
theorem separation {S C M : Type} (req : S → X → Bool) (label : X → M)
    (covers : C → S → Prop) (d : Nat) :
    (∃ F : S → Prop,
      (∀ s, F s → ∀ m, ∃ t : Tree I d, ∀ x, label x = m → run probe t x = req s x) ∧
      (∀ c, ∃ s, F s ∧ ¬ covers c s)) ↔
    ∀ c, ∃ s, (∀ m, good probe (req s) d (fun x => label x = m)) ∧ ¬ covers c s := by
  constructor
  · rintro ⟨F, feasible, misses⟩ c
    obtain ⟨s, hs, bad⟩ := misses c
    refine ⟨s, fun m => ?_, bad⟩
    obtain ⟨t, ht⟩ := feasible s hs m
    exact correct probe (req s) t _ ht
  · intro h
    refine ⟨fun s => ∀ m, good probe (req s) d (fun x => label x = m), ?_, h⟩
    exact fun s hs m => complete probe (req s) d _ (hs m)

-- Complement of the candidate set left after the last transposed intersection.
theorem transpose {S C : Type} (pool : S → Prop) (alive : C → Prop)
    (covers : C → S → Prop) :
    (¬ ∃ y, pool y ∧ ∀ c, alive c → ¬ covers c y) ↔
    (∀ y, pool y → ∃ c, alive c ∧ covers c y) := by
  classical
  constructor
  · intro h y hy
    apply Classical.byContradiction
    intro he
    exact h ⟨y, hy, fun c hc hit => he ⟨c, hc, hit⟩⟩
  · rintro h ⟨y, hy, bad⟩
    obtain ⟨c, hc, hit⟩ := h y hy
    exact bad c hc hit

end Nine91

#print axioms Nine91.correct
#print axioms Nine91.complete
#print axioms Nine91.separation
#print axioms Nine91.transpose
