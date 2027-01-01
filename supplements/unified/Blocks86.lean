import Std

/-!
Integer resource core of the disjoint parity-block theorem.
The combinatorial counting bounds, circuit graph inequalities and the
availability of parity-segment circuits are external hypotheses.
-/
namespace Blocks86

def rate (b m : Nat) := min b m.log2

def lo (k n G : Nat) := max k (n-G)
def hi (n R : Nat) := min n R

def Fits (k n Q G R s : Nat) : Prop :=
  n ≤ Q ∧ k ≤ s ∧ s ≤ n ∧ s ≤ R ∧ n-s ≤ G

def chooseWidth (k n G R gate bit : Nat) :=
  if gate ≤ bit then lo k n G else hi n R

def ticks (h read gate bit x g w : Nat) := h + read*x + gate*g + bit*w
def delay (h read gate bit n s : Nat) := ticks h read gate bit n (n-s) s

theorem rate_iff {s b m : Nat} (hm : m ≠ 0) :
    s ≤ rate b m ↔ s ≤ b ∧ 2^s ≤ m := by
  rw [← Nat.le_log2 hm]
  unfold rate
  omega

/-- n total bits, k fixed parities, u largest cell size, z used words. -/
theorem largest_cell_bits {n k u z : Nat} (hk : k ≤ n)
    (cover : 2^n ≤ z*u) (count : u ≤ 2^(n-k)) :
    2^k ≤ z := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (n-k))
  rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  exact Nat.le_trans cover (Nat.mul_le_mul_left z count)

theorem width_bound {k z w b m : Nat} (hz : 2^k ≤ z)
    (hw : z ≤ 2^w) (hm : z ≤ m) (hb : w ≤ b) :
    k ≤ min w (rate b m) := by
  have kw := (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp (Nat.le_trans hz hw)
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos k) (Nat.le_trans hz hm)
  have kr := (rate_iff (s:=k) (b:=b) (Nat.ne_of_gt pos)).mpr
    ⟨Nat.le_trans kw hb,Nat.le_trans hz hm⟩
  omega

/-- e edges, a retained inputs, d retained gates, c components. -/
theorem edge_bound {n a d c e g w R : Nat}
    (needed : n ≤ a) (trim : d ≤ g) (connect : a+d-c ≤ e)
    (fanin : e ≤ 2*d) (outputs : c ≤ min w R) :
    n ≤ g + min w R := by omega

theorem fits_iff (k n Q G R s : Nat) :
    Fits k n Q G R s ↔ n ≤ Q ∧ lo k n G ≤ s ∧ s ≤ hi n R := by
  unfold Fits lo hi
  omega

theorem interval_iff (k n Q G R : Nat) :
    (∃ s, Fits k n Q G R s) ↔ n ≤ Q ∧ lo k n G ≤ hi n R := by
  constructor
  · rintro ⟨s,hs⟩
    rw [fits_iff] at hs
    omega
  · intro h
    exact ⟨lo k n G,(fits_iff ..).mpr ⟨h.1,Nat.le_refl _,h.2⟩⟩

theorem static_iff {k n : Nat} (hk : k ≤ n) (Q G R : Nat) :
    (∃ s, Fits k n Q G R s) ↔ n ≤ Q ∧ k ≤ R ∧ n ≤ G+R := by
  rw [interval_iff]
  unfold lo hi
  omega

theorem chosen_fits {k n Q G R : Nat} (can : ∃ s, Fits k n Q G R s)
    (gate bit : Nat) : Fits k n Q G R (chooseWidth k n G R gate bit) := by
  rw [interval_iff] at can
  rw [fits_iff]
  unfold chooseWidth
  split <;> omega

theorem ticks_mono (h read gate bit : Nat) {x y g d w b : Nat}
    (reads : x ≤ y) (gates : g ≤ d) (bits : w ≤ b) :
    ticks h read gate bit x g w ≤ ticks h read gate bit y d b := by
  unfold ticks
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left read reads) h)
      (Nat.mul_le_mul_left gate gates)) (Nat.mul_le_mul_left bit bits)

theorem delay_balance (h read gate bit n : Nat) {i j : Nat}
    (le : i ≤ j) (jn : j ≤ n) :
    delay h read gate bit n i + bit*(j-i) =
    delay h read gate bit n j + gate*(j-i) := by
  have left := congrArg (fun x => gate*x) (show n-i = n-j + (j-i) by omega)
  have right := congrArg (fun x => bit*x) (show j = i + (j-i) by omega)
  simp only [Nat.mul_add] at left right
  unfold delay ticks
  omega

theorem endpoint_optimal (h read gate bit : Nat) {k n Q G R s : Nat}
    (f : Fits k n Q G R s) :
    delay h read gate bit n (chooseWidth k n G R gate bit) ≤
    delay h read gate bit n s := by
  rw [fits_iff] at f
  have hn : hi n R ≤ n := Nat.min_le_left _ _
  unfold chooseWidth
  split
  · rename_i slowBit
    have eq := delay_balance h read gate bit n f.2.1 (Nat.le_trans f.2.2 hn)
    have le := Nat.mul_le_mul_right (s-lo k n G) slowBit
    omega
  · rename_i slowGate
    have eq := delay_balance h read gate bit n f.2.2 hn
    have le := Nat.mul_le_mul_right (hi n R-s) (Nat.le_of_not_ge slowGate)
    omega

/-- Compare a given encoder with the chosen endpoint for its locked blocks.
    q,g,w are actual reads, gates and bits. Q,G,b,m are caps.
    n is the raw length of the k blocks locked on the chosen largest cell. -/
theorem normalize (h read gate bit : Nat) {k n q g w Q G b m z a d c e : Nat}
    (kn : k ≤ n) (nq : n ≤ q) (hq : q ≤ Q) (hg : g ≤ G) (hw : w ≤ b)
    (words : z ≤ 2^w) (alphabet : z ≤ m) (parities : 2^k ≤ z)
    (needed : n ≤ a) (trim : d ≤ g) (connect : a+d-c ≤ e)
    (fanin : e ≤ 2*d) (components : 2^c ≤ z) :
    let R := rate b m
    let t := chooseWidth k n G R gate bit
    Fits k n Q G R t ∧
    delay h read gate bit n t ≤ ticks h read gate bit q g w := by
  let R := rate b m
  have kw : k ≤ min w R := width_bound parities words alphabet hw
  have cw : c ≤ min w R := width_bound components words alphabet hw
  have bound := edge_bound needed trim connect fanin cw
  let s := min n (min w R)
  have f : Fits k n Q G R s := by unfold Fits s; omega
  exact ⟨chosen_fits ⟨s,f⟩ gate bit,
    Nat.le_trans (endpoint_optimal h read gate bit f)
      (ticks_mono h read gate bit nq (by unfold s; omega) (by unfold s; omega))⟩

/-- Positive integer scale D. A full tick interval counts at equality. -/
theorem clock_price {D : Nat} (scale : 0 < D) (p : Nat → Nat)
    (up : ∀ i j, i ≤ j → p i ≤ p j) {x y : Nat} (faster : x ≤ y) :
    p (x / D) ≤ p (y / D) ∧ D * (y / D) ≤ y := by
  exact ⟨up _ _ (Nat.div_le_div_right faster),by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le scale).mp (Nat.le_refl _)⟩

def equalMax (a r Q G R : Nat) := min (min r (Q/a)) (min R ((G+R)/a))

theorem equal_iff {a : Nat} (pos : 0 < a) (r Q G R k : Nat) :
    (k ≤ r ∧ ∃ s, Fits k (k*a) Q G R s) ↔ k ≤ equalMax a r Q G R := by
  rw [static_iff (Nat.le_mul_of_pos_right k pos),
      ← Nat.le_div_iff_mul_le pos, ← Nat.le_div_iff_mul_le pos]
  unfold equalMax
  omega

theorem equal_attained {a : Nat} (pos : 0 < a) (r Q G R : Nat) :
    let k := equalMax a r Q G R
    k ≤ r ∧ ∃ s, Fits k (k*a) Q G R s := by
  exact (equal_iff pos r Q G R _).mpr (Nat.le_refl _)

theorem equal_min_price {a : Nat} (pos : 0 < a) (r Q G R p : Nat) :
    let k := equalMax a r Q G R
    (k ≤ r ∧ ∃ s, Fits k (k*a) Q G R s) ∧
    ∀ j s, j ≤ r → Fits j (j*a) Q G R s → p*(r-k) ≤ p*(r-j) := by
  refine ⟨equal_attained pos r Q G R,?_⟩
  intro j s jr h
  have le := (equal_iff pos r Q G R j).mp ⟨jr,s,h⟩
  exact Nat.mul_le_mul_left p (Nat.sub_le_sub_left le _)

/-- Per-block integer segment counts with the resulting gate total. -/
inductive Segments : List Nat → Nat → Nat → Prop
  | nil : Segments [] 0 0
  | cons {a i ns s g} : 1 ≤ i → i ≤ a → Segments ns s g →
      Segments (a::ns) (i+s) (a-i+g)

theorem segment_bounds {ns : List Nat} {s g : Nat} (h : Segments ns s g) :
    ns.length ≤ s ∧ s + g = ns.sum := by
  induction h with
  | nil => simp
  | cons one cap _ ih =>
    simp only [List.length_cons,List.sum_cons]
    omega

theorem segment_fill (ns : List Nat) (pos : ∀ n ∈ ns, 1 ≤ n)
    (s : Nat) (lower : ns.length ≤ s) (upper : s ≤ ns.sum) :
    Segments ns s (ns.sum-s) := by
  induction ns generalizing s with
  | nil =>
    simp at upper
    subst s
    exact Segments.nil
  | cons n ns ih =>
    have cap : 1 ≤ n := pos n (by simp)
    have ps : ∀ i ∈ ns, 1 ≤ i := fun i hi => pos i (List.mem_cons_of_mem _ hi)
    have size : ns.length ≤ ns.sum := by
      clear ih lower upper pos
      induction ns with
      | nil => simp
      | cons a xs aux =>
        have ha := ps a (by simp)
        have hx := aux (fun i hi => ps i (List.mem_cons_of_mem _ hi))
        simp only [List.length_cons,List.sum_cons]
        omega
    simp only [List.length_cons,List.sum_cons] at lower upper ⊢
    let i := min n (s-ns.length)
    have ha : 1 ≤ i := by unfold i; omega
    have hb : i ≤ n := Nat.min_le_left _ _
    have tail := ih ps (s-i) (by unfold i; omega) (by unfold i; omega)
    have h := Segments.cons ha hb tail
    rw [show i+(s-i) = s by unfold i; omega,
        show n-i+(ns.sum-(s-i)) = n+ns.sum-s by unfold i; omega] at h
    exact h

theorem chosen_segments (ns : List Nat) (pos : ∀ n ∈ ns, 1 ≤ n)
    (Q G R gate bit : Nat) (can : ∃ s, Fits ns.length ns.sum Q G R s) :
    let s := chooseWidth ns.length ns.sum G R gate bit
    Segments ns s (ns.sum-s) := by
  have f := chosen_fits can gate bit
  exact segment_fill ns pos _ f.2.1 f.2.2.1

end Blocks86

#print axioms Blocks86.rate_iff
#print axioms Blocks86.largest_cell_bits
#print axioms Blocks86.width_bound
#print axioms Blocks86.edge_bound
#print axioms Blocks86.fits_iff
#print axioms Blocks86.interval_iff
#print axioms Blocks86.static_iff
#print axioms Blocks86.chosen_fits
#print axioms Blocks86.ticks_mono
#print axioms Blocks86.delay_balance
#print axioms Blocks86.endpoint_optimal
#print axioms Blocks86.normalize
#print axioms Blocks86.clock_price
#print axioms Blocks86.equal_iff
#print axioms Blocks86.equal_attained
#print axioms Blocks86.equal_min_price
#print axioms Blocks86.segment_bounds
#print axioms Blocks86.segment_fill
#print axioms Blocks86.chosen_segments
