import Std

/- Finite observation systems. A vertex is an actual hidden state together
   with the current tag. U,V,W are the supports of one common schedule.
   Values are scaled to integers. -/
namespace General92
variable {X : Type}
abbrev Support (X : Type) := X → Prop
abbrev Edges (X : Type) := X → X → Int → Prop
variable {U V W : Support X} {A B : Edges X} {f g h f' g' : X → Int}

def Best (U : Support X) (f : X → Int) (m : Int) : Prop :=
    (∀ x, U x → f x ≤ m) ∧ (∃ x, U x ∧ f x = m)

def Step (U V : Support X) (A : Edges X) (f g : X → Int) : Prop :=
    (∀ x y c, U x → A x y c → V y ∧ f x + c ≤ g y) ∧
    (∀ y, V y → ∃ x c, U x ∧ A x y c ∧ f x + c = g y)

def Compose (A B : Edges X) : Edges X :=
    fun x z c => ∃ y a b, A x y a ∧ B y z b ∧ a + b = c

theorem compose (a : Step U V A f g) (b : Step V W B g h) :
    Step U W (Compose A B) f h := by
  constructor
  · intro x z c hx e
    obtain ⟨y,i,j,l,r,eq⟩ := e
    obtain ⟨hy,p⟩ := a.1 x y i hx l
    obtain ⟨hz,q⟩ := b.1 y z j hy r
    exact ⟨hz,by omega⟩
  · intro z hz
    obtain ⟨y,j,hy,r,q⟩ := b.2 z hz
    obtain ⟨x,i,hx,l,p⟩ := a.2 y hy
    exact ⟨x,i+j,hx,⟨y,i,j,l,r,rfl⟩,by omega⟩

theorem order_step (a : Step U V A f g) (b : Step U V A f' g') {k : Int}
    (h₀ : ∀ x, U x → f x ≤ f' x + k) :
    ∀ y, V y → g y ≤ g' y + k := by
  intro y hy
  obtain ⟨x,i,hx,l,p⟩ := a.2 y hy
  have q := (b.1 x y i hx l).2
  specialize h₀ x hx
  omega

theorem order_best {m m' k : Int} (a : Best U f m) (b : Best U f' m')
    (h₀ : ∀ x, U x → f x ≤ f' x + k) : m ≤ m' + k := by
  obtain ⟨x,hx,r⟩ := a.2
  have s := b.1 x hx
  specialize h₀ x hx
  omega

def Raise (f : X → Int) (m cap : Int) : X → Int :=
    fun x => max (f x) (m-cap)

theorem raise_exact {m cap : Int} (a : Best V g m) (pos : 0 ≤ cap) :
    Best V (Raise g m cap) m := by
  constructor
  · intro x hx
    unfold Raise
    have p := a.1 x hx
    omega
  · obtain ⟨x,hx,q⟩ := a.2
    exact ⟨x,hx,by unfold Raise; omega⟩

theorem ramp (a : Step U V A f g) {m bound : Int} (best : Best U f m)
    (bounded : ∀ x y c, U x → A x y c → 0 ≤ c ∧ c ≤ bound)
    (total : ∀ x, U x → ∃ y c, A x y c)
    {k : Int} (next : Best V g k) : m ≤ k ∧ k ≤ m + bound := by
  obtain ⟨x,hx,q⟩ := best.2
  obtain ⟨y,c,l⟩ := total x hx
  obtain ⟨hy,p⟩ := a.1 x y c hx l
  have r := next.1 y hy
  have t := bounded x y c hx l
  obtain ⟨z,hz,s⟩ := next.2
  obtain ⟨u,i,hu,e,j⟩ := a.2 z hz
  have v := bounded u z i hu e
  have w := best.1 u hu
  omega

theorem finite_deficit {m cap : Int} (a : Best V g m) (pos : 0 ≤ cap)
    (x : X) (hx : V x) :
    0 ≤ m - Raise g m cap x ∧ m - Raise g m cap x ≤ cap := by
  unfold Raise
  have p := a.1 x hx
  omega

theorem transfer_ledger (a : Step U V A f g) (b : Step U V A f' g') {k loss m cap : Int}
    (prev : ∀ x, U x → f x ≤ f' x ∧ f' x ≤ f x + k)
    (err : ∀ y, V y → Raise g' m cap y ≤ g' y + loss) :
    ∀ y, V y → g y ≤ Raise g' m cap y ∧ Raise g' m cap y ≤ g y + (k + loss) := by
  intro y hy
  have p := order_step a b (k:=0) (by intro x hx; simpa using (prev x hx).1) y hy
  have q := order_step b a (k:=k) (fun x hx => (prev x hx).2) y hy
  specialize err y hy
  unfold Raise at *
  omega

-- The untruncated scores win and the raised scores have the same support.
theorem all_horizons (S : Nat → Support X) (E : Nat → Edges X)
    (real lifted raw : Nat → X → Int) (mx debt : Nat → Int) (cap : Int)
    (start : ∀ x, S 0 x → real 0 x = lifted 0 x) (zero : debt 0 = 0)
    (a : ∀ t, Step (S t) (S (t+1)) (E t) (real t) (real (t+1)))
    (b : ∀ t, Step (S t) (S (t+1)) (E t) (lifted t) (raw t))
    (clip : ∀ t, lifted (t+1) = Raise (raw t) (mx (t+1)) cap)
    (err : ∀ t y, S (t+1) y → lifted (t+1) y ≤ raw t y + (debt (t+1) - debt t))
    (n : Nat) :
    ∀ x, S n x → real n x ≤ lifted n x ∧ lifted n x ≤ real n x + debt n := by
  induction n with
  | zero => intro x hx; simp [start x hx,zero]
  | succ t ih =>
    rw [clip t]
    have p := transfer_ledger (a t) (b t) (loss:=debt (t+1)-debt t)
      (m:=mx (t+1)) (cap:=cap) ih (by rw [←clip t]; exact err t)
    intro x hx
    specialize p x hx
    exact ⟨p.1,by have := p.2; omega⟩

theorem interval {u v d : Int} (a : Best U f u) (b : Best U g v)
    (s : ∀ x, U x → f x ≤ g x ∧ g x ≤ f x+d) : v-d ≤ u ∧ u ≤ v := by
  have p := order_best b a (k:=d) (fun x hx => (s x hx).2)
  have q := order_best a b (k:=0) (by intro x hx; simpa using (s x hx).1)
  omega

-- A total relation from every origin to every endpoint controls the
-- spread of a whole block regardless of the incoming nonuniform scores.
theorem mixing (a : Step U V A f g) {m m' cap : Int}
    (pre : Best U f m) (post : Best V g m')
    (bounded : ∀ x y c, U x → A x y c → 0 ≤ c ∧ c ≤ cap)
    (dense : ∀ x y, U x → V y → ∃ c, A x y c) :
    ∀ y, V y → Raise g m' cap y = g y := by
  obtain ⟨x,hx,r⟩ := pre.2
  obtain ⟨z,hz,s⟩ := post.2
  obtain ⟨w,c,hw,e,i⟩ := a.2 z hz
  have p := bounded w z c hw e
  have q := pre.1 w hw
  intro y hy
  obtain ⟨j,l⟩ := dense x y hx hy
  have t := (a.1 x y j hx l).2
  have v := bounded x y j hx l
  unfold Raise
  omega


-- A full-clock lower price certificate on an arbitrary graph of ledgers.
-- The word relation need not be finite. A return has the same support
-- as its start, not necessarily the same vector of scores.
inductive Reach (R : X → X → Prop) : X → Nat → X → Prop
| stop (x) : Reach R x 0 x
| next {x y z n} : R x y → Reach R y n z → Reach R x (n+1) z

variable {R : X → X → Prop} {cost : X → Int} {p : Int}

def BoundedBelow (R : X → X → Prop) (cost : X → Int) (p : Int) : Prop :=
  ∀ x, ∃ b : Int, ∀ n y, Reach R x n y → b + p*n ≤ cost y

def Dual (R : X → X → Prop) (cost : X → Int) (p : Int) (H : X → Int) : Prop :=
  (∀ x, H x ≤ cost x) ∧ (∀ x y, R x y → H x + p ≤ H y)

theorem lower_certificate {H : X → Int} (cert : Dual R cost p H) {n : Nat} {x y : X}
    (path : Reach R x n y) : H x + p*n ≤ cost y := by
  induction path with
  | stop x => simpa using cert.1 x
  | @next x y z n e _ ih =>
    have h := cert.2 x y e
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
    omega

theorem nat_minimum (P : Nat → Prop) (m : Nat) (hm : P m) :
    ∃ n, P n ∧ ∀ k, P k → n ≤ k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : ∃ k, k < m ∧ P k
    · obtain ⟨k,hk,p₁⟩ := e
      exact ih k hk p₁
    · refine ⟨m,hm,?_⟩
      intro k hp
      apply Classical.byContradiction; intro lt
      exact e ⟨k,by omega,hp⟩

theorem opt_exists (bounds : BoundedBelow R cost p) (x : X) :
    ∃ h : Int, (∃ n y, Reach R x n y ∧ h + p*n = cost y) ∧
      ∀ n y, Reach R x n y → h + p*n ≤ cost y := by
  obtain ⟨b,lb⟩ := bounds x
  let P := fun t : Nat => ∃ n y, Reach R x n y ∧ (t : Int) + b + p*n = cost y
  have now : b ≤ cost x := by simpa using lb 0 x (.stop x)
  have start : P (cost x - b).toNat := by
    refine ⟨0,x,.stop x,?_⟩
    simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero]
    omega
  obtain ⟨j,hj,least⟩ := nat_minimum P _ start
  refine ⟨j+b,hj,?_⟩
  intro n y path
  have e := lb n y path
  have w : P (cost y - p*n - b).toNat := ⟨n,y,path,by omega⟩
  have := least _ w
  omega

theorem bellman_dual :
    BoundedBelow R cost p ↔ ∃ H : X → Int, Dual R cost p H := by
  constructor
  · intro bounds
    let H := fun x => Classical.choose (opt_exists bounds x)
    have ok := fun x => Classical.choose_spec (opt_exists bounds x)
    refine ⟨H,?_,?_⟩
    · intro x
      simpa [H] using (ok x).2 0 x (.stop x)
    · intro x y edge
      obtain ⟨n,z,path,h⟩ := (ok y).1
      have l := (ok x).2 (n+1) z (.next edge path)
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one] at l
      unfold H
      omega
  · rintro ⟨H,cert⟩ x
    exact ⟨H x,fun _ _ path => lower_certificate cert path⟩

def Close (R : X → X → Prop) (cost : X → Int) (accepted : Nat → Int → Prop) : Prop :=
  ∀ x, ∃ slack : Int, ∀ n y, Reach R x n y →
    ∃ m k, n ≤ m ∧ accepted m k ∧ k ≤ cost y + slack

def Pump (R : X → X → Prop) (cost : X → Int) (accepted : Nat → Int → Prop) : Prop :=
  ∀ m k, accepted m k → ∃ x, ∀ j : Nat,
    ∃ y, Reach R x (m*j) y ∧ cost y ≤ k*j

theorem return_duality {accepted : Nat → Int → Prop}
    (complete : Close R cost accepted) (repeatable : Pump R cost accepted) (price : 0 ≤ p) :
    (∀ m k, accepted m k → p*m ≤ k) ↔ ∃ H, Dual R cost p H := by
  constructor
  · intro hp
    apply bellman_dual.mp
    intro x
    obtain ⟨s,a⟩ := complete x
    refine ⟨-s,?_⟩
    intro n y path
    obtain ⟨m,k,hn,ha,hk⟩ := a n y path
    have t := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hn) price
    have v := hp m k ha
    omega
  · rintro ⟨H,cert⟩ m k ha
    obtain ⟨x,path⟩ := repeatable m k ha
    let j := (-H x).toNat+1
    obtain ⟨y,r,b⟩ := path j
    have a := lower_certificate cert r
    rw [Int.natCast_mul,←Int.mul_assoc] at a
    apply Classical.byContradiction; intro lt
    have z : k+1 ≤ p*m := by omega
    have big := Int.mul_le_mul_of_nonneg_right z (by omega : 0 ≤ (j : Int))
    rw [Int.add_mul,Int.one_mul] at big
    have e : -H x < (j:Int) := by unfold j; omega
    omega


-- Three constant histories, two labels. For one block of fixed labels
-- let x denote the exempt credit, y,z the two charged credits.
def energy (x y z : Int) := x^2+y^2+z^2

theorem epoch_energy (x y z h L : Int) (sum : x+y+z = 3*h) (nx : 0 ≤ x) (nl : 0 ≤ L) :
    6*h*(L-h) ≤ energy (x+2*L) (y-L) (z-L) - energy x y z := by
  have cross := Int.mul_nonneg nx nl
  have sq : 0 ≤ (L-h)*(L-h) := by
    by_cases e : 0 ≤ L-h
    · exact Int.mul_nonneg e e
    · have t := Int.mul_nonneg (by omega : 0 ≤ h-L) (by omega : 0 ≤ h-L)
      grind
  unfold energy
  have eq : (x+2*L)^2+(y-L)^2+(z-L)^2 - (x^2+y^2+z^2) =
      6*h*(L-h) + 6*(x*L) + 6*((L-h)*(L-h)) := by grind
  omega

theorem drop_credit (x y z w h : Int) (sum : x+y+z=3*h)
    (ny : 0 ≤ y) (nz : 0 ≤ z) (nw : 0 ≤ w) :
    energy x y z ≤ energy (x-3*w) y z + 18*w*h := by
  have a := Int.mul_nonneg nw ny
  have b := Int.mul_nonneg nw nz
  have c := Int.mul_nonneg nw nw
  unfold energy
  have eq : (x-3*w)^2+y^2+z^2 + 18*w*h =
      x^2+y^2+z^2 + 6*(w*y) + 6*(w*z) + 9*(w*w) := by grind
  omega

theorem energy_cap (x y z h : Int) (sum : x+y+z=3*h)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (nz : 0 ≤ z) : energy x y z ≤ 9*h^2 := by
  have a := Int.mul_nonneg nx ny
  have b := Int.mul_nonneg ny nz
  have c := Int.mul_nonneg nz nx
  unfold energy
  have eq : 9*h^2 = x^2+y^2+z^2 + 2*(x*y) + 2*(y*z) + 2*(z*x) := by grind
  omega

theorem next_credit (x y z w h L : Int) (sum : x+y+z=3*h)
    (nx : 0 ≤ x) (nw : 0 ≤ w) (nl : 0 ≤ L) (hy : L ≤ y) (hz : L ≤ z)
    (r : Int) (choice :
     r = energy (x+2*L-3*w) (y-L) (z-L) ∨
     r = energy (x+2*L) (y-L-3*w) (z-L) ∨
     r = energy (x+2*L) (y-L) (z-L-3*w)) :
    6*h*(L-h) ≤ r - energy x y z + 18*w*h := by
  have u := epoch_energy x y z h L sum nx nl
  rcases choice with e | e | e
  · have d := drop_credit (x+2*L) (y-L) (z-L) w h (by omega) (by omega) (by omega) nw
    omega
  · have d := drop_credit (y-L) (x+2*L) (z-L) w h (by omega) (by omega) (by omega) nw
    unfold energy at *
    omega
  · have d := drop_credit (z-L) (y-L) (x+2*L) w h (by omega) (by omega) (by omega) nw
    unfold energy at *
    omega

inductive Epochs (w : Int) : Int → Int → Int → Prop
| finish {h q L} : 0 < h → 0 ≤ q → q ≤ 9*h^2 → 2*L ≤ 3*h → Epochs w h q L
| link {h q r L t} : 0 < h → 0 ≤ q → 6*h*(L-h) ≤ r-q+18*w*h →
    Epochs w (h-w) r t → Epochs w h q (L+t)

theorem epoch_pos {h q t w : Int} (s : Epochs w h q t) : 0 < h ∧ 0 ≤ q := by
  cases s with
  | finish a b _ _ => exact ⟨a,b⟩
  | link a b _ _ => exact ⟨a,b⟩

theorem horizon {h q t w : Int} (nw : 0 ≤ w) (s : Epochs w h q t) :
    w*q ≤ 3*h*(h^2+7*w*h-2*w*t) := by
  induction s with
  | @finish h q L pos _ eq dur =>
    have p := Int.mul_le_mul_of_nonneg_left eq nw
    have a := Int.mul_le_mul_of_nonneg_left dur (Int.mul_nonneg nw (by omega : 0 ≤ 3*h))
    have b := Int.mul_nonneg (by omega : 0 ≤ 3*h) (Int.mul_nonneg (by omega : 0 ≤ h) (by omega : 0 ≤ h))
    have c := Int.mul_nonneg nw (Int.mul_nonneg (by omega : 0 ≤ h) (by omega : 0 ≤ h))
    grind
  | @link h q r L t pos _ step tail ih =>
    have hp := epoch_pos tail
    have nn : 0 ≤ (h-w)^2+7*w*(h-w)-2*w*t := by
      apply Int.le_of_mul_le_mul_left (a:=3*(h-w))
      · rw [Int.mul_zero]
        exact Int.le_trans (Int.mul_nonneg nw hp.2) ih
      · omega
    have a := Int.mul_le_mul_of_nonneg_right (by omega : 3*(h-w) ≤ 3*h) nn
    have b := Int.mul_le_mul_of_nonneg_left step nw
    grind

theorem prefix_barrier {h t w : Int} (nw : 0 ≤ w)
    (s : Epochs w h (energy h h h) t) : 2*w*t ≤ h^2+7*w*h := by
  have hp := epoch_pos s
  have v : 0 ≤ h^2+7*w*h-2*w*t := by
    apply Int.le_of_mul_le_mul_left (a:=3*h)
    · rw [Int.mul_zero]
      exact Int.le_trans (Int.mul_nonneg nw hp.2) (horizon nw s)
    · omega
  omega


-- The shrinking schedule. All times and prices can share an integer unit.
theorem warmup {B w : Int} (hw : 0 ≤ w) {M : Int} (setup : B = 3*M) :
    let d := B+3*w
    let x := d-M-3*w-2*M
    let y := d+2*M-2*M-3*w
    let z := d-M+4*M
    0 ≤ x ∧ B ≤ y ∧ 2*B+2*w ≤ z := by
  dsimp
  omega

theorem shrink {x y z L w : Int} (nx : 0 ≤ x) (hy : L ≤ y)
    (hz : 2*L+2*w ≤ z) :
    0 ≤ y-L ∧ L-w ≤ z-L-3*w ∧ 2*(L-w)+2*w ≤ x+2*L := by
  omega

theorem length_credit {w L T : Int} (hw : 0 ≤ w)
    (s : (L-w)^2 ≤ 2*w*T+4*w^2) : L^2 ≤ 2*w*(T+L)+4*w^2 := by
  have sq := Int.mul_nonneg hw hw
  grind

theorem ceiling_round {B t realStart service realService charge : Int}
    (old : 0 ≤ B - realStart + 3*realService - 3*charge)
    (hs : realService ≤ service) (ht : t ≤ realStart + 3) :
    0 ≤ B + 3 - t + 3*service - 3*charge := by omega

end General92

#print axioms General92.compose
#print axioms General92.order_step
#print axioms General92.order_best
#print axioms General92.raise_exact
#print axioms General92.ramp
#print axioms General92.finite_deficit
#print axioms General92.transfer_ledger
#print axioms General92.all_horizons
#print axioms General92.interval
#print axioms General92.mixing
#print axioms General92.lower_certificate
#print axioms General92.nat_minimum
#print axioms General92.opt_exists
#print axioms General92.bellman_dual
#print axioms General92.return_duality
#print axioms General92.epoch_energy
#print axioms General92.drop_credit
#print axioms General92.energy_cap
#print axioms General92.next_credit
#print axioms General92.epoch_pos
#print axioms General92.horizon
#print axioms General92.prefix_barrier
#print axioms General92.warmup
#print axioms General92.shrink
#print axioms General92.length_credit
#print axioms General92.ceiling_round
