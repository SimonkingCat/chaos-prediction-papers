import Std

/-! R89. Selection of compatible frequencies for a pair of signs, followed
by algebraic checks of the three-output quadratic obstruction. -/

namespace Pair89

variable {X V : Type}

def total (f : X → Int) : List X → Int
  | [] => 0
  | x :: l => f x + total f l

theorem byPoint (l : List X) {f g : X → Int} (h : ∀ x, f x = g x) :
    total f l = total g l := by rw [funext h]

theorem zero (l : List X) (f : X → Int) (h : ∀ x ∈ l, f x = 0) :
    total f l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [total,h x (List.Mem.head _), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

theorem plus (l : List X) (f g : X → Int) :
    total (fun x => f x + g x) l = total f l + total g l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total, ih]; omega

theorem left (l : List X) (f : X → Int) (a : Int) :
    total (fun x => a * f x) l = a * total f l := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp [total, ih, Int.mul_add]

theorem right (l : List X) (f : X → Int) (a : Int) :
    total (fun x => f x * a) l = total f l * a := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp [total, ih, Int.add_mul]

theorem swap (l : List X) (m : List V) (f : X → V → Int) :
    total (fun x => total (f x) m) l = total (fun v => total (fun x => f x v) l) m := by
  induction l with
  | nil =>
    symm
    apply zero
    intros
    rfl
  | cons x l ih =>
    simp only [total,ih]
    exact (plus m (f x) (fun v => total (fun y => f y v) l)).symm

def corr (l : List X) (f g : X → Int) := total (fun x => f x * g x) l

variable (l : List X) (m : List V) (χ : V → X → Int)

/-- Reconstruction in unnormalized integer coefficients. -/
def Reconstruct (N : Int) : Prop :=
  ∀ (f : X → Int) (x : X), total (fun v => corr l f (χ v) * χ v x) m = N * f x

theorem selectOne {N : Int} (hn : N ≠ 0) (inv : Reconstruct l m χ N)
    (f g : X → Int) (h : corr l f g ≠ 0) :
    ∃ v ∈ m, corr l f (χ v) ≠ 0 ∧ corr l g (χ v) ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have z : total (fun v => corr l f (χ v) * corr l g (χ v)) m = 0 := by
    apply zero
    intro v hv
    by_cases h0 : corr l f (χ v) = 0
    · rw [h0, Int.zero_mul]
    · have h1 : corr l g (χ v) = 0 := Classical.byContradiction (fun h1 => no ⟨v,hv,h0,h1⟩)
      rw [h1, Int.mul_zero]
  have e : N * corr l f g = 0 := by
    calc
      _ = total (fun x => N * (f x * g x)) l := (left _ _ _).symm
      _ = total (fun x => total (fun v => corr l f (χ v) * χ v x * g x) m) l := by
        apply byPoint
        intro x
        rw [right, inv, Int.mul_assoc]
      _ = total (fun v => total (fun x => corr l f (χ v) * χ v x * g x) l) m :=
        swap _ _ (fun x v => corr l f (χ v) * χ v x * g x)
      _ = total (fun v => corr l f (χ v) * corr l g (χ v)) m := by
        apply byPoint
        intro v
        unfold corr
        rw [← left]
        apply byPoint
        intro x
        rw [Int.mul_assoc, Int.mul_comm (χ v x)]
      _ = 0 := z
  exact (Int.mul_ne_zero hn h) e

theorem pair {N : Int} (hn : N ≠ 0) (inv : Reconstruct l m χ N)
    (add : V → V → V) (mul : ∀ p q x, χ (add p q) x = χ p x * χ q x)
    (f g : X → Int) (w : V) (hw : corr l (fun x => f x * g x) (χ w) ≠ 0) :
    ∃ v ∈ m, corr l f (χ v) ≠ 0 ∧ corr l g (χ (add w v)) ≠ 0 := by
  have h : corr l f (fun x => g x * χ w x) ≠ 0 := by
    simpa only [corr,Int.mul_assoc] using hw
  obtain ⟨v,hv,q,r⟩ := selectOne l m χ hn inv f _ h
  exact ⟨v,hv,q,by simpa only [corr,mul,Int.mul_assoc] using r⟩

theorem extend {N : Int} (hn : N ≠ 0) (inv : Reconstruct l m χ N)
    (add : V → V → V) (mul : ∀ p q x, χ (add p q) x = χ p x * χ q x)
    (f g : X → Int) (gg : ∀ x, g x * g x = 1)
    (w : V) (hw : corr l f (χ w) ≠ 0) :
    ∃ v ∈ m, corr l g (χ v) ≠ 0 ∧ corr l (fun x => f x * g x) (χ (add w v)) ≠ 0 := by
  apply pair l m χ hn inv add mul g (fun x => f x * g x) w
  have id : (fun x => g x * (f x * g x)) = f := by
    funext x
    rw [Int.mul_comm (g x), Int.mul_assoc, gg, Int.mul_one]
  rwa [id]

theorem five {N : Int} (hn : N ≠ 0) (inv : Reconstruct l m χ N)
    (add : V → V → V) (mul : ∀ p q x, χ (add p q) x = χ p x * χ q x)
    (f g h : X → Int) (gg : ∀ x, g x * g x = 1) (hh : ∀ x, h x * h x = 1)
    (ff : corr l f f ≠ 0) :
    ∃ u v w, corr l f (χ u) ≠ 0 ∧ corr l g (χ v) ≠ 0 ∧ corr l h (χ w) ≠ 0 ∧
      corr l (fun x => f x * g x) (χ (add u v)) ≠ 0 ∧
      corr l (fun x => f x * h x) (χ (add u w)) ≠ 0 := by
  obtain ⟨u,_,hu,_⟩ := selectOne l m χ hn inv f f ff
  obtain ⟨v,_,hv,hv'⟩ := extend l m χ hn inv add mul f g gg u hu
  obtain ⟨w,_,hw,hw'⟩ := extend l m χ hn inv add mul f h hh u hu
  exact ⟨u,v,w,hu,hv,hw,hv',hw'⟩

/-- Boolean polarization. The argument needs no arbitrary field library. -/
structure Quad (A : Type) (add : A → A → A) where
  q : A → Bool
  b : A → A → Bool
  polar : ∀ x y, q (add x y) = (q x ^^ q y ^^ b x y)
  linear : ∀ x y z, b x (add y z) = (b x y ^^ b x z)
  sym : ∀ x y, b x y = b y x
  alt : ∀ x, b x x = false

variable {A : Type} {add : A → A → A}

theorem triple (f : Quad A add) (x y z : A) (rad : ∀ t, f.b t (add (add x y) z) = false) :
    (f.q (add (add x y) z) ^^ f.q x ^^ f.q y ^^ f.q z) = f.b x z := by
  have hx := rad x
  have hz := rad z
  rw [f.linear,f.linear,f.alt] at hx hz
  rw [f.sym z x,f.sym z y] at hz
  rw [f.polar,f.polar,f.sym _ z,f.linear,f.sym z x,f.sym z y]
  generalize f.b x y = a, f.b x z = b, f.b y z = c,
    f.q x = d, f.q y = e, f.q z = t at *
  revert a b c d e t
  decide +kernel

/-- x, y, z are the witnesses on the pair masks 12, 13, 23.
w is the witness on the triple mask. The singleton witnesses are fixed
by the three linear dependencies. -/
def oddSum (f g h : Quad A add) (x y z w : A) : Bool :=
  f.q (add (add x y) w) ^^ g.q (add (add x z) w) ^^ h.q (add (add y z) w) ^^
  (f.q x ^^ g.q x) ^^ (f.q y ^^ h.q y) ^^ (g.q z ^^ h.q z) ^^ (f.q w ^^ g.q w ^^ h.q w)

theorem regroup (a b c i j k p q r u v w : Bool) :
    (a ^^ b ^^ c ^^ (i ^^ j) ^^ (k ^^ p) ^^ (q ^^ r) ^^ (u ^^ v ^^ w)) =
    ((a ^^ i ^^ k ^^ u) ^^ (b ^^ j ^^ q ^^ v) ^^ (c ^^ p ^^ r ^^ w)) := by
  simp only [Bool.xor_comm, Bool.xor_left_comm]

theorem reduce (f g h : Quad A add) (x y z w : A)
    (r1 : ∀ t, f.b t (add (add x y) w) = false)
    (r2 : ∀ t, g.b t (add (add x z) w) = false)
    (r3 : ∀ t, h.b t (add (add y z) w) = false)
    (r12 : ∀ t, f.b x t = g.b x t) :
    oddSum f g h x y z w = h.b y w := by
  rw [oddSum,regroup,triple f x y w r1,triple g x z w r2,triple h y z w r3,r12]
  simp

theorem six (f g h : Quad A add) (x y z w : A)
    (r1 : ∀ t, f.b t (add (add x y) w) = false)
    (r2 : ∀ t, g.b t (add (add x z) w) = false)
    (r3 : ∀ t, h.b t (add (add y z) w) = false)
    (r12 : ∀ t, f.b x t = g.b x t) (missing : ∀ t, h.b t w = false) :
    oddSum f g h x y z w = false := by
  rw [reduce f g h x y z w r1 r2 r3 r12,missing]

end Pair89

#print axioms Pair89.byPoint
#print axioms Pair89.zero
#print axioms Pair89.plus
#print axioms Pair89.left
#print axioms Pair89.right
#print axioms Pair89.swap
#print axioms Pair89.selectOne
#print axioms Pair89.pair
#print axioms Pair89.extend
#print axioms Pair89.five
#print axioms Pair89.triple
#print axioms Pair89.regroup
#print axioms Pair89.reduce
#print axioms Pair89.six
