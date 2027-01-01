import Std

/-!
第 89 轮。二位摘要的四频率刚性。
Signed incidence geometry after restriction to the biased hyperplane.
All quantities used for the density inequalities are integer counts.
-/
namespace Binary89

/-- Four signed Fourier averages of magnitude at most M must sum to 2a. -/
theorem peak (a M : Int) (bounds : 2*a ≤ 4*M) : a ≤ 2*M := by omega

/-- The larger side of the hyperplane has relative density at least 3/8. -/
theorem slice (a b N : Nat) (full : 4*a ≥ 2*N)
    (bias : 4*b ≥ 3*a) : 8*b ≥ 3*N := by omega

/-- For two balanced signs, m = 4 × correlation.
The hypothesis expresses the exact size of their joint success set. -/
theorem overlap (a n both m : Int) (hn : 0 < n)
    (large : 3*n ≤ 8*a) (agreement : a ≤ both)
    (moment : 16*both = (4+m)*n) : 2 ≤ m := by
  apply Classical.byContradiction
  intro h
  have lim := Int.mul_le_mul_of_nonneg_right (show 4+m ≤ 5 by omega) (show 0 ≤ n by omega)
  omega

theorem saturated (a n both : Nat) (large : 3*n ≤ 8*a)
    (agreement : a ≤ both) (sharp : 16*both = 6*n) : a = both := by omega

/-- Distinct signed four-point spectra intersect in at most two points.
If their correlation is at least 1/2, both signs on the overlap agree. -/
theorem match_pair (hits mismatch : Int)
    (h : hits ≤ 2) (k : 0 ≤ mismatch) (l : hits - 2*mismatch ≥ 2) :
    hits = 2 ∧ mismatch = 0 := by omega

/-- Three planes meeting pairwise on disjoint lines would each have odd parity. -/
theorem no_triangle (a b c d e f : Bool)
    (p : (a ^^ b ^^ c ^^ d) = true)
    (q : (a ^^ b ^^ e ^^ f) = true)
    (r : (c ^^ d ^^ e ^^ f) = true) : False := by
  revert a b c d e f
  decide +kernel

def maj (a b c : Bool) := (a && b) || (a && c) || (b && c)

def signVal (v : Bool) : Int := if v then 1 else -1

/-- On any three frequencies of a signed plane the function is the majority. -/
theorem majority (a b c : Bool) :
    signVal a + signVal b + signVal c - signVal (a ^^ b ^^ c) =
    2 * signVal (maj a b c) := by
  revert a b c
  decide +kernel

variable {I V : Type} {S : I → V → Prop}

def Edge (S : I → V → Prop) (i j : I) (x y : V) :=
  x ≠ y ∧ ∀ z, S i z ∧ S j z ↔ z = x ∨ z = y

theorem ends {i j : I} {a b : V} (h : Edge S i j a b) :
    S i a ∧ S j a ∧ S i b ∧ S j b := by
  have p := (h.2 a).mpr (Or.inl rfl)
  have q := (h.2 b).mpr (Or.inr rfl)
  exact ⟨p.1,p.2,q.1,q.2⟩

def Odd (S : I → V → Prop) (neg : V → Bool) :=
  ∀ (i : I) (a b c d : V), S i a → S i b → S i c → S i d →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (neg a ^^ neg b ^^ neg c ^^ neg d) = true

def Meets (S : I → V → Prop) := ∀ i j, i ≠ j → ∃ x y, Edge S i j x y

theorem triple {neg : V → Bool} (odd : Odd S neg) (meet : Meets S)
    (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ x, S i x ∧ S j x ∧ S k x := by
  obtain ⟨a,b,h⟩ := meet i j ij
  obtain ⟨c,d,g⟩ := meet i k ik
  obtain ⟨e,f,r⟩ := meet j k jk
  obtain ⟨ia,ja,ib,jb⟩ := ends h
  obtain ⟨ic,kc,id,kd⟩ := ends g
  obtain ⟨je,ke,jf,kf⟩ := ends r
  apply Classical.byContradiction
  intro bad
  have ac : a ≠ c := fun t => bad ⟨a,ia,ja,t.symm ▸ kc⟩
  have ad : a ≠ d := fun t => bad ⟨a,ia,ja,t.symm ▸ kd⟩
  have bc : b ≠ c := fun t => bad ⟨b,ib,jb,t.symm ▸ kc⟩
  have bd : b ≠ d := fun t => bad ⟨b,ib,jb,t.symm ▸ kd⟩
  have ae : a ≠ e := fun t => bad ⟨a,ia,ja,t.symm ▸ ke⟩
  have af : a ≠ f := fun t => bad ⟨a,ia,ja,t.symm ▸ kf⟩
  have be : b ≠ e := fun t => bad ⟨b,ib,jb,t.symm ▸ ke⟩
  have bf : b ≠ f := fun t => bad ⟨b,ib,jb,t.symm ▸ kf⟩
  have ce : c ≠ e := fun t => bad ⟨c,ic,t.symm ▸ je,kc⟩
  have cf : c ≠ f := fun t => bad ⟨c,ic,t.symm ▸ jf,kc⟩
  have de : d ≠ e := fun t => bad ⟨d,id,t.symm ▸ je,kd⟩
  have df : d ≠ f := fun t => bad ⟨d,id,t.symm ▸ jf,kd⟩
  exact no_triangle _ _ _ _ _ _
    (odd i a b c d ia ib ic id h.1 ac ad bc bd g.1)
    (odd j a b e f ja jb je jf h.1 ae af be bf r.1)
    (odd k c d e f kc kd ke kf g.1 ce cf de df r.1)

variable {X : Type}

def MajorityLaw (S : I → V → Prop) (w : X → V → Bool) (g : X → I → Bool) :=
  ∀ (i : I) (a b c : V), S i a → S i b → S i c → a ≠ b → a ≠ c → b ≠ c →
    ∀ x, g x i = maj (w x a) (w x b) (w x c)

def Together (g : X → I → Bool) :=
  ∀ (x : X) (i j k : I), i ≠ j → g x i = true → g x j = true → g x k = true

/-- The signed character values can be assigned a 2-2 split if the
four frequency vectors are independent.  Independence here is stated by
excluding singleton, pair, triple and four-term dependencies. -/
def FreeSplit (w : X → V → Bool) (zero : V) (sum3 : V → V → V → V) :=
  ∀ a b c d, a ≠ zero → b ≠ zero → c ≠ zero → d ≠ zero →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    sum3 a b c ≠ zero → sum3 a b d ≠ zero →
    sum3 a c d ≠ zero → sum3 b c d ≠ zero → sum3 a b c ≠ d →
    ∃ x, w x a = true ∧ w x b = true ∧ w x c = false ∧ w x d = false

def Closed (S : I → V → Prop) (sum3 : V → V → V → V) :=
  ∀ i a b c, S i a → S i b → S i c → S i (sum3 a b c)

theorem four {neg : V → Bool} (odd : Odd S neg) (meet : Meets S)
    {zero : V} {sum3 : V → V → V → V} (nz : ∀ i, ¬S i zero) (cl : Closed S sum3)
    {w : X → V → Bool} {g : X → I → Bool}
    (split : FreeSplit w zero sum3) (law : MajorityLaw S w g) (agree : Together g)
    (i j k l : I) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∃ x, S i x ∧ S j x ∧ S k x ∧ S l x := by
  obtain ⟨a,ia,ja,ka⟩ := triple odd meet i j k ij ik jk
  obtain ⟨b,ib,jb,lb⟩ := triple odd meet i j l ij il jl
  obtain ⟨c,ic,kc,lc⟩ := triple odd meet i k l ik il kl
  obtain ⟨d,jd,kd,ld⟩ := triple odd meet j k l jk jl kl
  apply Classical.byContradiction
  intro bad
  have la : ¬ S l a := fun h => bad ⟨a,ia,ja,ka,h⟩
  have kb : ¬ S k b := fun h => bad ⟨b,ib,jb,h,lb⟩
  have jc : ¬ S j c := fun h => bad ⟨c,ic,h,kc,lc⟩
  have id : ¬ S i d := fun h => bad ⟨d,h,jd,kd,ld⟩
  have ab : a ≠ b := fun h => la (h.symm ▸ lb)
  have ac : a ≠ c := fun h => la (h.symm ▸ lc)
  have ad : a ≠ d := fun h => la (h.symm ▸ ld)
  have bc : b ≠ c := fun h => kb (h.symm ▸ kc)
  have bd : b ≠ d := fun h => kb (h.symm ▸ kd)
  have cd : c ≠ d := fun h => jc (h.symm ▸ jd)
  obtain ⟨x,xa,xb,xc,xd⟩ := split a b c d
    (fun h => nz i (h ▸ ia)) (fun h => nz i (h ▸ ib))
    (fun h => nz i (h ▸ ic)) (fun h => nz j (h ▸ jd)) ab ac ad bc bd cd
    (fun h => nz i (h ▸ cl i a b c ia ib ic))
    (fun h => nz j (h ▸ cl j a b d ja jb jd))
    (fun h => nz k (h ▸ cl k a c d ka kc kd))
    (fun h => nz l (h ▸ cl l b c d lb lc ld))
    (fun h => id (h ▸ cl i a b c ia ib ic))
  have left := law i a b c ia ib ic ab ac bc x
  have right := law j a b d ja jb jd ab ad bd x
  have last := law k a c d ka kc kd ac ad cd x
  rw [xa,xb,xc] at left
  rw [xa,xb,xd] at right
  rw [xa,xc,xd] at last
  have ok := agree x i j k ij left right
  rw [ok] at last
  exact Bool.noConfusion last

/-- Arbitrary families, without a bound on the number of requests. -/
theorem common {neg : V → Bool} (odd : Odd S neg) (meet : Meets S)
    {zero : V} {sum3 : V → V → V → V} (nz : ∀ i, ¬S i zero) (cl : Closed S sum3)
    {w : X → V → Bool} {g : X → I → Bool}
    (split : FreeSplit w zero sum3) (law : MajorityLaw S w g) (agree : Together g)
    (i j : I) (ij : i ≠ j) : ∃ x, ∀ k, S k x := by
  obtain ⟨a,b,e⟩ := meet i j ij
  obtain ⟨ia,ja,ib,jb⟩ := ends e
  apply Classical.byContradiction
  intro bad
  have miss (x : V) : ∃ k, ¬ S k x := by
    apply Classical.byContradiction
    intro h
    exact bad ⟨x,fun k => Classical.byContradiction (fun f => h ⟨k,f⟩)⟩
  obtain ⟨k,ka⟩ := miss a
  obtain ⟨l,lb⟩ := miss b
  have ik : i ≠ k := fun h => ka (h ▸ ia)
  have il : i ≠ l := fun h => lb (h ▸ ib)
  have jk : j ≠ k := fun h => ka (h ▸ ja)
  have jl : j ≠ l := fun h => lb (h ▸ jb)
  have kl : k ≠ l := by
    intro h
    obtain ⟨v,u,q,t⟩ := triple odd meet i j k ij ik jk
    rcases (e.2 v).mp ⟨u,q⟩ with r | r
    · exact ka (r ▸ t)
    · exact lb (r ▸ h ▸ t)
  obtain ⟨v,u,q,t,z⟩ := four odd meet nz cl split law agree i j k l ij ik il jk jl kl
  rcases (e.2 v).mp ⟨u,q⟩ with r | r
  · exact ka (r ▸ t)
  · exact lb (r ▸ z)


/-- Stronger threshold: a cell larger than 5/24 of a cube becomes larger
than 5/16 of its favorable hyperplane. -/
theorem strict_slice (a b N : Nat) (full : 24*a > 10*N)
    (bias : 4*b ≥ 3*a) : 16*b > 5*N := by omega

theorem strict_overlap (a n both m : Int) (hn : 0 < n)
    (large : 5*n < 16*a) (agreement : a ≤ both)
    (moment : 16*both = (4+m)*n) : 2 ≤ m := by
  apply Classical.byContradiction
  intro h
  have lim := Int.mul_le_mul_of_nonneg_right (show 4+m ≤ 5 by omega) (show 0 ≤ n by omega)
  omega

/-- Four concurrent-majority constraints on independent signs accept
five of the sixteen assignments. -/
def accepts (a b c d : Bool) := maj a b c && maj a b d && maj a c d && maj b c d

theorem threshold :
    ((List.range 16).filter (fun x =>
      accepts (x.testBit 0) (x.testBit 1) (x.testBit 2) (x.testBit 3))).length = 5 := by
  decide +kernel

/-- The four characters can also be tested by Walsh expansion:
the simultaneous acceptance indicator is 1/16 times this multilinear
form. All nonconstant monomials have zero average under independence. -/
def score (a b c d : Int) :=
  5 + 3 * (a+b+c+d) + (a*b+a*c+a*d+b*c+b*d+c*d) -
  (a*b*c+a*b*d+a*c*d+b*c*d) - 3*a*b*c*d

theorem expansion : ∀ a b c d : Bool,
    score (signVal a) (signVal b) (signVal c) (signVal d) =
    if accepts a b c d then 16 else 0 := by
  decide +kernel

end Binary89
#print axioms Binary89.peak
#print axioms Binary89.slice
#print axioms Binary89.overlap
#print axioms Binary89.saturated
#print axioms Binary89.match_pair
#print axioms Binary89.no_triangle
#print axioms Binary89.majority
#print axioms Binary89.ends
#print axioms Binary89.triple
#print axioms Binary89.four
#print axioms Binary89.common
#print axioms Binary89.strict_slice
#print axioms Binary89.strict_overlap
#print axioms Binary89.threshold
#print axioms Binary89.expansion
