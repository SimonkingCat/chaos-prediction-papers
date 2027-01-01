import Std
/- Five labels. Exact four-row Bellman recurrence, including the two-lap C orbit.
   Costs measure twice the excess over six reads, in integer units. -/
namespace Period92

abbrev Tag := Fin 5
structure Row where
  a : Tag
  b : Tag
  c : Tag
  d : Tag
  deriving DecidableEq, Repr

structure Model where
  joint : Bool
  twice : Bool
  period : Nat
  r : Nat
  n : Nat

def admissible (m : Model) (u : Row) : Bool :=
  u.a != u.c && u.a != u.d &&
  (!m.joint || u.c == u.d || u.b == u.c || u.b == u.d) &&
  (!m.twice || (u.c != u.d && (u.b == u.c || u.b == u.d)))

def feeB (u : Row) :=
  if u.b = u.c ∨ u.b = u.d then 1
  else if u.c = u.d ∧ u.b ≠ u.a then 0 else 2

def sw (a b : Tag) := if a = b then 0 else 1

structure Fee where
  x : Nat
  y : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def Fee.peak (v : Fee) := max (max v.x v.y) (max v.c v.d)
def Fee.add (v w : Fee) : Fee := ⟨v.x+w.x,v.y+w.y,v.c+w.c,v.d+w.d⟩

def edge (m : Model) (t : Nat) (u v : Row) (flip : Bool) : Fee :=
  let x := m.n*sw u.a v.b
  let y := m.r*feeB u + m.n*sw u.b v.a
  let c := if m.twice then
      m.r + m.n*(sw u.c (if flip then v.d else v.c) + sw u.d (if flip then v.c else v.d))
    else 2*(m.r*(if u.c = u.d then 1 else 0)+m.n*sw u.c v.c)
  let d := 2*m.n*sw u.d v.d
  if m.period % 2 = 1 then ⟨x+y,0,c,d⟩
  else if t % 2 = 0 then ⟨2*x,2*y,c,d⟩ else ⟨2*y,2*x,c,d⟩

def rows (m : Model) : List Row :=
  let all := List.finRange 5
  (all.flatMap fun a => all.flatMap fun b => all.flatMap fun c =>
    all.map fun d => Row.mk a b c d).filter (admissible m)

theorem mem_rows (m : Model) (u : Row) :
    u ∈ rows m ↔ admissible m u = true := by
  cases u
  simp [rows,List.mem_finRange]

def choices (m : Model) := if m.twice then [false,true] else [false]

structure Entry where
  row : Row
  odd : Bool
  fee : Fee
  deriving DecidableEq, Repr

def start (u : Row) : Entry := ⟨u,false,⟨0,0,0,0⟩⟩
def push (m : Model) (t : Nat) (p : Entry) (v : Row) (flip : Bool) :=
  Entry.mk v (p.odd ^^ flip) (p.fee.add (edge m t p.row v flip))

def below (p q : Entry) : Bool :=
  p.row == q.row && p.odd == q.odd && p.fee.x ≤ q.fee.x && p.fee.y ≤ q.fee.y &&
    p.fee.c ≤ q.fee.c && p.fee.d ≤ q.fee.d

theorem refl (p : Entry) : below p p = true := by simp [below]

theorem trans {p q s : Entry} (hp : below p q) (hq : below q s) : below p s := by
  simp only [below,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at *
  exact ⟨⟨⟨⟨⟨hp.1.1.1.1.1.trans hq.1.1.1.1.1,hp.1.1.1.1.2.trans hq.1.1.1.1.2⟩,
    by omega⟩,by omega⟩,by omega⟩,by omega⟩

theorem cheaper {p q : Entry} (hp : below p q) : p.fee.peak ≤ q.fee.peak := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at hp
  unfold Fee.peak
  omega

theorem monotone {p q : Entry} (hp : below p q) (m : Model) (t : Nat) (v : Row) (b : Bool) :
    below (push m t p v b) (push m t q v b) := by
  simp only [below,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hp
  simp only [below,push,Fee.add,hp.1.1.1.1.1,hp.1.1.1.1.2,beq_self_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,true_and]
  omega

theorem past (m : Model) (t : Nat) (p : Entry) (v : Row) (b : Bool) :
    p.fee.peak ≤ (push m t p v b).fee.peak := by
  simp only [Fee.peak,push,Fee.add]
  omega

def insert (p : Entry) (xs : List Entry) :=
  if xs.any (fun q=>below q p) then xs
  else p :: xs.filter (fun q=>!(below p q))

def compress := List.foldr insert ([] : List Entry)

theorem insert_valid (p : Entry) (xs : List Entry) (e : Entry) :
    e ∈ insert p xs → e ∈ p :: xs := by
  unfold insert
  split
  · exact List.mem_cons_of_mem _
  · simp only [List.mem_cons,List.mem_filter]
    grind

theorem insert_covers (p : Entry) (xs : List Entry) (e : Entry) (h : e ∈ p :: xs) :
    ∃ z ∈ insert p xs, below z e := by
  unfold insert
  split
  · rename_i test
    rcases List.mem_cons.mp h with rfl|hw
    · exact List.any_eq_true.mp test
    · exact ⟨_,hw,refl _⟩
  · rcases List.mem_cons.mp h with rfl|hw
    · exact ⟨_,List.mem_cons_self,refl _⟩
    · by_cases z : below p e
      · exact ⟨_,List.mem_cons_self,z⟩
      · exact ⟨e,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hw,by simp [z]⟩),refl e⟩

theorem subset (xs : List Entry) (e : Entry) : e ∈ compress xs → e ∈ xs := by
  induction xs with
  | nil => exact id
  | cons p xs ih =>
    intro a
    rcases List.mem_cons.mp (insert_valid p (compress xs) e a) with rfl|v
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih v)

theorem cover (xs : List Entry) (e : Entry) (h : e ∈ xs) :
    ∃ z ∈ compress xs, below z e := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    rcases List.mem_cons.mp h with rfl|v
    · exact insert_covers _ (compress xs) _ List.mem_cons_self
    · obtain ⟨z,hz,le⟩ := ih v
      obtain ⟨y,hy,le'⟩ := insert_covers p (compress xs) z (List.mem_cons_of_mem _ hz)
      exact ⟨_,hy,trans le' le⟩


-- Unpruned semantics. The target state includes parity of C-copy exchanges.
inductive Walk (m : Model) (u : Row) : Nat → Entry → Prop where
  | init : admissible m u → Walk m u 0 (start u)
  | more {t p v flip} : Walk m u t p → admissible m v → flip ∈ choices m →
      Walk m u (t+1) (push m t p v flip)

def expand (m : Model) (cap t : Nat) (xs : List Entry) :=
  (xs.flatMap fun p => (rows m).flatMap fun v =>
    (choices m).map fun b => push m t p v b).filter (fun z=>decide (z.fee.peak < cap))

def dp (m : Model) (u : Row) (cap : Nat) : Nat → List Entry
  | 0 => if admissible m u then [start u] else []
  | t+1 => compress (expand m cap t (dp m u cap t))

theorem mem_expand {m : Model} {cap t : Nat} {xs : List Entry} {e : Entry} :
    e ∈ expand m cap t xs ↔
    (∃ p ∈ xs, ∃ v ∈ rows m, ∃ b ∈ choices m, push m t p v b = e) ∧ e.fee.peak < cap := by
  simp only [expand,List.mem_filter,List.mem_flatMap,List.mem_map,decide_eq_true_eq]

variable {m : Model} {u : Row} {cap t : Nat} {p : Entry}

theorem sound (h : p ∈ dp m u cap t) : Walk m u t p := by
  induction t generalizing p with
  | zero =>
    rw [dp] at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact .init (by assumption)
    · contradiction
  | succ t ih =>
    obtain ⟨⟨e,he,v,hv,b,hb,rfl⟩,_⟩ := mem_expand.mp (subset _ p h)
    exact .more (ih he) ((mem_rows _ _).mp hv) hb

theorem complete (walk : Walk m u t p) (under : p.fee.peak < cap) :
    ∃ z ∈ dp m u cap t, below z p := by
  induction walk with
  | init h =>
    rw [dp,if_pos h]
    exact ⟨_,List.mem_singleton_self _,refl _⟩
  | @more t p v b _ hv hb ih =>
    obtain ⟨q,hq,le⟩ := ih (Nat.lt_of_le_of_lt (past m t p v b) under)
    have z := monotone le m t v b
    have hi : push m t q v b ∈ expand m cap t (dp m u cap t) :=
      mem_expand.mpr ⟨⟨q,hq,v,(mem_rows _ _).mpr hv,b,hb,rfl⟩,
        Nat.lt_of_le_of_lt (cheaper z) under⟩
    obtain ⟨e,he,g⟩ := cover _ _ hi
    exact ⟨e,he,trans g z⟩

def final (m : Model) (u : Row) (e : Entry) : Bool := e.row == u && e.odd == m.twice
def answer (m : Model) (u : Row) (cap : Nat) :=
  (dp m u cap m.period).any (fun p=>final m u p && p.fee.peak < cap)

theorem accepts :
    answer m u cap = true ↔
      ∃ e, Walk m u m.period e ∧ e.row = u ∧ e.odd = m.twice ∧ e.fee.peak < cap := by
  simp only [answer,List.any_eq_true,Bool.and_eq_true,final,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨e,he,⟨v,f⟩,a⟩
    exact ⟨e,sound he,v,f,a⟩
  · rintro ⟨e,h,v,f,a⟩
    obtain ⟨q,hq,z⟩ := complete h a
    have under := Nat.lt_of_le_of_lt (cheaper z) a
    simp only [below,Bool.and_eq_true,beq_iff_eq] at z
    exact ⟨q,hq,⟨z.1.1.1.1.1.trans v,z.1.1.1.1.2.trans f⟩,under⟩

def existsOrbit (m : Model) (cap : Nat) :=
  (rows m).any (fun u=>answer m u cap)

theorem validStart (h : Walk m u t p) : admissible m u := by
  induction h with
  | init h => exact h
  | more _ _ _ ih => exact ih

def Orbit (m : Model) (cap : Nat) :=
  ∃ u e, Walk m u m.period e ∧ e.row = u ∧ e.odd = m.twice ∧ e.fee.peak < cap

theorem exact_orbit : existsOrbit m cap = true ↔ Orbit m cap := by
  rw [existsOrbit,List.any_eq_true]
  constructor
  · rintro ⟨a,_,f⟩
    exact ⟨a,accepts.mp f⟩
  · rintro ⟨a,e,h,rest⟩
    exact ⟨a,(mem_rows _ _).mpr (validStart h),accepts.mpr ⟨e,h,rest⟩⟩


-- On even periods 2p, the AB alignment winding twice cannot improve the frontier.
-- The result supplies the number 2k of positions in the simple replacement.
theorem replaceAB {p r n u h T : Nat} (hu : u ≤ 2*p) (hu' : u = 0 ∨ 2 ≤ u)
    (hh : h ≤ p) (budgetC : p*r + u*n ≤ T)
    (budgetB : (2*p-h)*r + (2*h-u)*n ≤ T) (strict : T < 2*p*r) :
    min (2*p*r) (p*r+2*p*n) ≤ T ∨
      ∃ k ≤ p, k*r ≤ T ∧ (2*p-2*k)*r ≤ T ∧ min (2*p) (2*k+1)*n ≤ T := by
  have pr : p*r ≤ T := by omega
  have b : (2*p-h)*r + h*r = 2*p*r := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  by_cases low : 2*n ≤ r
  · right
    refine ⟨p, Nat.le_refl _,pr,by simp,?_⟩
    have v := Nat.mul_le_mul_left p low
    rw [Nat.mul_left_comm] at v
    rw [Nat.min_eq_left (by omega),Nat.mul_assoc]
    exact Nat.le_trans v pr
  · have hi : r ≤ 2*n := by omega
    rcases hu' with e|he
    · left
      subst u
      simp only [Nat.sub_zero] at budgetB
      have v := Nat.mul_le_mul_left h hi
      rw [Nat.mul_left_comm] at v
      rw [Nat.mul_assoc 2 h] at budgetB
      apply Nat.le_trans (Nat.min_le_left _ _)
      omega
    · right
      let k := (u+3)/4
      have hk : k ≤ p := by unfold k; omega
      have y := Nat.mul_le_mul_right r (show 2*h ≤ 2*(2*k)+(2*h-u) by unfold k; omega)
      rw [Nat.add_mul,Nat.mul_assoc 2 h,Nat.mul_assoc 2 (2*k)] at y
      have z := Nat.mul_le_mul_left (2*h-u) hi
      rw [Nat.mul_left_comm] at z
      have b' : (2*p-2*k)*r+2*k*r = 2*p*r := by
        rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
      refine ⟨k,hk,Nat.le_trans (Nat.mul_le_mul_right r hk) pr,by omega,?_⟩
      have a := Nat.mul_le_mul_right n
        (show min (2*p) (2*k+1) ≤ u+2 by unfold k; omega)
      rw [Nat.add_mul] at a
      have b2 := Nat.mul_le_mul_right n he
      rw [Nat.mul_assoc 2 p r] at strict
      omega

-- The two-copy cost at zero is absorbed by the other four orbits.
theorem zeroCap {ab c d p r T z : Nat} (strict : T ≤ r*p) (h : ab ≤ 2*T)
    (k : c ≤ T ∨ r*p + c ≤ 2*T) (l : d ≤ T) (u : z ≤ 10*(r*p)+ab+c+d) :
    z ≤ 12*(r*p) + 2*T := by omega

-- When two C copies swap an odd number of times, their mean extra read is 1/2.
theorem twoLapFloor {p r n w E : Nat} (hw : 2 ≤ w) (hc : p*r + w*n ≤ 2*E) :
    p*r + 2*n ≤ 2*E := by
  have x := Nat.mul_le_mul_right n hw
  omega

-- Pointwise dominance of q-1 for the omitted odd four-color candidates.
theorem fourDiscard {q p r n : Nat} (odd : 3 ≤ q) (endRun : p-q ≤ 2) (hq : q ≤ p) :
    max (2*p*r+2*((q-1)*n)) (p*r+2*((p-(q-1))*n)) ≤ 2*p*r+2*(q*n) := by
  have a := Nat.mul_le_mul_right n (show q-1 ≤ q by omega)
  have b := Nat.mul_le_mul_right n (show p-(q-1) ≤ q by omega)
  rw [Nat.mul_assoc 2 p r]
  omega

-- Six or more tags, odd periods. Each cheap B requires a change in both
-- adjacent windows. Here N counts pairs, f the cheap B's, and w the writes.
theorem oddCost {p r n N f w T : Nat} (hf : f ≤ N) (hw : 2*f ≤ p*w)
    (fee : (2*(N-f))*r + w*n ≤ T) :
    2*N*min (p*r) n ≤ p*T := by
  have mul := Nat.mul_le_mul_left p fee
  rw [Nat.mul_add,← Nat.mul_assoc p w,Nat.mul_left_comm p (2*(N-f))] at mul
  have wx := Nat.mul_le_mul_right n hw
  have a := Nat.mul_le_mul_left (2*(N-f)) (Nat.min_le_left (p*r) n)
  have b := Nat.mul_le_mul_left (2*f) (Nat.min_le_right (p*r) n)
  rw [show 2*N = 2*(N-f)+2*f by omega,Nat.add_mul]
  omega


-- The seven-read policy gives the initial excess cap. Below that cap,
-- the returned numerator is attainable, and every smaller one is impossible.
def search (single dual : Model) : Nat → Nat
  | 0 => 0
  | a+1 => if existsOrbit single (a+1) || existsOrbit dual (a+1) then search single dual a
    else a+1
def possible (s d : Model) (a : Nat) := Orbit s a ∨ Orbit d a

theorem orbitUp {m : Model} {p q : Nat} (h : Orbit m p) (le : p ≤ q) : Orbit m q := by
  obtain ⟨a,e,w,r,j,b⟩ := h
  exact ⟨a,e,w,r,j,by omega⟩

theorem sharp (s d : Model) (c : Nat) :
    search s d c ≤ c ∧ ¬possible s d (search s d c) ∧
    (search s d c = c ∨ possible s d (search s d c+1)) := by
  have no : ∀ m, ¬Orbit m 0 := by
    rintro m ⟨_,_,_,_,_,z⟩
    omega
  induction c with
  | zero =>
    rw [search]
    exact ⟨Nat.le_refl _,fun h=>h.elim (no s) (no d),.inl rfl⟩
  | succ c ih =>
    rw [search]
    split
    · rename_i test
      have v : possible s d (c+1) := by
        simpa only [possible,Bool.or_eq_true,exact_orbit] using test
      refine ⟨by omega,ih.2.1,.inr ?_⟩
      rcases ih.2.2 with x|x
      · rw [x]
        exact v
      · exact x
    · rename_i test
      refine ⟨Nat.le_refl _,?_,.inl rfl⟩
      simpa only [possible,Bool.or_eq_true,exact_orbit] using test

def price (j : Bool) (P r n : Nat) :=
  search ⟨j,false,P,r,n⟩ ⟨j,true,P,r,n⟩ (2*P*r)

theorem exact_price (j : Bool) (P r n : Nat) :
    let x := price j P r n
    let s : Model := ⟨j,false,P,r,n⟩
    let d : Model := ⟨j,true,P,r,n⟩
    x ≤ 2*P*r ∧ (∀ y ≤ x, ¬possible s d y) ∧
       (x = 2*P*r ∨ possible s d (x+1)) := by
  intro x s d
  obtain ⟨le,no,yes⟩ := sharp s d (2*P*r)
  refine ⟨le,?_,yes⟩
  rintro y hy (h|h)
  · exact no (.inl (orbitUp h hy))
  · exact no (.inr (orbitUp h hy))

end Period92

#print axioms Period92.mem_rows
#print axioms Period92.refl
#print axioms Period92.trans
#print axioms Period92.cheaper
#print axioms Period92.monotone
#print axioms Period92.past
#print axioms Period92.insert_valid
#print axioms Period92.insert_covers
#print axioms Period92.subset
#print axioms Period92.cover
#print axioms Period92.mem_expand
#print axioms Period92.sound
#print axioms Period92.complete
#print axioms Period92.accepts
#print axioms Period92.validStart
#print axioms Period92.exact_orbit
#print axioms Period92.replaceAB
#print axioms Period92.zeroCap
#print axioms Period92.twoLapFloor
#print axioms Period92.fourDiscard
#print axioms Period92.oddCost
#print axioms Period92.orbitUp
#print axioms Period92.sharp
#print axioms Period92.exact_price
