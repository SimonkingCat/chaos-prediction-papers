import Std

/- Zero-row transport on five physical labels. An ordered pair tracks the two
   possible histories. Its order may reverse on returning to the first row. -/
namespace Transport92

set_option maxHeartbeats 850000
abbrev Tag := Fin 5
structure Row where
  a : Tag
  b : Tag
  c : Tag
  d : Tag
  deriving DecidableEq
structure Pair where
  x : Tag
  y : Tag
  deriving DecidableEq

def Fat (u : Row) := u.a ≠ u.b ∧ u.a ≠ u.c ∧ u.a ≠ u.d ∧
  u.b ≠ u.c ∧ u.b ≠ u.d ∧ u.c ≠ u.d
def Few (u : Row) := ∃ i j : Tag, (u.a=i ∨ u.a=j) ∧
  (u.b=i ∨ u.b=j) ∧ (u.c=i ∨ u.c=j) ∧ (u.d=i ∨ u.d=j)
def Mid (u : Row) := ¬Fat u ∧ ¬Few u
def Free (u : Row) (x : Tag) := x ≠ u.a ∧ x ≠ u.b ∧ x ≠ u.c ∧ x ≠ u.d
def Good (u : Row) (x : Tag) := Free u x ∨ (Fat u ∧ x ≠ u.c ∧ x ≠ u.d)
def OK (u : Row) (p : Pair) :=
  p.x ≠ p.y ∧ Good u p.x ∧ Good u p.y ∧ (Free u p.x ∨ Free u p.y)
def Pair.rev (p : Pair) : Pair := ⟨p.y,p.x⟩

variable {p q : Pair} {u v : Row}

theorem reverse (h : OK u p) : OK u p.rev :=
  ⟨Ne.symm h.1,h.2.2.1,h.2.1,h.2.2.2.symm⟩

theorem missing (a b c d : Tag) : ∃ x : Tag, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
  apply Classical.byContradiction
  intro hn
  have sub : List.finRange 5 ⊆ [a,b,c,d] := by
    intro x _
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    apply Classical.byContradiction
    intro z
    exact hn ⟨x,by grind⟩
  have h := (List.nodup_finRange 5).length_le_of_subset sub
  simp at h

theorem extra {x : Tag} (h : ¬Fat u) (_z : Free u x) :
    ∃ y : Tag, Free u y ∧ x ≠ y := by
  unfold Free at *
  unfold Fat at h
  obtain ⟨a,ha⟩ := missing u.a u.b u.c x
  obtain ⟨b,hb⟩ := missing u.a u.b u.d x
  obtain ⟨c,hc⟩ := missing u.a u.c u.d x
  obtain ⟨d,hd⟩ := missing u.b u.c u.d x
  by_cases g : a ≠ u.d
  · exact ⟨a,by grind⟩
  by_cases i : b ≠ u.c
  · exact ⟨b,by grind⟩
  by_cases j : c ≠ u.b
  · exact ⟨c,by grind⟩
  exact ⟨d,by grind⟩

theorem includeTag {x : Tag} (z : Good u x) : ∃ q, OK u q ∧ q.x=x := by
  by_cases g : Free u x
  · by_cases b : Fat u
    · exact ⟨⟨x,u.a⟩,⟨g.1,z,.inr ⟨b,b.2.1,b.2.2.1⟩,.inl g⟩,rfl⟩
    obtain ⟨y,h,h'⟩ := extra b g
    exact ⟨⟨x,y⟩,⟨h',z,.inl h,.inl g⟩,rfl⟩
  · obtain ⟨y,h⟩ := missing u.a u.b u.c u.d
    have ne : x ≠ y := fun eq => g (eq.symm ▸ (show Free u y from h))
    exact ⟨⟨x,y⟩,⟨ne,z,.inl h,.inr h⟩,rfl⟩

theorem existsPair (u : Row) : ∃ p, OK u p := by
  obtain ⟨x,h⟩ := missing u.a u.b u.c u.d
  obtain ⟨p,hp,_⟩ := includeTag (u:=u) (x:=x) (.inl h)
  exact ⟨_,hp⟩

def sw (a b : Tag) := if a = b then 0 else 1
def fee (u v : Row) :=
  sw u.a v.a + sw u.b v.b + sw u.c v.c + sw u.d v.d
def delta (p q : Pair) := sw p.x q.x + sw p.y q.y

theorem smallFee (h : fee u v ≤ 1) :
    (u.a=v.a ∧ u.b=v.b ∧ u.c=v.c) ∨ (u.a=v.a ∧ u.b=v.b ∧ u.d=v.d) ∨
    (u.a=v.a ∧ u.c=v.c ∧ u.d=v.d) ∨ (u.b=v.b ∧ u.c=v.c ∧ u.d=v.d) := by
  unfold fee sw at h
  split at h <;> split at h <;> split at h <;> split at h <;> grind

theorem keepTag (ok : OK u p) (h : fee u v ≤ 1) : Good v p.x ∨ Good v p.y := by
  have a := smallFee h
  by_cases b : Fat v
  · have z : (p.x ≠ v.c ∧ p.x ≠ v.d) ∨ (p.y ≠ v.c ∧ p.y ≠ v.d) := by
      unfold OK Good Free at ok
      grind (splits := 24)
    exact z.imp (fun s => .inr ⟨b,s⟩) (fun s => .inr ⟨b,s⟩)
  · have z : Free v p.x ∨ Free v p.y := by
      unfold OK Good at ok
      unfold Free Fat at *
      grind (splits := 24)
    exact z.imp Or.inl Or.inl

theorem twoCost (p q : Pair) : delta p q ≤ 2 := by
  unfold delta sw
  split <;> split <;> omega

theorem transport (ok : OK u p) (v : Row) : ∃ q, OK v q ∧ delta p q ≤ fee u v := by
  by_cases c : 2 ≤ fee u v
  · obtain ⟨q,g⟩ := existsPair v
    exact ⟨q,g,Nat.le_trans (twoCost p q) c⟩
  by_cases b : u = v
  · subst v
    exact ⟨p,ok,by simp [delta,sw]⟩
  have e : 1 ≤ fee u v := by
    cases u
    cases v
    simp only [fee,sw] at *
    grind
  rcases keepTag ok (v:=v) (by omega) with g|g
  · obtain ⟨q,h,ha⟩ := includeTag g
    exact ⟨q,h,Nat.le_trans (by simp [delta,sw,ha]; split <;> omega) e⟩
  · obtain ⟨q,h,ha⟩ := includeTag g
    exact ⟨q.rev,reverse h,Nat.le_trans (by simp [Pair.rev,delta,sw,ha]; split <;> omega) e⟩

theorem changes (h : Few u) (z : Fat v) : 2 ≤ fee u v := by
  apply Classical.byContradiction
  intro no
  have a := smallFee (u:=u) (v:=v) (by omega)
  obtain ⟨i,j,h⟩ := h
  unfold Fat at z
  grind


theorem exhaust {x y z : Tag} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    ∃ i j : Tag, ∀ t : Tag, t ≠ x → t ≠ y → t ≠ z → t=i ∨ t=j := by
  obtain ⟨i,hi⟩ := missing x y z z
  obtain ⟨j,hj⟩ := missing x y z i
  refine ⟨i,j,?_⟩
  intro t tx ty tz
  apply Classical.byContradiction
  intro no
  have nd : [t,j,i,z,y,x].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  have sub : [t,j,i,z,y,x] ⊆ List.finRange 5 := fun _ _ => List.mem_finRange _
  have h := nd.length_le_of_subset sub
  simp at h

theorem third {z : Tag} (h : Mid u) (ok : OK u p) (e : Free u z) : z=p.x ∨ z=p.y := by
  have a : Free u p.x := ok.2.1.elim id (fun g=>False.elim (h.1 g.1))
  have b : Free u p.y := ok.2.2.1.elim id (fun g=>False.elim (h.1 g.1))
  apply Classical.byContradiction
  intro no
  obtain ⟨i,j,ev⟩ := exhaust (x:=p.x) (y:=p.y) (z:=z) ok.1 (by grind) (by grind)
  apply h.2
  unfold Free at a b e
  exact ⟨i,j,ev _ (by grind) (by grind) (by grind),ev _ (by grind) (by grind) (by grind),
    ev _ (by grind) (by grind) (by grind),ev _ (by grind) (by grind) (by grind)⟩

theorem unique (h : Mid u) (a : OK u p) (b : OK u q) : q = p ∨ q = p.rev := by
  have x := third h a (z:=q.x) (b.2.1.elim id (fun g=>False.elim (h.1 g.1)))
  have y := third h a (z:=q.y) (b.2.2.1.elim id (fun g=>False.elim (h.1 g.1)))
  have z := b.1
  cases p
  cases q
  simp only [Pair.rev] at *
  grind

def swapAB (u : Row) : Row := ⟨u.b,u.a,u.c,u.d⟩
def swapCD (u : Row) : Row := ⟨u.a,u.b,u.d,u.c⟩

theorem aligned (u : Row) (p : Pair) : OK (swapAB u) p ↔ OK u p := by
  have f : Fat (swapAB u) ↔ Fat u := by unfold Fat swapAB; simp; grind
  have v (x : Tag) : Free (swapAB u) x ↔ Free u x := by unfold Free swapAB; simp; grind
  simp only [OK,Good,f,v]
  rfl

theorem exchanged (u : Row) (p : Pair) : OK (swapCD u) p ↔ OK u p := by
  have f : Fat (swapCD u) ↔ Fat u := by unfold Fat swapCD; simp; grind
  have v (x : Tag) : Free (swapCD u) x ↔ Free u x := by unfold Free swapCD; simp; grind
  simp only [OK,Good,f,v]
  unfold swapCD
  simp only [and_comm, and_assoc]

structure Edge where
  toRow : Row
  flip : Bool

def Edge.cost (e : Edge) (u : Row) :=
  fee (swapAB u) (if e.flip then swapCD e.toRow else e.toRow)

theorem carry (ok : OK u p) (e : Edge) : ∃ q, OK e.toRow q ∧ delta p q ≤ e.cost u := by
  unfold Edge.cost
  split
  · obtain ⟨q,h,a⟩ := transport ((aligned _ _).mpr ok) (swapCD e.toRow)
    exact ⟨q,(exchanged _ _).mp h,a⟩
  · exact transport ((aligned _ _).mpr ok) _

theorem alignedFew (h : Few u) : Few (swapAB u) := by
  obtain ⟨i,j,ha,hb,hc,hd⟩ := h
  exact ⟨i,j,hb,ha,hc,hd⟩

theorem cross {e : Edge} (h : Few u) (z : Fat e.toRow) : 2 ≤ e.cost u := by
  apply changes (alignedFew h)
  split
  · unfold Fat swapCD at *
    simp only at *
    grind
  · exact z

theorem crossBack {e : Edge} (h : Fat u) (z : Few e.toRow) : 2 ≤ e.cost u := by
  have sym (a b : Row) : fee a b = fee b a := by simp only [fee,sw,eq_comm]
  unfold Edge.cost
  rw [sym]
  have fu : Fat (swapAB u) := by unfold Fat swapAB at *; simp only at *; grind
  apply changes _ fu
  split
  · obtain ⟨i,j,ha,hb,hc,hd⟩ := z
    exact ⟨i,j,ha,hb,hd,hc⟩
  · exact z

def finish (u : Row) : List Edge → Row
  | [] => u
  | e::es => finish e.toRow es

def event (u : Row) : List Edge → Prop
  | [] => False
  | e::es => Mid u ∨ 2 ≤ e.cost u ∨ event e.toRow es

def holds (f : Row → Prop) (u : Row) : List Edge → Prop
  | [] => True
  | e::es => f u ∧ holds f e.toRow es


inductive Follows : Row → Pair → List Edge → Pair → Prop where
  | nil {u : Row} {p : Pair} : Follows u p [] p
  | more {u : Row} {p : Pair} {e : Edge} {es : List Edge} {q z : Pair} :
      OK e.toRow q → delta p q ≤ e.cost u →
      Follows e.toRow q es z → Follows u p (e::es) z

theorem follow (ok : OK u p) (es : List Edge) :
    ∃ z, OK (finish u es) z ∧ Follows u p es z := by
  induction es generalizing u p with
  | nil => exact ⟨p,ok,.nil⟩
  | cons e es ih =>
    obtain ⟨q,h,c⟩ := carry ok e
    obtain ⟨z,g,path⟩ := ih h
    exact ⟨z,g,.more h c path⟩

theorem revFlow {es : List Edge} (a : Follows u p es q) : Follows u p.rev es q.rev := by
  induction a with
  | nil => exact .nil
  | more h f _ ih =>
    exact .more (reverse h) (by simp only [Pair.rev,delta,Nat.add_comm] at f ⊢; exact f) ih

theorem append {xs ys : List Edge} {z : Pair} (a : Follows u p xs q)
    (b : Follows (finish u xs) q ys z) : Follows u p (xs ++ ys) z := by
  induction a with
  | nil => exact b
  | more h f _ ih => exact .more h f (ih b)

theorem reset {es : List Edge} (ev : event u es) :
    ∃ z, OK (finish u es) z ∧ ∀ p, OK u p →
      (Follows u p es z ∨ Follows u p es z.rev) := by
  induction es generalizing u with
  | nil => exact False.elim ev
  | cons e es ih =>
    rcases ev with m|big|late
    · obtain ⟨p,h⟩ := existsPair u
      obtain ⟨z,g,path⟩ := follow h (e::es)
      refine ⟨z,g,?_⟩
      intro q ok
      rcases unique m h ok with rfl|rfl
      · exact .inl path
      · exact .inr (revFlow path)
    · obtain ⟨p,h⟩ := existsPair e.toRow
      obtain ⟨z,g,path⟩ := follow h es
      exact ⟨z,g,fun q _ => .inl (.more h (Nat.le_trans (twoCost q p) big) path)⟩
    · obtain ⟨z,g,go⟩ := ih late
      refine ⟨z,g,?_⟩
      intro p ok
      obtain ⟨q,h,c⟩ := carry ok e
      exact (go q h).imp (.more h c) (.more h c)

theorem noEvent {es : List Edge} (ev : ¬event u es) :
    holds Few u es ∨ holds Fat u es := by
  induction es generalizing u with
  | nil => exact .inl trivial
  | cons e es ih =>
    have m : ¬Mid u := fun z => ev (.inl z)
    have c : ¬2 ≤ e.cost u := fun z => ev (.inr (.inl z))
    have choice : Few u ∨ Fat u := by unfold Mid at m; grind
    have rest := ih (u:=e.toRow) (fun h => ev (.inr (.inr h)))
    cases es with
    | nil => exact choice.imp (fun h => ⟨h,trivial⟩) (fun h => ⟨h,trivial⟩)
    | cons f es =>
      rcases rest with a|a
      · exact .inl ⟨choice.resolve_right (fun h => c (crossBack h a.1)),a⟩
      · exact .inr ⟨choice.resolve_left (fun h => c (cross h a.1)),a⟩

theorem closedPair {es : List Edge} (h : finish u es = u)
    (a : ¬holds Few u es) (b : ¬holds Fat u es) :
    ∃ p, OK u p ∧ (Follows u p es p ∨ Follows u p es p.rev) := by
  have ev : event u es := Classical.byContradiction (fun z => (noEvent z).elim a b)
  obtain ⟨p,ok,go⟩ := reset ev
  rw [h] at ok
  exact ⟨p,ok,go p ok⟩

theorem doubleCycle {es : List Edge} (h : finish u es = u)
    (a : ¬holds Few u es) (b : ¬holds Fat u es) :
    ∃ p, OK u p ∧ (Follows u p es p ∨ Follows u p (es ++ es) p) := by
  obtain ⟨p,ok,flow⟩ := closedPair h a b
  refine ⟨p,ok,flow.imp_right ?_⟩
  intro go
  exact append go (by rw [h]; exact revFlow go)


def writes (u : Row) : List Edge → Nat
  | [] => 0
  | e::es => e.cost u + writes e.toRow es

-- The local template chooses the two read charges for each ordered pair.
structure Rates where
  n : Nat
  r : Nat
  reads : Row → Pair → Nat × Nat
  bound : ∀ u p, OK u p → (reads u p).1 + (reads u p).2 ≤ 10*r

inductive Bill (s : Rates) : Row → Pair → List Edge → Pair → Nat → Nat → Prop where
  | nil {u : Row} {p : Pair} : Bill s u p [] p 0 0
  | more {u : Row} {p q z : Pair} {e : Edge} {es : List Edge} {a b : Nat} :
      OK e.toRow q → delta p q ≤ e.cost u →
      Bill s e.toRow q es z a b →
      Bill s u p (e::es) z ((s.reads u p).1 + s.n*sw p.x q.x + a)
                           ((s.reads u p).2 + s.n*sw p.y q.y + b)

theorem bill (s : Rates) {es : List Edge} (go : Follows u p es q) (ok : OK u p) :
    ∃ a b, Bill s u p es q a b ∧ a+b ≤ 10*s.r*es.length + s.n*writes u es := by
  induction go with
  | nil => exact ⟨0,0,.nil,Nat.zero_le _⟩
  | @more v x e tail y z h c _ ih =>
    obtain ⟨a,b,t,k⟩ := ih h
    have d := s.bound v x ok
    have w := Nat.mul_le_mul_left s.n c
    rw [delta,Nat.mul_add] at w
    refine ⟨_,_,.more h c t,?_⟩
    rw [List.length_cons,Nat.mul_succ,writes,Nat.mul_add]
    omega

theorem pickOrbit {a b T : Nat} (h : a+b ≤ 2*T) :
    (a ≤ T ∨ b ≤ T) ∧ a+b ≤ 2*T := by omega


-- The remaining homogeneous cases each force one orbit to pay seven reads.
theorem fewForces {u : Row} (h : Few u) (a : u.a ≠ u.c) (b : u.a ≠ u.d) : u.c = u.d := by
  obtain ⟨i,j,g⟩ := h
  grind

theorem priced {es : List Edge} (s : Rates) (h : finish u es = u)
    (a : ¬holds Few u es) (b : ¬holds Fat u es)
    (T : Nat) (cap : 10*s.r*es.length + s.n*writes u es ≤ 2*T) :
    ∃ p q i j, OK u p ∧ Bill s u p es q i j ∧
      ((q = p ∧ (i ≤ T ∨ j ≤ T)) ∨ (q = p.rev ∧ i+j ≤ 2*T)) := by
  obtain ⟨p,g,flow⟩ := closedPair h a b
  rcases flow with f|f
  · obtain ⟨i,j,t,k⟩ := bill s f g
    exact ⟨p,p,i,j,g,t,.inl ⟨rfl,(pickOrbit (Nat.le_trans k cap)).1⟩⟩
  · obtain ⟨i,j,t,k⟩ := bill s f g
    exact ⟨p,p.rev,i,j,g,t,.inr ⟨rfl,Nat.le_trans k cap⟩⟩

end Transport92

#print axioms Transport92.reverse
#print axioms Transport92.missing
#print axioms Transport92.extra
#print axioms Transport92.includeTag
#print axioms Transport92.existsPair
#print axioms Transport92.smallFee
#print axioms Transport92.keepTag
#print axioms Transport92.twoCost
#print axioms Transport92.transport
#print axioms Transport92.changes
#print axioms Transport92.exhaust
#print axioms Transport92.third
#print axioms Transport92.unique
#print axioms Transport92.aligned
#print axioms Transport92.exchanged
#print axioms Transport92.carry
#print axioms Transport92.alignedFew
#print axioms Transport92.cross
#print axioms Transport92.crossBack
#print axioms Transport92.follow
#print axioms Transport92.revFlow
#print axioms Transport92.append
#print axioms Transport92.reset
#print axioms Transport92.noEvent
#print axioms Transport92.closedPair
#print axioms Transport92.doubleCycle
#print axioms Transport92.bill
#print axioms Transport92.pickOrbit
#print axioms Transport92.fewForces
#print axioms Transport92.priced
