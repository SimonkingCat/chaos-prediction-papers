import Std

namespace Bridge92
def bit (x i : Nat) : Nat := (x >>> i) % 2

/-- 低七位为当前开启掩码，第 7、8 位分别是第 3、5 个群体的滞后状态。 -/
def free (x : Nat) : Nat :=
  let a := bit x 0
  let b := bit x 1
  let c := bit x 7
  let d := bit x 3
  let e := bit x 8
  let f := bit x 5
  let g := bit x 6
  (if 6 ≤ a+3*c+2*f+2*g then 1 else 0) +
  (if 6 ≤ 3*b+3*d+3*e+f+g then 2 else 0) +
  (if 7 ≤ a+b+3*c+3*d then 4 else 0) +
  (if 6 ≤ a+b+3*e+2*g then 8 else 0) +
  (if 6 ≤ 2*b+c+3*d+f then 16 else 0) +
  (if 4 ≤ a+c+3*f then 32 else 0) +
  (if 4 ≤ 2*a+b+3*c+3*e+g then 64 else 0) +
  128 * bit x 2 + 256 * bit x 4


def view (y d : Nat) := y &&& (127-d)
def hit (y d : Nat) := 128 * (y/128) + view y d
def nxt (y d : Nat) := free (hit y d)
def out (y d : Nat) := nxt y d % 128
def recurrent (y o z : Nat) : Bool :=
  (y == 0 && o == 0 && z == 0) ||
  (y == 478 && o == 94 && z == y) ||
  (y == 479 && o == 95 && z == y) ||
  (y == 511 && (o == 126 || o == 127) && z == y) ||
  (y == 383 && o == 127 && z == 506) ||
  (y == 506 && o == 122 && z == 383)

def D : List Nat := [0,1,2,4,8,16,32,64]
abbrev A := 383
abbrev B := 506
abbrev C := 479

-- Bit-packed certificates indexed by the actual row or probe transcript.
def liveBits := 0xfee8e880e8808000e88080008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084c48fafc4c08f27000400010004000584c48c0fc4c40c07000000010004000584848e2bc4c08e27000400010004000584c48fafc4c48f770004000100040005
def tagBits := 0x6d86807186006d88006000007186006000006000000000002000006000002000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000809000808008928104929000806800008004920100930000000000800000000000040000000000c00000000000c34000c04c00c04006c00006db4c00c04800800006c0000099000000000000000000000000000000000080000000000080200040200040200248008209240040240000200248008049000000000040000000000001000000000040000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def live (x : Nat) := liveBits.testBit x
def tag (x : Nat) := (tagBits >>> (3*x)) % 8
def mask (m o : Nat) :=
  if m = 4 ∧ (o &&& 95 = 94 ∨ o &&& 95 = 95) then 95
  else if (m = 3 ∧ o &&& 126 = 126) ∨ (m = 0 ∧ o &&& 126 = 0) then 126
  else 127
def coreTag (u : Bool) (x : Nat) :=
  if (if u then x = B else x = C ∨ x = 478) then 4 else x/128
def coreMask (u : Bool) (m o : Nat) :=
  if m = 4 then (if u then 122 else 95)
  else if (m = 3 ∧ (o &&& 126 = 126 ∨ o &&& 126 = 122)) ∨
    (m = 0 ∧ o &&& 126 = 0) then 126 else 127
def num (j : Bool) (r n : Nat) := if 2*n ≤ r then 1 else if j then r+2*n else 2*n
def den (j : Bool) (r n : Nat) := if 2*n ≤ r then 3 else if j then 5*r+2*n else 4*n+r

structure Mix where
  u : Nat
  l : Nat
  s : Nat

def Mix.len (q : Mix) := q.u + q.l + q.s
def Mix.ab (q : Mix) (j : Bool) (r n : Nat) :=
  r*q.l + (if j then r+2*n else 2*r)*q.s
def Opt (q : Mix) (j : Bool) (r n : Nat) :=
  0 < q.len ∧ 0 < den j r n ∧ q.u*den j r n = num j r n*q.len ∧
  n*q.l ≤ r*q.u ∧ q.ab j r n ≤ 2*r*q.u

def mix (j : Bool) (r n : Nat) : Mix :=
  if 2*n ≤ r then ⟨1,2,0⟩
  else if j then ⟨n*(r+2*n),r*(r+2*n),r*(2*n-r)⟩
  else ⟨2*n,2*r,2*n-r⟩

theorem optimal (m : Bool) {r n : Nat} (hr : 0 < r) :
    Opt (mix m r n) m r n := by
  unfold Opt mix den num Mix.len Mix.ab
  split
  · rename_i h
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.one_mul]
    simp <;> omega
  · rename_i h
    have h' : r ≤ 2*n := by omega
    have e := Nat.sub_add_cancel h'
    have p : 0 < n := by omega
    have q := Nat.mul_pos p (show 0 < r+2*n by omega)
    generalize 2*n-r=z at e ⊢
    cases m
    · simp only [Bool.false_eq_true,↓reduceIte]
      refine ⟨by omega,by omega,?_,?_,?_⟩
      · grind
      · exact Nat.le_of_eq (by ac_rfl)
      · apply Nat.le_of_eq
        grind
    · simp only [↓reduceIte]
      refine ⟨by omega,by omega,?_,?_,?_⟩
      · grind
      · exact Nat.le_of_eq (by ac_rfl)
      · apply Nat.le_of_eq
        grind

inductive Phase where | u | l | last deriving DecidableEq
def Mix.block (q : Mix) (k : Nat) :=
  List.replicate (q.u*k) Phase.u ++ List.replicate (q.l*k) Phase.l ++
  List.replicate (q.s*k) Phase.last

def Mix.plan (q : Mix) : Nat → List Phase
  | 0 => []
  | k+1 => q.plan k ++ q.block (k+1)

def Mix.duration (q : Mix) (k : Nat) := (q.plan k).length

theorem extend (q : Mix) (k : Nat) : q.plan k <+: q.plan (k+1) :=
  List.prefix_append _ _

theorem tick (q : Mix) (k : Nat) :
    q.duration (k+1) = q.duration k + q.len*(k+1) := by
  simp only [Mix.duration,Mix.plan,Mix.block,List.length_append,List.length_replicate,
    Mix.len,Nat.add_mul]

theorem square (q : Mix) (k : Nat) :
    2 * q.duration k = q.len*k*(k+1) := by
  induction k with
  | zero => simp [Mix.duration,Mix.plan]
  | succ k ih =>
    rw [tick]
    grind

theorem quadratic (q : Mix) (g : 0 < q.len) (k : Nat) :
    k*k ≤ 2*q.duration k := by
  rw [square]
  have l := Nat.mul_le_mul_right k g
  have a : k ≤ q.len*k := by omega
  exact Nat.mul_le_mul a (Nat.le_succ _)

theorem epoch (q : Mix) (g : 0 < q.len) (N : Nat) :
    ∃ k, q.duration k ≤ N ∧ N < q.duration (k+1) := by
  induction N with
  | zero =>
    refine ⟨0,by simp [Mix.duration,Mix.plan],?_⟩
    rw [tick]
    simp [Mix.duration,Mix.plan,g]
  | succ N ih =>
    obtain ⟨k,h1,h2⟩ := ih
    by_cases z : N+1 < q.duration (k+1)
    · exact ⟨k,by omega,z⟩
    · refine ⟨k+1,by omega,?_⟩
      have p : 0 < q.len*(k+1+1) := Nat.mul_pos g (by omega)
      rw [tick q (k+1)]
      omega


-- W is twice the cumulative charge, Ht is height at consecutive block boundaries.
-- The three ordinary terms are, respectively, AB, C/E and D. A block containing
-- a drop may be charged at the unrestricted single-step cap.
structure Blocks (q : Mix) (m : Bool) (r n K : Nat) (W Ht : Nat → Nat) : Prop where
  init : W 0 = 0
  mono : ∀ a b, a ≤ b → W a ≤ W b
  dec : ∀ k, Ht (k+1) ≤ Ht k
  cap : ∀ k, W (q.duration (k+1)) ≤ W (q.duration k) + (14*r+2*n)*q.len*(k+1)
  steady : ∀ k, Ht (k+1) = Ht k →
    ∃ e, (e = q.ab m r n ∨ e = 2*r*q.u ∨ e = 2*n*q.l ∨ e = 0) ∧
    W (q.duration (k+1)) ≤ W (q.duration k) + (12*r*q.len + e)*(k+1)+K


open Phase

-- Absolute parity alternates the 2/4 or 2/3 rename.
def rawTag (j : Bool) (p : Phase) (x : Nat) :=
  if p = last ∧ j = false then tag x else coreTag (decide (p = u)) x

def swap (p : Phase) (odd : Bool) (m : Nat) :=
  if odd ∧ p ≠ last then
    let b := if p = u then 4 else 3
    if m = 2 then b else if m = b then 2 else m
  else m

theorem undo (p : Phase) (odd : Bool) (m : Nat) :
    swap p odd (swap p odd m) = m := by
  cases odd <;> cases p <;> simp [swap] <;> split <;> simp_all <;> split <;> simp_all

def ticket (j : Bool) (p : Phase) (odd : Bool) (x : Nat) := swap p odd (rawTag j p x)
def probes (j : Bool) (p : Phase) (x o : Nat) :=
  let m := rawTag j p x
  let bits := if p = last ∧ j = false then mask m o else coreMask (decide (p = u)) m o
  if bits = 127 then 7 else if bits = 122 then 5 else 6

def lane (x : Nat) :=
  if x = A ∨ x = B then 1 else if x = C ∨ x = 478 then 2 else if x = 511 then 3 else 0
def extraR (j : Bool) (p : Phase) (d : Nat) :=
  if d = 1 then (if p = u then 0 else if p = last ∧ j = false then 2 else 1)
  else if d = 2 ∧ p = u then 2 else 0
def extraW (j : Bool) (p : Phase) (d : Nat) :=
  if (d = 3 ∧ p = l) ∨ (d = 1 ∧ p = last ∧ j = true) then 2 else 0
def bank (j : Bool) (p : Phase) (x : Nat) :=
  if x = A then 2 - extraR j p 1 else 0

def fee (j : Bool) (p : Phase) (d r n : Nat) :=
  12*r+extraR j p d*r+extraW j p d*n

theorem localPrice (j : Bool) (p : Phase) (odd : Bool) (x o y : Nat)
    (h : recurrent x o y = true) :
    lane x = lane y ∧
    2*probes j p x o + bank j p y ≤ 12+extraR j p (lane x)+bank j p x ∧
    2*(if ticket j p odd x = ticket j p (!odd) y then 0 else 1) ≤ extraW j p (lane x) := by
  simp only [recurrent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (((((⟨⟨rfl,rfl⟩,rfl⟩|⟨⟨rfl,rfl⟩,rfl⟩)|⟨⟨rfl,rfl⟩,rfl⟩)|
     ⟨⟨rfl,rfl|rfl⟩,rfl⟩)|⟨⟨rfl,rfl⟩,rfl⟩)|⟨⟨rfl,rfl⟩,rfl⟩)
  all_goals cases j <;> cases p <;> cases odd <;> decide +kernel

-- A date in a unique epoch is in one of its three consecutive intervals.
theorem increasing (q : Mix) (a b : Nat) (h : a ≤ b) : q.duration a ≤ q.duration b := by
  induction b with
  | zero => have e : a=0 := by omega
            subst a; exact Nat.le_refl _
  | succ b ih =>
    rw [tick]
    by_cases hb : a ≤ b
    · have z := ih hb
      omega
    · have e : a = b+1 := by omega
      rw [e,tick]; exact Nat.le_refl _

noncomputable def day (q : Mix) (g : 0 < q.len) (t : Nat) : Phase :=
  let k := Classical.choose (epoch q g t)
  let a := q.duration k + q.u*(k+1)
  if t < a then u else if t < a + q.l*(k+1) then l else last

theorem locate (q : Mix) (g : 0 < q.len) (t k : Nat)
    (lo : q.duration k ≤ t) (hi : t < q.duration (k+1)) :
    day q g t =
      if t < q.duration k + q.u*(k+1) then u
      else if t < q.duration k + q.u*(k+1) + q.l*(k+1) then l else last := by
  let z := Classical.choose (epoch q g t)
  have a : q.duration z ≤ t ∧ t < q.duration (z+1) := Classical.choose_spec (epoch q g t)
  have e : z = k := by
    by_cases h : z < k
    · have x := increasing q (z+1) k h
      omega
    by_cases h' : k < z
    · have x := increasing q (k+1) z h'
      omega
    omega
  unfold day
  change Classical.choose _ = k at e
  rw [e]


def flip : Nat → Bool
  | 0 => false
  | k+1 => !(flip k)

def cost (j : Bool) (p v : Phase) (odd : Bool) (x o y r n : Nat) :=
  2 * probes j p x o * r + (if ticket j p odd x = ticket j v (!odd) y then 0 else 2*n)

theorem cheap (j : Bool) (p v : Phase) (odd : Bool) (x o y r n : Nat)
    (h : recurrent x o y = true) :
    lane x = lane y ∧
    cost j p v odd x o y r n + bank j p y*r ≤
    fee j p (lane x) r n + bank j p x*r + (if p = v then 0 else 2*n) := by
  obtain ⟨stable,a,b⟩ := localPrice j p odd x o y h
  have s := Nat.mul_le_mul_right r a
  have t := Nat.mul_le_mul_right n b
  simp only [Nat.add_mul] at s
  refine ⟨stable,?_⟩
  unfold cost fee
  by_cases e : p = v
  · subst v
    split at t <;> rename_i z <;> simp only [z,↓reduceIte,Nat.mul_zero,Nat.zero_mul] at t ⊢ <;> omega
  · rw [if_neg e]
    split <;> omega

structure Legal (x o h : Nat → Nat) : Prop where
  down : ∀ t, h (t+1) ≤ h t
  stay : ∀ t, h (t+1) = h t → recurrent (x t) (o t) (x (t+1)) = true

variable {x o h : Nat → Nat} {q : Mix} {r n : Nat} {j : Bool}

def bill (j : Bool) (f : Nat → Phase) (x o : Nat → Nat) (r n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => bill j f x o r n t + cost j (f t) (f (t+1)) (flip t) (x t) (o t) (x (t+1)) r n

theorem grossBound (j : Bool) (f : Nat → Phase) (x o : Nat → Nat) (r n t k : Nat) :
    bill j f x o r n t ≤ bill j f x o r n (t+k) ∧
    bill j f x o r n (t+k) ≤ bill j f x o r n t + (14*r+2*n)*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,bill,Nat.mul_succ]
    have b : 2 * probes j (f (t+k)) (x (t+k)) (o (t+k)) ≤ 14 := by
      unfold probes
      dsimp
      repeat' split
      all_goals decide
    have s := Nat.mul_le_mul_right r b
    unfold cost
    split <;> omega

theorem downAll (run : Legal x o h) (a b : Nat) (e : a ≤ b) : h b ≤ h a := by
  induction b with
  | zero => have f : a=0 := by omega
            subst a; exact Nat.le_refl _
  | succ b ih =>
    by_cases hb : a ≤ b
    · exact Nat.le_trans (run.down b) (ih hb)
    · have f : a=b+1 := by omega
      subst a; exact Nat.le_refl _

theorem segment (run : Legal x o h) (j : Bool) (f : Nat → Phase) (p : Phase) (r n t k : Nat)
    (stable : h (t+k) = h t) (plan : ∀ i, t ≤ i → i < t+k → f i = p) :
    lane (x (t+k)) = lane (x t) ∧
    bill j f x o r n (t+k) + bank j p (x (t+k))*r ≤
      bill j f x o r n t + fee j p (lane (x t)) r n*k + bank j p (x t)*r + 2*n := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have st : h (t+1) = h t :=
      Nat.le_antisymm (run.down t) (stable ▸ downAll run (t+1) (t+k.succ) (by omega))
    have a := cheap j p (f (t+1)) (flip t) (x t) (o t) (x (t+1)) r n (run.stay t st)
    have first := plan t (by omega) (by omega)
    have eq : t+k.succ = t+1+k := by omega
    rw [eq] at stable plan ⊢
    have rest := ih (t+1) (stable.trans st.symm)
      (fun i hi hj => plan i (by omega) hj)
    rw [Nat.mul_succ]
    refine ⟨rest.1.trans a.1.symm,?_⟩
    by_cases z : k=0
    · subst k
      simp only [Nat.add_zero,bill,first,Nat.mul_zero]
      split at a <;> omega
    · have second := plan (t+1) (by omega) (by omega)
      rw [second,if_pos rfl] at a
      rw [bill,first,second,←a.1] at rest
      omega


theorem one (run : Legal x o h) (j : Bool) (f : Nat → Phase) (p : Phase) (r n t k : Nat)
    (stable : h (t+k) = h t) (plan : ∀ i, t ≤ i → i < t+k → f i = p) :
    lane (x (t+k)) = lane (x t) ∧
    bill j f x o r n (t+k) ≤
      bill j f x o r n t + fee j p (lane (x t)) r n*k + 2*(r+n) := by
  obtain ⟨a,b⟩ := segment run j f p r n t k stable plan
  have cap : bank j p (x t) ≤ 2 := by unfold bank; split <;> omega
  have c := Nat.mul_le_mul_right r cap
  exact ⟨a, by omega⟩

theorem groupcost (q : Mix) (j : Bool) (r n d : Nat) :
    ∃ e, (e = q.ab j r n ∨ e = 2*r*q.u ∨ e = 2*n*q.l ∨ e = 0) ∧
    fee j u d r n*q.u + fee j l d r n*q.l + fee j last d r n*q.s = 12*r*q.len+e := by
  by_cases a : d = 1
  · subst d
    refine ⟨q.ab j r n, Or.inl rfl, ?_⟩
    cases j <;> simp [fee,extraR,extraW,Mix.len,Mix.ab] <;> grind
  by_cases b : d = 2
  · subst d
    refine ⟨2*r*q.u, Or.inr (Or.inl rfl), ?_⟩
    simp [fee,extraR,extraW,Mix.len]
    grind
  by_cases c : d = 3
  · subst d
    refine ⟨2*n*q.l, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    simp [fee,extraR,extraW,Mix.len]
    grind
  refine ⟨0, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
  simp [fee,extraR,extraW,Mix.len,a,b,c]
  grind

theorem blocks (run : Legal x o h) (q : Mix) (g : 0 < q.len) (j : Bool) (r n : Nat) :
    Blocks q j r n (6*(r+n)) (bill j (day q g) x o r n) (fun k => h (q.duration k)) := by
  constructor
  · rfl
  · intro a b e
    have p := (grossBound j (day q g) x o r n a (b-a)).1
    simpa only [Nat.add_sub_of_le e] using p
  · intro k
    exact downAll run _ _ (increasing q _ _ (by omega))
  · intro k
    rw [tick,Nat.mul_assoc (14*r+2*n)]
    exact (grossBound j (day q g) x o r n _ _).2
  · intro k stable
    let a := q.duration k
    let b := a+q.u*(k+1)
    let c := b+q.l*(k+1)
    let z := c+q.s*(k+1)
    have e : q.duration (k+1)=z := by
      rw [tick]
      simp only [Mix.len,Nat.add_mul]
      unfold z c b a
      omega
    rw [e] at stable ⊢
    have holds : ∀ i, a≤i → i≤z → h i=h a := by
      intro i lo hi
      exact Nat.le_antisymm (downAll run a i lo) (stable ▸ downAll run i z hi)
    have su := one run j (day q g) u r n a (q.u*(k+1)) (holds b (by omega) (by omega))
      (by intro i lo hi; rw [locate q g i k lo (by omega),if_pos hi])
    have sl := one run j (day q g) l r n b (q.l*(k+1))
      ((holds c (by omega) (by omega)).trans (holds b (by omega) (by omega)).symm)
      (by intro i lo hi; rw [locate q g i k (by omega) (by omega),if_neg (by omega),if_pos hi])
    have ss := one run j (day q g) last r n c (q.s*(k+1))
      (stable.trans (holds c (by omega) (by omega)).symm)
      (by intro i lo hi; rw [locate q g i k (by omega) (by omega),if_neg (by omega),if_neg (by omega)])
    obtain ⟨e',ok,eq⟩ := groupcost q j r n (lane (x a))
    refine ⟨e', ok, ?_⟩
    rw [←eq, Nat.add_mul, Nat.add_mul, Nat.mul_assoc (fee j u _ _ _),
      Nat.mul_assoc (fee j l _ _ _), Nat.mul_assoc (fee j last _ _ _)]
    rw [sl.1, su.1] at ss
    rw [su.1] at sl
    simp only [z,c,b,a] at ss sl su ⊢
    omega

variable {K : Nat} {W Ht : Nat → Nat}

def drift (q : Mix) (r : Nat) := 12*r*q.len + 2*r*q.u
def gross (q : Mix) (r n : Nat) := (14*r+2*n)*q.len

theorem prefix_bound (opt : Opt q j r n) (run : Blocks q j r n K W Ht) (k : Nat) :
    W (q.duration k) ≤ drift q r * (k*(k+1)/2) +
      (K + gross q r n * (Ht 0 - Ht k))*k := by
  induction k with
  | zero => simp [Mix.duration,Mix.plan,run.init]
  | succ k ih =>
    have e : (k+1)*(k+1+1)/2 = k*(k+1)/2+(k+1) := by
      rw [show (k+1)*(k+1+1) = k*(k+1) + 2*(k+1) by grind]
      omega
    rw [e,Nat.mul_add (drift q r)]
    have drop := run.dec k
    by_cases he : Ht (k+1) = Ht k
    · obtain ⟨b,hb,inc⟩ := run.steady k he
      have cap : 12*r*q.len + b ≤ drift q r := by
        unfold drift
        have u := opt.2.2.2.1
        have a := opt.2.2.2.2
        rcases hb with rfl|rfl|rfl|rfl <;> simp only [Nat.mul_assoc] at a u ⊢ <;> omega
      have m := Nat.mul_le_mul_right (k+1) cap
      rw [he,Nat.mul_succ (K + _)]
      omega
    · have lim : Ht k ≤ Ht 0 := by
        clear ih drop he e
        induction k with
        | zero => exact Nat.le_refl _
        | succ k ih => exact Nat.le_trans (run.dec k) ih
      have grow : Ht 0 - Ht k + 1 ≤ Ht 0 - Ht (k+1) := by omega
      have u := Nat.mul_le_mul_right (k+1) (Nat.add_le_add_left
        (Nat.mul_le_mul_left (gross q r n) grow) K)
      rw [Nat.mul_succ (gross q r n),← Nat.add_assoc K,Nat.add_mul,
        Nat.mul_succ (K+_)] at u
      have v : W (q.duration (k+1)) ≤ W (q.duration k) + gross q r n*(k+1) := run.cap k
      omega


def target (m : Bool) (r n : Nat) := 2*(6*den m r n + num m r n)*r
def loss (q : Mix) (m : Bool) (r n K h : Nat) :=
  target m r n*q.len + den m r n*(K+gross q r n*h)

theorem uniform (opt : Opt q j r n) (run : Blocks q j r n K W Ht) (N : Nat) :
    ∃ k, k*k ≤ 2*N ∧
       den j r n * W N ≤ target j r n*N + loss q j r n K (Ht 0)*(k+1) := by
  obtain ⟨k,h1,h2⟩ := epoch q opt.1 N
  refine ⟨k, Nat.le_trans (quadratic q opt.1 k) (by omega),?_⟩
  have a := Nat.le_trans (run.mono _ _ (Nat.le_of_lt h2)) (prefix_bound opt run (k+1))
  have u := Nat.mul_le_mul_right (k+1) (Nat.add_le_add_left
    (Nat.mul_le_mul_left (gross q r n) (Nat.sub_le (Ht 0) (Ht (k+1)))) K)
  have aa : W N ≤ drift q r * ((k+1)*(k+1+1)/2) +
      (K+gross q r n*Ht 0)*(k+1) := by omega
  have e : den j r n * drift q r = target j r n * q.len := by
    have y := opt.2.2.1
    unfold target drift
    grind
  have g := Nat.mul_le_mul_left q.len (show 2*((k+1)*(k+1+1)/2) ≤ (k+1)*(k+1+1) by omega)
  rw [← Nat.mul_assoc q.len (k+1), ← square q (k+1),Nat.mul_left_comm] at g
  have u1 : q.len*((k+1)*(k+1+1)/2) ≤ N + q.len*(k+1) := by
    rw [tick] at g
    omega
  have b := Nat.mul_le_mul_left (den j r n) aa
  rw [Nat.mul_add,← Nat.mul_assoc,e,Nat.mul_assoc (target j r n)] at b
  have h := Nat.mul_le_mul_left (target j r n) u1
  rw [Nat.mul_add (target j r n) N] at h
  unfold loss
  rw [Nat.add_mul,Nat.mul_assoc (target j r n),Nat.mul_assoc (den j r n)]
  omega

theorem smallError (k N m : Nat) (a : k*k ≤ 2*N) (b : m*(4*m+1) ≤ N) :
    m*(k+1) ≤ N := by
  by_cases h : k ≤ 4*m
  · exact Nat.le_trans (Nat.mul_le_mul_left m (by omega)) b
  · have u := Nat.mul_le_mul_left m (show k+1 ≤ 2*k by omega)
    have v := Nat.mul_le_mul_right k (show 4*m ≤ k by omega)
    rw [Nat.mul_left_comm] at u
    rw [Nat.mul_assoc] at v
    omega

theorem asymptotic (opt : Opt q j r n) (B Hmax : Nat) :
    ∃ N, ∀ T ≥ N, ∀ W Ht, Blocks q j r n K W Ht → Ht 0 ≤ Hmax →
      B*(den j r n*W T) ≤ B*(target j r n*T)+T := by
  let m := B * loss q j r n K Hmax
  refine ⟨m*(4*m+1),?_⟩
  intro T h W Ht run lim
  obtain ⟨k,a,b⟩ := uniform opt run T
  have h' : loss q j r n K (Ht 0) ≤ loss q j r n K Hmax :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ lim) _)) _
  have z := Nat.le_trans (Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul_left B h'))
    (smallError k T m a h)
  have v := Nat.mul_le_mul_left B b
  rw [Nat.mul_add,← Nat.mul_assoc B (loss _ _ _ _ _ _)] at v
  omega

def raw := 0xfffffdfe3bfdfedf63f5fafd3e1b5daed3617fbfddee33f9fcde6375badd2e1359acd261eff7b9fc2afd7a9f42e5f2b93c0a5d2a93406fb799ec22f9789e4265b2992c0259289240fbfdbcfe2bbddacf62f1f8bc3e0b1d8ac3607bbd9cee23b9d8ce6271b89c2e031988c260eb75b8dc2ab55a8d42e170b81c0a150a81406b3598cc22b1588c426130980c0211088040fd76bd5c2bd56ad542f572bd1c0b552ad1407d369d4c23d168d44275329d0c035128d040e572b95c2a552a9542e572b91c0a552a91406532994c22512894426532990c0251289040f974bc582b954ac502f170bc180b150ac10079349c48239148c40271309c08031108c000e170b8582a150a8502e170b8180a150a8100613098482211088402613098080211088000fbfdfcbe1bbddecb61f0f87c3e1b0d86c3617bbddcae13b9dcca6170b85c2e130984c261ebf5b8bc0abd5a8b40e0f0383c0a0d0283406bb598ac02b9588a4060b0182c0209008240fbfdbcba0bbddacb20f0f83c3a0b0d82c3207bbd9caa03b9d8ca2070b81c2a030980c220eb75b8980ab55a8900e07038180a050281006b35988802b1588800603018080201008000f964b4180b944a4100f06034180b04024100792494080390484000702014080300004000e160b0180a140a0100e06030180a04020100612090080210080000602010080200000000d964b41809944a4100d06034180904024100592494080190484000502014080100004000c160b01808140a0100c06030180804020100412090080010080000402010080000000000
def heights := 0xded5dcd5aa647753cc6499536654443397946664655344438753544255433322bb75b67455445433555454524444323266646664443344334443443233332222c7a46554a5435433c763644265434322555444445533443355533332553333228553554354434432444333224342222144434443443344323333222233322221bb64bb5344443333555455434444333376536643333333334443443233332222bb63b6524443333255535442444332326643664233333332444244313332222185335522433332224432332142322121433343223333322233222211322221115533552233332222443233213232212133333322333322223322221122221110

def table (x : Nat) := (raw >>> (9*x)) % 512
def level (x : Nat) := (heights >>> (4*x)) % 16
set_option maxHeartbeats 10000000 in
theorem transcription :
    (List.range 512).all (fun x => table x == free x && level x ≤ 14) = true := by
  decide +kernel


def valid (y d : Nat) : Bool :=
  let x := hit y d
  let z := table x
  x < 512 && view y d < 128 &&
    (level z < level y || (level z == level y && recurrent y (view y d) z))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 120000000 in
theorem audit :
    (List.range 512).all (fun y => (List.range 128).all (valid y)) = true := by
  decide +kernel

theorem descent (y d : Nat) (hy : y < 512) (hd : d < 128) :
    nxt y d < 512 ∧ view y d < 128 ∧
    (level (nxt y d) < level y ∨
      level (nxt y d) = level y ∧ recurrent y (view y d) (nxt y d) = true) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp audit y (List.mem_range.mpr hy))
    d (List.mem_range.mpr hd)
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have e := List.all_eq_true.mp transcription (hit y d) (List.mem_range.mpr h.1.1)
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  have ht : nxt y d = table (hit y d) := e.1.symm
  rw [ht]
  exact ⟨Nat.mod_lt _ (by decide),h.1.2,h.2⟩


theorem trajectory (x d : Nat → Nat) (hx : x 0 < 512) (hd : ∀ t, d t < 128)
    (step : ∀ t, x (t+1) = nxt (x t) (d t)) :
    Legal x (fun t => view (x t) (d t)) (fun t => level (x t)) := by
  have range : ∀ t, x t < 512 := by
    intro t
    induction t with
    | zero => exact hx
    | succ t ih => rw [step]; exact (descent _ _ ih (hd t)).1
  constructor
  · intro t
    rw [step]
    exact ((descent _ _ (range t) (hd t)).2.2).elim Nat.le_of_lt (fun e => Nat.le_of_eq e.1)
  · intro t e
    rw [step] at e ⊢
    rcases (descent _ _ (range t) (hd t)).2.2 with lt | good
    · exact False.elim (Nat.ne_of_lt lt e)
    · exact good.2

theorem physical (j : Bool) (r n : Nat) (hr : 0 < r) (precision : Nat) :
    ∃ N, ∀ T ≥ N, ∀ x d : Nat → Nat, x 0 < 512 → (∀ t, d t < 128) →
      (∀ t, x (t+1) = nxt (x t) (d t)) →
      precision*(den j r n *
        bill j (day (mix j r n) (optimal j (n:=n) hr).1) x
          (fun t => view (x t) (d t)) r n T) ≤ precision*(target j r n*T)+T := by
  have opt := optimal j (n:=n) hr
  obtain ⟨N,uni⟩ := asymptotic (K:=6*(r+n)) opt precision 14
  refine ⟨N,?_⟩
  intro T big x d hx hd step
  have b := blocks (trajectory x d hx hd step) _ opt.1 j r n
  have hi := List.all_eq_true.mp transcription (x 0) (List.mem_range.mpr hx)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hi
  exact uni T big _ _ b hi.2

end Bridge92

#print axioms Bridge92.optimal
#print axioms Bridge92.extend
#print axioms Bridge92.tick
#print axioms Bridge92.square
#print axioms Bridge92.quadratic
#print axioms Bridge92.epoch
#print axioms Bridge92.undo
#print axioms Bridge92.localPrice
#print axioms Bridge92.increasing
#print axioms Bridge92.locate
#print axioms Bridge92.cheap
#print axioms Bridge92.grossBound
#print axioms Bridge92.downAll
#print axioms Bridge92.segment
#print axioms Bridge92.one
#print axioms Bridge92.groupcost
#print axioms Bridge92.blocks
#print axioms Bridge92.prefix_bound
#print axioms Bridge92.uniform
#print axioms Bridge92.smallError
#print axioms Bridge92.asymptotic
#print axioms Bridge92.transcription
#print axioms Bridge92.audit
#print axioms Bridge92.descent
#print axioms Bridge92.trajectory
#print axioms Bridge92.physical
