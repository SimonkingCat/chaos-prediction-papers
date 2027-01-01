import Std
/-! b=0 denotes a blank store. b=t+1 freezes the past through epoch t. -/
namespace Renew89

variable {X M Q : Type}

structure Game (X M Q : Type) where
  same : Nat → X → X → Prop
  equivAt : ∀ b, Equivalence (same b)
  nested : ∀ b c x y, b ≤ c → same c x y → same b x y
  observe : Nat → Q → X → Bool
  target : Nat → X → Bool
  fee : Nat → Nat
  d : Nat → Nat → Nat
  hard : ∀ b t x (qs : List Q), b ≤ t → qs.length < d b t →
    ∃ y, same b x y ∧ (∀ q ∈ qs, observe t q x = observe t q y) ∧
      target t x ≠ target t y
  mem : Nat → X → M
  blank : ∀ x y, mem 0 x = mem 0 y
  causal : ∀ b x y, same b x y → mem b x = mem b y
  write : Nat → X → Bool
  past : ∀ t x y, same (t+1) x y → write t x = write t y
  retain : ∀ t x, write t x = false → mem (t+1) x = mem t x
  path : Nat → X → List Q
  correct : ∀ t x y, mem t x = mem t y →
    (∀ q ∈ path t x, observe t q x = observe t q y) → target t x = target t y

variable (g : Game X M Q)

def price (b t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => g.d b t + min (price b (t+1) n) (g.fee t + price (t+1) (t+1) n)

def bill (x : X) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (g.path t x).length + ((if g.write t x then g.fee t else 0) + bill x (t+1) n)

def flat (b t : Nat) (x : X) :=
  ∀ y, g.same b x y → g.mem t x = g.mem t y

theorem local_cost {b t : Nat} {x z : X} (le : b ≤ t)
    (f : flat g b t x) (hz : g.same b x z) :
    g.d b t ≤ (g.path t z).length := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨y,hy,hq,ne⟩ := g.hard b t z _ le small
  exact ne (g.correct t z y ((f z hz).symm.trans
    (f y ((g.equivAt b).trans hz hy))) hq)

theorem keep_flat {b t : Nat} {x : X} (f : flat g b t x)
    (off : ∀ y, g.same b x y → g.write t y = false) : flat g b (t+1) x := by
  intro y hy
  rw [g.retain _ _ (off x ((g.equivAt b).refl x)),g.retain _ _ (off y hy)]
  exact f y hy

/-- Take the earliest available write. Silence by itself may reveal information. -/
theorem worst_extension (n b t : Nat) (le : b ≤ t) (x : X) (f : flat g b t x) :
    ∃ z, g.same b x z ∧ price g b t n ≤ bill g z t n := by
  induction n generalizing b t x with
  | zero => exact ⟨x,(g.equivAt b).refl _,Nat.le_refl _⟩
  | succ n ih =>
    by_cases now : ∃ y, g.same b x y ∧ g.write t y = true
    · obtain ⟨y,hy,w⟩ := now
      obtain ⟨z,hz,h⟩ := ih (t+1) (t+1) (Nat.le_refl _) y (g.causal _ y)
      have hc := (g.equivAt b).trans hy (g.nested b (t+1) _ _ (by omega) hz)
      have wz := (g.past t y z hz).symm.trans w
      refine ⟨z,hc,?_⟩
      rw [price,bill,wz,if_pos rfl]
      exact Nat.add_le_add (local_cost g le f hc)
        (Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left h _))
    · have off : ∀ y, g.same b x y → g.write t y = false := by
        intro y hy
        cases e : g.write t y with
        | false => rfl
        | true => exact (now ⟨y,hy,e⟩).elim
      obtain ⟨z,hz,h⟩ := ih b (t+1) (by omega) x (keep_flat g f off)
      refine ⟨z,hz,?_⟩
      simp only [price,bill,off z hz,Bool.false_eq_true,if_false,Nat.zero_add]
      exact Nat.add_le_add (local_cost g le f hz) (Nat.le_trans (Nat.min_le_left _ _) h)

theorem adaptive_bound (n : Nat) (x : X) :
    ∃ z, price g 0 0 n ≤ bill g z 0 n := by
  obtain ⟨z,_,h⟩ := worst_extension g n 0 0 (Nat.le_refl _) x
    (fun y _ => g.blank x y)
  exact ⟨z,h⟩

def calendar (b t : Nat) : List Bool → Nat
  | [] => 0
  | w::ws => g.d b t + if w then g.fee t + calendar (t+1) (t+1) ws
                           else calendar b (t+1) ws

theorem below_calendar (b t : Nat) (ws : List Bool) :
    price g b t ws.length ≤ calendar g b t ws := by
  induction ws generalizing b t with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    cases w
    · simp only [List.length_cons,price,calendar,Bool.false_eq_true,if_false]
      exact Nat.add_le_add_left (Nat.le_trans (Nat.min_le_left _ _) (ih b (t+1))) _
    · simp only [List.length_cons,price,calendar,if_true]
      exact Nat.add_le_add_left (Nat.le_trans (Nat.min_le_right _ _)
        (Nat.add_le_add_left (ih (t+1) (t+1)) _)) _

theorem attains (n b t : Nat) :
    ∃ ws, ws.length = n ∧ calendar g b t ws = price g b t n := by
  induction n generalizing b t with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    by_cases h : price g b (t+1) n ≤ g.fee t + price g (t+1) (t+1) n
    · obtain ⟨ws,hl,hv⟩ := ih b (t+1)
      exact ⟨false::ws,by simp [hl],by simp [calendar,price,hv,Nat.min_eq_left h]⟩
    · obtain ⟨ws,hl,hv⟩ := ih (t+1) (t+1)
      have u := Nat.le_of_lt (Nat.lt_of_not_ge h)
      exact ⟨true::ws,by simp [hl],by simp [calendar,price,hv,Nat.min_eq_right u]⟩

end Renew89
#print axioms Renew89.local_cost
#print axioms Renew89.keep_flat
#print axioms Renew89.worst_extension
#print axioms Renew89.adaptive_bound
#print axioms Renew89.below_calendar
#print axioms Renew89.attains
