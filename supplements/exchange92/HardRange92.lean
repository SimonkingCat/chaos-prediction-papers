import Std

/- Arithmetic consequences for the calendar-free cycle parameters.
   Write cap = (s+t)/(2s), saving = (h+p)/(2m). -/
namespace HardRange92
variable {k m h p s t : Nat}

def Allowed (k s t m h p : Nat) :=
  0 < h ∧ p ≤ h ∧ h ≤ m ∧ m+4+p ≤ k ∧ (m+h)*s ≤ m*(s+t)

theorem gain_limit (v : Allowed k s t m h p) : (h+p)*s ≤ 2*(m*t) := by
  obtain ⟨_,ph,_,_,j⟩ := v
  have g := Nat.mul_le_mul_right s ph
  rw [Nat.add_mul,Nat.mul_add] at j
  rw [Nat.add_mul]
  omega

theorem saturated (v : Allowed k s t m h p) (hs : 0 < s)
    (e : 2*(m*t) ≤ (h+p)*s) : h=p ∧ h*s=m*t := by
  obtain ⟨_,ph,_,_,j⟩ := v
  have g := Nat.mul_le_mul_right s ph
  rw [Nat.add_mul,Nat.mul_add] at j
  rw [Nat.add_mul] at e
  exact ⟨Nat.le_antisymm (Nat.le_of_mul_le_mul_right (by omega) hs) ph,by omega⟩

theorem first_exact (ht : 0<t) (ts : t≤s) (cop : s.Coprime t) :
    (∃ m h p, Allowed k s t m h p ∧ 2*(m*t) ≤ (h+p)*s) ↔ s+4+t ≤ k := by
  constructor
  · rintro ⟨m,h,p,u,e⟩
    obtain ⟨eq,he⟩ := saturated u (by omega) e
    obtain ⟨pos,_,hm,room,_⟩ := u
    have div : s ∣ t*m := by
      rw [Nat.mul_comm t,← he]
      exact Nat.dvd_mul_left _ _
    have ms := Nat.le_of_dvd (show 0<m by omega) (cop.dvd_of_dvd_mul_left div)
    have le : t ≤ h := by
      apply Nat.le_of_mul_le_mul_right (c:=s) _ (by omega)
      rw [he,Nat.mul_comm t]
      exact Nat.mul_le_mul_right _ ms
    omega
  intro enough
  refine ⟨s,t,t,⟨ht,Nat.le_refl _,ts,enough,?_⟩,?_⟩
  · exact Nat.le_of_eq (Nat.mul_comm _ _)
  · rw [Nat.add_mul,Nat.mul_comm t]
    omega

theorem first_gain (hk : 5 ≤ k) :
    (∃ m h p, Allowed k s t m h p) ↔ s ≤ (k-4)*t := by
  constructor
  · rintro ⟨m,h,p,ph,_,_,room,fit⟩
    have a := Nat.mul_le_mul_right s (show 1≤h by omega)
    have b := Nat.mul_le_mul_right t (show m≤k-4 by omega)
    rw [Nat.add_mul,Nat.mul_add] at fit
    omega
  intro e
  refine ⟨k-4,1,0,by decide,by decide,by omega,by omega,?_⟩
  rw [Nat.add_mul,Nat.mul_add]
  omega

end HardRange92

#print axioms HardRange92.gain_limit
#print axioms HardRange92.saturated
#print axioms HardRange92.first_exact
#print axioms HardRange92.first_gain
