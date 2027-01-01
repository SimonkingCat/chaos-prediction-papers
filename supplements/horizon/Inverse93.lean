import Std

namespace Inverse93
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

-- All time and distance variables have the same units as the R82 instance.
-- Logical/arithmetic consequences only. Analytic inputs are explicit below.
structure Witness (p h l t : R) where
  dx : R
  dv : R
  bottom : R
  top : R
  near : R
  far : R
  lowFinal : R
  actualFinal : R
  contains : p ≤ h
  forecast : 9969 ≤ 1000000*p
  dxNonneg : 0 ≤ dx
  dvNonneg : 0 ≤ dv
  upper : far ≤ top
  exactWidth : 1000*(far-near) = 1
  boxWidth : 1000*(top-bottom) ≤ 1+24*(h-p)
  spatial : 990*(dx+h*dv) ≤ 1000*(near-bottom)
  transfer : 64000*(actualFinal-lowFinal) ≤ 1009*(64*dx+dv)
  success : 0 ≤ actualFinal
  delay : l ≤ t

theorem missing {p h l t : R} (w : Witness p h l t) :
    990*(w.dx+h*w.dv) ≤ 24*(h-p) := by
  have := w.upper
  have := w.exactWidth
  have := w.boxWidth
  have := w.spatial
  grind

theorem carry {p h l t : R} (w : Witness p h l t) :
    25000*(w.actualFinal-w.lowFinal) ≤ 960*(h-p) := by
  have hp := w.forecast
  have hh := w.contains
  have hfloor : (9969 : R) ≤ 1000000*h := by grind
  have hd := OrderedRing.mul_le_mul_of_nonneg_right hfloor w.dvNonneg
  have hx := w.dxNonneg
  have hn := w.dvNonneg
  have hu := w.transfer
  have hb := missing w
  grind

theorem cap6 {p h l t : R} (w : Witness p h l t)
    (drop : 6400*w.lowFinal ≤ 594*(l-t)) :
    1000*(t-l) ≤ 414*(h-p) := by
  have := w.success
  have := w.contains
  have := carry w
  grind

theorem cap7 {p h l t : R} (w : Witness p h l t)
    (drop : 6400*w.lowFinal ≤ 693*(l-t)) :
    1000*(t-l) ≤ 355*(h-p) := by
  have := w.success
  have := w.contains
  have := carry w
  grind

theorem cap8 {p h l t : R} (w : Witness p h l t)
    (drop : 6400*w.lowFinal ≤ 792*(l-t)) :
    1000*(t-l) ≤ 311*(h-p) := by
  have := w.success
  have := w.contains
  have := carry w
  grind

theorem sharp_gap {p h l t : R} (w : Witness p h l t)
    (drop : 6400*w.lowFinal ≤ 594*(l-t))
    (earlier : l < p) :
    t < h ∧ p-l ≤ h-t ∧ (p-l = h-t ↔ p = h) := by
  have h1 := cap6 w drop
  have h2 := w.delay
  have h3 := w.contains
  grind

-- Worst and best possible input are measured at time h. A four-unit
-- pulse at time zero has the largest available gain for that budget.
theorem four_fails (gapAtH gapAtT top base pulse : R)
    (width : 1 ≤ 1000*gapAtH)
    (passage : 990*gapAtH ≤ 1009*gapAtT)
    (lo : base + gapAtT = top)
    (bound : 1000000*top ≤ 745865)
    (gain : 1024000*(pulse-base) ≤ 1009) :
    500*pulse < 373 := by
  grind

-- At equal natural distances, moving from the left edge to a point with
-- larger position trades away enough velocity to decrease the final value.
theorem edge (dx dv h f g : R)
    (dd : 0 ≤ dx) (vv : 0 ≤ dv) (time : 200*h ≤ 3)
    (level : 990*dx ≤ 1009*(h*dv))
    (terminal : 64000*(f-g) ≤ 1009*64*dx-990*dv) :
    f ≤ g := by
  have := OrderedRing.mul_le_mul_of_nonneg_right time vv
  grind

theorem spread_grows (dx dv slope : R)
    (pos : 10000*dx ≤ 8) (vel : 12 ≤ 1000*dv)
    (estimate : 9*dv-40*dx ≤ 10*slope) : 0 < slope := by
  grind

theorem strong_velocity (dx dv h : R)
    (pos : 10000*dx ≤ 8) (vel : 0 ≤ dv)
    (time : 64*h ≤ 1) (width : 1 ≤ 1009*(dx+h*dv)) :
    12 ≤ 1000*dv := by
  have := OrderedRing.mul_le_mul_of_nonneg_right time vel
  grind

end Inverse93
#print axioms Inverse93.missing
#print axioms Inverse93.carry
#print axioms Inverse93.cap6
#print axioms Inverse93.cap7
#print axioms Inverse93.cap8
#print axioms Inverse93.sharp_gap
#print axioms Inverse93.four_fails
#print axioms Inverse93.edge
#print axioms Inverse93.spread_grows
#print axioms Inverse93.strong_velocity
