import Std

namespace Template92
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

def D : List Nat := [0,1,2,4,8,16,32,64]
abbrev A := 383
abbrev B := 506
abbrev C := 479

-- Bit-packed certificates indexed by the actual row or probe transcript.
def liveBits := 0xfee8e880e8808000e88080008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084c48fafc4c08f27000400010004000584c48c0fc4c40c07000000010004000584848e2bc4c08e27000400010004000584c48fafc4c48f770004000100040005
def tagBits := 0x6d86807186006d88006000007186006000006000000000002000006000002000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000809000808008928104929000806800008004920100930000000000800000000000040000000000c00000000000c34000c04c00c04006c00006db4c00c04800800006c0000099000000000000000000000000000000000080000000000080200040200040200248008209240040240000200248008049000000000040000000000001000000000040000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def decodeBits := 0xf5fafd3e1b5dac00007fbfdde003f9fcde0075badd200358000000eff7b9fc2afd780000e5f2800000000000006fb799e002f8000000658000000000000000000000000000000000f1f8800000000000007b80000003b8000000718000000000000060eb75800000000000000000000000000000006b0000000000000000000000000000000040007ffde00bfd680142f5f2bd3c0b5d2801407fbfdde003d168d44275b28000035128d040eff2b9fc2afd280142e5f2b9200a5d2800006fb280000251289442658000000251289040fb8000000005480000f1f08000000508000000000000039148000000000000031108c000007080000005080000e10000000005080140000000000211080000000000000001088040fd76bd400bd5fc0163f572bd000b55ac01617d369d4003d1fcde6375001d2e1359acd261e572b9400a55780142e572b91c0a552801406500000002f9789e426532992c0259289240f90000000005d80000f10000000005880160790000000001d8ce6200001c20031988c260e10000000005580000e170800000050801000000000002b1588c42000018000001088000fbfdfca00bbddc0161f0f87c200b0d8401617bbddca003b9dcca6170801c2e130984c261ebf5b8bc0abd580140e0f0383c0a0d0000006bb598a002b9588a4060b0182c0209008240fb8000000005d80000f080000000058001207b80000003b9d8ca0000001c20030980c220eb7580000005580000e070000000050001006b00000002b1588800000018000001008000f964b41e3b944adf00f06034180b04000100792494000390484000702014080300004000e160b0180a14080100e06030180a04000100612090000210080000602010080200000000d97dbce00bbc480000d06000000004000100590000000190484000500014000100004000c16080000004080000c06000000004000100410000000010080000002010080000000000

def live (x : Nat) := liveBits.testBit x
def tag (x : Nat) := (tagBits >>> (3*x)) % 8
def mask (m o : Nat) :=
  if m = 4 ∧ (o &&& 95 = 94 ∨ o &&& 95 = 95) then 95
  else if (m = 3 ∧ o &&& 126 = 126) ∨ (m = 0 ∧ o &&& 126 = 0) then 126
  else 127
def decode (m o : Nat) :=
  (decodeBits >>> (9 * (m*128+(o &&& mask m o)))) % 512

def eligible (u : Nat) := ((List.range 7).map (bit u)).sum ≤ 2
def menu (x : Nat) := if x ≥ 512 then [0] else D
def target (x d : Nat) := nxt (x%512) d

set_option maxHeartbeats 50000000
set_option maxRecDepth 4096
theorem initCheck :
    (List.range 128).all (fun u => decide (((List.range 7).map (bit u)).sum ≤ 2) ==
       live (512+(511-u))) = true := by decide +kernel

def check (x : Nat) :=
  !live x || (tag x < 5 && (menu x).all (fun d =>
    live (target x d) && decode (tag x) (view x d) == target x d))

theorem zCheck : (List.range 1024).all check = true := by decide +kernel

theorem startTag (u : Nat) (h : u < 128) (ok : eligible u) : live (512+(511-u)) := by
  have g := List.all_eq_true.mp initCheck u (List.mem_range.mpr h)
  exact (beq_iff_eq.mp g).symm.trans (decide_eq_true ok)

theorem zStep {x d : Nat} (h : x < 1024) (a : live x) (e : d ∈ menu x) :
    tag x < 5 ∧ live (target x d) ∧ decode (tag x) (view x d) = target x d ∧ target x d < 512 := by
  have p := List.all_eq_true.mp zCheck x (List.mem_range.mpr h)
  simp only [check,a,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at p
  have q := List.all_eq_true.mp p.2 d e
  simp only [Bool.and_eq_true,beq_iff_eq] at q
  refine ⟨p.1,q.1,q.2,?_⟩
  rw [← q.2]
  exact Nat.mod_lt _ (by decide)

theorem zCycle :
    tag A = tag B ∧ tag C = tag 478 ∧ tag 511 = 3 ∧ tag 0 = 0 ∧
    mask (tag A) 127 = 127 ∧ mask (tag B) 122 = 127 ∧ mask (tag C) 95 = 95 ∧
    mask (tag 478) 94 = 95 ∧ mask (tag 511) 126 = 126 ∧
    mask (tag 511) 127 = 126 ∧ mask (tag 0) 0 = 126 := by decide +kernel


-- U = dedicate tag 4 to B. L and W use tag 4 for C and E.
def coreTag (u : Bool) (x : Nat) :=
  if (if u then x = B else x = C ∨ x = 478) then 4 else x/128
def coreMask (u : Bool) (m o : Nat) :=
  if m = 4 then (if u then 122 else 95)
  else if (m = 3 ∧ (o &&& 126 = 126 ∨ o &&& 126 = 122)) ∨
    (m = 0 ∧ o &&& 126 = 0) then 126 else 127
def coreDecode (u : Bool) (m o : Nat) :=
  free (128 * (min m 3) + (o &&& coreMask u m o))

theorem ordinary :
    (List.range 4).all (fun m => (List.range 128).all (fun o =>
      coreDecode false m o == free (128*m+o) &&
      coreDecode true m o == free (128*m+o))) = true := by decide +kernel

theorem special :
    (List.range 128).all (fun d =>
      coreDecode true 4 (view B d) == nxt B d &&
      coreDecode false 4 (view C d) == nxt C d &&
      coreDecode false 4 (view 478 d) == nxt 478 d) = true := by decide +kernel

theorem coreStep (u : Bool) (x d : Nat) (hx : x < 512) (hd : d < 128) :
    coreTag u x < 5 ∧ coreDecode u (coreTag u x) (view x d) = nxt x d := by
  have s := List.all_eq_true.mp special d (List.mem_range.mpr hd)
  simp only [Bool.and_eq_true,beq_iff_eq] at s
  have z : view x d < 128 := Nat.lt_succ_of_le (Nat.le_trans Nat.and_le_right (Nat.sub_le _ _))
  have b := List.all_eq_true.mp (List.all_eq_true.mp ordinary (x/128)
    (List.mem_range.mpr (by omega))) (view x d) (List.mem_range.mpr z)
  simp only [Bool.and_eq_true,beq_iff_eq] at b
  cases u
  · simp only [coreTag,Bool.false_eq_true,↓reduceIte]
    split
    · rename_i h
      rcases h with rfl|rfl
      · exact ⟨by decide,s.1.2⟩
      · exact ⟨by decide,s.2⟩
    · exact ⟨by omega,b.1⟩
  · simp only [coreTag,↓reduceIte]
    split
    · rename_i h
      subst x
      exact ⟨by decide,s.1.1⟩
    · exact ⟨by omega,b.2⟩

end Template92

#print axioms Template92.initCheck
#print axioms Template92.zCheck
#print axioms Template92.startTag
#print axioms Template92.zStep
#print axioms Template92.zCycle
#print axioms Template92.ordinary
#print axioms Template92.special
#print axioms Template92.coreStep
