import Std

-- R89 transition and height certificates, extended to joint prices.
namespace Upper91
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


def raw := 0xfffffdfe3bfdfedf63f5fafd3e1b5daed3617fbfddee33f9fcde6375badd2e1359acd261eff7b9fc2afd7a9f42e5f2b93c0a5d2a93406fb799ec22f9789e4265b2992c0259289240fbfdbcfe2bbddacf62f1f8bc3e0b1d8ac3607bbd9cee23b9d8ce6271b89c2e031988c260eb75b8dc2ab55a8d42e170b81c0a150a81406b3598cc22b1588c426130980c0211088040fd76bd5c2bd56ad542f572bd1c0b552ad1407d369d4c23d168d44275329d0c035128d040e572b95c2a552a9542e572b91c0a552a91406532994c22512894426532990c0251289040f974bc582b954ac502f170bc180b150ac10079349c48239148c40271309c08031108c000e170b8582a150a8502e170b8180a150a8100613098482211088402613098080211088000fbfdfcbe1bbddecb61f0f87c3e1b0d86c3617bbddcae13b9dcca6170b85c2e130984c261ebf5b8bc0abd5a8b40e0f0383c0a0d0283406bb598ac02b9588a4060b0182c0209008240fbfdbcba0bbddacb20f0f83c3a0b0d82c3207bbd9caa03b9d8ca2070b81c2a030980c220eb75b8980ab55a8900e07038180a050281006b35988802b1588800603018080201008000f964b4180b944a4100f06034180b04024100792494080390484000702014080300004000e160b0180a140a0100e06030180a04020100612090080210080000602010080200000000d964b41809944a4100d06034180904024100592494080190484000502014080100004000c160b01808140a0100c06030180804020100412090080010080000402010080000000000
def heights := 0xded5dcd5aa647753cc6499536654443397946664655344438753544255433322bb75b67455445433555454524444323266646664443344334443443233332222c7a46554a5435433c763644265434322555444445533443355533332553333228553554354434432444333224342222144434443443344323333222233322221bb64bb5344443333555455434444333376536643333333334443443233332222bb63b6524443333255535442444332326643664233333332444244313332222185335522433332224432332142322121433343223333322233222211322221115533552233332222443233213232212133333322333322223322221122221110

def table (x : Nat) := (raw >>> (9*x)) % 512
def level (x : Nat) := (heights >>> (4*x)) % 16
def view (y d : Nat) := y &&& (127-d)
def hit (y d : Nat) := 128 * (y/128) + view y d
def nxt (y d : Nat) := free (hit y d)
def out (y d : Nat) := nxt y d % 128
def merge (y : Nat) := if y = 506 then 383 else y

set_option maxHeartbeats 10000000 in
theorem transcription :
    (List.range 512).all (fun x => table x == free x && level x ≤ 14) = true := by
  decide +kernel


def recurrent (y o z : Nat) : Bool :=
  (y == 0 && o == 0 && z == 0) ||
  (y == 478 && o == 94 && z == y) ||
  (y == 479 && o == 95 && z == y) ||
  (y == 511 && (o == 126 || o == 127) && z == y) ||
  (y == 383 && o == 127 && z == 506) ||
  (y == 506 && o == 122 && z == 383)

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

def bad (d : Nat) := decide (view 383 d = view 506 d ∧ out 383 d ≠ out 506 d)

def five (y : Nat) := if y = 383 ∨ y = 506 then 4 else y/128
def decode (m o : Nat) :=
  if m = 4 then free (128 * (if o &&& 122 = o then 3 else 2) + o)
  else free (128*m+o)

theorem special :
    (List.range 128).all (fun d =>
      bad d || (decode 4 (view 383 d) == nxt 383 d &&
                decode 4 (view 506 d) == nxt 506 d)) = true := by
  decide +kernel

theorem five_correct (y d : Nat) (hy : y < 512) (hd : d < 128) (ok : bad d = false) :
    five y < 5 ∧ decode (five y) (view y d) = nxt y d := by
  have s := List.all_eq_true.mp special d (List.mem_range.mpr hd)
  simp only [ok,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at s
  by_cases e : y = 383 ∨ y = 506
  · unfold five
    rw [if_pos e]
    rcases e with rfl|rfl
    · exact ⟨by decide,s.1⟩
    · exact ⟨by decide,s.2⟩
  · unfold five
    rw [if_neg e]
    refine ⟨by omega,?_⟩
    unfold decode
    rw [if_neg (by omega)]
    rfl


inductive Scheme
  | four | fast5 | fast6 | steady
  deriving DecidableEq

def size : Scheme → Nat
  | .four => 4
  | .fast5 | .steady => 5
  | .fast6 => 6

def code (s : Scheme) (y : Nat) : Nat :=
  if s = .steady then five y else
  if s = .fast6 ∧ y = 506 then 5 else
  if s ≠ .four ∧ (y = 478 ∨ y = 479) then 4 else y/128

-- A single access to a bit of the current display. The accumulator stores
-- the number of accesses and the value of the bits already acquired.
def probe (o : Nat) (i : Fin 7) (a : Nat × Nat) : Nat × Nat :=
  (a.1+1,a.2 + bit o i.val * (2^i.val))

def batch (o : Nat) : List (Fin 7) → Nat × Nat
  | [] => (0,0)
  | i::is => probe o i (batch o is)

def scan (s : Scheme) (m o : Nat) : Nat × Nat :=
  if s = .steady then batch o [0,1,2,3,4,5,6] else
  if m = 5 then batch o [1,3,4,5,6] else
  if m = 4 then batch o [0,1,2,3,4,6] else
  let a := batch o [1,2,3,4,5,6]
  if (m = 3 ∧ (a.2 = 126 ∨ a.2 = 122)) ∨ (m = 0 ∧ a.2 = 0) then a
  else probe o 0 a

def infer (s : Scheme) (m u : Nat) :=
  if s = .steady then decode m u else
  if m = 4 ∨ m = 5 then free (384+u) else free (128*m+u)

def predict (s : Scheme) (m o : Nat) := infer s m (scan s m o).2
def reply (s : Scheme) (m o : Nat) :=
  let z := predict s m o
  (z % 128,code s z)

theorem size_ok (s : Scheme) (y : Nat) (hy : y < 512) : code s y < size s := by
  cases s <;> simp [code, five, size] <;> (repeat' split) <;> omega

theorem probe_limit (s : Scheme) (m o : Nat) : (scan s m o).1 ≤ 7 := by
  unfold scan
  split
  · exact Nat.le_refl 7
  split
  · exact (show 5 ≤ 7 by decide)
  split
  · exact (show 6 ≤ 7 by decide)
  dsimp only
  split
  · exact (show 6 ≤ 7 by decide)
  · exact Nat.le_refl 7

set_option maxHeartbeats 10000000 in
theorem lag_tests :
    (List.range 4).all (fun m => (List.range 128).all (fun o =>
       predict .four m o == free (128*m+o))) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem extra_tests :
    (List.range 128).all (fun d =>
      predict .fast6 5 (view 506 d) == nxt 506 d &&
      predict .fast6 4 (view 478 d) == nxt 478 d &&
      predict .fast6 4 (view 479 d) == nxt 479 d) = true := by
  decide +kernel

theorem full_tests :
    (List.range 128).all (fun o => (batch o [0,1,2,3,4,5,6]).2 == o) = true := by
  decide +kernel

theorem scan_same (s : Scheme) (ns : s ≠ .steady) (m o : Nat) :
    predict s m o = predict .four m o := by
  simp [predict,infer,scan,ns]

theorem correct (s : Scheme) (y d : Nat) (hy : y < 512) (hd : d < 128) (ok : bad d = false) :
    predict s (code s y) (view y d) = nxt y d := by
  have vo := (descent y d hy hd).2.1
  by_cases e : s = .steady
  · subst s
    have t := List.all_eq_true.mp full_tests (view y d) (List.mem_range.mpr vo)
    simp only [beq_iff_eq] at t
    simpa [predict,infer,scan,code,t] using (five_correct y d hy hd ok).2
  rw [scan_same s e]
  have l := List.all_eq_true.mp extra_tests d (List.mem_range.mpr hd)
  simp only [Bool.and_eq_true,beq_iff_eq,scan_same .fast6 (by decide)] at l
  unfold code
  rw [if_neg e]
  split
  · next h => rw [h.2]; exact l.1.1
  split
  · next h =>
      rcases h.2 with rfl|rfl
      · exact l.1.2
      · exact l.2
  have lt : y/128 < 4 := by omega
  have t := List.all_eq_true.mp (List.all_eq_true.mp lag_tests (y/128)
    (List.mem_range.mpr lt)) (view y d) (List.mem_range.mpr vo)
  exact beq_iff_eq.mp t

theorem step (s : Scheme) (y d : Nat) (hy : y < 512) (hd : d < 128) (ok : bad d = false) :
    code s y < size s ∧ (scan s (code s y) (view y d)).1 ≤ 7 ∧
    reply s (code s y) (view y d) = (out y d,code s (nxt y d)) ∧
    code s (nxt y d) < size s := by
  refine ⟨size_ok s y hy,probe_limit _ _ _,?_,size_ok s _ (descent y d hy hd).1⟩
  rw [reply,correct s y d hy hd ok]
  rfl


def width (s : Scheme) (y o : Nat) := (scan s (code s y) o).1
def writes (s : Scheme) (y z : Nat) : Nat := if code s y = code s z then 0 else 1
def fee (s : Scheme) (r w y o z : Nat) := width s y o * r + writes s y z * w
def twice (s : Scheme) (r w : Nat) :=
  match s with
  | .four => max (14*r) (13*r+2*w)
  | .fast5 => 13*r+2*w
  | .fast6 => 12*r+2*w
  | .steady => 14*r

def bump (s : Scheme) (y : Nat) :=
  if y = 383 then
    match s with
    | .four | .fast5 => 1
    | .fast6 => 2
    | .steady => 0
  else 0

-- Coefficients of r,w on self-loops and alternating edges.
def rate (s : Scheme) (y z : Nat) : Nat × Nat :=
  match s with
  | .four => if y = z then (14,0) else (13,2)
  | .fast5 => (13,2)
  | .fast6 => (12,2)
  | .steady => (14,0)

def edges : List (Nat × Nat × Nat) :=
  [(0,0,0),(478,94,478),(479,95,479),(511,126,511),(511,127,511),
   (383,127,506),(506,122,383)]

def drift (s : Scheme) (y o z : Nat) : Prop :=
  2 * width s y o + bump s z ≤ (rate s y z).1 + bump s y ∧
  2 * writes s y z ≤ (rate s y z).2

instance (s : Scheme) (y o z : Nat) : Decidable (drift s y o z) := by
  unfold drift
  infer_instance

set_option maxHeartbeats 5000000 in
theorem recurrent_drift (s : Scheme) (y o z : Nat) (hr : recurrent y o z = true) :
    drift s y o z := by
  have a : [Scheme.four,.fast5,.fast6,.steady].all (fun t =>
      edges.all fun e => decide (drift t e.1 e.2.1 e.2.2)) = true := by decide +kernel
  have m : (y,o,z) ∈ edges := by
    simp only [recurrent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,or_assoc,and_assoc] at hr
    rcases hr with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,(rfl|rfl),rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp a s (by cases s <;> decide)) _ m
  exact of_decide_eq_true h

theorem rate_bound (s : Scheme) (r w y z : Nat) :
    (rate s y z).1*r + (rate s y z).2*w ≤ twice s r w := by
  cases s
  · by_cases t : y = z <;> simp [rate,twice,t] <;> omega
  all_goals simp [rate,twice]

theorem recurrent_fee (s : Scheme) (r w y o z : Nat) (hr : recurrent y o z = true) :
    2 * fee s r w y o z + bump s z * r ≤ twice s r w + bump s y * r := by
  obtain ⟨a,b⟩ := recurrent_drift s y o z hr
  have u := Nat.mul_le_mul_right r a
  have v := Nat.mul_le_mul_right w b
  have t := rate_bound s r w y z
  simp only [Nat.add_mul,Nat.mul_assoc] at u v
  rw [fee,Nat.mul_add]
  omega

theorem fee_bound (s : Scheme) (r w y o z : Nat) :
    fee s r w y o z ≤ 7*r + w := by
  have p : width s y o ≤ 7 := probe_limit s (code s y) o
  have q : writes s y z ≤ 1 := by unfold writes; split <;> decide
  exact Nat.add_le_add (Nat.mul_le_mul_right r p)
    (by simpa using Nat.mul_le_mul_right w q)

theorem bump_bound (s : Scheme) (y : Nat) : bump s y ≤ 2 := by
  unfold bump
  split
  · cases s <;> decide
  · decide

def potential (s : Scheme) (r w y : Nat) :=
  level y * (16*r+2*w) + bump s y * r

theorem scaled_fee (s : Scheme) (r w y d : Nat) (hy : y < 512) (hd : d < 128) :
    2 * fee s r w y (view y d) (nxt y d) + potential s r w (nxt y d) ≤
    twice s r w + potential s r w y := by
  unfold potential
  rcases (descent y d hy hd).2.2 with h|⟨h,g⟩
  · have b := Nat.mul_le_mul_right (16*r+2*w) (show level (nxt y d)+1 ≤ level y from h)
    rw [Nat.add_mul,Nat.one_mul] at b
    have a := fee_bound s r w y (view y d) (nxt y d)
    have l := Nat.mul_le_mul_right r (bump_bound s (nxt y d))
    omega
  · have p := recurrent_fee s r w y (view y d) (nxt y d) g
    rw [h]
    omega


-- The controller sees only its previous label and the queried bits.
-- y is used by the environment to supply the display and to evolve the system.
def play (s : Scheme) (r w y m : Nat) : List Nat → List Nat × Nat
  | [] => ([],0)
  | d :: ds =>
    let o := view y d
    let a := reply s m o
    let b := play s r w (nxt y d) a.2 ds
    (a.1 :: b.1, ((scan s m o).1*r + (if m = a.2 then 0 else 1)*w) + b.2)

def answers (y : Nat) : List Nat → List Nat
  | [] => []
  | d :: ds => out y d :: answers (nxt y d) ds

def Safe (ds : List Nat) := ∀ d ∈ ds, d < 128 ∧ bad d = false

theorem run (s : Scheme) (r w y : Nat) (hy : y < 512) (ds : List Nat) (ok : Safe ds) :
    (play s r w y (code s y) ds).1 = answers y ds ∧
    2 * (play s r w y (code s y) ds).2 + potential s r w (ds.foldl nxt y) ≤
      ds.length * twice s r w + potential s r w y := by
  induction ds generalizing y with
  | nil => simp [play,answers]
  | cons d ds ih =>
    obtain ⟨hd,hb⟩ := ok d (by simp)
    have rest : Safe ds := fun e he => ok e (List.mem_cons_of_mem _ he)
    obtain ⟨a,b⟩ := ih (nxt y d) (descent y d hy hd).1 rest
    have z := (step s y d hy hd hb).2.2.1
    have v := scaled_fee s r w y d hy hd
    simp only [play,z,answers,a,true_and,List.foldl_cons,List.length_cons]
    change 2 * (fee s r w y (view y d) (nxt y d) +
        (play s r w (nxt y d) (code s (nxt y d)) ds).2) + _ ≤ _
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega

theorem initial_bound (s : Scheme) (r w y : Nat) (hy : y < 512) :
    potential s r w y ≤ 226*r + 28*w := by
  have h := List.all_eq_true.mp transcription y (List.mem_range.mpr hy)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have t := Nat.mul_le_mul_right (16*r+2*w) h.2
  have a := Nat.mul_le_mul_right r (bump_bound s y)
  unfold potential
  omega

theorem finite (s : Scheme) (r w y : Nat) (hy : y < 512) (ds : List Nat) (ok : Safe ds) :
    2 * (play s r w y (code s y) ds).2 ≤ ds.length * twice s r w + (226*r+28*w) := by
  have h := (run s r w y hy ds ok).2
  have f := initial_bound s r w y hy
  omega

def target (k r w : Nat) :=
  if k = 4 then max (14*r) (13*r+2*w)
  else if k = 5 then min (14*r) (13*r+2*w)
  else min (14*r) (12*r+2*w)

def choose (k r w : Nat) : Scheme :=
  if k = 4 then .four
  else if k = 5 then (if 13*r+2*w ≤ 14*r then .fast5 else .steady)
  else if 12*r+2*w ≤ 14*r then .fast6 else .steady

theorem selection (k r w : Nat) (hk : 4 ≤ k) :
    size (choose k r w) ≤ k ∧ twice (choose k r w) r w = target k r w := by
  unfold choose target
  repeat' split
  all_goals simp only [size,twice,and_true] <;> omega

theorem finite_upper (k r w : Nat) (hk : 4 ≤ k) :
    ∃ s : Scheme, size s ≤ k ∧ ∀ y, y < 512 → ∀ ds, Safe ds →
      (play s r w y (code s y) ds).1 = answers y ds ∧
      2 * (play s r w y (code s y) ds).2 ≤ ds.length * target k r w + (226*r+28*w) := by
  obtain ⟨a,b⟩ := selection k r w hk
  refine ⟨choose k r w,a,?_⟩
  intro y hy ds ok
  rw [← b]
  exact ⟨(run _ _ _ _ hy _ ok).1,finite _ _ _ _ hy _ ok⟩

theorem limiting_upper (k r w : Nat) (hk : 4 ≤ k) :
    ∃ s : Scheme, size s ≤ k ∧ ∀ q : Nat, ∃ N : Nat, ∀ y, y < 512 →
      ∀ ds : List Nat, Safe ds → N ≤ ds.length →
      q * (2 * (play s r w y (code s y) ds).2) ≤ q * (ds.length * target k r w) + ds.length := by
  obtain ⟨s,hs,h⟩ := finite_upper k r w hk
  refine ⟨s,hs,?_⟩
  intro q
  refine ⟨q * (226*r+28*w),?_⟩
  intro y hy ds ok len
  have z := Nat.mul_le_mul_left q (h y hy ds ok).2
  rw [Nat.mul_add] at z
  exact Nat.le_trans z (Nat.add_le_add (Nat.le_refl _) len)


def single : List Nat := [0,1,2,4,8,16,32,64]
def joint : List Nat := (List.range 128).filter fun d =>
  (d &&& 5) != 5 || out 383 d == out 506 d

set_option maxHeartbeats 5000000 in
theorem menus :
    joint.length = 104 ∧ single ⊆ joint ∧
    joint.all (fun d => d < 128 && !bad d) = true := by
  decide +kernel

theorem safe_initial {ds : List Nat} (ok : ds ⊆ joint) : Safe (0 :: ds) := by
  intro d hd
  have m : d ∈ joint := (List.mem_cons.mp hd).elim
    (fun e => e.symm ▸ menus.2.1 (show 0 ∈ single by decide)) (fun t => ok t)
  have t := List.all_eq_true.mp menus.2.2 d m
  simpa using t

-- Initialization is free. Every subset of the joint menu inherits the
-- bound. The stronger conclusion allows any seven-bit initial closure.
theorem physical_upper (k r w : Nat) (hk : 4 ≤ k) :
    ∃ s : Scheme, size s ≤ k ∧ ∀ u, u < 128 → ∀ ds : List Nat, ds ⊆ joint →
      let y := 511 - u
      let result := play s r w y (code s y) (0::ds)
      result.1 = answers y (0::ds) ∧
      2 * result.2 ≤ (ds.length+1)*target k r w + (226*r+28*w) := by
  obtain ⟨s,hs,h⟩ := finite_upper k r w hk
  exact ⟨s,hs,fun u _ ds ok => h (511-u) (by omega) _ (safe_initial ok)⟩


-- An explicit finite binary decision tree realizes each display procedure.
-- Leaves contain both the seven-bit prediction and the next label.
inductive Tree where
  | leaf (answer : Nat × Nat)
  | ask (i : Fin 7) (more : Bool → Tree)

def see (o : Nat) (i : Fin 7) := decide (bit o i.val = 1)
def evaluate (o : Nat) : Tree → (Nat × Nat) × Nat
  | .leaf a => (a,0)
  | .ask i f =>
    let r := evaluate o (f (see o i))
    (r.1,r.2+1)

theorem observed (o : Nat) (i : Fin 7) : (see o i).toNat = bit o i.val := by
  have h : bit o i.val < 2 := Nat.mod_lt _ (by decide)
  by_cases e : bit o i.val = 1
  · simp [see,e]
  · simp [see,show bit o i.val = 0 by omega]

def query : List (Fin 7) → (Nat → Tree) → Tree
  | [], f => f 0
  | i :: is, f => query is fun a =>
    .ask i fun b => f (a + b.toNat * 2^i.val)

theorem query_ok (o : Nat) (l : List (Fin 7)) (f : Nat → Tree) :
    evaluate o (query l f) =
    let a := batch o l
    let r := evaluate o (f a.2)
    (r.1,r.2+a.1) := by
  induction l generalizing f with
  | nil => simp [query,batch]
  | cons i is ih =>
    rw [query,ih]
    simp only [evaluate,observed,batch,probe]
    apply Prod.ext
    · rfl
    · dsimp only
      omega

def emit (s : Scheme) (m u : Nat) : Tree :=
  .leaf ((infer s m u)%128,code s (infer s m u))

def build (s : Scheme) (m : Nat) : Tree :=
  if s = .steady then query [0,1,2,3,4,5,6] (emit s m) else
  if m = 5 then query [1,3,4,5,6] (emit s m) else
  if m = 4 then query [0,1,2,3,4,6] (emit s m) else
  query [1,2,3,4,5,6] fun a =>
    if (m = 3 ∧ (a = 126 ∨ a = 122)) ∨ (m = 0 ∧ a = 0) then emit s m a
    else .ask 0 fun b => emit s m (a + b.toNat)

theorem build_ok (s : Scheme) (m o : Nat) :
    evaluate o (build s m) = (reply s m o,(scan s m o).1) := by
  unfold build reply predict scan
  split
  · simp only [query_ok,emit,evaluate,Nat.zero_add]
  split
  · simp only [query_ok,emit,evaluate,Nat.zero_add]
  split
  · simp only [query_ok,emit,evaluate,Nat.zero_add]
  rw [query_ok]
  dsimp only
  split
  · simp only [emit,evaluate,Nat.zero_add]
  · simp only [emit,evaluate,observed,probe,Fin.val_zero,Nat.pow_zero,Nat.mul_one,
      Nat.zero_add,Nat.add_comm 1]


-- Also check off-path leaves, so each tree uses only the promised label set.
def Bounded (k : Nat) : Tree → Prop
  | .leaf a => a.1 < 128 ∧ a.2 < k
  | .ask _ f => ∀ b, Bounded k (f b)

theorem free_bound (x : Nat) : free x < 512 := by
  have cost (a b n : Nat) : (if a ≤ b then n else 0) ≤ n := by
    split <;> omega
  have lag (i : Nat) : bit x i < 2 := Nat.mod_lt _ (by decide)
  have u := lag 2
  have v := lag 4
  unfold free
  dsimp only
  generalize (bit x 0) = a
  generalize (bit x 1) = b
  generalize (bit x 7) = c
  generalize (bit x 3) = d
  generalize (bit x 8) = e
  generalize (bit x 5) = f
  generalize (bit x 6) = g
  have e1 := cost 6 (a+3*c+2*f+2*g) 1
  have e2 := cost 6 (3*b+3*d+3*e+f+g) 2
  have e3 := cost 7 (a+b+3*c+3*d) 4
  have e4 := cost 6 (a+b+3*e+2*g) 8
  have e5 := cost 6 (2*b+c+3*d+f) 16
  have e6 := cost 4 (a+c+3*f) 32
  have e7 := cost 4 (2*a+b+3*c+3*e+g) 64
  omega

theorem emit_bound (s : Scheme) (m u : Nat) : Bounded (size s) (emit s m u) := by
  refine ⟨Nat.mod_lt _ (by decide),size_ok s _ ?_⟩
  unfold infer
  split
  · unfold decode
    split <;> exact free_bound _
  · split <;> exact free_bound _

theorem query_bound (k : Nat) (l : List (Fin 7)) (f : Nat → Tree)
    (ok : ∀ u, Bounded k (f u)) : Bounded k (query l f) := by
  induction l generalizing f with
  | nil => exact ok 0
  | cons i is ih =>
    rw [query]
    apply ih
    intro a
    rw [Bounded]
    exact fun _ => ok _

theorem build_bound (s : Scheme) (m : Nat) : Bounded (size s) (build s m) := by
  unfold build
  split
  · exact query_bound _ _ _ (emit_bound _ _)
  split
  · exact query_bound _ _ _ (emit_bound _ _)
  split
  · exact query_bound _ _ _ (emit_bound _ _)
  apply query_bound
  intro u
  split
  · exact emit_bound _ _ _
  · rw [Bounded]
    exact fun _ => emit_bound _ _ _

end Upper91

#print axioms Upper91.transcription
#print axioms Upper91.audit
#print axioms Upper91.descent
#print axioms Upper91.special
#print axioms Upper91.five_correct
#print axioms Upper91.size_ok
#print axioms Upper91.probe_limit
#print axioms Upper91.lag_tests
#print axioms Upper91.extra_tests
#print axioms Upper91.full_tests
#print axioms Upper91.scan_same
#print axioms Upper91.correct
#print axioms Upper91.step
#print axioms Upper91.recurrent_drift
#print axioms Upper91.rate_bound
#print axioms Upper91.recurrent_fee
#print axioms Upper91.fee_bound
#print axioms Upper91.bump_bound
#print axioms Upper91.scaled_fee
#print axioms Upper91.run
#print axioms Upper91.initial_bound
#print axioms Upper91.finite
#print axioms Upper91.selection
#print axioms Upper91.finite_upper
#print axioms Upper91.limiting_upper
#print axioms Upper91.menus
#print axioms Upper91.safe_initial
#print axioms Upper91.physical_upper
#print axioms Upper91.observed
#print axioms Upper91.query_ok
#print axioms Upper91.build_ok
#print axioms Upper91.free_bound
#print axioms Upper91.emit_bound
#print axioms Upper91.query_bound
#print axioms Upper91.build_bound
