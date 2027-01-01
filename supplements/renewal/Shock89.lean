import Std

/-!
七群体关停冲击。低七位为本期可见位，高两位为滞后。
时序为预算内关停、读取显示、预测自然后继并更新缓存。
本文件验证通用势界、冲突证书和三条四色阻碍链。
-/
namespace Shock89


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

def valid (y d : Nat) : Bool :=
  let x := hit y d
  let z := table x
  x < 512 && level z + (if merge y = merge z then 0 else 1) ≤ level y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 40000000 in
theorem audit :
    (List.range 512).all (fun y => (List.range 128).all (valid y)) = true := by
  decide +kernel

theorem descent (y d : Nat) (hy : y < 512) (hd : d < 128) :
    nxt y d < 512 ∧ level (nxt y d) +
      (if merge y = merge (nxt y d) then 0 else 1) ≤ level y := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp audit y (List.mem_range.mpr hy))
    d (List.mem_range.mpr hd)
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have e := List.all_eq_true.mp transcription (hit y d) (List.mem_range.mpr h.1)
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  have ht : nxt y d = table (hit y d) := e.1.symm
  rw [ht]
  exact ⟨Nat.mod_lt _ (by decide),h.2⟩

def cost (m : Nat → Nat) (y : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (if m y = m (nxt y d) then 0 else 1) + cost m (nxt y d) ds

theorem charge (m : Nat → Nat) (join : m 383 = m 506) (y : Nat) (hy : y < 512)
    (ds : List Nat) (ok : ∀ d ∈ ds, d < 128) : cost m y ds ≤ level y := by
  induction ds generalizing y with
  | nil => exact Nat.zero_le _
  | cons d ds ih =>
    have h := descent y d hy (ok d (by simp))
    have rest := ih (nxt y d) h.1 (by intro e he; exact ok e (by simp [he]))
    have eq (u : Nat) : m (merge u) = m u := by
      unfold merge
      split
      · rename_i e; rw [e,join]
      · rfl
    have c : merge y = merge (nxt y d) → m y = m (nxt y d) := by
      intro hc
      exact (eq y).symm.trans ((congrArg m hc).trans (eq _))
    rw [cost]
    split
    · omega
    · rename_i ne
      have p := mt c ne
      have q := h.2
      rw [if_neg p] at q
      omega

theorem bounded (m : Nat → Nat) (join : m 383 = m 506) (y : Nat) (hy : y < 512)
    (ds : List Nat) (ok : ∀ d ∈ ds, d < 128) : cost m y ds ≤ 14 := by
  have e := List.all_eq_true.mp transcription y (List.mem_range.mpr hy)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  exact Nat.le_trans (charge m join y hy ds ok) e.2


def bad (d : Nat) := decide (view 383 d = view 506 d ∧ out 383 d ≠ out 506 d)

theorem critical_count :
    ((List.range 128).filter bad).length = 24 ∧ bad 5 = true ∧ bad 39 = false := by
  decide +kernel

theorem cycle : nxt 383 0 = 506 ∧ nxt 506 0 = 383 ∧ free (511-4) = 383 := by
  decide +kernel

abbrev Word := Nat × List Nat
def legal (D : List Nat) (a : Word) : Bool :=
  let u := a.1
  u < 128 && ((List.range 7).map (bit u)).sum ≤ 2 && a.2.all (D.contains ·)
def row (a : Word) := a.2.foldl nxt (free (511-a.1))
def responsive {M : Type} (D : List Nat) (p : M → Nat → Nat) (y : Nat) (m : M) : Prop :=
  ∀ d ∈ D, p m (view y d) = out y d

theorem critical {M : Type} (D : List Nat) (p : M → Nat → Nat) (a b : M)
    (ha : responsive D p 383 a) (hb : responsive D p 506 b)
    (d : Nat) (hd : d ∈ D) (h : bad d = true) : a ≠ b := by
  intro ab
  simp only [bad,decide_eq_true_eq] at h
  exact h.2 (by rw [← ha d hd,← hb d hd,ab,h.1])

def clash (D : List Nat) (a b : Word) : Bool :=
  legal D a && legal D b && D.any fun d => D.any fun e =>
    view (row a) d == view (row b) e && out (row a) d != out (row b) e

abbrev L := Fin 4

def proper (D : List Nat) (m : Word → L) : Prop :=
  ∀ a b, clash D a b = true → m a ≠ m b

theorem separate (D : List Nat) (p : L → Nat → Nat) (m : Word → L)
    (h : ∀ a, legal D a = true → responsive D p (row a) (m a)) : proper D m := by
  intro a b c e
  simp only [clash,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,bne_iff_ne] at c
  obtain ⟨⟨ha,hb⟩,d,hd,f,hf,hv,ho⟩ := c
  exact ho (by rw [← h a ha d hd, ← h b hb f hf,e,hv])

set_option synthInstance.maxSize 2048 in
theorem force :
    ∀ a b c x y : Fin 4, a ≠ b → a ≠ c → b ≠ c → x ≠ a → x ≠ b → x ≠ c →
      y ≠ a → y ≠ b → y ≠ c → x = y := by
  decide +kernel

def barrier (D : List Nat) (x y a b c : Word) : Bool :=
  clash D a b && clash D a c && clash D b c &&
  clash D x a && clash D x b && clash D x c &&
  clash D y a && clash D y b && clash D y c

theorem link {D : List Nat} {m : Word → L} (h : proper D m)
    (x y a b c : Word) (ok : barrier D x y a b c = true) : m x = m y := by
  simp only [barrier,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨s,t⟩,u⟩,v⟩,w⟩,i⟩,j⟩,k⟩,l⟩ := ok
  exact force (m a) (m b) (m c) (m x) (m y)
    (h _ _ s) (h _ _ t) (h _ _ u) (h _ _ v) (h _ _ w) (h _ _ i)
    (h _ _ j) (h _ _ k) (h _ _ l)


set_option maxHeartbeats 4000000 in
theorem chain8 {m : Word → L} (h : proper [0, 1, 4, 8] m) :
    m (5,[]) ≠ m (5,[0]) := by
  have n : m (5,[]) ≠ m (1,[]) := h _ _ (by decide +kernel)
  have e0 := link h (1,[]) (64,[]) (20,[]) (17,[]) (5,[]) (by decide +kernel)
  have e1 := link h (64,[]) (65,[]) (18,[4]) (80,[]) (68,[]) (by decide +kernel)
  have e2 := link h (65,[]) (20,[0]) (72,[0, 0]) (10,[0, 0]) (20,[4]) (by decide +kernel)
  have e3 := link h (20,[0]) (5,[0]) (72,[0, 0]) (10,[0, 0]) (20,[4]) (by decide +kernel)
  rw [← e3,← e2,← e1,← e0]
  exact n

set_option maxHeartbeats 4000000 in
theorem chain16 {m : Word → L} (h : proper [0, 1, 4, 16] m) :
    m (5,[]) ≠ m (5,[0]) := by
  have n : m (5,[]) ≠ m (1,[]) := h _ _ (by decide +kernel)
  have e0 := link h (1,[]) (2,[]) (20,[]) (17,[]) (5,[]) (by decide +kernel)
  have e1 := link h (2,[]) (9,[]) (10,[0]) (18,[]) (6,[]) (by decide +kernel)
  have e2 := link h (9,[]) (68,[0]) (72,[0]) (24,[]) (12,[]) (by decide +kernel)
  have e3 := link h (68,[0]) (5,[0]) (6,[4]) (5,[16]) (5,[4]) (by decide +kernel)
  rw [← e3,← e2,← e1,← e0]
  exact n

set_option maxHeartbeats 4000000 in
theorem chain32 {m : Word → L} (h : proper [0, 1, 4, 32] m) :
    m (5,[]) ≠ m (5,[0]) := by
  have n : m (5,[]) ≠ m (1,[]) := h _ _ (by decide +kernel)
  have e0 := link h (1,[]) (32,[]) (20,[]) (17,[]) (5,[]) (by decide +kernel)
  have e1 := link h (32,[]) (33,[]) (9,[32]) (48,[]) (36,[]) (by decide +kernel)
  have e2 := link h (33,[]) (5,[1]) (40,[1]) (34,[1]) (33,[4]) (by decide +kernel)
  have e3 := link h (5,[1]) (5,[0]) (12,[1]) (6,[1]) (5,[4, 0]) (by decide +kernel)
  rw [← e3,← e2,← e1,← e0]
  exact n

theorem obstruction (D : List Nat) (p : L → Nat → Nat)
    (cover : ∀ a, legal D a = true → ∃ m, responsive D p (row a) m)
    (family : D = [0,1,4,8] ∨ D = [0,1,4,16] ∨ D = [0,1,4,32])
    (m : L) (h : responsive D p 383 m) (k : responsive D p 506 m) : False := by
  have pick : ∀ a, ∃ z : L,
      (legal D a = true → responsive D p (row a) z) ∧
      (a = (5,[]) ∨ a = (5,[0]) → z = m) := by
    intro a
    by_cases e : a = (5,[]) ∨ a = (5,[0])
    · refine ⟨m,?_,fun _ => rfl⟩
      intro _
      rcases e with rfl|rfl
      · exact h
      · exact k
    · by_cases g : legal D a = true
      · obtain ⟨z,hz⟩ := cover a g
        exact ⟨z,fun _ => hz,fun x => (e x).elim⟩
      · exact ⟨m,fun x => (g x).elim,fun _ => rfl⟩
  let r := fun a => Classical.choose (pick a)
  have prop := fun a => Classical.choose_spec (pick a)
  have z := separate D p r (fun a => (prop a).1)
  have eq : r (5,[]) = r (5,[0]) :=
    ((prop _).2 (Or.inl rfl)).trans ((prop _).2 (Or.inr rfl)).symm
  rcases family with rfl|rfl|rfl
  · exact chain8 z eq
  · exact chain16 z eq
  · exact chain32 z eq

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

theorem five_cost (y : Nat) (hy : y < 512) (ds : List Nat)
    (ok : ∀ d ∈ ds, d < 128) : cost five y ds ≤ 14 :=
  bounded five (by decide) y hy ds ok


end Shock89

#print axioms Shock89.transcription
#print axioms Shock89.audit
#print axioms Shock89.descent
#print axioms Shock89.charge
#print axioms Shock89.bounded
#print axioms Shock89.critical_count
#print axioms Shock89.cycle
#print axioms Shock89.critical
#print axioms Shock89.separate
#print axioms Shock89.force
#print axioms Shock89.link
#print axioms Shock89.chain8
#print axioms Shock89.chain16
#print axioms Shock89.chain32
#print axioms Shock89.obstruction
#print axioms Shock89.special
#print axioms Shock89.five_correct
#print axioms Shock89.five_cost
