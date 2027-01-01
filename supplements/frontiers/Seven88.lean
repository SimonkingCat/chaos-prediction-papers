import Std

/-!
第 88 轮。七个群体与两个滞后位。宿主系统使用 snapshot.py 的自由演化方程。
控制器使用当期可见七位与两位缓存。writes 仅计数，不能参与预测和状态转移。
初始消息来自可见关闭掩码。无时钟。时刻从零开始，初始化不计改写。
测试的是显式重述的九位自由演化与固定的 78 键表。
没有把 Python 源码到本文件的转录、模周期分类与初始化探测成本纳入证明。
表中首次写入的 29 个标签按关闭掩码递增依次为 00211102233221200012312203111。
-/
namespace Seven88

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

def closed : List Nat := [0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,32,33,34,36,40,48,64,65,66,68,72,80,96]

def valid (u : Nat) : Bool :=
  decide (u < 128 ∧ bit u 0 + bit u 1 + bit u 2 + bit u 3 +
    bit u 4 + bit u 5 + bit u 6 ≤ 2)

theorem starts :
    (List.range 128).filter valid = closed ∧ closed.length = 29 ∧ closed.Nodup := by
  decide +kernel

/-- 每个关闭掩码占二位，位移为 2u。未使用的掩码补零。 -/
def initial (u : Nat) : Nat := (0x1000000010001030a00000001000302100000021a033a0560 >>> (2*u)) % 4

def key (o m : Nat) : Nat := 128*m+o

/-- 每行是一对 (键值, 下一次开启掩码)。键值低七位为本次显示。 -/
def rows : List (Nat × Nat) := [
  (0,0),(32,0),(61,103),(94,94),(95,95),(96,97),
  (97,32),(103,107),(107,119),(111,122),(119,96),(121,111),
  (122,119),(126,127),(127,127),(128,0),(130,66),(159,86),
  (160,0),(175,119),(183,99),(194,0),(202,94),(207,95),
  (214,74),(221,79),(222,2),(223,87),(225,105),(227,107),
  (233,32),(235,114),(237,111),(239,119),(242,0),(247,97),
  (250,127),(251,127),(252,99),(255,122),(256,0),(258,66),
  (318,118),(319,119),(322,0),(330,94),(347,95),(350,2),
  (351,74),(353,104),(360,0),(363,127),(366,127),(367,127),
  (370,97),(374,107),(375,107),(381,111),(383,119),(384,0),
  (386,0),(402,66),(443,119),(450,74),(458,2),(459,95),
  (471,75),(479,66),(489,111),(490,127),(491,122),(495,114),
  (498,107),(499,107),(501,105),(503,106),(506,18),(511,114)]

/-- 每个键占八位，答案加一，零专门表示没有定义。 -/
def packed := rows.foldr (fun p a => ((p.2+1) <<< (8*p.1)) + a) 0

def code (k : Nat) : Nat := (packed >>> (8*k)) % 256

def memory (o m : Nat) : Nat :=
  if o == 95 && m == 1 then 3
  else if o == 107 && m == 2 then 3
  else if o == 111 && m == 3 then 2
  else if o == 122 && m == 0 then 3
  else m

theorem table :
    rows.length = 78 ∧ (rows.map Prod.fst).Nodup ∧
    rows.all (fun p => p.1 < 512 && p.2 < 128 && code p.1 == p.2+1) = true ∧
    (rows.filter (fun p => memory (p.1 % 128) (p.1/128) != p.1/128)).length = 4 := by
  decide +kernel

structure State where
  world : Nat
  obs : Nat
  msg : Nat
  writes : Nat
  deriving DecidableEq

def start (u : Nat) : State := ⟨511-u,127-u,initial u,0⟩

def step (s : State) : State :=
  let q := memory s.obs s.msg
  ⟨free s.world,code (key s.obs s.msg)-1,q,s.writes + (if q = s.msg then 0 else 1)⟩

def run (u : Nat) : Nat → State
  | 0 => start u
  | t+1 => step (run u t)

def good (s : State) : Bool :=
  s.world < 512 && s.obs == s.world%128 && s.msg < 4 && s.writes ≤ 1 &&
  code (key s.obs s.msg) == (free s.world)%128 + 1 &&
  (rows.map Prod.fst).contains (key s.obs s.msg)

def audit (u : Nat) : Bool :=
  (List.range 15).all (fun t => good (run u t)) &&
  decide (run u 15 = run u 13) && (run u 14).writes == (run u 13).writes

def keyAt (u t : Nat) := key (run u t).obs (run u t).msg

-- 所列每个键均实际出现。
set_option maxHeartbeats 9000000 in
theorem used :
    rows.all (fun p => closed.any (fun u => (List.range 15).any
      (fun t => keyAt u t == p.1))) = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem finite :
    closed.all audit = true ∧
    (closed.filter (fun u => (run u 13).writes == 1)).length = 12 ∧
    (closed.filter (fun u => (run u 13).writes == 0)).length = 17 ∧
    (closed.map (fun u => (run u 13).writes)).sum = 12 := by
  decide +kernel

variable {u : Nat}

theorem admissible : u ∈ closed ↔ valid u = true := by
  rw [← starts.1,List.mem_filter,List.mem_range]
  exact ⟨fun h => h.2,fun h => ⟨(of_decide_eq_true h).1,h⟩⟩

theorem base (h : u ∈ closed) :
    (∀ t, t < 15 → good (run u t) = true) ∧
    run u 15 = run u 13 ∧ (run u 14).writes = (run u 13).writes := by
  have hc := List.all_eq_true.mp finite.1 u h
  simp only [audit,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq,beq_iff_eq] at hc
  exact ⟨hc.1.1,hc.1.2,hc.2⟩

/-- 完整九位状态、模拟显示、两位标签和累计改写数一并进入二周期。 -/
theorem period (h : u ∈ closed) (t : Nat) (ht : 13 ≤ t) :
    run u (t+2) = run u t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction n with
  | zero => exact (base h).2.1
  | succ k ih => exact congrArg step ih

theorem phases (h : u ∈ closed) (t : Nat) (ht : 13 ≤ t) :
    run u t = run u 13 ∨ run u t = run u 14 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction n with
  | zero => exact .inl rfl
  | succ k ih =>
    rcases ih with h0 | h1
    · exact .inr (congrArg step h0)
    · exact .inl ((congrArg step h1).trans (base h).2.1)

theorem forever (h : u ∈ closed) (t : Nat) : good (run u t) = true := by
  by_cases short : t < 15
  · exact (base h).1 t short
  · rcases phases h t (by omega) with e | e
    · rw [e]; exact (base h).1 _ (by decide)
    · rw [e]; exact (base h).1 _ (by decide)

theorem settled (h : u ∈ closed) (t : Nat) (ht : 13 ≤ t) :
    (run u t).writes = (run u 13).writes := by
  rcases phases h t ht with e | e
  · rw [e]
  · rw [e]; exact (base h).2.2

def world (u : Nat) : Nat → Nat
  | 0 => 511-u
  | t+1 => free (world u t)

def view (u t : Nat) := world u t % 128

theorem reference (u t : Nat) : (run u t).world = world u t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg free ih

theorem correctness (h : u ∈ closed) (t : Nat) :
    (run u t).world < 512 ∧ (run u t).obs = view u t ∧
    (run u t).msg < 4 ∧ (run u t).writes ≤ 1 ∧
    code (keyAt u t) = view u (t+1) + 1 ∧ keyAt u t ∈ rows.map Prod.fst := by
  have g := forever h t
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.contains_iff_mem] at g
  unfold view
  rw [world,← reference]
  exact ⟨g.1.1.1.1.1,g.1.1.1.1.2,g.1.1.1.2,g.1.1.2,g.1.2,g.2⟩

theorem total_writes (t : Nat) (ht : 13 ≤ t) :
    (closed.map (fun u => (run u t).writes)).sum = 12 := by
  have eq : closed.map (fun u => (run u t).writes) =
      closed.map (fun u => (run u 13).writes) :=
    List.map_congr_left (fun _ hu => settled hu _ ht)
  rw [eq]
  exact finite.2.2.2
/- 还允许消息由外部任意安排。若在此放宽下也无法少写，真正的控制器同样不能。 -/
abbrev Labels (M : Type) := Nat → Nat → M

def Fits {M : Type} (m : Labels M) (predict : Nat → M → Nat) : Prop :=
  ∀ u ∈ closed, ∀ t, predict (view u t) (m u t) = view u (t+1)

def Clash (u t v s : Nat) : Prop :=
  u ∈ closed ∧ v ∈ closed ∧ view u t = view v s ∧ view u (t+1) ≠ view v (s+1)

instance (u t v s : Nat) : Decidable (Clash u t v s) := by unfold Clash; infer_instance

theorem distinct {M : Type} {m : Labels M} {p : Nat → M → Nat}
    (h : Fits m p) (u t v s : Nat) (c : Clash u t v s) : m u t ≠ m v s := by
  intro eq
  apply c.2.2.2
  rw [← h u c.1 t,← h v c.2.1 s,c.2.2.1,eq]

/-- 任意正确方案在第 1 期必须能取四个互异的消息。 -/
theorem four_states {M : Type} {m : Labels M} {p : Nat → M → Nat}
    (h : Fits m p) :
    m 0 1 ≠ m 4 1 ∧ m 0 1 ≠ m 16 1 ∧ m 0 1 ≠ m 20 1 ∧
    m 4 1 ≠ m 16 1 ∧ m 4 1 ≠ m 20 1 ∧ m 16 1 ≠ m 20 1 :=
  ⟨distinct h _ _ _ _ (by decide +kernel),distinct h _ _ _ _ (by decide +kernel),
   distinct h _ _ _ _ (by decide +kernel),distinct h _ _ _ _ (by decide +kernel),
   distinct h _ _ _ _ (by decide +kernel),distinct h _ _ _ _ (by decide +kernel)⟩

/-- 无钟时即使消息集不限，只初始化一次、永不改写也不够。 -/
theorem no_frozen {M : Type} (m : Nat → M) (p : Nat → M → Nat) :
    ¬ Fits (fun u _ => m u) p := by
  intro h
  exact distinct h 8 1 8 4 (by decide +kernel) rfl

abbrev Label := Fin 4

def charge (m : Labels Label) (u : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => charge m u t + (if m u (t+1) = m u t then 0 else 1)

variable {m : Labels Label} {p : Nat → Label → Nat}

theorem more (m : Labels Label) (u i j : Nat) (le : i ≤ j) :
    charge m u i ≤ charge m u j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [charge]; omega

theorem stable (m : Labels Label) (u i j : Nat) (le : i ≤ j)
    (eq : charge m u i = charge m u j) : m u i = m u j := by
  induction le with
  | refl => rfl
  | @step j hj ih =>
    have lo := more m u i j hj
    rw [charge] at eq
    split at eq
    · rename_i h
      exact (ih (by omega)).trans h.symm
    · omega

theorem must (h : Fits m p) (u i j : Nat) (lt : i ≤ j) (bad : Clash u i u j) :
    charge m u i < charge m u j := by
  have le := more m u i j lt
  exact Nat.lt_of_le_of_ne le (fun e => distinct h u i u j bad (stable m u i j lt e))

theorem some_cost (h : Fits m p) (u i j : Nat) (lim : i ≤ j ∧ j ≤ 8)
    (bad : Clash u i u j) : 1 ≤ charge m u 8 := by
  have lo := must h u i j lim.1 bad
  have hi := more m u j 8 lim.2
  omega

theorem fixed (m : Labels Label) (u : Nat) (z : charge m u 8 = 0)
    (i : Nat) (le : i ≤ 8) : m u i = m u 0 := by
  have b := more m u i 8 le
  exact (stable m u 0 i (by omega) (by rw [charge]; omega)).symm

set_option synthInstance.maxSize 2048 in
theorem four_only :
    ∀ a b c d e : Label, a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
    e ≠ a → e ≠ b → e ≠ c → d ≠ e → False := by
  unfold Label
  decide +kernel

/-- 若 10、66、72 全程不写，16 仅写一次也无法满足四个标签的容量。 -/
theorem extra (h : Fits m p) (a : charge m 10 8 = 0)
    (b : charge m 66 8 = 0) (c : charge m 72 8 = 0)
    (d : charge m 16 8 ≤ 1) : False := by
  have first := must h 16 1 4 (by decide) (by decide +kernel)
  have both := must h 16 3 6 (by decide) (by decide +kernel)
  have z := more m 16 0 3 (by decide)
  have w := more m 16 6 8 (by decide)
  have v := more m 16 4 5 (by decide)
  have u := more m 16 5 6 (by decide)
  have before := stable m 16 0 3 (by decide) (by omega)
  have after := stable m 16 5 6 (by decide) (by omega)
  apply four_only (m 10 0) (m 66 0) (m 72 0) (m 16 3) (m 16 6)
  · rw [← fixed m _ a 4 (by decide),← fixed m _ b 5 (by decide)]
    exact distinct h _ _ _ _ (by decide +kernel)
  · rw [← fixed m _ a 3 (by decide),← fixed m _ c 3 (by decide)]
    exact distinct h _ _ _ _ (by decide +kernel)
  · rw [← fixed m _ b 2 (by decide),← fixed m _ c 2 (by decide)]
    exact distinct h _ _ _ _ (by decide +kernel)
  · rw [← before,← fixed m _ a 2 (by decide)]
    exact distinct h _ _ _ _ (by decide +kernel)
  · rw [← fixed m _ b 2 (by decide)]
    exact distinct h _ _ _ _ (by decide +kernel)
  · rw [← fixed m _ c 2 (by decide)]
    exact distinct h _ _ _ _ (by decide +kernel)
  · rw [← after,← fixed m _ a 3 (by decide)]
    exact distinct h _ _ _ _ (by decide +kernel)
  · rw [← fixed m _ b 2 (by decide)]
    exact distinct h _ _ _ _ (by decide +kernel)
  · rw [← fixed m _ c 2 (by decide)]
    exact distinct h _ _ _ _ (by decide +kernel)
  · exact distinct h _ _ _ _ (by decide +kernel)

def sumCost (m : Labels Label) (t : Nat) := (closed.map (fun u => charge m u t)).sum

theorem lower (h : Fits m p) : 12 ≤ sumCost m 8 := by
  have l2 := some_cost h 2 2 5 (by decide) (by decide +kernel)
  have l6 := some_cost h 6 2 8 (by decide) (by decide +kernel)
  have l8 := some_cost h 8 1 4 (by decide) (by decide +kernel)
  have l9 := some_cost h 9 1 4 (by decide) (by decide +kernel)
  have l16 := some_cost h 16 1 4 (by decide) (by decide +kernel)
  have l17 := some_cost h 17 1 4 (by decide) (by decide +kernel)
  have l20 := some_cost h 20 0 3 (by decide) (by decide +kernel)
  have l34 := some_cost h 34 2 5 (by decide) (by decide +kernel)
  have l48 := some_cost h 48 1 4 (by decide) (by decide +kernel)
  have l64 := some_cost h 64 2 5 (by decide) (by decide +kernel)
  have l65 := some_cost h 65 2 5 (by decide) (by decide +kernel)
  apply Nat.le_of_not_lt
  intro bad
  simp only [sumCost,closed,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at bad
  exact extra h (by omega) (by omega) (by omega) (by omega)

def actual : Labels Label := fun u t =>
  ⟨(run u t).msg % 4, Nat.mod_lt _ (by decide)⟩

def controller (o : Nat) (m : Label) : Nat := code (key o m.val)-1

theorem actual_val (h : u ∈ closed) (t : Nat) :
    (actual u t).val = (run u t).msg :=
  Nat.mod_eq_of_lt (correctness h t).2.2.1

theorem implements : Fits actual controller := by
  intro u h t
  have spec := correctness h t
  unfold controller
  rw [actual_val h t,← spec.2.1]
  change code (keyAt u t) - 1 = _
  rw [spec.2.2.2.2.1]
  omega

theorem controller_update (h : u ∈ closed) (t : Nat) :
    (actual u (t+1)).val = memory (view u t) (actual u t).val := by
  rw [actual_val h,actual_val h,← (correctness h t).2.1]
  rfl

theorem counts (h : u ∈ closed) (t : Nat) : charge actual u t = (run u t).writes := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have same : actual u (t+1) = actual u t ↔
        memory (run u t).obs (run u t).msg = (run u t).msg := by
      rw [Fin.ext_iff,actual_val h,actual_val h]
      rfl
    simp only [charge,ih,same]
    rfl

theorem cost_bound (h : u ∈ closed) (t : Nat) : charge actual u t ≤ 1 := by
  rw [counts h]
  exact (correctness h t).2.2.2.1

theorem price (t : Nat) (ht : 13 ≤ t) : sumCost actual t = 12 := by
  have eq : closed.map (fun u => charge actual u t) =
      closed.map (fun u => (run u t).writes) :=
    List.map_congr_left (fun _ hu => counts hu t)
  unfold sumCost
  rw [eq,total_writes t ht]

theorem sum_more (m : Labels Label) (t : Nat) (ht : 8 ≤ t) :
    sumCost m 8 ≤ sumCost m t := by
  unfold sumCost
  generalize closed = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (more m x 8 t ht) ih

/-- 初次写入不计。任意长期正确的四标签方案在前八期已至少改写十二次。
    给出的机器到第十三期完成所有必要改写，之后永远保持此总价。 -/
theorem optimal (t : Nat) (ht : 13 ≤ t) :
    Fits actual controller ∧ sumCost actual t = 12 ∧
    ∀ (m' : Labels Label) (p' : Nat → Label → Nat), Fits m' p' → 12 ≤ sumCost m' t :=
  ⟨implements,price t ht,fun m' _ h => Nat.le_trans (lower h) (sum_more m' t (by omega))⟩

end Seven88

#print axioms Seven88.starts
#print axioms Seven88.table
#print axioms Seven88.used
#print axioms Seven88.finite
#print axioms Seven88.admissible
#print axioms Seven88.base
#print axioms Seven88.period
#print axioms Seven88.phases
#print axioms Seven88.forever
#print axioms Seven88.settled
#print axioms Seven88.reference
#print axioms Seven88.correctness
#print axioms Seven88.total_writes
#print axioms Seven88.distinct
#print axioms Seven88.four_states
#print axioms Seven88.no_frozen
#print axioms Seven88.more
#print axioms Seven88.stable
#print axioms Seven88.must
#print axioms Seven88.some_cost
#print axioms Seven88.fixed
#print axioms Seven88.four_only
#print axioms Seven88.extra
#print axioms Seven88.lower
#print axioms Seven88.actual_val
#print axioms Seven88.implements
#print axioms Seven88.controller_update
#print axioms Seven88.counts
#print axioms Seven88.cost_bound
#print axioms Seven88.price
#print axioms Seven88.sum_more
#print axioms Seven88.optimal
