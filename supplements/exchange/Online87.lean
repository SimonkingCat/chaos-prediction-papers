import Std

/-!
第 87 轮 · 在确定性的二元探测模型中，一份预先收到的信息能节省多少最坏探测次数？

X 可以包含完整历史，合法集合 s 不要求各坐标独立。每次探测 q 单位收费，
可依据已有观察选下一次探测。ok x a 指在历史 x 上允许动作 a。
消息 h x 免费到手，固定后不能额外泄露信息。结论对任意这些函数成立。
非空动作集保证不可能到达的分支也可放一个叶子。
-/
namespace Online87

variable {X A Q I : Type}

/-- 每条历史只沿一条路径走。两个子树都必须在剩余的深度预算内。 -/
inductive Tree (Q A : Type) where
  | leaf : A → Tree Q A
  | ask : Q → (Bool → Tree Q A) → Tree Q A

def depth : Tree Q A → Nat
  | .leaf _ => 0
  | .ask _ k => max (depth (k false)) (depth (k true)) + 1

def run (p : Q → X → Bool) (x : X) : Tree Q A → A
  | .leaf a => a
  | .ask q k => run p x (k (p q x))

def Sub (t s : X → Prop) : Prop := ∀ x, t x → s x

def Cell {Y : Type} (s : X → Prop) (h : X → Y) (i : Y) : X → Prop :=
  fun x => s x ∧ h x = i

def Common (ok : X → A → Prop) (s : X → Prop) : Prop :=
  ∃ a, ∀ x, s x → ok x a

/-- 上界证书。可以立刻行动，或花一次探测同时解决两个分支。 -/
inductive Can (p : Q → X → Bool) (ok : X → A → Prop) :
    (X → Prop) → Nat → Prop where
  | stop {s d} : Common ok s → Can p ok s d
  | step {s d} (q : Q) : (∀ b, Can p ok (Cell s (p q) b) d) → Can p ok s (d+1)

/-- 下界证书。任何第一步探测都有一个仍然困难的分支。 -/
inductive Hard (p : Q → X → Bool) (ok : X → A → Prop) :
    (X → Prop) → Nat → Prop where
  | zero {s} : (¬ Common ok s) → Hard p ok s 0
  | succ {s d} (b : Q → Bool) : (¬ Common ok s) →
      (∀ q, Hard p ok (Cell s (p q) (b q)) d) → Hard p ok s (d+1)

variable {p : Q → X → Bool} {ok : X → A → Prop} {s t : X → Prop} {d n : Nat}

theorem can_tree (sol : Can p ok s d) :
    ∃ u : Tree Q A, depth u ≤ d ∧ ∀ x, s x → ok x (run p x u) := by
  induction sol with
  | @stop s d h =>
    obtain ⟨a,ha⟩ := h
    exact ⟨.leaf a, Nat.zero_le _, ha⟩
  | @step s d q _ ih =>
    obtain ⟨k,hk⟩ := Classical.skolem.mp ih
    refine ⟨.ask q k, Nat.succ_le_succ (Nat.max_le.mpr ⟨(hk false).1, (hk true).1⟩), ?_⟩
    exact fun x hx => (hk (p q x)).2 x ⟨hx, rfl⟩

theorem tree_can (u : Tree Q A) (budget : depth u ≤ d)
    (valid : ∀ x, s x → ok x (run p x u)) : Can p ok s d := by
  induction u generalizing s d with
  | leaf a => exact .stop ⟨a, valid⟩
  | ask q k ih =>
    cases d with
    | zero => simp [depth] at budget
    | succ d =>
      have bnd := Nat.max_le.mp (Nat.le_of_succ_le_succ budget)
      refine .step q fun b => ih b ?_ ?_
      · cases b
        · exact bnd.1
        · exact bnd.2
      · rintro x ⟨hx, eq⟩
        rw [← eq]
        exact valid x hx

theorem can_restrict (sub : Sub t s) (sol : Can p ok s d) : Can p ok t d := by
  obtain ⟨u,bd,hu⟩ := can_tree sol
  exact tree_can u bd (fun x hx => hu x (sub x hx))

theorem can_more (le : d ≤ n) (sol : Can p ok s d) : Can p ok s n := by
  obtain ⟨u,bd,hu⟩ := can_tree sol
  exact tree_can u (Nat.le_trans bd le) hu

theorem hard_impossible (hard : Hard p ok s d) : ¬ Can p ok s d := by
  induction hard with
  | zero h => intro sol; cases sol with | stop h' => exact h h'
  | succ b h _ ih =>
    intro sol
    cases sol with
    | stop h' => exact h h'
    | step q kids => exact ih q (kids (b q))

theorem hard_iff (p : Q → X → Bool) (ok : X → A → Prop) (s : X → Prop) (d : Nat) :
    Hard p ok s d ↔ ¬ Can p ok s d := by
  refine ⟨hard_impossible, ?_⟩
  induction d generalizing s with
  | zero => exact fun h => .zero (fun c => h (.stop c))
  | succ d ih =>
    intro h
    have branch : ∀ q, ∃ b, Hard p ok (Cell s (p q) b) d := by
      intro q
      apply Classical.byContradiction
      intro none
      apply h
      refine .step q fun b => ?_
      exact Classical.byContradiction fun bad => none ⟨b,ih _ bad⟩
    obtain ⟨b,hb⟩ := Classical.skolem.mp branch
    exact .succ b (fun c => h (.stop c)) hb

theorem hard_extend (sub : Sub t s) (hard : Hard p ok t d) : Hard p ok s d :=
  (hard_iff ..).mpr fun h => hard_impossible hard (can_restrict sub h)

theorem hard_less (le : d ≤ n) (hard : Hard p ok s n) : Hard p ok s d :=
  (hard_iff ..).mpr fun h => hard_impossible hard (can_more le h)

/-- 收到 i 后选取一棵树。这张表只按消息索引，不得参考真实历史。 -/
def Advised (p : Q → X → Bool) (ok : X → A → Prop)
    (s : X → Prop) (h : X → I) (d : Nat) : Prop :=
  ∃ f : I → Tree Q A, (∀ i, depth (f i) ≤ d) ∧ ∀ x, s x → ok x (run p x (f (h x)))

def Split (h : X → I) (t : X → Prop) : Prop :=
  ∃ x y, t x ∧ t y ∧ h x ≠ h y

variable {h : X → I}

theorem advised_iff_cells (p : Q → X → Bool) (ok : X → A → Prop)
    (s : X → Prop) (h : X → I) (d : Nat) :
    Advised p ok s h d ↔ ∀ i, Can p ok (Cell s h i) d := by
  constructor
  · rintro ⟨f,bd,hf⟩ i
    refine tree_can (f i) (bd i) ?_
    rintro x ⟨hx,eq⟩
    rw [← eq]
    exact hf x hx
  · intro cells
    have each := fun i => can_tree (cells i)
    obtain ⟨f,hf⟩ := Classical.skolem.mp each
    exact ⟨f, fun i => (hf i).1, fun x hx => (hf (h x)).2 x ⟨hx,rfl⟩⟩

theorem advised_more (le : d ≤ n) (sol : Advised p ok s h d) : Advised p ok s h n := by
  obtain ⟨f,bd,hf⟩ := sol
  exact ⟨f, fun i => Nat.le_trans (bd i) le, hf⟩

theorem ignore_message (h : X → I) (sol : Can p ok s d) : Advised p ok s h d := by
  obtain ⟨u,bd,hu⟩ := can_tree sol
  exact ⟨fun _ => u, fun _ => bd, hu⟩

theorem advised_iff_split [Nonempty A] (p : Q → X → Bool) (ok : X → A → Prop)
    (s : X → Prop) (h : X → I) (d : Nat) :
    Advised p ok s h d ↔ ∀ t, Sub t s → Hard p ok t d → Split h t := by
  rw [advised_iff_cells]
  constructor
  · intro cells t sub bad
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    have witness : ∃ x, t x := by
      apply Classical.byContradiction
      intro no
      exact hard_impossible bad (.stop ⟨a,fun x hx => (no ⟨x,hx⟩).elim⟩)
    obtain ⟨x,hx⟩ := witness
    apply Classical.byContradiction
    intro mono
    apply hard_impossible bad
    apply can_restrict _ (cells (h x))
    exact fun y hy => ⟨sub y hy, Classical.byContradiction fun ne => mono ⟨y,x,hy,hx,ne⟩⟩
  · intro split i
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,y,hx,hy,ne⟩ := split (Cell s h i) (fun _ hx => hx.1) ((hard_iff ..).mpr bad)
    exact ne (hx.2.trans hy.2.symm)

theorem refine_advice [Nonempty A] {J : Type} {k : X → J}
    (refines : ∀ x y, s x → s y → k x = k y → h x = h y)
    (sol : Advised p ok s h d) : Advised p ok s k d := by
  rw [advised_iff_split] at sol ⊢
  intro t sub bad
  obtain ⟨x,y,hx,hy,ne⟩ := sol t sub bad
  exact ⟨x,y,hx,hy,fun eq => ne (refines x y (sub x hx) (sub y hy) eq)⟩

/-- 消息可以任意设计时，只需用可解集合覆盖。各覆盖集允许重叠。 -/
theorem arbitrary_iff_cover (I : Type) [Nonempty I] (p : Q → X → Bool) (ok : X → A → Prop)
    (s : X → Prop) (d : Nat) :
    (∃ h : X → I, Advised p ok s h d) ↔
      ∃ c : I → X → Prop, (∀ x, s x → ∃ i, c i x) ∧ ∀ i, Can p ok (c i) d := by
  constructor
  · rintro ⟨h,sol⟩
    exact ⟨Cell s h, fun x hx => ⟨h x,hx,rfl⟩, (advised_iff_cells ..).mp sol⟩
  · rintro ⟨c,cover,good⟩
    have chooser : ∀ x, ∃ i, s x → c i x := by
      intro x
      by_cases hx : s x
      · obtain ⟨i,hi⟩ := cover x hx
        exact ⟨i,fun _ => hi⟩
      · obtain ⟨i⟩ := (inferInstance : Nonempty I)
        exact ⟨i,fun sx => (hx sx).elim⟩
    obtain ⟨h,hh⟩ := Classical.skolem.mp chooser
    refine ⟨h,(advised_iff_cells ..).mpr fun i => can_restrict ?_ (good i)⟩
    rintro x ⟨hx,eq⟩
    rw [← eq]
    exact hh x hx

/-- 一组无解，且删去任何非空部分后都可解。 -/
def MinimalHard (p : Q → X → Bool) (ok : X → A → Prop)
    (d : Nat) (t : X → Prop) : Prop :=
  Hard p ok t d ∧ ∀ u, Sub u t → Hard p ok u d → Sub t u

theorem least_nat (r : Nat → Prop) (h : ∃ n, r n) :
    ∃ a, r a ∧ ∀ b, r b → a ≤ b := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lower : ∃ i, i < n ∧ r i
    · obtain ⟨i,lt,hi⟩ := lower
      exact ih i lt hi
    · exact ⟨n,hn,fun i hi => Nat.le_of_not_lt fun lt => lower ⟨i,lt,hi⟩⟩

/-- 列表只需覆盖合法历史，可含重复。 -/
theorem minimal_exists (xs : List X) (all : ∀ x, s x → x ∈ xs)
    (bad : Hard p ok s d) : ∃ t, Sub t s ∧ MinimalHard p ok d t := by
  classical
  let count := fun t : X → Prop => (xs.filter (fun x => decide (t x))).length
  let r := fun n => ∃ t, Sub t s ∧ Hard p ok t d ∧ count t = n
  obtain ⟨n,⟨t,subt,failt,eq⟩,least⟩ :=
    least_nat r ⟨count s,s,fun _ h => h,bad,rfl⟩
  refine ⟨t,subt,failt,?_⟩
  intro u subu failu x hx
  have ht : count t ≤ count u := eq ▸ least (count u)
    ⟨u,fun y hy => subt y (subu y hy),failu,rfl⟩
  let ys := xs.filter (fun y => decide (t y))
  have same : ys.filter (fun y => decide (u y)) = xs.filter (fun y => decide (u y)) := by
    unfold ys
    rw [List.filter_filter]
    apply List.filter_congr
    intro y _
    by_cases hu : u y
    · simp [hu,subu y hu]
    · simp [hu]
  have hlen : (ys.filter (fun y => decide (u y))).length = ys.length := by
    apply Nat.le_antisymm (List.length_filter_le _ _)
    rw [same]
    exact ht
  have mem : x ∈ ys := List.mem_filter.mpr ⟨all x (subt x hx),decide_eq_true hx⟩
  exact of_decide_eq_true (List.length_filter_eq_length_iff.mp hlen x mem)

theorem advised_iff_minimal [Nonempty A] (xs : List X) (all : ∀ x, s x → x ∈ xs)
    (p : Q → X → Bool) (ok : X → A → Prop) (h : X → I) (d : Nat) :
    Advised p ok s h d ↔ ∀ t, Sub t s → MinimalHard p ok d t → Split h t := by
  rw [advised_iff_split]
  constructor
  · exact fun split t sub bad => split t sub bad.1
  · intro split t sub bad
    obtain ⟨u,subu,badu⟩ := minimal_exists xs (fun x hx => all x (sub x hx)) bad
    obtain ⟨x,y,hx,hy,ne⟩ := split u (fun x hx => sub x (subu x hx)) badu
    exact ⟨x,y,subu x hx,subu y hy,ne⟩

/-- 用同一种探测算出消息，再接上该消息对应的树。 -/
theorem compose {c : Nat} (enc : Can p (fun x i => h x = i) s c)
    (sol : Advised p ok s h d) : Can p ok s (c + d) := by
  induction enc with
  | @stop s c info =>
    obtain ⟨i,hi⟩ := info
    have cell := (advised_iff_cells ..).mp sol i
    exact can_more (by omega) (can_restrict (fun x hx => ⟨hx,hi x hx⟩) cell)
  | @step s c q _ ih =>
    rw [Nat.succ_add]
    refine .step q fun b => ih b ?_
    obtain ⟨f,bd,hf⟩ := sol
    exact ⟨f,bd,fun x hx => hf x hx.1⟩

/-- 最低深度。没有有限可行树时不定义自然数节省量。 -/
def Best (r : Nat → Prop) (v : Nat) : Prop := r v ∧ ∀ b, r b → v ≤ b

theorem advised_best (h : X → I) (sol : Can p ok s n) :
    ∃ d, Best (Advised p ok s h) d :=
  least_nat _ ⟨n,ignore_message h sol⟩

theorem advised_best_iff (opt : Best (Advised p ok s h) d) (b : Nat) :
    d ≤ b ↔ Advised p ok s h b :=
  ⟨fun le => advised_more le opt.1, opt.2 b⟩

theorem advice_le_base (base : Best (Can p ok s) n)
    (opt : Best (Advised p ok s h) d) : d ≤ n :=
  opt.2 n (ignore_message h base.1)

/-- 节省量至多等于生成消息所用的探测预算，生成和执行必须用同一种探测。 -/
theorem saving_le_generation {c : Nat} (base : Best (Can p ok s) n)
    (opt : Best (Advised p ok s h) d)
    (enc : Can p (fun x i => h x = i) s c) : n - d ≤ c := by
  have := base.2 _ (compose enc opt.1)
  omega

/-- 精确门槛。要省 k 次，必须且只需分开深度 n−k 的所有困难集合。 -/
theorem saving_iff_split [Nonempty A] (base : Best (Can p ok s) n)
    (opt : Best (Advised p ok s h) d) (k : Nat) :
    k ≤ n - d ↔ k ≤ n ∧ ∀ t, Sub t s → Hard p ok t (n-k) → Split h t := by
  have := advice_le_base base opt
  rw [← advised_iff_split, ← advised_best_iff opt]
  omega

theorem saving_iff_minimal [Nonempty A] (xs : List X) (all : ∀ x, s x → x ∈ xs)
    (base : Best (Can p ok s) n) (opt : Best (Advised p ok s h) d) (k : Nat) :
    k ≤ n - d ↔ k ≤ n ∧ ∀ t, Sub t s → MinimalHard p ok (n-k) t → Split h t := by
  have := advice_le_base base opt
  rw [← advised_iff_minimal xs all, ← advised_best_iff opt]
  omega

/-- 若预先知道一个探测结果，最多省一次。 -/
theorem one_probe_saves_at_most_one (q : Q) (base : Best (Can p ok s) n)
    (opt : Best (Advised p ok s (p q)) d) : n - d ≤ 1 := by
  exact saving_le_generation base opt (.step q fun b => .stop ⟨b,fun _ hx => hx.2⟩)

/-- 一条定长 k 位消息，按探测结果的顺序排列。 -/
def Bits : Nat → Type
  | 0 => Unit
  | k+1 => Bool × Bits k

def zeros : (k : Nat) → Bits k
  | 0 => ()
  | k+1 => (false, zeros k)

theorem recode {J : Type} {f g : X → I} (r : I → J)
    (same : ∀ x, s x → f x = g x) (enc : Can p (fun x i => f x = i) s d) :
    Can p (fun x j => r (g x) = j) s d := by
  induction enc with
  | stop sol =>
    obtain ⟨a,ha⟩ := sol
    exact .stop ⟨r a,fun x hx => congrArg r ((same x hx).symm.trans (ha x hx))⟩
  | step q _ ih => exact .step q fun b => ih b (fun x hx => same x hx.1)

/-- 把树切在第 k 层。早停的路径用零补齐。接收树时只靠探测结果即可恢复所在节点。 -/
theorem factor (p : Q → X → Bool) (ok : X → A → Prop) (s : X → Prop) (k d : Nat) :
    Can p ok s (k+d) ↔ ∃ msg : X → Bits k,
      Can p (fun x i => msg x = i) s k ∧ Advised p ok s msg d := by
  refine ⟨?_, fun ⟨_,enc,sol⟩ => compose enc sol⟩
  induction k generalizing s with
  | zero =>
    intro sol
    rw [Nat.zero_add] at sol
    exact ⟨fun _ => zeros 0,.stop ⟨zeros 0,fun _ _ => rfl⟩,ignore_message _ sol⟩
  | succ k ih =>
    rw [Nat.succ_add]
    intro sol
    cases sol with
    | stop c =>
      exact ⟨fun _ => zeros (k+1),.stop ⟨zeros (k+1),fun _ _ => rfl⟩,ignore_message _ (.stop c)⟩
    | step q kids =>
      have child := fun b => ih _ (kids b)
      obtain ⟨f,hf⟩ := Classical.skolem.mp child
      let msg : X → Bool × Bits k := fun x => (p q x, f (p q x) x)
      change ∃ m : X → Bool × Bits k, _
      refine ⟨msg,.step q ?_,(advised_iff_cells ..).mpr ?_⟩
      · intro b
        have env := recode (fun i => (b,i)) (g := f b) (fun _ _ => rfl) (hf b).1
        have lift : ∀ x, Cell s (p q) b x → (b,f b x) = msg x := by
          rintro x ⟨_,eq⟩
          simp [msg,eq]
        exact recode id (g := msg) lift env
      · rintro ⟨b,i⟩
        have good := (advised_iff_cells ..).mp (hf b).2 i
        refine can_restrict ?_ good
        rintro x ⟨hx,eq⟩
        obtain ⟨hb,hi⟩ := Prod.mk.inj eq
        exact ⟨⟨hx,hb⟩,hb ▸ hi⟩

/-- 可选任意 k 位摘要时，在同类探测下花 k 次预处理，在线最低最坏深度恰为 n−k。 -/
theorem optimal_preprocess (base : Best (Can p ok s) n) (k : Nat) :
    Best (fun d => ∃ msg : X → Bits k,
      Can p (fun x i => msg x = i) s k ∧ Advised p ok s msg d) (n-k) := by
  constructor
  · exact (factor ..).mp (can_more (by omega) base.1)
  · intro b sol
    have := base.2 _ ((factor ..).mpr sol)
    omega

end Online87

#print axioms Online87.can_tree
#print axioms Online87.tree_can
#print axioms Online87.can_restrict
#print axioms Online87.can_more
#print axioms Online87.hard_impossible
#print axioms Online87.hard_iff
#print axioms Online87.hard_extend
#print axioms Online87.hard_less
#print axioms Online87.advised_iff_cells
#print axioms Online87.advised_more
#print axioms Online87.ignore_message
#print axioms Online87.advised_iff_split
#print axioms Online87.refine_advice
#print axioms Online87.arbitrary_iff_cover
#print axioms Online87.least_nat
#print axioms Online87.minimal_exists
#print axioms Online87.advised_iff_minimal
#print axioms Online87.compose
#print axioms Online87.advised_best
#print axioms Online87.advised_best_iff
#print axioms Online87.advice_le_base
#print axioms Online87.saving_le_generation
#print axioms Online87.saving_iff_split
#print axioms Online87.saving_iff_minimal
#print axioms Online87.one_probe_saves_at_most_one
#print axioms Online87.recode
#print axioms Online87.factor
#print axioms Online87.optimal_preprocess
