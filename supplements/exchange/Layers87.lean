import Std

/-!
第 87 轮增补。预处理最多读 p 次，留下 b 位，任务 j 随后才公布。
一次请求可再读 d 次。预读树不依赖 j，接收者只见 j 和消息。
X 可为无限历史空间，s 指定合法历史，ok j x a 指明允许的行动。
这里按原始二元探测收费，不另收生成标签的布尔门和译码表费用。
-/
namespace Layers87

variable {X Q J A I V Y : Type} {p b d n : Nat}

def Bits : Nat → Type
  | 0 => Unit
  | k+1 => Bool × Bits k

def zero : (k : Nat) → Bits k
  | 0 => ()
  | k+1 => (false, zero k)

/-- 下标是最坏深度的上限，允许提前停止。 -/
inductive Tree (Q Y : Type) : Nat → Type where
  | leaf {k : Nat} (v : Y) : Tree Q Y k
  | ask {k : Nat} (q : Q) (next : Bool → Tree Q Y k) : Tree Q Y (k+1)

variable (read : Q → X → Bool)

def run (x : X) : {k : Nat} → Tree Q Y k → Y
  | _, .leaf y => y
  | _, .ask q f => run x (f (read q x))

/-- 固定树的路径，早停时尾部补零。 -/
def route (x : X) : {k : Nat} → Tree Q Y k → Bits k
  | k, .leaf _ => zero k
  | _+1, .ask q f => (read q x, route x (f (read q x)))

def strip : {k : Nat} → Tree Q Y k → Tree Q Unit k
  | _, .leaf _ => .leaf ()
  | _, .ask q f => .ask q (fun o => strip (f o))

def label : {k : Nat} → Tree Q Y k → Bits k → Y
  | _, .leaf y, _ => y
  | _, .ask _ f, u => label (f u.1) u.2

/-- 每片叶子只得到一个标签。路径长度不会另行传给接收方。 -/
def paint : {k : Nat} → Tree Q Unit k → (Bits k → Y) → Tree Q Y k
  | k, .leaf _, f => .leaf (f (zero k))
  | _, .ask q t, f => .ask q fun o => paint (t o) (fun u => f (o,u))

theorem label_run (x : X) (t : Tree Q Y p) :
    label t (route read x (strip t)) = run read x t := by
  induction t with
  | leaf => rfl
  | ask q f ih => exact ih (read q x)

theorem paint_run (x : X) (t : Tree Q Unit p) (c : Bits p → Y) :
    run read x (paint t c) = c (route read x t) := by
  induction t with
  | leaf => rfl
  | ask q f ih => exact ih (read q x) (fun u => c (read q x,u))

def Generates (s : X → Prop) (h : X → I) (k : Nat) : Prop :=
  ∃ t : Tree Q I k, ∀ x, s x → run read x t = h x

theorem generated_iff (s : X → Prop) (h : X → I) :
    Generates read s h p ↔
    ∃ (t : Tree Q Unit p) (c : Bits p → I), ∀ x, s x → c (route read x t) = h x := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨strip t, label t, fun x sx => (label_run read x t).trans (ht x sx)⟩
  · rintro ⟨t,c,hc⟩
    exact ⟨paint t c, fun x sx => (paint_run read x t c).trans (hc x sx)⟩

variable (ok : J → X → A → Prop)

/-- 在指定历史组里，每个请求可选择一棵自己的在线树。 -/
def Joint (s : X → Prop) (d : Nat) : Prop :=
  ∀ j, ∃ f : Tree Q A d, ∀ x, s x → ok j x (run read x f)

def Online (s : X → Prop) (h : X → I) (d : Nat) : Prop :=
  ∃ f : I → J → Tree Q A d, ∀ x, s x → ∀ j, ok j x (run read x (f (h x) j))

def Fits (s : X → Prop) (p b d : Nat) : Prop :=
  ∃ t : Tree Q (Bits b) p, Online read ok s (fun x => run read x t) d

variable {read ok} {s u : X → Prop} {h : X → I}

theorem joint_restrict (sub : ∀ x, u x → s x) (sol : Joint read ok s d) :
    Joint read ok u d := by
  intro j
  obtain ⟨t, valid⟩ := sol j
  exact ⟨t, fun x hx => valid x (sub x hx)⟩

theorem online_cells :
    Online read ok s h d ↔ ∀ i, Joint read ok (fun x => s x ∧ h x = i) d := by
  constructor
  · rintro ⟨f,hf⟩ i j
    refine ⟨f i j, ?_⟩
    rintro x ⟨sx,eq⟩
    exact eq ▸ hf x sx j
  · intro valid
    have each := fun i => Classical.skolem.mp (valid i)
    obtain ⟨f,hf⟩ := Classical.skolem.mp each
    exact ⟨f, fun x sx j => hf (h x) j x ⟨sx,rfl⟩⟩

theorem online_pull {k : X → V} (map : V → I)
    (recovers : ∀ x, s x → map (k x) = h x)
    (sol : Online read ok s h d) : Online read ok s k d := by
  obtain ⟨f,hf⟩ := sol
  refine ⟨fun v => f (map v), fun x sx j => ?_⟩
  simp only [recovers x sx]
  exact hf x sx j

theorem fits_message :
    Fits read ok s p b d ↔
    ∃ h : X → Bits b, Generates read s h p ∧ Online read ok s h d := by
  constructor
  · rintro ⟨t,sol⟩
    exact ⟨_,⟨t,fun _ _ => rfl⟩,sol⟩
  · rintro ⟨h,⟨t,ht⟩,sol⟩
    exact ⟨t, online_pull id ht sol⟩

theorem fits_paint :
    Fits read ok s p b d ↔ ∃ (t : Tree Q Unit p) (c : Bits p → Bits b),
      Online read ok s (fun x => c (route read x t)) d := by
  constructor
  · rintro ⟨t,sol⟩
    exact ⟨strip t,label t,online_pull id (fun x _ => label_run read x t) sol⟩
  · rintro ⟨t,c,sol⟩
    exact ⟨paint t c,online_pull id (fun x _ => paint_run read x t c) sol⟩

/-- 顶点是预读记录，不是原始历史。坏边可含任何个顶点，也允许单点。 -/
def Edge (read : Q → X → Bool) (ok : J → X → A → Prop)
    (s : X → Prop) (r : X → V) (d : Nat) (e : V → Prop) : Prop :=
  ¬ Joint read ok (fun x => s x ∧ e (r x)) d

def Proper (bad : (V → Prop) → Prop) (c : V → I) : Prop :=
  ∀ e, bad e → ∀ i, ¬ ∀ v, e v → c v = i

variable {r : X → V} {c : V → I}

theorem online_proper :
    Online read ok s (fun x => c (r x)) d ↔ Proper (Edge read ok s r d) c := by
  rw [online_cells]
  constructor
  · intro cells e bad i one
    exact bad (joint_restrict (fun x hx => ⟨hx.1,one _ hx.2⟩) (cells i))
  · intro good i
    apply Classical.byContradiction
    intro bad
    exact good (fun v => c v = i) bad i (fun _ eq => eq)

theorem fits_coloring :
    Fits read ok s p b d ↔ ∃ (t : Tree Q Unit p) (c : Bits p → Bits b),
      Proper (Edge read ok s (fun x => route read x t) d) c := by
  rw [fits_paint]
  exact exists_congr fun _ => exists_congr fun _ => online_proper

/-- 对于任意两个预读方案，只需模拟旧的记录，便能沿用旧着色。 -/
theorem pull_coloring {V' : Type} {r' : X → V'} (map : V' → V)
    (refines : ∀ x, s x → map (r' x) = r x)
    (old : Proper (Edge read ok s r d) c) :
    Proper (Edge read ok s r' d) (c ∘ map) :=
  online_proper.mp (online_pull id (fun x sx => congrArg c (refines x sx))
    (online_proper.mpr old))

/-- 枚举路径不要求原始历史有限。 -/
def words : (k : Nat) → List (Bits k)
  | 0 => [()]
  | k+1 => (words k).map (fun v => (false,v)) ++ (words k).map (fun v => (true,v))

theorem mem_words (k : Nat) (v : Bits k) : v ∈ words k := by
  induction k with
  | zero => cases v; exact List.Mem.head _
  | succ k ih =>
    obtain ⟨o,w⟩ := v
    change (o,w) ∈ (words k).map (fun v => (false,v)) ++ (words k).map (fun v => (true,v))
    rw [List.mem_append]
    cases o
    · exact .inl (List.mem_map.mpr ⟨w,ih w,rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨w,ih w,rfl⟩)

theorem length_words (k : Nat) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((words k).map (fun v => (false,v)) ++ (words k).map (fun v => (true,v))).length = _
    simp [ih,Nat.pow_succ,Nat.mul_two]

def MinEdge (bad : (V → Prop) → Prop) (e : V → Prop) : Prop :=
  bad e ∧ ∀ f, bad f → (∀ v, f v → e v) → ∀ v, e v → f v

theorem minimize {bad : (Bits p → Prop) → Prop} {e : Bits p → Prop} (he : bad e) :
    ∃ f, MinEdge bad f ∧ ∀ v, f v → e v := by
  classical
  let l := fun f : Bits p → Prop => (words p).filter (fun v => decide (f v))
  suffices finish : ∀ n (f : Bits p → Prop), bad f → (∀ v, f v → e v) → (l f).length = n →
      ∃ g, MinEdge bad g ∧ ∀ v, g v → e v from finish _ e he (fun _ h => h) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf sub size
    by_cases m : MinEdge bad f
    · exact ⟨f,m,sub⟩
    · apply Classical.byContradiction
      intro no
      apply m
      refine ⟨hf, fun g hg le => ?_⟩
      have nest : (l f).filter (fun v => decide (g v)) = l g := by
        unfold l
        rw [List.filter_filter]
        apply List.filter_congr
        intro v _
        by_cases h : g v
        · simp [h, le v h]
        · simp [h]
      have ge : n ≤ (l g).length :=
        Nat.le_of_not_lt (fun lt => no (ih _ lt g hg (fun v h => sub v (le v h)) rfl))
      rw [←nest,←size] at ge
      have same := Nat.le_antisymm (List.length_filter_le _ _) ge
      intro v hv
      exact of_decide_eq_true ((List.length_filter_eq_length_iff.mp same) v
        (List.mem_filter.mpr ⟨mem_words p v,decide_eq_true hv⟩))

theorem proper_minimal {bad : (Bits p → Prop) → Prop} {f : Bits p → I} :
    Proper bad f ↔ Proper (MinEdge bad) f := by
  constructor
  · exact fun h e he => h e he.1
  · intro good e he i mono
    obtain ⟨small,hs,sub⟩ := minimize he
    exact good small hs i fun v hv => mono v (sub v hv)

/-- 预读次数、存储位数、在线深度和未知请求的联合充要条件。 -/
theorem fits_minimal :
    Fits read ok s p b d ↔ ∃ (t : Tree Q Unit p) (c : Bits p → Bits b),
      Proper (MinEdge (Edge read ok s (fun x => route read x t) d)) c := by
  rw [fits_coloring]
  exact exists_congr fun _ => exists_congr fun _ => proper_minimal

/-- 先忽略位数限制，接收者知道完整预读路径。 -/
def FreePath (read : Q → X → Bool) (ok : J → X → A → Prop)
    (s : X → Prop) (p d : Nat) : Prop :=
  ∃ t : Tree Q Unit p, Online read ok s (fun x => route read x t) d

theorem forget_cap (sol : Fits read ok s p b d) : FreePath read ok s p d := by
  obtain ⟨t,c,ht⟩ := fits_paint.mp sol
  exact ⟨t,online_pull c (fun _ _ => rfl) ht⟩

theorem word_extension (le : p ≤ b) :
    ∃ (pad : Bits p → Bits b) (drop : Bits b → Bits p), ∀ w, drop (pad w) = w := by
  induction le with
  | refl => exact ⟨id,id,fun _ => rfl⟩
  | @step b _ ih =>
    obtain ⟨pad,drop,left⟩ := ih
    exact ⟨fun w => (false,pad w),fun w => drop w.2,left⟩

theorem storage_more {b' : Nat} (le : b ≤ b') (sol : Fits read ok s p b d) :
    Fits read ok s p b' d := by
  obtain ⟨t,c,ht⟩ := fits_paint.mp sol
  obtain ⟨pad,drop,left⟩ := word_extension le
  exact fits_paint.mpr ⟨t,pad ∘ c,online_pull drop (fun _ _ => left _) ht⟩

theorem wide_iff (wide : p ≤ b) :
    Fits read ok s p b d ↔ FreePath read ok s p d := by
  refine ⟨forget_cap,?_⟩
  rintro ⟨t,sol⟩
  exact storage_more wide (fits_paint.mpr ⟨t,id,sol⟩)

theorem skip_pre (sol : Joint read ok s d) : FreePath read ok s p d := by
  obtain ⟨f,hf⟩ := Classical.skolem.mp sol
  exact ⟨.leaf (),fun _ => f,fun x hx j => hf j x hx⟩

theorem path_zero : FreePath read ok s 0 d ↔ Joint read ok s d := by
  refine ⟨?_,skip_pre⟩
  rintro ⟨t,f,hf⟩ j
  cases t
  exact ⟨f () j, fun x hx => hf x hx j⟩

def side (s : X → Prop) (test : X → Bool) (o : Bool) : X → Prop :=
  fun x => s x ∧ test x = o

/-- 同一棵预读树要服务未来全部请求，故先选探测，再量化两个分支。 -/
theorem path_step : FreePath read ok s (p+1) d ↔
    Joint read ok s d ∨ ∃ q, ∀ o, FreePath read ok (side s (read q) o) p d := by
  constructor
  · rintro ⟨t,f,hf⟩
    cases t with
    | leaf => exact .inl fun j => ⟨f (zero (p+1)) j, fun x hx => hf x hx j⟩
    | ask q k =>
      refine .inr ⟨q, fun o => ⟨k o, fun w => f (o,w), ?_⟩⟩
      rintro x ⟨hx,rfl⟩ j
      exact hf x hx j
  · rintro (done | ⟨q, step⟩)
    · exact skip_pre done
    · obtain ⟨t,ht⟩ := Classical.skolem.mp step
      have each := fun o => show ∃ f : Bits p → J → Tree Q A d,
          ∀ x, side s (read q) o x → ∀ j, ok j x (run read x (f (route read x (t o)) j))
          from ht o
      obtain ⟨f,hf⟩ := Classical.skolem.mp each
      exact ⟨.ask q t,fun w => f w.1 w.2,fun x hx j => hf (read q x) x ⟨hx,rfl⟩ j⟩

def relax : {k : Nat} → Tree Q Y k → Tree Q Y (k+1)
  | _, .leaf v => .leaf v
  | _, .ask q f => .ask q fun o => relax (f o)

theorem relax_run (x : X) (t : Tree Q Y p) :
    run read x (relax t) = run read x t := by
  induction t with
  | leaf => rfl
  | ask q k ih => exact ih (read q x)

theorem joint_relax (sol : Joint read ok s d) : Joint read ok s (d+1) := by
  intro j
  obtain ⟨t,ht⟩ := sol j
  refine ⟨relax t,fun x sx => ?_⟩
  rw [relax_run]
  exact ht x sx

theorem pre_more (sol : Fits read ok s p b d) : Fits read ok s (p+1) b d := by
  obtain ⟨t,f,hf⟩ := sol
  refine ⟨relax t,f,fun x sx j => ?_⟩
  simp only [relax_run]
  exact hf x sx j

theorem join_step (q : Q) (sol : ∀ o, Joint read ok (side s (read q) o) d) :
    Joint read ok s (d+1) := by
  intro j
  obtain ⟨f,hf⟩ := Classical.skolem.mp (fun o => sol o j)
  exact ⟨.ask q f,fun x sx => hf (read q x) x ⟨sx,rfl⟩⟩

theorem move_last (sol : FreePath read ok s (p+1) d) : FreePath read ok s p (d+1) := by
  induction p generalizing s with
  | zero =>
    apply path_zero.mpr
    rcases path_step.mp sol with h | ⟨q,step⟩
    · exact joint_relax h
    · exact join_step q fun o => path_zero.mp (step o)
  | succ p ih =>
    rcases path_step.mp sol with h | ⟨q,step⟩
    · exact skip_pre (joint_relax h)
    · exact path_step.mpr (.inr ⟨q,fun o => ih (step o)⟩)

/-- 只要较短的预读轨迹能存下，就可把最后一次预读搬到线上。 -/
theorem shift_one (wide : p ≤ b) (sol : Fits read ok s (p+1) b d) :
    Fits read ok s p b (d+1) :=
  (wide_iff wide).mpr (move_last (forget_cap sol))

theorem total_bound (sol : Fits read ok s p b d) : Joint read ok s (p+d) := by
  have full := forget_cap sol
  clear sol
  induction p generalizing d with
  | zero => rw [Nat.zero_add]; exact path_zero.mp full
  | succ p ih =>
    rw [Nat.succ_add,← Nat.add_succ]
    exact ih (move_last full)

/-- 最小在线深度。 -/
def Best (r : Nat → Prop) (v : Nat) : Prop := r v ∧ ∀ t, r t → v ≤ t

theorem pre_marginal (wide : p ≤ b) (a : Best (Fits read ok s p b) n)
    (z : Best (Fits read ok s (p+1) b) d) : d ≤ n ∧ n ≤ d+1 :=
  ⟨z.2 _ (pre_more a.1),a.2 _ (shift_one wide z.1)⟩

theorem saved_at_most_pre (base : Best (Joint read ok s) n)
    (sol : Fits read ok s p b d) : n - d ≤ p := by
  have le := base.2 _ (total_bound sol)
  omega

theorem no_storage : Fits read ok s p 0 d ↔ Joint read ok s d := by
  constructor
  · rintro ⟨t,f,hf⟩ j
    refine ⟨f () j, fun x sx => ?_⟩
    have eq : run read x t = () := Subsingleton.elim (α:=Unit) _ _
    rw [←eq]
    exact hf x sx j
  · intro sol
    obtain ⟨f,hf⟩ := Classical.skolem.mp sol
    exact ⟨.leaf (),fun _ => f,fun x hx j => hf j x hx⟩

/-- 一份下界证书。列中任意两条历史都至少被一项请求区分。
    因此在给定在线预算下，任何一条消息都不能覆盖其中两条历史。 -/
def Incompatible (read : Q → X → Bool) (ok : J → X → A → Prop)
    (d : Nat) (x y : X) : Prop :=
  ∃ j, ∀ f : Tree Q A d, ok j x (run read x f) → ¬ ok j y (run read y f)

theorem label_bound (sol : Fits read ok s p b d) (xs : List X)
    (legal : ∀ x ∈ xs, s x) (pairs : xs.Pairwise (Incompatible read ok d)) :
    xs.length ≤ 2^b := by
  obtain ⟨t,f,hf⟩ := sol
  let h := fun x => run read x t
  have sep : (xs.map h).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ pairs
    intro x y hx hy bad eq
    obtain ⟨j,ob⟩ := bad
    have good : ok j y (run read y (f (h x) j)) := by
      rw [eq]
      exact hf y (legal y hy) j
    exact ob _ (hf x (legal x hx) j) good
  have sub : xs.map h ⊆ words b := fun v _ => mem_words b v
  have len := sep.length_le_of_subset sub
  rw [List.length_map,length_words] at len
  exact len

/-- n 个可能历史。任务号 q 问真实历史是否等于 q，可以一次探测完成。 -/
def point (q x : Fin n) : Bool := decide (q=x)
def query (j x : Fin n) (a : Bool) := a = point j x
def known (j : Fin n) (_ : Unit) (x : Fin n) (a : Bool) := query j x a

/-- 预知哪一个任务时，一次预读和一位消息足以零次在线读取。 -/
theorem known_free (j : Fin n) : Fits point (known j) (fun _ => True) 1 1 0 := by
  refine ⟨.ask j (fun o => .leaf (o,())),fun v _ => .leaf v.1,?_⟩
  exact fun _ _ _ => rfl

theorem zero_same (f : Tree Q A 0) (x y : X) : run read x f = run read y f := by
  cases f
  rfl

/-- 同时服务未知请求时，若标签不足，则任意预读次数都不能省掉唯一一次在线读取。 -/
theorem unknown_exact (scarce : 2^b < n) (p : Nat) :
    Best (Fits (point (n:=n)) query (fun _ => True) p b) 1 := by
  constructor
  · exact ⟨.leaf (zero b),fun _ j => .ask j (fun o => .leaf o),fun _ _ _ => rfl⟩
  · intro d sol
    cases d with
    | succ => omega
    | zero =>
      have pairs : (List.finRange n).Pairwise (Incompatible point query 0) := by
        apply (List.nodup_finRange n).imp
        intro x y ne
        refine ⟨x,?_⟩
        intro f first second
        have eq : point x x = point x y :=
          Eq.trans (Eq.symm first) (Eq.trans (zero_same f x y) second)
        simp [point,ne] at eq
      have le := label_bound sol (List.finRange n) (fun _ _ => trivial) pairs
      rw [List.length_finRange] at le
      omega

/- 同一历史上顺序执行。预读和在线探测允许来自不同集合。 -/
section Total

variable {Q' : Type} {L C S : Nat}
variable (early : Q → X → Bool) (late : Q' → X → Bool)

def paid (x : X) : {k : Nat} → Tree Q Y k → Nat
  | _, .leaf _ => 0
  | _, .ask q next => 1 + paid x (next (early q x))

theorem all_or_none (t : Tree Q Y p) :
    (∀ x, paid early x t = 0) ∨ (∀ x, 1 ≤ paid early x t) := by
  cases t with
  | leaf => exact .inl fun _ => rfl
  | ask q f => right; intro x; rw [paid]; omega

def bill (v : J → Nat) (js : List J) := (js.map v).sum

theorem repeated (v : J → Nat) (j : J) (l : Nat) :
    bill v (List.replicate l j) = l * v j := by
  induction l with
  | zero => simp [bill]
  | succ l ih =>
    unfold bill at *
    rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem sum_limit (v : J → Nat) (js : List J) (k : Nat) (h : ∀ j, v j ≤ k) :
    bill v js ≤ js.length * k := by
  induction js with
  | nil => simp [bill]
  | cons j more ih =>
    unfold bill at *
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h j
    omega

/-- 未知请求可重复。固定历史上只须检查同一请求重复 L 次。 -/
theorem all_requests [Nonempty J] (v : J → Nat) (a : Nat) :
    (∀ js : List J, js.length = L → a + bill v js ≤ C) ↔
    (∀ j, a + L * v j ≤ C) := by
  constructor
  · intro h j
    have hh := h (List.replicate L j) (by simp)
    rwa [repeated] at hh
  · intro h js length
    obtain ⟨j⟩ := ‹Nonempty J›
    have start := h j
    by_cases pos : 0 < L
    · have limit : ∀ i, v i ≤ (C-a)/L := by
        intro i
        apply (Nat.le_div_iff_mul_le pos).mpr
        rw [Nat.mul_comm]
        have := h i
        omega
      have bd := sum_limit v js _ limit
      rw [length] at bd
      have := Nat.mul_div_le (C-a) L
      omega
    · have : js = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this,bill]
      omega

/-- t 生成 b 位消息，f 根据消息和未知任务选树。两种计价共用同一可行方案集。 -/
def Budget (ok' : J → X → A → Prop) (s' : X → Prop) (p' b' : Nat)
    (test : (X → Nat) → (X → J → Nat) → Prop) : Prop :=
  ∃ (t : Tree Q (Bits b') p') (d' : Nat) (f : Bits b' → J → Tree Q' A d'),
    (∀ x, s' x → ∀ j, ok' j x (run late x (f (run early x t) j))) ∧
    test (fun x => paid early x t) (fun x j => paid late x (f (run early x t) j))

def Along (s' : X → Prop) (l c : Nat) (a : X → Nat) (v : X → J → Nat) : Prop :=
  ∀ x, s' x → ∀ j, a x + l * v x j ≤ c

def Separate (s' : X → Prop) (l c : Nat) (a : X → Nat) (v : X → J → Nat) : Prop :=
  ∃ u w, u + l*w ≤ c ∧ (∀ x, s' x → a x ≤ u) ∧ (∀ x, s' x → ∀ j, v x j ≤ w)

theorem along_of_separate (h : Budget early late ok s p b (Separate s L C)) :
    Budget early late ok s p b (Along s L C) := by
  obtain ⟨t,d',f,good,u,w,bound,ha,hv⟩ := h
  exact ⟨t,d',f,good,fun x hx j =>
    Nat.le_trans (Nat.add_le_add (ha x hx) (Nat.mul_le_mul_left L (hv x hx j))) bound⟩

theorem separate_of_along [Nonempty J] (pos : 0 < L)
    (h : Budget early late ok s p b (Along s L C)) :
    Budget early late ok s p b (Separate s L (C + L*((C-1)/L))) := by
  obtain ⟨t,d',f,good,bound⟩ := h
  unfold Along at bound
  refine ⟨t,d',f,good,?_⟩
  rcases all_or_none early t with free | costly
  · refine ⟨0,C/L,?_,fun x _ => Nat.le_of_eq (free x),?_⟩
    · have := Nat.mul_div_le C L
      omega
    · intro x hx j
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.mul_comm]
      have := bound x hx j
      omega
  · refine ⟨C,(C-1)/L,Nat.le_refl _,?_,?_⟩
    · intro x hx
      obtain ⟨j⟩ := ‹Nonempty J›
      have := bound x hx j
      omega
    · intro x hx j
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.mul_comm]
      have := bound x hx j
      dsimp only at this ⊢
      have := costly x
      omega

theorem total_comparison [Nonempty J] (pos : 0 < L)
    (hc : Best (fun w => Budget early late ok s p b (Along s L w)) C)
    (hs : Best (fun w => Budget early late ok s p b (Separate s L w)) S) :
    C ≤ S ∧ S ≤ C + L*((C-1)/L) ∧ S ≤ 2*C-1 := by
  have upper := hs.2 _ (separate_of_along early late pos hc.1)
  have := Nat.mul_div_le (C-1) L
  exact ⟨hc.2 _ (along_of_separate early late hs.1),upper,by omega⟩

end Total

end Layers87

#print axioms Layers87.label_run
#print axioms Layers87.paint_run
#print axioms Layers87.generated_iff
#print axioms Layers87.joint_restrict
#print axioms Layers87.online_cells
#print axioms Layers87.online_pull
#print axioms Layers87.fits_message
#print axioms Layers87.fits_paint
#print axioms Layers87.online_proper
#print axioms Layers87.fits_coloring
#print axioms Layers87.pull_coloring
#print axioms Layers87.mem_words
#print axioms Layers87.length_words
#print axioms Layers87.minimize
#print axioms Layers87.proper_minimal
#print axioms Layers87.fits_minimal
#print axioms Layers87.forget_cap
#print axioms Layers87.word_extension
#print axioms Layers87.storage_more
#print axioms Layers87.wide_iff
#print axioms Layers87.skip_pre
#print axioms Layers87.path_zero
#print axioms Layers87.path_step
#print axioms Layers87.relax_run
#print axioms Layers87.joint_relax
#print axioms Layers87.pre_more
#print axioms Layers87.join_step
#print axioms Layers87.move_last
#print axioms Layers87.shift_one
#print axioms Layers87.total_bound
#print axioms Layers87.pre_marginal
#print axioms Layers87.saved_at_most_pre
#print axioms Layers87.no_storage
#print axioms Layers87.label_bound
#print axioms Layers87.known_free
#print axioms Layers87.zero_same
#print axioms Layers87.unknown_exact
#print axioms Layers87.all_or_none
#print axioms Layers87.repeated
#print axioms Layers87.sum_limit
#print axioms Layers87.all_requests
#print axioms Layers87.along_of_separate
#print axioms Layers87.separate_of_along
#print axioms Layers87.total_comparison
