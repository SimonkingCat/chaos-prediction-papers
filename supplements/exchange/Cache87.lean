import Std

/-!
第 87 轮 · 预先保存导线，未来能省多少个二输入布尔门？

X 是所有合法历史，原始导线可任意相关。在 X 上相等的函数视为同一条线。
初始池 W 及缓存 H 都用函数谓词表示，允许免费复制、反相和常数。
一次计算可以共享已产生的任意中间结果。跨任务只保留指定的 H 和 W。
以下计数是门数，不收读取、存储、布线、通信费用，不等同于门的并行深度。
-/
namespace Cache87

abbrev Wire (X : Type) := X → Bool
abbrev Pool (X : Type) := Wire X → Prop
abbrev Task (X : Type) := Pool X → Prop

variable {X : Type}
variable {U V W H T : Pool X} {a b : Wire X} {n d p k : Nat} {job : Task X}

def join (U V : Pool X) : Pool X := fun f => U f ∨ V f

def add (W : Pool X) (a : Wire X) : Pool X := fun f => W f ∨ f = a

def binary (op : Bool → Bool → Bool) (a b : Wire X) : Wire X :=
  fun x => op (a x) (b x)

/-- 同一个池中的所有免费导线。 -/
inductive Free (W : Pool X) : Wire X → Prop where
  | input {f} : W f → Free W f
  | const (v : Bool) : Free W (fun _ => v)
  | neg {f} : Free W f → Free W (fun x => !(f x))

def Feeds (U V : Pool X) : Prop := ∀ f, U f → Free V f

theorem free_more (s : Feeds U V) (h : Free U a) : Free V a := by
  induction h with
  | input i => exact s _ i
  | const v => exact .const v
  | neg _ ih => exact .neg ih

theorem add_more (s : Feeds U V) (a : Wire X) : Feeds (add U a) (add V a) := by
  rintro f (hf | rfl)
  · exact free_more (fun _ h => .input (.inl h)) (s f hf)
  · exact .input (.inr rfl)

theorem join_more (s : Feeds U V) (H : Pool X) : Feeds (join U H) (join V H) := by
  rintro f (hf | hf)
  · exact free_more (fun _ h => .input (.inl h)) (s f hf)
  · exact .input (.inr hf)

/-- 任意二输入真值表算一门。只记录一套共同程序，不能逐历史挑门。 -/
inductive Build : Pool X → Pool X → Nat → Prop where
  | done {W T : Pool X} {d : Nat} : Feeds T W → Build W T d
  | gate {W T : Pool X} {d : Nat} {a b : Wire X} (op : Bool → Bool → Bool) :
      Free W a → Free W b → Build (add W (binary op a b)) T d → Build W T (d+1)

/-- 任务给出可接受的共同输出池。指定唯一向量时可取 job = (· = T)。 -/
def Solve (W : Pool X) (job : Task X) (d : Nat) : Prop :=
  ∃ T, job T ∧ Build W T d

theorem build_more_wires (sub : Feeds W V) (h : Build W T d) : Build V T d := by
  induction h generalizing V with
  | done out => exact .done (fun f hf => free_more sub (out f hf))
  | gate op i j _ ih =>
    exact .gate op (free_more sub i) (free_more sub j) (ih (add_more sub _))

theorem build_more_gates (le : d ≤ n) (h : Build W T d) : Build W T n := by
  induction h generalizing n with
  | done out => exact .done out
  | gate op i j _ ih =>
    cases n with
    | zero => omega
    | succ m => exact .gate op i j (ih (by omega))

theorem solve_more_wires (sub : Feeds W V) (h : Solve W job d) : Solve V job d := by
  obtain ⟨t,ok,prog⟩ := h
  exact ⟨t,ok,build_more_wires sub prog⟩

theorem solve_more_gates (le : d ≤ n) (h : Solve W job d) : Solve W job n := by
  obtain ⟨t,ok,prog⟩ := h
  exact ⟨t,ok,build_more_gates le prog⟩

theorem ignore_cache (H : Pool X) (h : Solve W job n) : Solve (join W H) job n :=
  solve_more_wires (fun _ hf => .input (.inl hf)) h

/-- 把缓存生成程序接到后续程序之前。后者不需要依赖前者的私有中间结果。 -/
theorem inline_build (pre : Build W H p) (post : Build (join W H) T d) :
    Build W T (p + d) := by
  induction pre with
  | done avail =>
    apply build_more_gates (Nat.le_add_left _ _)
    refine build_more_wires ?_ post
    rintro f (hf | hf)
    · exact .input hf
    · exact avail f hf
  | gate op i j _ ih =>
    rw [Nat.succ_add]
    exact .gate op i j (ih (build_more_wires (join_more (fun _ hf => .input (.inl hf)) _) post))

theorem inline_solve (pre : Build W H p) (post : Solve (join W H) job d) :
    Solve W job (p + d) := by
  obtain ⟨t,ok,prog⟩ := post
  exact ⟨t,ok,inline_build pre prog⟩

def Best (r : Nat → Prop) (m : Nat) : Prop := r m ∧ ∀ i, r i → m ≤ i

theorem best_exists {r : Nat → Prop} (ok : r n) : ∃ m, Best r m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases less : ∃ i, i < n ∧ r i
    · obtain ⟨i,lt,hi⟩ := less
      exact ih i lt hi
    · exact ⟨n,ok,fun i hi => Nat.le_of_not_lt fun h => less ⟨i,h,hi⟩⟩

theorem best_after_cache (H : Pool X) (h : Solve W job n) :
    ∃ d, Best (Solve (join W H) job) d := best_exists (ignore_cache H h)

theorem cache_le_base (base : Best (Solve W job) n) (cached : Best (Solve (join W H) job) d) :
    d ≤ n := cached.2 _ (ignore_cache H base.1)

theorem saving_bounds (pre : Build W H p) (base : Best (Solve W job) n)
    (cached : Best (Solve (join W H) job) d) : d ≤ n ∧ n ≤ p + d ∧ n - d ≤ p := by
  have lower := cache_le_base base cached
  have upper := base.2 _ (inline_solve pre cached.1)
  omega

/-- 要节省至少 k 门，须能把缓存后的预算压到 n−k 门。 -/
theorem saving_iff (base : Best (Solve W job) n)
    (cached : Best (Solve (join W H) job) d) (k : Nat) :
    k ≤ n - d ↔ k ≤ n ∧ Solve (join W H) job (n-k) := by
  have := cache_le_base base cached
  constructor
  · intro enough
    exact ⟨by omega,solve_more_gates (by omega) cached.1⟩
  · rintro ⟨cap,prog⟩
    have := cached.2 _ prog
    omega

/-- 给定的总预算容得下两段独立程序，段间只传递缓存和已有输入。 -/
def Factored (W H : Pool X) (job : Task X) (n : Nat) : Prop :=
  ∃ u v, Build W H u ∧ Solve (join W H) job v ∧ u + v ≤ n

theorem factored_iff (prep : Best (Build W H) p)
    (cached : Best (Solve (join W H) job) d) (k : Nat) :
    Factored W H job k ↔ p + d ≤ k := by
  constructor
  · rintro ⟨u,v,pre,post,cap⟩
    exact Nat.le_trans (Nat.add_le_add (prep.2 _ pre) (cached.2 _ post)) cap
  · exact fun cap => ⟨p,d,prep.1,cached.1,cap⟩

theorem saving_eq_iff_factored (prep : Best (Build W H) p) (base : Best (Solve W job) n)
    (cached : Best (Solve (join W H) job) d) :
    n - d = p ↔ Factored W H job n := by
  have := saving_bounds prep.1 base cached
  rw [factored_iff prep cached]
  omega

/-- 同一输入重复运行同一任务，各次不得复用 H 之外的中间结果。 -/
theorem reuse_profitable (base : Best (Solve W job) n)
    (cached : Best (Solve (join W H) job) d) (p k : Nat) :
    p + k * d < k * n ↔ p < k * (n - d) := by
  have monotone := Nat.mul_le_mul_left k (cache_le_base base cached)
  rw [Nat.mul_sub_left_distrib]
  omega

/-- 各项任务可以不同。每项独立求最优门数，再分别累加缓存前后的费用。 -/
inductive Ledger (W H : Pool X) : List (Task X) → Nat → Nat → Prop where
  | nil : Ledger W H [] 0 0
  | cons {task : Task X} {more : List (Task X)} {u v m r : Nat} :
      Best (Solve W task) u → Best (Solve (join W H) task) v →
      Ledger W H more m r → Ledger W H (task :: more) (u+m) (v+r)

variable {jobs : List (Task X)}

theorem ledger_bounds (pre : Build W H p) (work : Ledger W H jobs n d) :
    d ≤ n ∧ n - d ≤ jobs.length * p := by
  induction work with
  | nil => simp
  | cons base cached _ ih =>
    have := saving_bounds pre base cached
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem ledger_profitable (p : Nat) (work : Ledger W H jobs n d) :
    p + d < n ↔ p < n - d := by
  have le : d ≤ n := by
    induction work with
    | nil => exact Nat.le_refl _
    | cons base cached _ ih => exact Nat.add_le_add (cache_le_base base cached) ih
  omega

/-- 总节省达到逐项上界，当且仅当每个任务都可由最优的两段程序完成。 -/
theorem ledger_saturated (prep : Best (Build W H) p) (work : Ledger W H jobs n d) :
    n - d = jobs.length * p ↔
    ∀ task ∈ jobs, ∃ m, Best (Solve W task) m ∧ Factored W H task m := by
  induction work with
  | nil => simp
  | @cons task more u v m r base cached rest ih =>
    have tail := ledger_bounds prep.1 rest
    have head := saving_bounds prep.1 base cached
    rw [List.length_cons,Nat.succ_mul]
    constructor
    · intro full task' mem
      rcases List.mem_cons.mp mem with same | later
      · subst task'
        exact ⟨u,base,(saving_eq_iff_factored prep base cached).mp (by omega)⟩
      · exact ih.mp (by omega) task' later
    · intro fact
      obtain ⟨z,best,sep⟩ := fact task (.head _)
      have same : z = u := Nat.le_antisymm (best.2 _ base.1) (base.2 _ best.1)
      subst z
      have first := (saving_eq_iff_factored prep base cached).mpr sep
      have others := ih.mpr (fun t mem => fact t (.tail _ mem))
      omega

/-! 另一个问题：固定传一位或两位，接收端免费解码。只要求还原一个布尔目标。 -/

def single (a : Wire X) : Pool X := fun w => w = a

def pair (a b : Wire X) : Pool X := fun w => w = a ∨ w = b

def SendOne (W : Pool X) (f : Wire X) (d : Nat) : Prop :=
  ∃ (a : Wire X) (op : Bool → Bool), Build W (single a) d ∧ f = fun x => op (a x)

def SendTwo (W : Pool X) (f : Wire X) (d : Nat) : Prop :=
  ∃ (a b : Wire X) (op : Bool → Bool → Bool), Build W (pair a b) d ∧ f = binary op a b

variable {f : Wire X}

theorem free_unary (op : Bool → Bool) (ha : Free W a) :
    Free W (fun x => op (a x)) := by
  cases e₀ : op false <;> cases e₁ : op true
  · have e : (fun x => op (a x)) = (fun _ => false) := by
      funext x
      cases a x <;> assumption
    rw [e]
    exact .const false
  · have e : (fun x => op (a x)) = a := by
      funext x
      cases a x <;> assumption
    rw [e]
    exact ha
  · have e : (fun x => op (a x)) = (fun x => !(a x)) := by
      funext x
      cases a x <;> assumption
    rw [e]
    exact .neg ha
  · have e : (fun x => op (a x)) = (fun _ => true) := by
      funext x
      cases a x <;> assumption
    rw [e]
    exact .const true

theorem map_outputs (h : Build W T d) (map : ∀ V, Feeds T V → Feeds U V) :
    Build W U d := by
  induction h with
  | done avail => exact .done (map _ avail)
  | gate op i j _ ih => exact .gate op i j (ih map)

/-- 一位的任意解码可归入免费操作。 -/
theorem one_iff_build : SendOne W f d ↔ Build W (single f) d := by
  constructor
  · rintro ⟨a,op,prog,rfl⟩
    apply map_outputs prog
    intro V out
    rintro g rfl
    exact free_unary op (out _ rfl)
  · exact fun prog => ⟨f,id,prog,rfl⟩

/-- 两位解码表就是一门。 -/
theorem fold_decoder (h : SendTwo W f d) : SendOne W f (d+1) := by
  obtain ⟨a,b,op,prog,rfl⟩ := h
  apply one_iff_build.mpr
  apply inline_build prog
  have first : Free (join W (pair a b)) a := .input (.inr (.inl rfl))
  have second : Free (join W (pair a b)) b := .input (.inr (.inr rfl))
  refine .gate op first second (.done ?_)
  rintro g rfl
  exact .input (.inr rfl)

theorem free_pair (ha : Free W a) (hb : Free W b) : Build W (pair a b) d := by
  refine .done ?_
  rintro g (rfl | rfl)
  · exact ha
  · exact hb

theorem free_send_two (hf : Free W f) : SendTwo W f d :=
  ⟨f,f,fun x _ => x,free_pair hf hf,rfl⟩

/-- 最后一门之后的免费输出，均可由门之前的两条线解码。 -/
theorem last_gate {op : Bool → Bool → Bool} (ha : Free W a) (hb : Free W b)
    (hf : Free (add W (binary op a b)) f) : SendTwo W f 0 := by
  induction hf with
  | input h =>
    rcases h with i | same
    · exact free_send_two (.input i)
    · exact ⟨a,b,op,free_pair ha hb,same⟩
  | const v => exact free_send_two (.const v)
  | neg _ ih =>
    obtain ⟨u,v,dec,prog,rfl⟩ := ih
    exact ⟨u,v,fun x y => !(dec x y),prog,rfl⟩

theorem strip_gate (prog : Build W (single f) n) : SendTwo W f (n-1) := by
  induction n generalizing W with
  | zero =>
    cases prog with
    | done out => exact free_send_two (out f rfl)
  | succ n ih =>
    cases prog with
    | done out => exact free_send_two (out f rfl)
    | gate op ha hb rest =>
      cases n with
      | zero =>
        cases rest with
        | done out => exact last_gate ha hb (out f rfl)
      | succ m =>
        obtain ⟨u,v,dec,prog,eq⟩ := ih rest
        exact ⟨u,v,dec,.gate op ha hb prog,eq⟩

/-- 自然数减法在零截断。输入可相关，目标可以是非线性的。 -/
theorem two_bits_optimal (one : Best (SendOne W f) n) :
    Best (SendTwo W f) (n-1) := by
  refine ⟨strip_gate (one_iff_build.mp one.1),?_⟩
  intro d prog
  have := one.2 _ (fold_decoder prog)
  omega

/-! 一般码宽下的精确统一上界。取 I = Fin (b+1)、J = Fin b 即为少传一位。 -/
variable {Y I J : Type}

/-- 沿给定的输入映射复用同一套电路。多条线在受限输入上可以合并。 -/
def pull (e : Y → X) (W : Pool X) : Pool Y :=
  fun g => ∃ f, W f ∧ g = f ∘ e

theorem free_pull (e : Y → X) (h : Free W a) : Free (pull e W) (a ∘ e) := by
  induction h with
  | input i => exact .input ⟨_,i,rfl⟩
  | const v => exact .const v
  | neg _ ih => exact .neg ih

theorem build_pull (e : Y → X) (prog : Build W T n) :
    Build (pull e W) (pull e T) n := by
  induction prog with
  | done out =>
    refine .done ?_
    rintro g ⟨t,ht,rfl⟩
    exact free_pull e (out t ht)
  | gate op ha hb _ ih =>
    refine .gate op (free_pull e ha) (free_pull e hb) ?_
    apply build_more_wires _ ih
    rintro g ⟨t,(ht | rfl),rfl⟩
    · exact .input (.inl ⟨t,ht,rfl⟩)
    · exact .input (.inr rfl)

/-- 导线按 I 索引，重复线只存一份。 -/
def code (c : X → I → Bool) : Pool X := fun g => ∃ i, g = fun x => c x i

def raw (I : Type) : Pool (I → Bool) := code id

def Send (I : Type) (W : Pool X) (f : Wire X) (n : Nat) : Prop :=
  ∃ (c : X → I → Bool) (dec : (I → Bool) → Bool), Build W (code c) n ∧ f = dec ∘ c

theorem pull_code (e : Y → X) (c : X → I → Bool) :
    pull e (code c) = code (c ∘ e) := by
  funext g
  apply propext
  constructor
  · rintro ⟨u,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩

/-- 在完整的 I 位立方体上，任意布尔目标都可用 k 门发 J 位解决。 -/
def Reencode (I J : Type) (k : Nat) : Prop :=
  ∀ dec : (I → Bool) → Bool, Send J (raw I) dec k

theorem recode (old : Send I W f d) (bound : Reencode I J k) : Send J W f (d+k) := by
  obtain ⟨c,dec,first,rfl⟩ := old
  obtain ⟨a,output,second,rfl⟩ := bound dec
  have part := build_pull c second
  unfold raw at part
  rw [pull_code,pull_code] at part
  refine ⟨a ∘ c,output,inline_build first ?_,rfl⟩
  exact build_more_wires (fun _ hf => .input (.inr hf)) part

/-- 充要性给出最小统一增量。反向只需取独立的 I 位输入并全部直传。 -/
theorem exact_ceiling (I J : Type) (k : Nat) :
    Reencode I J k ↔ ∀ (X : Type) (W : Pool X) (f : Wire X) (d : Nat),
      Send I W f d → Send J W f (d+k) := by
  constructor
  · exact fun bound _ _ _ _ old => recode old bound
  · intro bound dec
    have direct : Send I (raw I) dec 0 := ⟨id,dec,.done (fun _ hf => .input hf),rfl⟩
    simpa only [Nat.zero_add] using bound _ _ _ _ direct

end Cache87

#print axioms Cache87.free_more
#print axioms Cache87.add_more
#print axioms Cache87.join_more
#print axioms Cache87.build_more_wires
#print axioms Cache87.build_more_gates
#print axioms Cache87.solve_more_wires
#print axioms Cache87.solve_more_gates
#print axioms Cache87.ignore_cache
#print axioms Cache87.inline_build
#print axioms Cache87.inline_solve
#print axioms Cache87.best_exists
#print axioms Cache87.best_after_cache
#print axioms Cache87.cache_le_base
#print axioms Cache87.saving_bounds
#print axioms Cache87.saving_iff
#print axioms Cache87.factored_iff
#print axioms Cache87.saving_eq_iff_factored
#print axioms Cache87.reuse_profitable
#print axioms Cache87.ledger_bounds
#print axioms Cache87.ledger_profitable
#print axioms Cache87.ledger_saturated
#print axioms Cache87.free_unary
#print axioms Cache87.map_outputs
#print axioms Cache87.one_iff_build
#print axioms Cache87.fold_decoder
#print axioms Cache87.free_pair
#print axioms Cache87.free_send_two
#print axioms Cache87.last_gate
#print axioms Cache87.strip_gate
#print axioms Cache87.two_bits_optimal
#print axioms Cache87.free_pull
#print axioms Cache87.build_pull
#print axioms Cache87.pull_code
#print axioms Cache87.recode
#print axioms Cache87.exact_ceiling
