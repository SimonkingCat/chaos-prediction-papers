import Std
/-!
七群体预测的下界。第一个参数 u 是初始关闭掩码，当前物理观测为低七位。
允许不同初态在每一步任意选标签，甚至不要求标签由可见数据生成。
只有回答表需要统一。这放宽了策略限制，所以所得下界也适用于真实状态机。
初始化不计改写费，总计只用到时刻 0 至 8 之前发生的改写。
-/
namespace DynamicSeven88

def bit (x k : Nat) := (x / 2^k) % 2
def yes (n k : Nat) := if k ≤ n then 1 else 0
def update (x : Nat) :=
  let a := bit x 0
  let b := bit x 1
  let c := bit x 7
  let d := bit x 3
  let e := bit x 8
  let f := bit x 5
  let g := bit x 6
  yes (a+3*c+2*f+2*g) 6 + 2*yes (3*b+3*d+3*e+f+g) 6 +
  4*yes (a+b+3*c+3*d) 7 + 8*yes (a+b+3*e+2*g) 6 +
  16*yes (2*b+c+3*d+f) 6 + 32*yes (a+c+3*f) 4 +
  64*yes (2*a+b+3*c+3*e+g) 4 + 128*bit x 2 + 256*bit x 4
def state (u : Nat) : Nat → Nat
  | 0 => 511-u
  | t+1 => update (state u t)
def obs (u t : Nat) := state u t % 128

def inputs : List Nat := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48, 64, 65, 66, 68, 72, 80, 96]

abbrev Label := Fin 4
abbrev Decoder (L : Type) := Nat → Nat → L → Nat
def Exact {L : Type} (clk : Nat → Nat) (answer : Decoder L)
    (m : Nat → Nat → L) : Prop :=
  ∀ u, u ∈ inputs → ∀ t, answer (clk t) (obs u t) (m u t) = obs u (t+1)

variable {L : Type} {clk : Nat → Nat} {answer : Decoder L} {m : Nat → Nat → L}

theorem conflict (ok : Exact clk answer m) (u t v s : Nat)
    (key : clk t = clk s)
    (data : u ∈ inputs ∧ v ∈ inputs ∧ obs u t = obs v s ∧ obs u (t+1) ≠ obs v (s+1)) :
    m u t ≠ m v s := by
  intro h
  have a := ok u data.1 t
  have b := ok v data.2.1 s
  rw [key,data.2.2.1,h] at a
  exact data.2.2.2 (a.symm.trans b)

theorem four (a b c d : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : False := by
  omega

theorem five (a b c d e : Fin 4) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (ae : a ≠ e) (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) : False := by
  omega

theorem need_four {output : Decoder (Fin 3)} {messages : Nat → Nat → Fin 3}
    (ok : Exact clk output messages) : False := by
  apply four (messages 0 1) (messages 4 1) (messages 16 1) (messages 20 1)
  · exact conflict ok 0 1 4 1 rfl (by decide +kernel)
  · exact conflict ok 0 1 16 1 rfl (by decide +kernel)
  · exact conflict ok 0 1 20 1 rfl (by decide +kernel)
  · exact conflict ok 4 1 16 1 rfl (by decide +kernel)
  · exact conflict ok 4 1 20 1 rfl (by decide +kernel)
  · exact conflict ok 16 1 20 1 rfl (by decide +kernel)

def phase (p t : Nat) := t % p
def Frozen (p : Nat) (out : Decoder L) (code : Nat → L) :=
  Exact (phase p) out (fun u _ => code u)

theorem frozen_edge {p : Nat} {code : Nat → L} (ok : Frozen p answer code)
    (u t v s : Nat)
    (data : phase p t = phase p s ∧ u ∈ inputs ∧ v ∈ inputs ∧
            obs u t = obs v s ∧ obs u (t+1) ≠ obs v (s+1)) :
    code u ≠ code v :=
  conflict ok u t v s data.1 data.2

theorem impossible_1 {code : Nat → L} (ok : Frozen 1 answer code) : False :=
  frozen_edge ok 8 1 8 4 (by decide +kernel) rfl

theorem impossible_2 {code : Nat → L} (ok : Frozen 2 answer code) : False :=
  frozen_edge ok 6 2 6 8 (by decide +kernel) rfl

theorem impossible_3 {code : Nat → L} (ok : Frozen 3 answer code) : False :=
  frozen_edge ok 8 1 8 4 (by decide +kernel) rfl

theorem need_five_4 {out : Decoder Label} {code : Nat → Label}
    (ok : Frozen 4 out code) : False := by
  apply five (code 0) (code 2) (code 4) (code 6) (code 16)
  · exact frozen_edge ok 0 2 2 2 (by decide +kernel)
  · exact frozen_edge ok 0 1 4 1 (by decide +kernel)
  · exact frozen_edge ok 0 1 6 5 (by decide +kernel)
  · exact frozen_edge ok 0 1 16 1 (by decide +kernel)
  · exact frozen_edge ok 2 5 4 1 (by decide +kernel)
  · exact frozen_edge ok 2 1 6 1 (by decide +kernel)
  · exact frozen_edge ok 2 5 16 1 (by decide +kernel)
  · exact frozen_edge ok 4 2 6 2 (by decide +kernel)
  · exact frozen_edge ok 4 1 16 1 (by decide +kernel)
  · exact frozen_edge ok 6 5 16 1 (by decide +kernel)

theorem need_five_5 {out : Decoder Label} {code : Nat → Label}
    (ok : Frozen 5 out code) : False := by
  apply five (code 0) (code 2) (code 4) (code 6) (code 64)
  · exact frozen_edge ok 0 2 2 2 (by decide +kernel)
  · exact frozen_edge ok 0 1 4 1 (by decide +kernel)
  · exact frozen_edge ok 0 0 6 5 (by decide +kernel)
  · exact frozen_edge ok 0 3 64 3 (by decide +kernel)
  · exact frozen_edge ok 2 5 4 5 (by decide +kernel)
  · exact frozen_edge ok 2 1 6 1 (by decide +kernel)
  · exact frozen_edge ok 2 7 64 2 (by decide +kernel)
  · exact frozen_edge ok 4 2 6 2 (by decide +kernel)
  · exact frozen_edge ok 4 3 64 3 (by decide +kernel)
  · exact frozen_edge ok 6 7 64 2 (by decide +kernel)

theorem impossible_6 {code : Nat → L} (ok : Frozen 6 answer code) : False :=
  frozen_edge ok 6 2 6 8 (by decide +kernel) rfl

theorem need_five_7 {out : Decoder Label} {code : Nat → Label}
    (ok : Frozen 7 out code) : False := by
  apply five (code 0) (code 2) (code 4) (code 6) (code 20)
  · exact frozen_edge ok 0 2 2 2 (by decide +kernel)
  · exact frozen_edge ok 0 1 4 1 (by decide +kernel)
  · exact frozen_edge ok 0 5 6 5 (by decide +kernel)
  · exact frozen_edge ok 0 1 20 1 (by decide +kernel)
  · exact frozen_edge ok 2 5 4 5 (by decide +kernel)
  · exact frozen_edge ok 2 1 6 1 (by decide +kernel)
  · exact frozen_edge ok 2 7 20 0 (by decide +kernel)
  · exact frozen_edge ok 4 2 6 2 (by decide +kernel)
  · exact frozen_edge ok 4 1 20 1 (by decide +kernel)
  · exact frozen_edge ok 6 7 20 0 (by decide +kernel)

def changes (w : Nat → Label) : Nat → Nat
  | 0 => 0
  | t+1 => changes w t + if w t = w (t+1) then 0 else 1

theorem monotone (w : Nat → Label) {s t : Nat} (le : s ≤ t) :
    changes w s ≤ changes w t := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [changes]
    omega

theorem same (w : Nat → Label) {s t : Nat} (le : s ≤ t)
    (eq : changes w s = changes w t) : w s = w t := by
  induction le with
  | refl => rfl
  | @step t e ih =>
    have bound := monotone w e
    rw [changes] at eq
    split at eq
    · rename_i hh
      exact (ih (by omega)).trans hh
    · omega

theorem increases (w : Nat → Label) {s t : Nat} (le : s ≤ t) (h : w s ≠ w t) :
    changes w s < changes w t := by
  have weak := monotone w le
  have ne : changes w s ≠ changes w t := fun e => h (same w le e)
  omega

def charge (w : Nat → Label) := changes w 8

theorem static_at {w : Nat → Label} (none : charge w = 0)
    (i : Nat) (hi : i ≤ 8) : w i = w 0 := by
  have h := monotone w hi
  unfold charge at none
  exact (same w (Nat.zero_le i) (by rw [changes]; omega)).symm

theorem forced_write {w : Nat → Label} {s t : Nat} (limits : s ≤ t ∧ t ≤ 8)
    (h : w s ≠ w t) : 1 ≤ charge w := by
  unfold charge
  have a := increases w limits.1 h
  have b := monotone w limits.2
  omega

/-- 1、4 期和 3、6 期的两对冲突把唯一一次改写夹在 3 与 4 之间。 -/
theorem crossing {w : Nat → Label} (small : charge w ≤ 1)
    (p : w 1 ≠ w 4) (q : w 3 ≠ w 6) :
    w 0 = w 3 ∧ w 4 = w 6 ∧ w 3 ≠ w 6 := by
  unfold charge at small
  have a := increases w (s:=1) (t:=4) (by decide) p
  have b := increases w (s:=3) (t:=6) (by decide) q
  have c := monotone w (s:=0) (t:=3) (by decide)
  have d := monotone w (s:=4) (t:=6) (by decide)
  have e := monotone w (s:=6) (t:=8) (by decide)
  exact ⟨same w (by decide) (by omega),same w (by decide) (by omega),q⟩

variable {out : Decoder Label} {msg : Nat → Nat → Label}

/-- 只取 10、16、66、72 四条轨道，即迫使合计至少两次改写。 -/
theorem extra_write (ok : Exact (fun _ => 0) out msg) :
    2 ≤ charge (msg 10) + charge (msg 16) + charge (msg 66) + charge (msg 72) := by
  have a := conflict ok 16 1 16 4 rfl (by decide +kernel)
  have b := conflict ok 16 3 16 6 rfl (by decide +kernel)
  have once := forced_write (w:=msg 16) (s:=1) (t:=4) (by decide) a
  by_cases total : 2 ≤ charge (msg 10) + charge (msg 16) + charge (msg 66) + charge (msg 72)
  · exact total
  exfalso
  have z10 : charge (msg 10) = 0 := by omega
  have z66 : charge (msg 66) = 0 := by omega
  have z72 : charge (msg 72) = 0 := by omega
  have cut := crossing (w:=msg 16) (by omega) a b
  apply five (msg 10 0) (msg 66 0) (msg 72 0) (msg 16 3) (msg 16 6)
  · have h := conflict ok 10 4 66 5 rfl (by decide +kernel)
    rwa [static_at z10 4 (by decide), static_at z66 5 (by decide)] at h
  · have h := conflict ok 10 3 72 3 rfl (by decide +kernel)
    rwa [static_at z10 3 (by decide), static_at z72 3 (by decide)] at h
  · have h := conflict ok 10 2 16 0 rfl (by decide +kernel)
    rwa [static_at z10 2 (by decide), cut.1] at h
  · have h := conflict ok 10 3 16 5 rfl (by decide +kernel)
    have le := monotone (msg 16) (s:=5) (t:=8) (by decide)
    have back := monotone (msg 16) (s:=4) (t:=5) (by decide)
    have from4 := increases (msg 16) (s:=1) (t:=4) (by decide) a
    have end6 := monotone (msg 16) (s:=6) (t:=8) (by decide)
    have to6 := monotone (msg 16) (s:=5) (t:=6) (by decide)
    have bound : changes (msg 16) 8 ≤ 1 := by change charge (msg 16) ≤ 1; omega
    rwa [static_at z10 3 (by decide), same (msg 16) (s:=5) (t:=6) (by decide) (by omega)] at h
  · have h := conflict ok 66 2 72 2 rfl (by decide +kernel)
    rwa [static_at z66 2 (by decide), static_at z72 2 (by decide)] at h
  · have h := conflict ok 66 2 16 3 rfl (by decide +kernel)
    rwa [static_at z66 2 (by decide)] at h
  · have h := conflict ok 66 2 16 6 rfl (by decide +kernel)
    rwa [static_at z66 2 (by decide)] at h
  · have h := conflict ok 72 2 16 3 rfl (by decide +kernel)
    rwa [static_at z72 2 (by decide)] at h
  · have h := conflict ok 72 2 16 6 rfl (by decide +kernel)
    rwa [static_at z72 2 (by decide)] at h
  · exact cut.2.2

def total (f : Nat → Nat → Label) := (inputs.map (fun u => charge (f u))).sum

/-- 所有 29 个初态前八个间隔内的改写次数之和已至少为 12。 -/
theorem twelve (ok : Exact (fun _ => 0) out msg) : 12 ≤ total msg := by
  have core := extra_write ok
  have w2 := forced_write (w:=msg 2) (s:=2) (t:=5) (by decide)
    (conflict ok 2 2 2 5 rfl (by decide +kernel))
  have w6 := forced_write (w:=msg 6) (s:=2) (t:=8) (by decide)
    (conflict ok 6 2 6 8 rfl (by decide +kernel))
  have w8 := forced_write (w:=msg 8) (s:=1) (t:=4) (by decide)
    (conflict ok 8 1 8 4 rfl (by decide +kernel))
  have w9 := forced_write (w:=msg 9) (s:=1) (t:=4) (by decide)
    (conflict ok 9 1 9 4 rfl (by decide +kernel))
  have w17 := forced_write (w:=msg 17) (s:=1) (t:=4) (by decide)
    (conflict ok 17 1 17 4 rfl (by decide +kernel))
  have w20 := forced_write (w:=msg 20) (s:=0) (t:=3) (by decide)
    (conflict ok 20 0 20 3 rfl (by decide +kernel))
  have w34 := forced_write (w:=msg 34) (s:=2) (t:=5) (by decide)
    (conflict ok 34 2 34 5 rfl (by decide +kernel))
  have w48 := forced_write (w:=msg 48) (s:=1) (t:=4) (by decide)
    (conflict ok 48 1 48 4 rfl (by decide +kernel))
  have w64 := forced_write (w:=msg 64) (s:=2) (t:=5) (by decide)
    (conflict ok 64 2 64 5 rfl (by decide +kernel))
  have w65 := forced_write (w:=msg 65) (s:=2) (t:=5) (by decide)
    (conflict ok 65 2 65 5 rfl (by decide +kernel))
  simp only [total,inputs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

/-- 任何仿射摘要都满足此差分不变性。与任务无关的常数偏移已消去。 -/
def DiffOnly (code : Nat → Label) :=
  ∀ a b c d : Nat, a ^^^ b = c ^^^ d → code a = code b → code c = code d

theorem no_difference_code {code : Nat → Label}
    (ok : Exact clk out (fun u _ => code u)) (sameDiff : DiffOnly code) : False := by
  apply five (code 0) (code 2) (code 4) (code 16) (code 64)
  · exact conflict ok 0 2 2 2 rfl (by decide +kernel)
  · exact conflict ok 0 1 4 1 rfl (by decide +kernel)
  · exact conflict ok 0 1 16 1 rfl (by decide +kernel)
  · exact conflict ok 0 3 64 3 rfl (by decide +kernel)
  · exact conflict ok 2 5 4 5 rfl (by decide +kernel)
  · exact fun h => conflict ok 24 4 10 4 rfl (by decide +kernel) (sameDiff 2 16 24 10 rfl h)
  · exact fun h => conflict ok 65 2 3 2 rfl (by decide +kernel) (sameDiff 2 64 65 3 rfl h)
  · exact conflict ok 4 1 16 1 rfl (by decide +kernel)
  · exact conflict ok 4 3 64 3 rfl (by decide +kernel)
  · exact fun h => conflict ok 96 5 48 5 rfl (by decide +kernel) (sameDiff 16 64 96 48 rfl h)

/-- 计算固定初始摘要的自适应二元探测树。测点从 0 到 6 编号。 -/
inductive Prep where
  | done (m : Label)
  | ask (j : Fin 7) (next : Nat → Prep)

def run (x : Nat) : Prep → Label
  | .done m => m
  | .ask j f => run x (f (bit x j.val))

def trace (x : Nat) : Prep → List Nat
  | .done _ => []
  | .ask j f => j.val :: trace x (f (bit x j.val))

theorem necessary (u v k : Nat) (t : Prep)
    (dif : (List.range 7).filter (fun j => bit u j != bit v j) = [k])
    (sep : run u t ≠ run v t) : k ∈ trace u t := by
  induction t with
  | done => exact False.elim (sep rfl)
  | ask j f ih =>
    rw [trace]
    by_cases equal : bit u j.val = bit v j.val
    · rw [run,run,← equal] at sep
      exact List.mem_cons_of_mem _ (ih _ sep)
    · have h : j.val ∈ (List.range 7).filter (fun i => bit u i != bit v i) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,bne_iff_ne.mpr equal⟩
      rw [dif,List.mem_singleton] at h
      exact List.mem_cons.mpr (.inl h.symm)

theorem five_sensors (t : Prep) (ok : Exact clk out (fun u _ => run u t)) :
    [1,2,3,4,6] ⊆ trace 64 t := by
  simp only [List.cons_subset]
  exact ⟨necessary 64 66 1 t (by decide +kernel) (conflict ok 64 2 66 2 rfl (by decide +kernel)),
    necessary 64 68 2 t (by decide +kernel) (conflict ok 64 1 68 1 rfl (by decide +kernel)),
    necessary 64 72 3 t (by decide +kernel) (conflict ok 64 2 72 2 rfl (by decide +kernel)),
    necessary 64 80 4 t (by decide +kernel) (conflict ok 64 1 80 1 rfl (by decide +kernel)),
    necessary 64 0 6 t (by decide +kernel) (conflict ok 64 3 0 3 rfl (by decide +kernel)),
    List.nil_subset _⟩

theorem five_reads (t : Prep) (ok : Exact clk out (fun u _ => run u t)) :
    5 ≤ (trace 64 t).length :=
  List.Nodup.length_le_of_subset (by decide +kernel) (five_sensors t ok)

theorem six_reads (t : Prep) {p : Nat} (which : p=8 ∨ p=9)
    (ok : Frozen p out (fun u => run u t)) : 6 ≤ (trace 64 t).length := by
  have h2 : run 2 t ≠ run 96 t := by
    rcases which with rfl | rfl
    · exact frozen_edge ok 2 12 96 4 (by decide +kernel)
    · exact frozen_edge ok 2 11 96 2 (by decide +kernel)
  have h6 : run 6 t ≠ run 96 t := by
    rcases which with rfl | rfl
    · exact frozen_edge ok 6 12 96 4 (by decide +kernel)
    · exact frozen_edge ok 6 11 96 2 (by decide +kernel)
  have sep : run 64 t ≠ run 96 t := by
    intro eq
    apply five (run 0 t) (run 2 t) (run 4 t) (run 6 t) (run 64 t)
    · exact conflict ok 0 2 2 2 rfl (by decide +kernel)
    · exact conflict ok 0 1 4 1 rfl (by decide +kernel)
    · exact conflict ok 0 5 6 5 rfl (by decide +kernel)
    · exact conflict ok 0 3 64 3 rfl (by decide +kernel)
    · exact conflict ok 2 5 4 5 rfl (by decide +kernel)
    · exact conflict ok 2 1 6 1 rfl (by decide +kernel)
    · rwa [eq]
    · exact conflict ok 4 2 6 2 rfl (by decide +kernel)
    · exact conflict ok 4 3 64 3 rfl (by decide +kernel)
    · rwa [eq]
  have sub : [5,1,2,3,4,6] ⊆ trace 64 t :=
    List.cons_subset.mpr ⟨necessary 64 96 5 t (by decide +kernel) sep,five_sensors t ok⟩
  exact List.Nodup.length_le_of_subset (by decide +kernel) sub

/-- 线性部分对异或保加，另加固定偏移量。多余高位可忽略。 -/
theorem no_affine {code : Nat → Label}
    (ok : Exact clk out (fun u _ => code u)) (lin : Nat → Nat) (bias : Nat)
    (add : ∀ x y, lin (x ^^^ y) = lin x ^^^ lin y)
    (form : ∀ x, (code x).val = bias ^^^ lin x) : False := by
  apply no_difference_code ok
  intro a b c d delta sameAB
  have e := congrArg (fun m : Label => m.val) sameAB
  change (code a).val = (code b).val at e
  rw [form,form] at e
  have h := congrArg (fun x => bias ^^^ x) e
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,
      ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at h
  have q := congrArg lin delta
  rw [add,add,h,Nat.xor_self] at q
  have s := congrArg (fun x => x ^^^ lin d) q
  rw [Nat.zero_xor,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at s
  apply Fin.ext
  rw [form,form,s]

end DynamicSeven88

#print axioms DynamicSeven88.conflict
#print axioms DynamicSeven88.four
#print axioms DynamicSeven88.five
#print axioms DynamicSeven88.need_four
#print axioms DynamicSeven88.frozen_edge
#print axioms DynamicSeven88.impossible_1
#print axioms DynamicSeven88.impossible_2
#print axioms DynamicSeven88.impossible_3
#print axioms DynamicSeven88.need_five_4
#print axioms DynamicSeven88.need_five_5
#print axioms DynamicSeven88.impossible_6
#print axioms DynamicSeven88.need_five_7
#print axioms DynamicSeven88.monotone
#print axioms DynamicSeven88.same
#print axioms DynamicSeven88.increases
#print axioms DynamicSeven88.static_at
#print axioms DynamicSeven88.forced_write
#print axioms DynamicSeven88.crossing
#print axioms DynamicSeven88.extra_write
#print axioms DynamicSeven88.twelve
#print axioms DynamicSeven88.no_difference_code
#print axioms DynamicSeven88.necessary
#print axioms DynamicSeven88.five_sensors
#print axioms DynamicSeven88.five_reads
#print axioms DynamicSeven88.six_reads
#print axioms DynamicSeven88.no_affine
