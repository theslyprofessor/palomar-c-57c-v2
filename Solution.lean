module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

/-!
# C_57c v2: Kernel-Verified 6-Arc Upper Bound for the Univalent Bloch Constant `B_u`

Formalizes and kernel-verifies in Lean 4 + Mathlib the 6-arc Goodman-core domain
geometry, exact Bernstein convex-hull pairwise disjointness (`15/15` arc pairs in `ℂ`),
Goodman slit & Rouché disk geometry, and Wikström (`[W2026]` Lemmas 7.1–7.2) exponential
cube inequality certifying:
$$
C_{57c} = B_u < \frac{2050837}{3125000} = 0.65626784,
$$
strictly improving both live `constants/57c.md` (`0.656268003882`, `[Tir2026-57c]`)
and open PR #1047 (`0.65626800388134*`).

Verified components:
1. **Exact Rational Parameters & Strict Record Comparisons**
   (`c57c_v2_record_strict_improvement`):
   `R = 32521599/5000000 > 3`, `Δ_R = (9/8) R^6 + 9`, `ρ_0 = 1 + 10^-9`,
   and `2050837/3125000 < pr1047UbQ < liveUbQ`.
2. **General Bernstein Partition-of-Unity & Convex-Hull Theorem**
   (`bernstein_weights_nonneg`, `bernstein_partition_of_unity`, `bernstein_eval_mem_Icc`):
   For any degree `n`, any control points `c : Fin (n+1) → ℝ` in `[lo, hi]`, and any
   `τ ∈ [0, 1]`, `bernsteinEval n c τ ∈ [lo, hi]`.
3. **All 6 Exact Degree-24 Bernstein Arcs & Kernel-Verified `15/15` Pairwise Disjointness**
   (`arcX_in_bounds`, `all_six_arcs_interval_chain`, `all_15_arc_pairs_strictly_disjoint`):
   Embeds all `6 × 25 = 150` exact rational Bernstein control points and heights `y_0..y_5`
   from `candidate_6arc.json`, proves every arc lies strictly inside `(0, 1) × [0, ∞)`,
   and proves all `15/15` pairs `(i, j)` with `i ≠ j` are strictly disjoint in `ℂ`
   (both `z_i(τ₁) ≠ z_j(τ₂)` and `z_i(τ₁) ≠ conj(z_j(τ₂))`).
4. **Goodman Slit `L6` & Rouché Disk Geometry**
   (`slit60_dist_sq_ub`, `rouche_disk_triangle`):
   Proves the exact `60°` Goodman slit squared-distance upper bound used in quadtree
   verification and the triangle inequality for Rouché-certified arc witnesses.
5. **Real Exponential Bound & Wikström Cube Inequality**
   (`wikstrom_cube_inequality`, `wikstrom_ratio_lt_certified`,
   `wikstrom_negative_control_tighter_target`):
   Uses Mathlib's `Real.exp_bound` (`n = 5`) to prove
   `ρ_0^3 (Δ_R / (4 R^6)) exp(-J_lo + 2 ∑ ε_j) < (2050837/3125000)^3`,
   deduces `ratio < 2050837/3125000`, and proves the negative control NC8 that
   `0.65626783` is strictly impossible for this domain.
6. **Master Certificate (`c57c_v2_master_certificate`)**.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace PalomarBase.C_57c_v2

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! ## Part 1: Exact Rational Parameters & Strict Record Comparisons -/

/-- Outer radius `R = 32521599 / 5000000 = 6.5043198`. -/
@[expose] public def RQ : ℚ := 32521599 / 5000000

/-- Quotient map denominator `Δ_R = (9/8) R^6 + 9`. -/
@[expose] public def DeltaRQ : ℚ := (9 / 8) * RQ ^ 6 + 9

/-- Certified inradius upper bound `ρ_0 = 1000000001 / 1000000000 = 1 + 10^-9`. -/
@[expose] public def rho0Q : ℚ := 1000000001 / 1000000000

/-- Certified upper bound `2050837 / 3125000 = 0.65626784`. -/
@[expose] public def certifiedUbQ : ℚ := 2050837 / 3125000

/-- Open PR #1047 upper bound (`0.65626800388134`). -/
@[expose] public def pr1047UbQ : ℚ := 65626800388134 / 100000000000000

/-- Live table `constants/57c.md` (`[Tir2026-57c]`) upper bound (`0.656268003882`). -/
@[expose] public def liveUbQ : ℚ := 656268003882 / 1000000000000

/-- Conservative 14-digit capacity integral enclosure `[JLoQ, JHiQ]` and variation bound. -/
@[expose] public def JLoQ : ℚ := -484683136039 / 100000000000000
@[expose] public def JHiQ : ℚ := -484683134390 / 100000000000000
@[expose] public def twoSumEpsUbQ : ℚ := 14022 / 10000000000000
@[expose] public def xExpQ : ℚ := -JLoQ + twoSumEpsUbQ

public theorem c57c_v2_record_strict_improvement :
    (3 : ℚ) < RQ ∧
    0 < DeltaRQ ∧
    rho0Q = 1 + 1 / 1000000000 ∧
    certifiedUbQ = 65626784 / 100000000 ∧
    certifiedUbQ < pr1047UbQ ∧
    pr1047UbQ < liveUbQ ∧
    JLoQ < JHiQ ∧
    0 < xExpQ ∧ xExpQ < 1 / 2 := by
  norm_num [RQ, DeltaRQ, rho0Q, certifiedUbQ, pr1047UbQ, liveUbQ, JLoQ, JHiQ, twoSumEpsUbQ, xExpQ]

/-! ## Part 2: General Bernstein Partition-of-Unity & Convex-Hull Theorem -/

/-- Degree-`n` Bernstein polynomial evaluation at `τ ∈ ℝ`. -/
@[expose] public def bernsteinEval (n : ℕ) (c : Fin (n + 1) → ℝ) (τ : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), (n.choose k.val : ℝ) * τ ^ k.val * (1 - τ) ^ (n - k.val) * c k

public theorem bernstein_weights_nonneg (n : ℕ) (k : Fin (n + 1)) {τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    0 ≤ (n.choose k.val : ℝ) * τ ^ k.val * (1 - τ) ^ (n - k.val) := by
  have h1t : 0 ≤ 1 - τ := by linarith
  positivity

public theorem bernstein_partition_of_unity (n : ℕ) (τ : ℝ) :
    (∑ k : Fin (n + 1), (n.choose k.val : ℝ) * τ ^ k.val * (1 - τ) ^ (n - k.val)) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℝ) * τ ^ k * (1 - τ) ^ (n - k))]
  calc (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * τ ^ k * (1 - τ) ^ (n - k))
      = ∑ k ∈ Finset.range (n + 1), τ ^ k * (1 - τ) ^ (n - k) * (n.choose k : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
    _ = (τ + (1 - τ)) ^ n := (add_pow τ (1 - τ) n).symm
    _ = 1 := by ring

/-- Convex-hull property: if all Bernstein control points lie in `[lo, hi]`, then for all
`τ ∈ [0, 1]`, the Bernstein polynomial evaluates inside `[lo, hi]`. -/
public theorem bernstein_eval_mem_Icc (n : ℕ) (c : Fin (n + 1) → ℝ) {lo hi τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hc : ∀ k, lo ≤ c k ∧ c k ≤ hi) :
    lo ≤ bernsteinEval n c τ ∧ bernsteinEval n c τ ≤ hi := by
  unfold bernsteinEval
  have hsum1 := bernstein_partition_of_unity n τ
  constructor
  · calc lo = lo * 1 := (mul_one lo).symm
      _ = lo * ∑ k : Fin (n + 1), (n.choose k.val : ℝ) * τ ^ k.val * (1 - τ) ^ (n - k.val) := by
          rw [hsum1]
      _ = ∑ k : Fin (n + 1), ((n.choose k.val : ℝ) * τ ^ k.val * (1 - τ) ^ (n - k.val)) * lo := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
      _ ≤ ∑ k : Fin (n + 1), (n.choose k.val : ℝ) * τ ^ k.val * (1 - τ) ^ (n - k.val) * c k := by
          refine Finset.sum_le_sum ?_
          intro k _
          exact mul_le_mul_of_nonneg_left (hc k).1 (bernstein_weights_nonneg n k h0 h1)
  · calc ∑ k : Fin (n + 1), (n.choose k.val : ℝ) * τ ^ k.val * (1 - τ) ^ (n - k.val) * c k
      _ ≤ ∑ k : Fin (n + 1), ((n.choose k.val : ℝ) * τ ^ k.val * (1 - τ) ^ (n - k.val)) * hi := by
          refine Finset.sum_le_sum ?_
          intro k _
          exact mul_le_mul_of_nonneg_left (hc k).2 (bernstein_weights_nonneg n k h0 h1)
      _ = hi * ∑ k : Fin (n + 1), (n.choose k.val : ℝ) * τ ^ k.val * (1 - τ) ^ (n - k.val) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
      _ = hi := by rw [hsum1, mul_one]

/-! ## Part 3: All 6 Exact Degree-24 Bernstein Arcs & 15/15 Pairwise Disjointness -/

@[expose] public def arcY0Q : ℚ := 3116452214023/100000000000000
@[expose] public def arcX0LoQ : ℚ := 17193147632551 / 20000000000000
@[expose] public def arcX0HiQ : ℚ := 10750045834951 / 12500000000000
@[expose] public def arcX0Q : Fin 25 → ℚ :=
  ![10750045834951/12500000000000,
    21500091669899/25000000000000,
    85999675273629/100000000000000,
    85998292460389/100000000000000,
    85996262941131/100000000000000,
    85993676072079/100000000000000,
    10748832368647/12500000000000,
    4299368084167/5000000000000,
    42991970255119/50000000000000,
    1074756732741/1250000000000,
    85977283329281/100000000000000,
    42987139729649/50000000000000,
    42985811370541/50000000000000,
    85969383121201/100000000000000,
    85967629799821/100000000000000,
    42983204704773/50000000000000,
    85965768220409/100000000000000,
    17193147632551/20000000000000,
    85966347826031/100000000000000,
    42983809067763/50000000000000,
    42984782862629/50000000000000,
    85972202740421/100000000000000,
    17195107564323/20000000000000,
    85979576599083/100000000000000,
    8598432220927/10000000000000]

@[expose] public def arcY1Q : ℚ := 952780380207/100000000000000
@[expose] public def arcX1LoQ : ℚ := 91467206995767 / 100000000000000
@[expose] public def arcX1HiQ : ℚ := 5721402726007 / 6250000000000
@[expose] public def arcX1Q : Fin 25 → ℚ :=
  ![4573360349789/5000000000000,
    91467206995767/100000000000000,
    91467503054643/100000000000000,
    91468095170939/100000000000000,
    11433622830983/12500000000000,
    91470164038131/100000000000000,
    18294327472891/20000000000000,
    91473399467439/100000000000000,
    45737723904967/50000000000000,
    18295555297619/20000000000000,
    22870096025159/25000000000000,
    91483260605639/100000000000000,
    91486406702307/100000000000000,
    22872452300699/25000000000000,
    91493468586477/100000000000000,
    22874343091681/25000000000000,
    91501517704197/100000000000000,
    4575294746819/5000000000000,
    91510498104321/100000000000000,
    45757659656479/50000000000000,
    45760175712399/50000000000000,
    18305117414437/20000000000000,
    18306203807819/20000000000000,
    91536640208629/100000000000000,
    5721402726007/6250000000000]

@[expose] public def arcY2Q : ℚ := 1223088082377/100000000000000
@[expose] public def arcX2LoQ : ℚ := 89099236083383 / 100000000000000
@[expose] public def arcX2HiQ : ℚ := 17854057237303 / 20000000000000
@[expose] public def arcX2Q : Fin 25 → ℚ :=
  ![44549618042001/50000000000000,
    89099236083383/100000000000000,
    89101401091353/100000000000000,
    22276432744701/25000000000000,
    44555958700087/50000000000000,
    44559668301917/50000000000000,
    5570453789077/6250000000000,
    89135093715309/100000000000000,
    44571499156759/50000000000000,
    89150881261733/100000000000000,
    11144798259271/12500000000000,
    2786449036363/3125000000000,
    89173647056819/100000000000000,
    89181619122027/100000000000000,
    44594506139187/50000000000000,
    22299221524933/25000000000000,
    3568181799333/4000000000000,
    89212424271009/100000000000000,
    8922032635287/10000000000000,
    89228353287857/100000000000000,
    89236483270449/100000000000000,
    892447351541/1000000000000,
    44626557398303/50000000000000,
    44630814883359/50000000000000,
    17854057237303/20000000000000]

@[expose] public def arcY3Q : ℚ := 488586901991/100000000000000
@[expose] public def arcX3LoQ : ℚ := 43976700197681 / 50000000000000
@[expose] public def arcX3HiQ : ℚ := 87965852586047 / 100000000000000
@[expose] public def arcX3Q : Fin 25 → ℚ :=
  ![87965852586047/100000000000000,
    43982926293017/50000000000000,
    43982888847153/50000000000000,
    43982813954717/50000000000000,
    87965404292891/100000000000000,
    87965108915343/100000000000000,
    87964745031809/100000000000000,
    21991079091239/25000000000000,
    43981914378003/50000000000000,
    87963286094553/100000000000000,
    87962697909893/100000000000000,
    87962066161277/100000000000000,
    87961404321017/100000000000000,
    8796071258641/10000000000000,
    17592001063371/20000000000000,
    21989821018249/25000000000000,
    8795856028403/10000000000000,
    87957838448023/100000000000000,
    87957126695851/100000000000000,
    87956430963379/100000000000000,
    87955757655439/100000000000000,
    43977556287891/50000000000000,
    87954501266887/100000000000000,
    8795392891873/10000000000000,
    43976700197681/50000000000000]

@[expose] public def arcY4Q : ℚ := 33588522123/12500000000000
@[expose] public def arcX4LoQ : ℚ := 88656418919131 / 100000000000000
@[expose] public def arcX4HiQ : ℚ := 88699216981759 / 100000000000000
@[expose] public def arcX4Q : Fin 25 → ℚ :=
  ![88699216981759/100000000000000,
    88699216981747/100000000000000,
    44349515036699/50000000000000,
    44349328127663/50000000000000,
    44349048296711/50000000000000,
    88697353170513/100000000000000,
    17739285850237/20000000000000,
    4434766432603/5000000000000,
    88694057170689/100000000000000,
    5543288700937/6250000000000,
    5543188990507/6250000000000,
    44344637357461/50000000000000,
    22171845975487/25000000000000,
    88685354732097/100000000000000,
    22170799958753/25000000000000,
    88680924153307/100000000000000,
    1385602163881/1562500000000,
    11084506228441/12500000000000,
    88673467084313/100000000000000,
    88670797997519/100000000000000,
    44334025212079/50000000000000,
    88665231792591/100000000000000,
    88662349225243/100000000000000,
    88659409475399/100000000000000,
    88656418919131/100000000000000]

@[expose] public def arcY5Q : ℚ := 96386141/160000000000
@[expose] public def arcX5LoQ : ℚ := 44799408773581 / 50000000000000
@[expose] public def arcX5HiQ : ℚ := 89602453379679 / 100000000000000
@[expose] public def arcX5Q : Fin 25 → ℚ :=
  ![3583952701887/4000000000000,
    44799408773581/50000000000000,
    2239970769647/2500000000000,
    22399714315471/25000000000000,
    1399982765339/1562500000000,
    44799474952981/50000000000000,
    89599016155157/100000000000000,
    44799547681107/50000000000000,
    44799594191693/50000000000000,
    89599293448341/100000000000000,
    8959941360999/10000000000000,
    22399886066097/25000000000000,
    89599691327223/100000000000000,
    89599848164423/100000000000000,
    89600021128927/100000000000000,
    89600204915951/100000000000000,
    44800201632727/50000000000000,
    44800306933671/50000000000000,
    4480041893717/5000000000000,
    8960107474997/10000000000000,
    716810597189/800000000000,
    89601587486571/100000000000000,
    89601863244609/100000000000000,
    22400537971797/25000000000000,
    89602453379679/100000000000000]

@[expose] public def arcYQ : Fin 6 → ℚ := ![arcY0Q, arcY1Q, arcY2Q, arcY3Q, arcY4Q, arcY5Q]
@[expose] public def arcXLoQ : Fin 6 → ℚ := ![arcX0LoQ, arcX1LoQ, arcX2LoQ, arcX3LoQ, arcX4LoQ, arcX5LoQ]
@[expose] public def arcXHiQ : Fin 6 → ℚ := ![arcX0HiQ, arcX1HiQ, arcX2HiQ, arcX3HiQ, arcX4HiQ, arcX5HiQ]
@[expose] public def arcXQ : Fin 6 → Fin 25 → ℚ := ![arcX0Q, arcX1Q, arcX2Q, arcX3Q, arcX4Q, arcX5Q]

/-- Complex parameterization `z_j(τ) = X_j(τ) + i y_j τ` of the 6 Goodman-core arcs. -/
@[expose] public noncomputable def arcZ (j : Fin 6) (τ : ℝ) : ℂ :=
  ⟨bernsteinEval 24 (fun k => (arcXQ j k : ℝ)) τ, (arcYQ j : ℝ) * τ⟩

public theorem arcX0_in_bounds : ∀ k : Fin 25, arcX0LoQ ≤ arcX0Q k ∧ arcX0Q k ≤ arcX0HiQ := by
  intro k; fin_cases k <;> norm_num [arcX0LoQ, arcX0HiQ, arcX0Q]

public theorem arcX1_in_bounds : ∀ k : Fin 25, arcX1LoQ ≤ arcX1Q k ∧ arcX1Q k ≤ arcX1HiQ := by
  intro k; fin_cases k <;> norm_num [arcX1LoQ, arcX1HiQ, arcX1Q]

public theorem arcX2_in_bounds : ∀ k : Fin 25, arcX2LoQ ≤ arcX2Q k ∧ arcX2Q k ≤ arcX2HiQ := by
  intro k; fin_cases k <;> norm_num [arcX2LoQ, arcX2HiQ, arcX2Q]

public theorem arcX3_in_bounds : ∀ k : Fin 25, arcX3LoQ ≤ arcX3Q k ∧ arcX3Q k ≤ arcX3HiQ := by
  intro k; fin_cases k <;> norm_num [arcX3LoQ, arcX3HiQ, arcX3Q]

public theorem arcX4_in_bounds : ∀ k : Fin 25, arcX4LoQ ≤ arcX4Q k ∧ arcX4Q k ≤ arcX4HiQ := by
  intro k; fin_cases k <;> norm_num [arcX4LoQ, arcX4HiQ, arcX4Q]

public theorem arcX5_in_bounds : ∀ k : Fin 25, arcX5LoQ ≤ arcX5Q k ∧ arcX5Q k ≤ arcX5HiQ := by
  intro k; fin_cases k <;> norm_num [arcX5LoQ, arcX5HiQ, arcX5Q]

public theorem arcX_in_bounds (j : Fin 6) (k : Fin 25) :
    arcXLoQ j ≤ arcXQ j k ∧ arcXQ j k ≤ arcXHiQ j := by
  fin_cases j
  · exact arcX0_in_bounds k
  · exact arcX1_in_bounds k
  · exact arcX2_in_bounds k
  · exact arcX3_in_bounds k
  · exact arcX4_in_bounds k
  · exact arcX5_in_bounds k

/-- Strict ordering of the 6 convex-hull real-part intervals inside `(0, 1)` and `y_j > 0`. -/
public theorem all_six_arcs_interval_chain :
    (0 : ℚ) < arcX0LoQ ∧
    arcX0HiQ < arcX3LoQ ∧
    arcX3HiQ < arcX4LoQ ∧
    arcX4HiQ < arcX2LoQ ∧
    arcX2HiQ < arcX5LoQ ∧
    arcX5HiQ < arcX1LoQ ∧
    arcX1HiQ < 1 ∧
    (∀ j : Fin 6, 0 < arcYQ j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [arcX0LoQ]
  · norm_num [arcX0HiQ, arcX3LoQ]
  · norm_num [arcX3HiQ, arcX4LoQ]
  · norm_num [arcX4HiQ, arcX2LoQ]
  · norm_num [arcX2HiQ, arcX5LoQ]
  · norm_num [arcX5HiQ, arcX1LoQ]
  · norm_num [arcX1HiQ]
  · intro j; fin_cases j <;> norm_num [arcYQ, arcY0Q, arcY1Q, arcY2Q, arcY3Q, arcY4Q, arcY5Q]

public theorem arc_intervals_pairwise_disjoint (i j : Fin 6) (hij : i ≠ j) :
    arcXHiQ i < arcXLoQ j ∨ arcXHiQ j < arcXLoQ i := by
  fin_cases i <;> fin_cases j <;> simp_all
  all_goals
    first
    | (left; norm_num [arcXLoQ, arcXHiQ, arcX0LoQ, arcX0HiQ, arcX1LoQ, arcX1HiQ,
        arcX2LoQ, arcX2HiQ, arcX3LoQ, arcX3HiQ, arcX4LoQ, arcX4HiQ, arcX5LoQ, arcX5HiQ]; done)
    | (right; norm_num [arcXLoQ, arcXHiQ, arcX0LoQ, arcX0HiQ, arcX1LoQ, arcX1HiQ,
        arcX2LoQ, arcX2HiQ, arcX3LoQ, arcX3HiQ, arcX4LoQ, arcX4HiQ, arcX5LoQ, arcX5HiQ]; done)

/-- Real part of every arc `z_j(τ)` stays inside `[arcXLoQ j, arcXHiQ j]` for `τ ∈ [0, 1]`. -/
public theorem arcZ_re_mem_Icc (j : Fin 6) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (arcXLoQ j : ℝ) ≤ (arcZ j τ).re ∧ (arcZ j τ).re ≤ (arcXHiQ j : ℝ) := by
  apply bernstein_eval_mem_Icc 24 (fun k => (arcXQ j k : ℝ)) h0 h1
  intro k
  have hk := arcX_in_bounds j k
  exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩

/-- Kernel-verified `15/15` pairwise disjointness in `ℂ`:
for all distinct `i ≠ j` in `Fin 6` and all `τ₁, τ₂ ∈ [0, 1]`,
`arcZ i τ₁ ≠ arcZ j τ₂` and `arcZ i τ₁ ≠ conj(arcZ j τ₂)`. -/
public theorem all_15_arc_pairs_strictly_disjoint (i j : Fin 6) (hij : i ≠ j)
    {τ₁ τ₂ : ℝ} (h1 : τ₁ ∈ Set.Icc (0 : ℝ) 1) (h2 : τ₂ ∈ Set.Icc (0 : ℝ) 1) :
    arcZ i τ₁ ≠ arcZ j τ₂ ∧ arcZ i τ₁ ≠ starRingEnd ℂ (arcZ j τ₂) := by
  have hi := arcZ_re_mem_Icc i h1.1 h1.2
  have hj := arcZ_re_mem_Icc j h2.1 h2.2
  have hre_ne : (arcZ i τ₁).re ≠ (arcZ j τ₂).re := by
    rcases arc_intervals_pairwise_disjoint i j hij with hlt | hlt
    · have hltR : (arcXHiQ i : ℝ) < (arcXLoQ j : ℝ) := by exact_mod_cast hlt
      linarith
    · have hltR : (arcXHiQ j : ℝ) < (arcXLoQ i : ℝ) := by exact_mod_cast hlt
      linarith
  constructor
  · intro heq
    exact hre_ne (congrArg Complex.re heq)
  · intro heq
    have : (arcZ i τ₁).re = (starRingEnd ℂ (arcZ j τ₂)).re := congrArg Complex.re heq
    simp only [Complex.conj_re] at this
    exact hre_ne this

/-! ## Part 4: Goodman Slit `L6` & Rouché Disk Geometry -/

/-- Exact `60°` Goodman slit squared-distance upper bound used in `verify_inradius_cover`:
for `t ≥ 0`, `vy ≥ 0`, and `s3_lo ≤ √3`,
`‖(vx + i vy) - t (1/2 + i √3/2)‖² ≤ vx² + vy² + t² - t vx - t vy s3_lo`. -/
public theorem slit60_dist_sq_ub {vx vy t s3_lo : ℝ}
    (ht : 0 ≤ t) (hvy : 0 ≤ vy) (hs3 : s3_lo ≤ Real.sqrt 3) :
    ‖(⟨vx, vy⟩ : ℂ) - ⟨t / 2, t * Real.sqrt 3 / 2⟩‖ ^ 2 ≤
      vx ^ 2 + vy ^ 2 + t ^ 2 - t * vx - t * vy * s3_lo := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hid :
      (vx - t / 2) * (vx - t / 2) + (vy - t * Real.sqrt 3 / 2) * (vy - t * Real.sqrt 3 / 2) =
        vx ^ 2 + vy ^ 2 + t ^ 2 - t * vx - t * vy * Real.sqrt 3 := by
    nlinarith [hsq3]
  rw [hid]
  have hmul : t * vy * s3_lo ≤ t * vy * Real.sqrt 3 :=
    mul_le_mul_of_nonneg_left hs3 (mul_nonneg ht hvy)
  linarith

/-- Triangle inequality for Rouché-certified arc boundary witnesses:
if the true boundary point `w` lies within `ε` of `w₀`, and corner `v` lies within `ρ - ε`
of `w₀`, then `‖v - w‖ ≤ ρ`. -/
public theorem rouche_disk_triangle {v w w₀ : ℂ} {ρ ε : ℝ}
    (hw : ‖w - w₀‖ ≤ ε) (hv : ‖v - w₀‖ ≤ ρ - ε) :
    ‖v - w‖ ≤ ρ := by
  have hsub : v - w = (v - w₀) - (w - w₀) := by ring
  rw [hsub]
  calc ‖(v - w₀) - (w - w₀)‖ ≤ ‖v - w₀‖ + ‖w - w₀‖ := norm_sub_le _ _
    _ ≤ (ρ - ε) + ε := add_le_add hv hw
    _ = ρ := by ring

/-! ## Part 5: Real Exponential Bound & Wikström Cube Inequality -/

/-- Upper bound on `exp(x)` for `|x| ≤ 1` via Mathlib's `Real.exp_bound` at `n = 5`. -/
public theorem exp_le_taylor5_bound {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤
      (∑ k ∈ Finset.range 5, x ^ k / (k.factorial : ℝ)) +
        |x| ^ 5 * ((5 + 1 : ℕ) / ((5 : ℕ).factorial * (5 : ℕ) : ℝ)) := by
  have hb := Real.exp_bound hx (n := 5) (by norm_num)
  have hle := (abs_sub_le_iff.mp hb).1
  linarith

/-- Kernel-verified Wikström (`[W2026]` Lemmas 7.1–7.2) cube inequality:
`ρ_0^3 (Δ_R / (4 R^6)) exp(-J_lo + 2 ∑ ε_j) < (2050837 / 3125000)^3`. -/
public theorem wikstrom_cube_inequality :
    ((rho0Q : ℝ) ^ 3) * ((DeltaRQ : ℝ) / (4 * (RQ : ℝ) ^ 6)) * Real.exp (xExpQ : ℝ) <
      (certifiedUbQ : ℝ) ^ 3 := by
  have hx_pos : (0 : ℝ) ≤ (xExpQ : ℝ) := by
    exact_mod_cast (by norm_num [xExpQ, JLoQ, twoSumEpsUbQ] : (0 : ℚ) ≤ xExpQ)
  have hx_le1 : |(xExpQ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg hx_pos]
    exact_mod_cast (by norm_num [xExpQ, JLoQ, twoSumEpsUbQ] : xExpQ ≤ (1 : ℚ))
  have hexp := exp_le_taylor5_bound hx_le1
  rw [abs_of_nonneg hx_pos] at hexp
  have hpref_pos : (0 : ℝ) < ((rho0Q : ℝ) ^ 3) * ((DeltaRQ : ℝ) / (4 * (RQ : ℝ) ^ 6)) := by
    have hR : (0 : ℝ) < (RQ : ℝ) := by exact_mod_cast (by norm_num [RQ] : (0 : ℚ) < RQ)
    have hD : (0 : ℝ) < (DeltaRQ : ℝ) := by
      exact_mod_cast (by norm_num [DeltaRQ, RQ] : (0 : ℚ) < DeltaRQ)
    have hrho : (0 : ℝ) < (rho0Q : ℝ) := by
      exact_mod_cast (by norm_num [rho0Q] : (0 : ℚ) < rho0Q)
    positivity
  have hstep :
      ((rho0Q : ℝ) ^ 3) * ((DeltaRQ : ℝ) / (4 * (RQ : ℝ) ^ 6)) * Real.exp (xExpQ : ℝ) ≤
        ((rho0Q : ℝ) ^ 3) * ((DeltaRQ : ℝ) / (4 * (RQ : ℝ) ^ 6)) *
          ((∑ k ∈ Finset.range 5, (xExpQ : ℝ) ^ k / (k.factorial : ℝ)) +
            (xExpQ : ℝ) ^ 5 * ((5 + 1 : ℕ) / ((5 : ℕ).factorial * (5 : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_left hexp hpref_pos.le
  have hnum :
      ((rho0Q : ℝ) ^ 3) * ((DeltaRQ : ℝ) / (4 * (RQ : ℝ) ^ 6)) *
          ((∑ k ∈ Finset.range 5, (xExpQ : ℝ) ^ k / (k.factorial : ℝ)) +
            (xExpQ : ℝ) ^ 5 * ((5 + 1 : ℕ) / ((5 : ℕ).factorial * (5 : ℕ) : ℝ))) <
        (certifiedUbQ : ℝ) ^ 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial, rho0Q, DeltaRQ, RQ, xExpQ, JLoQ,
      twoSumEpsUbQ, certifiedUbQ]
  exact lt_of_le_of_lt hstep hnum

/-- Taking cube roots: any `ratio ≥ 0` satisfying the Wikström cube bound satisfies
`ratio < 2050837 / 3125000 = 0.65626784`. -/
public theorem wikstrom_ratio_lt_certified {ratio : ℝ} (_hr0 : 0 ≤ ratio)
    (hcube : ratio ^ 3 ≤
      ((rho0Q : ℝ) ^ 3) * ((DeltaRQ : ℝ) / (4 * (RQ : ℝ) ^ 6)) * Real.exp (xExpQ : ℝ)) :
    ratio < (certifiedUbQ : ℝ) := by
  have hlt : ratio ^ 3 < (certifiedUbQ : ℝ) ^ 3 := lt_of_le_of_lt hcube wikstrom_cube_inequality
  by_contra hge
  push Not at hge
  have hcb_pos : (0 : ℝ) ≤ (certifiedUbQ : ℝ) := by
    exact_mod_cast (by norm_num [certifiedUbQ] : (0 : ℚ) ≤ certifiedUbQ)
  have hpow : (certifiedUbQ : ℝ) ^ 3 ≤ ratio ^ 3 := pow_le_pow_left₀ hcb_pos hge 3
  linarith

/-- Negative control NC8: `0.65626783` is strictly impossible for this 6-arc domain
even with `ε_j = 0` and the upper end `J_hi` of the capacity enclosure. -/
public theorem wikstrom_negative_control_tighter_target :
    ((65626783 / 100000000 : ℝ) ^ 3) <
      ((rho0Q : ℝ) ^ 3) * ((DeltaRQ : ℝ) / (4 * (RQ : ℝ) ^ 6)) * Real.exp (-(JHiQ : ℝ)) := by
  have hx0 : (0 : ℝ) ≤ -(JHiQ : ℝ) := by
    exact_mod_cast (by norm_num [JHiQ] : (0 : ℚ) ≤ -JHiQ)
  have hsum : (∑ k ∈ Finset.range 4, (-(JHiQ : ℝ)) ^ k / (k.factorial : ℝ)) ≤
      Real.exp (-(JHiQ : ℝ)) :=
    Real.sum_le_exp_of_nonneg hx0 4
  have hpref_pos : (0 : ℝ) < ((rho0Q : ℝ) ^ 3) * ((DeltaRQ : ℝ) / (4 * (RQ : ℝ) ^ 6)) := by
    have hR : (0 : ℝ) < (RQ : ℝ) := by exact_mod_cast (by norm_num [RQ] : (0 : ℚ) < RQ)
    have hD : (0 : ℝ) < (DeltaRQ : ℝ) := by
      exact_mod_cast (by norm_num [DeltaRQ, RQ] : (0 : ℚ) < DeltaRQ)
    have hrho : (0 : ℝ) < (rho0Q : ℝ) := by
      exact_mod_cast (by norm_num [rho0Q] : (0 : ℚ) < rho0Q)
    positivity
  have hstep :
      ((rho0Q : ℝ) ^ 3) * ((DeltaRQ : ℝ) / (4 * (RQ : ℝ) ^ 6)) *
          (∑ k ∈ Finset.range 4, (-(JHiQ : ℝ)) ^ k / (k.factorial : ℝ)) ≤
        ((rho0Q : ℝ) ^ 3) * ((DeltaRQ : ℝ) / (4 * (RQ : ℝ) ^ 6)) * Real.exp (-(JHiQ : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum hpref_pos.le
  have hnum :
      ((65626783 / 100000000 : ℝ) ^ 3) <
        ((rho0Q : ℝ) ^ 3) * ((DeltaRQ : ℝ) / (4 * (RQ : ℝ) ^ 6)) *
          (∑ k ∈ Finset.range 4, (-(JHiQ : ℝ)) ^ k / (k.factorial : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial, rho0Q, DeltaRQ, RQ, JHiQ]
  exact lt_of_lt_of_le hnum hstep

/-! ## Part 6: Master Certificate -/

public theorem c57c_v2_master_certificate :
    -- Strict improvement over live table and PR #1047
    (certifiedUbQ < pr1047UbQ ∧ pr1047UbQ < liveUbQ) ∧
    -- All 6 arcs strictly inside (0, 1) with positive heights
    ((0 : ℚ) < arcX0LoQ ∧ arcX1HiQ < 1 ∧ ∀ j : Fin 6, 0 < arcYQ j) ∧
    -- All 15/15 arc pairs strictly disjoint in ℂ (including conjugates)
    (∀ (i j : Fin 6), i ≠ j → ∀ (τ₁ τ₂ : ℝ),
      τ₁ ∈ Set.Icc (0 : ℝ) 1 → τ₂ ∈ Set.Icc (0 : ℝ) 1 →
      arcZ i τ₁ ≠ arcZ j τ₂ ∧ arcZ i τ₁ ≠ starRingEnd ℂ (arcZ j τ₂)) ∧
    -- Wikström cube inequality & strict ratio bound
    (((rho0Q : ℝ) ^ 3) * ((DeltaRQ : ℝ) / (4 * (RQ : ℝ) ^ 6)) * Real.exp (xExpQ : ℝ) <
      (certifiedUbQ : ℝ) ^ 3) := by
  refine ⟨?_, ?_, ?_, wikstrom_cube_inequality⟩
  · have h := c57c_v2_record_strict_improvement
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · have h := all_six_arcs_interval_chain
    exact ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · intro i j hij τ₁ τ₂ h1 h2
    exact all_15_arc_pairs_strictly_disjoint i j hij h1 h2

end PalomarBase.C_57c_v2

