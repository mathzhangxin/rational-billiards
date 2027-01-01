/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.GrowthWalk

/-!
# The drift inequality of the bounded walk

The proof of the growth lemma (Lemma 4.2, step "Occupation away from proper loci", tex lines
1429–1440) runs the walk `z ↦ a_1 u_s z`, `s` uniform on `[-2, 2]`, with transition operator `P`,
and needs the drift inequality `P^m f ≤ f / 4 + B` for the regularized heights `f = f_N` of Lemma
2.1. The paper's argument, formalized here on an abstract space `Y` with an action of `SL(2, ℝ)`.

* After `m ≥ 1` steps the walk is at `a_m u_{R_m} z` (`stepProd_eq`), where `|R_m| ≤ 4` and the
  law of `R_m` has density at most `1/4` (`lintegral_shearSum_le`); so
  `P^m f(z) ≤ (1/4) ∫_{-4}^{4} f(a_m u_r z) dr` (`lintegral_walk_le`).
* With `r = tan φ`, the identity `a_m u_r = ū_b a_c · a_m r_{-φ}` (`SL2.a_mul_u_eq`) has
  `|b| ≤ 4` and `0 ≤ c ≤ 17`, uniformly in `m`: the element `a_m u_r (a_m r_{-φ})⁻¹` lies in a
  fixed compact set.  Iterating the local distortion bound a bounded number `n` of times gives
  `f(a_m u_r z) ≤ D f(a_m r_{-φ} z)` with `D = σ^{2n}` (`exists_distortion_aSL_uSL`).
* The bounded angular density: `dr = (1 + r²) dφ ≤ 17 dφ` on `|r| ≤ 4`, and rotation invariance
  of `f` moves the arc into `(0, 2π]`; so `∫_{-4}^{4} f(a_m u_r z) dr ≤ 17 D · 2π · A_m f(z)`
  (`lintegral_uSL_le_circleAvg`).  Hence `P^m f ≤ C_* A_m f` (`lintegral_walk_le_circleAvg`).
* Choosing the contraction constant below `1/(4 C_*)` and then `m` large gives
  `P^m f ≤ f / 4 + B` (`walk_drift_of`, with only the properties used;
  `IsRegularHeight.walk_drift`, `drift_of_isRegularHeight`).

The paper takes `|R_m| ≤ R_* = 2/(1 - e^{-2})`; here the cruder bound `4` is used.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal MatrixGroups

namespace RationalBilliards

open Dynamics Moduli

namespace SL2

private lemma continuous_ubarSL' : Continuous ubarSL := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [ubar] <;> fun_prop

private lemma aSL_mul_uSL' (t s : ℝ) : aSL t * uSL s =
    ubarSL (exp (-2 * t) * s / (1 + s ^ 2)) * aSL (log (sqrt (1 + s ^ 2))) * aSL t *
      rSL (-arctan s) :=
  Subtype.ext (a_mul_u_eq t s)

private lemma aSL_mul_rSL_pi (t : ℝ) : aSL t * rSL π = rSL π * aSL t := by
  apply Subtype.ext
  change a t * r π = r π * a t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, r, Matrix.mul_apply, Fin.sum_univ_two]

private lemma aSL_pow (t : ℝ) (n : ℕ) : aSL t ^ n = aSL (n * t) := by
  induction n with
  | zero => simp [aSL_zero]
  | succ n ih => rw [pow_succ, ih, aSL_mul]; push_cast; ring_nf

private lemma ubarSL_pow (t : ℝ) (n : ℕ) : ubarSL t ^ n = ubarSL (n * t) := by
  induction n with
  | zero => simp [ubarSL_zero]
  | succ n ih => rw [pow_succ, ih, ubarSL_mul]; push_cast; ring_nf

end SL2

variable {Y : Type*} [MulAction SL(2, ℝ) Y]

/-- iterated distortion -/
private lemma le_pow_mul_of_mem {F : Y → ℝ≥0∞} {σ : ℝ≥0∞} {g : SL(2, ℝ)}
    (hg : ∀ x, F (g • x) ≤ σ * F x) (k : ℕ) (x : Y) : F ((g ^ k) • x) ≤ σ ^ k * F x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_smul, pow_succ, mul_assoc]
    exact (ih (g • x)).trans (by gcongr; exact hg x)

/-- **Local distortion on a compact set.**  If `F (h • x) ≤ σ F x` for `h` near `1`, then there
is a constant `D` with `F (a_t u_s x) ≤ D F (a_t r_{-arctan s} x)` for all `t ≥ 0`, `|s| ≤ 4`. -/
theorem exists_distortion_aSL_uSL {F : Y → ℝ≥0∞} {σ : ℝ≥0∞} (hσ : σ ≠ ∞)
    (hV : ∀ᶠ h : SL(2, ℝ) in 𝓝 1, ∀ x : Y, F (h • x) ≤ σ * F x) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ t : ℝ, 0 ≤ t → ∀ s ∈ Icc (-4 : ℝ) 4, ∀ x : Y,
      F ((SL2.aSL t * SL2.uSL s) • x) ≤ D * F ((SL2.aSL t * SL2.rSL (-arctan s)) • x) := by
  set V : Set SL(2, ℝ) := {h | ∀ x : Y, F (h • x) ≤ σ * F x}
  have hV' : V ∈ 𝓝 (1 : SL(2, ℝ)) := hV
  have ha : SL2.aSL ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    SL2.continuous_aSL.continuousAt.preimage_mem_nhds (by rw [SL2.aSL_zero]; exact hV')
  have hb : SL2.ubarSL ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    SL2.continuous_ubarSL'.continuousAt.preimage_mem_nhds (by rw [SL2.ubarSL_zero]; exact hV')
  obtain ⟨δa, hδa, hδa'⟩ := Metric.mem_nhds_iff.1 ha
  obtain ⟨δb, hδb, hδb'⟩ := Metric.mem_nhds_iff.1 hb
  set δ := min δa δb with hδdef
  have hδ : 0 < δ := lt_min hδa hδb
  obtain ⟨n, hn⟩ := exists_nat_gt (17 / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hsmall : ∀ y : ℝ, |y| ≤ 17 → |y / n| < δ := by
    intro y hy
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ hn0]
    calc |y| ≤ 17 := hy
      _ = 17 / δ * δ := by field_simp
      _ < n * δ := by gcongr
      _ = δ * n := mul_comm _ _
  refine ⟨σ ^ n * σ ^ n, ENNReal.mul_ne_top (ENNReal.pow_ne_top hσ) (ENNReal.pow_ne_top hσ),
    fun t ht s hs x => ?_⟩
  have hs' : |s| ≤ 4 := abs_le.2 hs
  set b := exp (-2 * t) * s / (1 + s ^ 2) with hbdef
  set c := log (sqrt (1 + s ^ 2)) with hcdef
  have h1 : (1 : ℝ) ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  have hb17 : |b| ≤ 17 := by
    rw [hbdef, abs_div, abs_mul, abs_of_pos (exp_pos _),
      abs_of_pos (show (0 : ℝ) < 1 + s ^ 2 by positivity)]
    have he : exp (-2 * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
    calc exp (-2 * t) * |s| / (1 + s ^ 2) ≤ exp (-2 * t) * |s| := div_le_self (by positivity) h1
      _ ≤ 1 * 4 := mul_le_mul he hs' (abs_nonneg _) zero_le_one
      _ ≤ 17 := by norm_num
  have hc17 : |c| ≤ 17 := by
    have hsq1 : 1 ≤ sqrt (1 + s ^ 2) := by rw [Real.one_le_sqrt]; exact h1
    have hc0 : 0 ≤ c := Real.log_nonneg hsq1
    rw [abs_of_nonneg hc0]
    have hsq : sqrt (1 + s ^ 2) ≤ 1 + s ^ 2 := by
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have hss : s ^ 2 ≤ 16 := by nlinarith [hs.1, hs.2]
    calc c ≤ sqrt (1 + s ^ 2) := Real.log_le_self (by positivity)
      _ ≤ 1 + s ^ 2 := hsq
      _ ≤ 17 := by linarith
  have hbV : SL2.ubarSL (b / n) ∈ V := by
    apply hδb'
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (hsmall b hb17).trans_le (min_le_right _ _)
  have hcV : SL2.aSL (c / n) ∈ V := by
    apply hδa'
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (hsmall c hc17).trans_le (min_le_left _ _)
  have hbn : SL2.ubarSL b = SL2.ubarSL (b / n) ^ n := by
    rw [SL2.ubarSL_pow]; congr 1; field_simp
  have hcn : SL2.aSL c = SL2.aSL (c / n) ^ n := by
    rw [SL2.aSL_pow]; congr 1; field_simp
  rw [SL2.aSL_mul_uSL', mul_assoc, mul_assoc, mul_smul, hbn, mul_smul, hcn, mul_assoc]
  calc F (SL2.ubarSL (b / n) ^ n • SL2.aSL (c / n) ^ n •
        ((SL2.aSL t * SL2.rSL (-arctan s)) • x))
      ≤ σ ^ n * F (SL2.aSL (c / n) ^ n • ((SL2.aSL t * SL2.rSL (-arctan s)) • x)) :=
        le_pow_mul_of_mem hbV n _
    _ ≤ σ ^ n * (σ ^ n * F ((SL2.aSL t * SL2.rSL (-arctan s)) • x)) :=
        by gcongr; exact le_pow_mul_of_mem hcV n _

/-- `a_t r_{π - arctan s} = r_π a_t r_{-arctan s}`, so a rotation-invariant `F` takes the same
value at both points. -/
private lemma rot_shift {F : Y → ℝ≥0∞} (hrot : ∀ (θ : ℝ) (x : Y), F (SL2.rSL θ • x) = F x)
    (t s : ℝ) (z : Y) :
    F ((SL2.aSL t * SL2.rSL (-arctan s)) • z) = F ((SL2.aSL t * SL2.rSL (π - arctan s)) • z) := by
  have h : SL2.aSL t * SL2.rSL (π - arctan s) =
      SL2.rSL π * (SL2.aSL t * SL2.rSL (-arctan s)) := by
    rw [sub_eq_add_neg, ← SL2.rSL_mul, ← mul_assoc, ← mul_assoc, SL2.aSL_mul_rSL_pi]
  rw [h, mul_smul (SL2.rSL π), hrot]

/-- The substitution `θ = π - arctan s` maps `[-4, 4]` into `(0, 2π]`. -/
private lemma image_subset_Ioc :
    (fun s : ℝ => π - arctan s) '' Icc (-4 : ℝ) 4 ⊆ Ioc 0 (2 * π) := by
  rintro _ ⟨s, -, rfl⟩
  have h1 := arctan_lt_pi_div_two s
  have h2 := neg_pi_div_two_lt_arctan s
  have hπ := pi_pos
  exact ⟨by linarith, by linarith⟩

/-- **Bounded angular density.**  With `D` the constant of the local distortion on the compact
set, `∫_{-4}^{4} F (a_t u_s z) ds ≤ 17 D · 2π · A_t F (z)`. -/
theorem lintegral_uSL_le_circleAvg {F : Y → ℝ≥0∞}
    (hrot : ∀ (θ : ℝ) (x : Y), F (SL2.rSL θ • x) = F x) {D : ℝ≥0∞} (hD : D ≠ ∞)
    (hDle : ∀ t : ℝ, 0 ≤ t → ∀ s ∈ Icc (-4 : ℝ) 4, ∀ x : Y,
      F ((SL2.aSL t * SL2.uSL s) • x) ≤ D * F ((SL2.aSL t * SL2.rSL (-arctan s)) • x))
    {t : ℝ} (ht : 0 ≤ t) (z : Y) :
    ∫⁻ s in Icc (-4 : ℝ) 4, F ((SL2.aSL t * SL2.uSL s) • z) ≤
      ENNReal.ofReal 17 * D * ENNReal.ofReal (2 * π) * circleAvg t F z := by
  set ψ : ℝ → ℝ := fun s => π - arctan s with hψ
  set ψ' : ℝ → ℝ := fun s => -(1 / (1 + s ^ 2)) with hψ'
  set g : ℝ → ℝ≥0∞ := fun θ => F ((SL2.aSL t * SL2.rSL θ) • z) with hg
  have hderiv : ∀ s ∈ Icc (-4 : ℝ) 4, HasDerivWithinAt ψ (ψ' s) (Icc (-4 : ℝ) 4) s :=
    fun s _ => ((Real.hasDerivAt_arctan s).const_sub π).hasDerivWithinAt
  have hinj : InjOn ψ (Icc (-4 : ℝ) 4) := fun x _ y _ hxy => by
    have h : arctan x = arctan y := by simp only [hψ] at hxy; linarith
    exact arctan_injective h
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hderiv hinj g
  have h17 : ENNReal.ofReal 17 ≠ ∞ := ENNReal.ofReal_ne_top
  have hpt : ∀ s ∈ Icc (-4 : ℝ) 4, F ((SL2.aSL t * SL2.uSL s) • z) ≤
      ENNReal.ofReal 17 * D * (ENNReal.ofReal |ψ' s| * g (ψ s)) := by
    intro s hs
    have hss : s ^ 2 ≤ 16 := by nlinarith [hs.1, hs.2]
    have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have habs : |ψ' s| = 1 / (1 + s ^ 2) := by
      rw [hψ', abs_neg, abs_of_pos (by positivity)]
    have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 17 * ENNReal.ofReal |ψ' s| := by
      rw [← ENNReal.ofReal_mul (by norm_num), habs, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_one_div, le_div_iff₀ hpos]
      linarith
    calc F ((SL2.aSL t * SL2.uSL s) • z)
        ≤ D * F ((SL2.aSL t * SL2.rSL (-arctan s)) • z) := hDle t ht s hs z
      _ = 1 * (D * g (ψ s)) := by rw [one_mul, hg, hψ, rot_shift hrot]
      _ ≤ (ENNReal.ofReal 17 * ENNReal.ofReal |ψ' s|) * (D * g (ψ s)) := by gcongr
      _ = ENNReal.ofReal 17 * D * (ENNReal.ofReal |ψ' s| * g (ψ s)) := by ring
  have h2π0 : ENNReal.ofReal (2 * π) ≠ 0 := by simpa using pi_pos
  have h2π : ENNReal.ofReal (2 * π) ≠ ∞ := ENNReal.ofReal_ne_top
  calc ∫⁻ s in Icc (-4 : ℝ) 4, F ((SL2.aSL t * SL2.uSL s) • z)
      ≤ ∫⁻ s in Icc (-4 : ℝ) 4, ENNReal.ofReal 17 * D * (ENNReal.ofReal |ψ' s| * g (ψ s)) :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal 17 * D * ∫⁻ s in Icc (-4 : ℝ) 4, ENNReal.ofReal |ψ' s| * g (ψ s) :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top h17 hD)
    _ = ENNReal.ofReal 17 * D * ∫⁻ θ in ψ '' Icc (-4 : ℝ) 4, g θ := by rw [hcv]
    _ ≤ ENNReal.ofReal 17 * D * ∫⁻ θ in Ioc 0 (2 * π), g θ := by
        gcongr
        exact image_subset_Ioc
    _ = ENNReal.ofReal 17 * D * ENNReal.ofReal (2 * π) * circleAvg t F z := by
        rw [circleAvg, mul_assoc (ENNReal.ofReal 17 * D), ← mul_assoc (ENNReal.ofReal (2 * π)),
          ENNReal.mul_inv_cancel h2π0 h2π, one_mul]

/-! ### The walk and its shear -/

private lemma abs_clamp2_le (x : ℝ) : |clamp2 x| ≤ 2 := abs_le.2 (clamp2_mem x)

/-- The shear `R_m` of truncated steps is at most `4` in absolute value. -/
private lemma abs_shearSum_clamp2_le (m : ℕ) (s : ℕ → ℝ) :
    |shearSum m (fun i => clamp2 (s i))| ≤ 4 := by
  have he : exp (-2) ≤ 1 / 2 := by
    have h2 : 3 ≤ exp 2 := by linarith [Real.add_one_le_exp 2]
    have hprod : exp (-2) * exp 2 = 1 := by rw [← Real.exp_add]; simp
    have hpos := exp_pos (-2)
    nlinarith
  have hterm : ∀ i : ℕ, |exp (-2 * i) * clamp2 (s i)| ≤ 2 * (1 / 2) ^ i := by
    intro i
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have hi : exp (-2 * i) ≤ (1 / 2) ^ i := by
      rw [show (-2 : ℝ) * i = i * (-2) by ring, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (exp_pos _).le he i
    calc exp (-2 * i) * |clamp2 (s i)| ≤ (1 / 2) ^ i * 2 :=
          mul_le_mul hi (abs_clamp2_le _) (abs_nonneg _) (by positivity)
      _ = 2 * (1 / 2) ^ i := mul_comm _ _
  calc |shearSum m (fun i => clamp2 (s i))|
      ≤ ∑ i ∈ Finset.range m, |exp (-2 * i) * clamp2 (s i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range m, 2 * (1 / 2 : ℝ) ^ i := Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * 2 := by gcongr; exact sum_geometric_two_le m
    _ = 4 := by norm_num

variable [TopologicalSpace Y] [ContinuousSMul SL(2, ℝ) Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Density of the shear.**  After `m ≥ 1` steps the walk is at `a_m u_{R_m} z`, and the law
of `R_m` is carried by `[-4, 4]` with density at most `1/4`. -/
theorem lintegral_walk_le {F : Y → ℝ≥0∞} (hF : Measurable F) {m : ℕ} (hm : 1 ≤ m) (z : Y) :
    ∫⁻ s, F (stepProd m (fun i => clamp2 (s i)) • z) ∂(Measure.infinitePi fun _ : ℕ => unifStep)
      ≤ (4 : ℝ≥0∞)⁻¹ * ∫⁻ x in Icc (-4 : ℝ) 4, F ((SL2.aSL m * SL2.uSL x) • z) := by
  set G : ℝ → ℝ≥0∞ := (Icc (-4 : ℝ) 4).indicator fun x => F ((SL2.aSL m * SL2.uSL x) • z)
    with hG
  have hcont : Continuous fun x : ℝ => (SL2.aSL m * SL2.uSL x) • z :=
    (continuous_const.mul SL2.continuous_uSL).smul continuous_const
  have hGm : Measurable G := (hF.comp hcont.measurable).indicator measurableSet_Icc
  calc ∫⁻ s, F (stepProd m (fun i => clamp2 (s i)) • z)
        ∂(Measure.infinitePi fun _ : ℕ => unifStep)
      = ∫⁻ s, G (shearSum m (fun i => clamp2 (s i)))
          ∂(Measure.infinitePi fun _ : ℕ => unifStep) := by
        refine lintegral_congr fun s => ?_
        rw [hG, indicator_of_mem (abs_le.1 (abs_shearSum_clamp2_le m s)), stepProd_eq]
    _ = ∫⁻ s, G (shearSum m s) ∂(Measure.infinitePi fun _ : ℕ => unifStep) :=
        lintegral_clamp2_seq (fun s => G (shearSum m s))
    _ ≤ (4 : ℝ≥0∞)⁻¹ * ∫⁻ x, G x := lintegral_shearSum_le m hm hGm
    _ = (4 : ℝ≥0∞)⁻¹ * ∫⁻ x in Icc (-4 : ℝ) 4, F ((SL2.aSL m * SL2.uSL x) • z) := by
        rw [hG, lintegral_indicator measurableSet_Icc]

/-- **The walk is dominated by circle averages** (`P^m f ≤ C_* A_m f`, proof of Lemma 4.2):
with the distortion constant `D` on the compact set, for every `m ≥ 1`,
`P^m F ≤ C_* A_m F` where `C_* = (1/4) · 17 D · 2π`. -/
theorem lintegral_walk_le_circleAvg {F : Y → ℝ≥0∞} (hF : Measurable F)
    (hrot : ∀ (θ : ℝ) (x : Y), F (SL2.rSL θ • x) = F x) {D : ℝ≥0∞} (hD : D ≠ ∞)
    (hDle : ∀ t : ℝ, 0 ≤ t → ∀ s ∈ Icc (-4 : ℝ) 4, ∀ x : Y,
      F ((SL2.aSL t * SL2.uSL s) • x) ≤ D * F ((SL2.aSL t * SL2.rSL (-arctan s)) • x))
    {m : ℕ} (hm : 1 ≤ m) (z : Y) :
    ∫⁻ s, F (stepProd m (fun i => clamp2 (s i)) • z) ∂(Measure.infinitePi fun _ : ℕ => unifStep)
      ≤ (4 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal 17 * D * ENNReal.ofReal (2 * π)) * circleAvg m F z := by
  calc ∫⁻ s, F (stepProd m (fun i => clamp2 (s i)) • z)
        ∂(Measure.infinitePi fun _ : ℕ => unifStep)
      ≤ (4 : ℝ≥0∞)⁻¹ * ∫⁻ x in Icc (-4 : ℝ) 4, F ((SL2.aSL m * SL2.uSL x) • z) :=
        lintegral_walk_le hF hm z
    _ ≤ (4 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal 17 * D * ENNReal.ofReal (2 * π) * circleAvg m F z) := by
        gcongr
        exact lintegral_uSL_le_circleAvg hrot hD hDle (Nat.cast_nonneg m) z
    _ = _ := by ring

/-! ### The drift inequality -/

/-- **The drift inequality of the bounded walk** (proof of Lemma 4.2, step "Occupation away from
proper loci", tex lines 1429–1440), from the properties of a regularized height that the paper uses
there.  Hypotheses (all from Lemma 2.1): `F` is measurable (it is lower semicontinuous); "rotation
invariance"; `F = ∞` on `N`; the contraction estimate `A_t F ≤ c F + b` off `N` for `t > t₀(c)`
([EMM15, Proposition 2.13(b)]: "Choose the contraction constant … below `1/(4C_*)` and then fix an
integer `m` sufficiently large"); and the upper local distortion bound `F (h x) ≤ σ F x` for `h`
near `1` ("By the local height distortion, iterated a bounded number of times").  Conclusion:
`P^m F ≤ F / 4 + B` for the walk with steps `a_1 u_s`, `s` uniform on `[-2, 2]`.

The constants are explicit: with `n` the number of distortion steps needed to reach the compact
set of the elements `a_t u_s (a_t r_{-arctan s})⁻¹` (`exists_distortion_aSL_uSL`, giving
`D = σ^{2n}`), put `C_* = (1/4) · 17 D · 2π`, take the contraction constant
`c = 1 / (4 (C_* + 1))` with its threshold `t₀`, and `m = ⌊t₀⌋₊ + 1`, `B = C_* b`. -/
theorem walk_drift_of {N : Set Y} {F : Y → ℝ≥0∞} (hmeas : Measurable F)
    (hrot : ∀ (θ : ℝ) (x : Y), F (SL2.rSL θ • x) = F x) (hN : ∀ x ∈ N, F x = ∞)
    (hcontr : ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ c : ℝ, 0 < c → c < 1 → ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ x : Y, x ∉ N → ∀ t : ℝ, t₀ < t → circleAvg t F x ≤ ENNReal.ofReal c * F x + b)
    {σ : ℝ≥0∞} (hσ : σ ≠ ∞) (hdist : ∀ᶠ h : SL(2, ℝ) in 𝓝 1, ∀ x : Y, F (h • x) ≤ σ * F x) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ z : Y,
      ∫⁻ s, F (stepProd m (fun i => clamp2 (s i)) • z)
        ∂(Measure.infinitePi fun _ : ℕ => unifStep) ≤ F z / 4 + B := by
  obtain ⟨D, hD, hDle⟩ := exists_distortion_aSL_uSL hσ hdist
  set K : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal 17 * D * ENNReal.ofReal (2 * π)) with hKdef
  have hK : K ≠ ∞ := ENNReal.mul_ne_top (by simp)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD) ENNReal.ofReal_ne_top)
  obtain ⟨b, hb, hcontr⟩ := hcontr
  set c : ℝ := 1 / (4 * (K.toReal + 1)) with hcdef
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by
    rw [hcdef, div_lt_one (by positivity)]
    linarith
  have hKc : K * ENNReal.ofReal c ≤ (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul hK0]
    have h : K.toReal * c ≤ 1 / 4 := by
      rw [hcdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc ENNReal.ofReal (K.toReal * c) ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal h
      _ = (4 : ℝ≥0∞)⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  obtain ⟨t₀, -, ht₀⟩ := hcontr c hc0 hc1
  refine ⟨⌊t₀⌋₊ + 1, le_add_self, K * b, ENNReal.mul_ne_top hK hb, fun z => ?_⟩
  by_cases hz : z ∈ N
  · rw [hN z hz, ENNReal.top_div_of_ne_top (by simp), top_add]
    exact le_top
  have hm : t₀ < ((⌊t₀⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one t₀
  calc ∫⁻ s, F (stepProd (⌊t₀⌋₊ + 1) (fun i => clamp2 (s i)) • z)
        ∂(Measure.infinitePi fun _ : ℕ => unifStep)
      ≤ K * circleAvg ((⌊t₀⌋₊ + 1 : ℕ) : ℝ) F z :=
        lintegral_walk_le_circleAvg hmeas hrot hD hDle le_add_self z
    _ ≤ K * (ENNReal.ofReal c * F z + b) := by gcongr; exact ht₀ z hz _ hm
    _ = K * ENNReal.ofReal c * F z + K * b := by ring
    _ ≤ (4 : ℝ≥0∞)⁻¹ * F z + K * b := by gcongr
    _ = F z / 4 + K * b := by rw [ENNReal.div_eq_inv_mul]

/-- **The drift inequality for a regularized height** (Lemma 2.1 ⇒ drift of the bounded walk,
proof of Lemma 4.2): `P^m F ≤ F / 4 + B`. -/
theorem IsRegularHeight.walk_drift {N : Set Y} {F : Y → ℝ≥0∞} (hF : IsRegularHeight N F) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ z : Y,
      ∫⁻ s, F (stepProd m (fun i => clamp2 (s i)) • z)
        ∂(Measure.infinitePi fun _ : ℕ => unifStep) ≤ F z / 4 + B := by
  obtain ⟨σ, -, hσ, hdist⟩ := hF.distortion
  exact walk_drift_of hF.lsc.measurable hF.rot (fun x hx => (hF.eq_top_iff x).2 hx)
    hF.contraction hσ (hdist.mono fun _ hh x => (hh x).2)

/-- **The field `GrowthSetup.drift`** for a family of regularized heights (Lemma 2.1): every
height of the family satisfies the drift inequality `P^m f ≤ f / 4 + B` of the bounded walk. -/
theorem drift_of_isRegularHeight {ι : Type*} {N : ι → Set Y} {f : ι → Y → ℝ≥0∞}
    (hf : ∀ a, IsRegularHeight (N a) (f a)) :
    ∀ a : ι, ∃ m : ℕ, 1 ≤ m ∧ ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ z : Y,
      ∫⁻ s, f a (stepProd m (fun i => clamp2 (s i)) • z)
        ∂(Measure.infinitePi fun _ : ℕ => unifStep) ≤ f a z / 4 + B :=
  fun a => (hf a).walk_drift

end RationalBilliards
