/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Lyapunov.BalancedSpectrum
import RationalBilliards.Lyapunov.ChartHodgeFrames

/-!
# The top exponent on `𝒱_a` is `1`, with multiplicity one

`TopExp.not_ae_exponent_ge_one`: "Integrate the strictly smaller logarithmic norm" (tex 1039–1043):
on the balanced part the exponents are smaller than one. So the top exponent of the
Kontsevich–Zorich cocycle on `𝒱_a` is `1`, with multiplicity one (`TopExp.ktop_of_balanced`).
-/

open MeasureTheory Set Filter Matrix Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace TopExp

open Ruelle79

section Abstract

variable {Ω : Type*} {m : ℕ}

/-- the iterates of a cocycle grow at most by the Birkhoff sums of a one-step logarithmic bound -/
theorem eucl_iter_le (τ : Ω → Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) (f : Ω → ℝ)
    (hfb : ∀ x c, eucl (T x *ᵥ c) ≤ Real.exp (f x) * eucl c) (n : ℕ) (x : Ω)
    (c : Fin m → ℝ) :
    eucl (iter τ T n x *ᵥ c) ≤ Real.exp (∑ i ∈ Finset.range n, f (τ^[i] x)) * eucl c := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter, ← Matrix.mulVec_mulVec, Finset.sum_range_succ, Real.exp_add]
    calc eucl (T (τ^[n] x) *ᵥ (iter τ T n x *ᵥ c))
        ≤ Real.exp (f (τ^[n] x)) * eucl (iter τ T n x *ᵥ c) := hfb _ _
      _ ≤ Real.exp (f (τ^[n] x)) *
          (Real.exp (∑ i ∈ Finset.range n, f (τ^[i] x)) * eucl c) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by ring

variable [MeasurableSpace Ω] {ρ : Measure Ω} {τ : Ω ≃ᵐ Ω} {T : Ω → Matrix (Fin m) (Fin m) ℝ}

/-- every exponent of the Oseledets data is the forward rate of some vector (an eigenvector of
`Λ_x` for `e^{λ_x^{(r)}}`, which lies in no sum of eigenspaces of other eigenvalues) -/
theorem exists_rate (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} (hr : r < D.s x) :
    ∃ u : Fin m → ℝ, Tendsto (fun n : ℕ => Real.log (eucl (iter τ T n x *ᵥ u)) / n) atTop
      (𝓝 (D.lam x r)) := by
  obtain ⟨u, hu⟩ := ((D.hasEigenvalue_iff x hx _).2 ⟨r, hr, rfl⟩).exists_hasEigenvector
  have h1 : u ∈ ⨆ (r' : ℕ) (_ : r' ≤ r),
      Module.End.eigenspace (Matrix.toLin' (D.Λ x)) (Real.exp (D.lam x r')) := by
    have hle : Module.End.eigenspace (Matrix.toLin' (D.Λ x)) (Real.exp (D.lam x r)) ≤
        ⨆ (r' : ℕ) (_ : r' ≤ r),
          Module.End.eigenspace (Matrix.toLin' (D.Λ x)) (Real.exp (D.lam x r')) :=
      le_iSup₂_of_le (f := fun (r' : ℕ) (_ : r' ≤ r) =>
        Module.End.eigenspace (Matrix.toLin' (D.Λ x)) (Real.exp (D.lam x r'))) r le_rfl le_rfl
    exact hle hu.1
  have h2 : u ∉ ⨆ (r' : ℕ) (_ : r' < r),
      Module.End.eigenspace (Matrix.toLin' (D.Λ x)) (Real.exp (D.lam x r')) := by
    intro hmem
    have hle : (⨆ (r' : ℕ) (_ : r' < r),
        Module.End.eigenspace (Matrix.toLin' (D.Λ x)) (Real.exp (D.lam x r'))) ≤
        ⨆ (ν : ℝ) (_ : ν ≠ Real.exp (D.lam x r)),
          Module.End.eigenspace (Matrix.toLin' (D.Λ x)) ν :=
      iSup₂_le fun r' hr' => le_iSup₂_of_le (f := fun (ν : ℝ) (_ : ν ≠ Real.exp (D.lam x r)) =>
          Module.End.eigenspace (Matrix.toLin' (D.Λ x)) ν) (Real.exp (D.lam x r'))
        (fun h => (D.lam_strictMono x hx r' r hr' hr).ne (Real.exp_injective h)) le_rfl
    have hdisj := (Module.End.eigenspaces_iSupIndep (Matrix.toLin' (D.Λ x)))
      (Real.exp (D.lam x r))
    exact hu.2 ((Submodule.disjoint_def.1 hdisj) u hu.1 (hle hmem))
  have h := D.fwd_rate x hx r hr u h1 h2
  exact ⟨u, h⟩

/-- **"Integrate the strictly smaller logarithmic norm"** (tex 1039–1041), the dynamical half of
fact (b) of Section 3: if the one-step norms of the cocycle are bounded by `e^{f}` with
`0 ≤ f ≤ 1` and `∫ f < 1`, then it is not the case that almost every point has an exponent
`≥ 1`.  Proof: at such a point some vector grows at rate `≥ 1` (`exists_rate`), so the Birkhoff
averages of `f` have `liminf ≥ 1` (`eucl_iter_le`); by Fatou and invariance of `ρ`,
`1 ≤ ∫ liminf ≤ liminf ∫ (averages) = ∫ f < 1`. -/
theorem not_ae_exponent_ge_one [IsProbabilityMeasure ρ] (hτ : MeasurePreserving τ ρ ρ)
    (D : METData ρ τ T) {f : Ω → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) (hfint : ∫ x, f x ∂ρ < 1)
    (hfb : ∀ x c, eucl (T x *ᵥ c) ≤ Real.exp (f x) * eucl c) :
    ¬ ∀ᵐ x ∂ρ, ∃ r < D.s x, 1 ≤ D.lam x r := by
  intro hall
  set S : ℕ → Ω → ℝ := fun n x => ∑ i ∈ Finset.range n, f ((⇑τ)^[i] x) with hS
  set gF : ℕ → Ω → ℝ≥0∞ := fun n x => ENNReal.ofReal ((n : ℝ)⁻¹ * S n x) with hgF
  have hSm : ∀ n, Measurable (S n) := fun n =>
    Finset.measurable_sum _ fun i _ => hfm.comp (τ.measurable.iterate i)
  have hgm : ∀ n, Measurable (gF n) := fun n =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul (hSm n))
  -- the lower bound at almost every point
  have hΔ : ∀ᵐ x ∂ρ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
  have hlow : ∀ᵐ x ∂ρ, 1 ≤ liminf (fun n => gF n x) atTop := by
    filter_upwards [hall, hΔ] with x ⟨r, hr, hr1⟩ hx
    obtain ⟨u, hu⟩ := exists_rate D hx hr
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hcl, hc⟩ := exists_between hcon
    have hct : c ≠ ⊤ := ne_top_of_lt hc
    have ht1 : c.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal hct ENNReal.one_ne_top).2 hc
      simpa using this
    set t := c.toReal with ht
    -- eventually the rate exceeds `(1 + t)/2 > t`
    have hev : ∀ᶠ n : ℕ in atTop, (1 + t) / 2 < Real.log (eucl (iter τ T n x *ᵥ u)) / n :=
      hu.eventually (lt_mem_nhds (by linarith))
    -- `log ‖u‖ / n → 0`
    have hev2 : ∀ᶠ n : ℕ in atTop, Real.log (eucl u) / n < (1 - t) / 2 := by
      have h0 : Tendsto (fun n : ℕ => Real.log (eucl u) / n) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      exact h0.eventually (gt_mem_nhds (by linarith))
    have hev3 : ∀ᶠ n : ℕ in atTop, c ≤ gF n x := by
      filter_upwards [hev, hev2, eventually_ge_atTop 1] with n h1 h2 hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hpos : 0 < Real.log (eucl (iter τ T n x *ᵥ u)) := by
        have : 0 < (1 + t) / 2 := by
          have := ENNReal.toReal_nonneg (a := c); linarith
        have h' := lt_trans this h1
        rwa [lt_div_iff₀ hnpos, zero_mul] at h'
      have hE : 0 < eucl (iter τ T n x *ᵥ u) := by
        by_contra hle
        push Not at hle
        have := Real.log_nonpos (eucl_nonneg _) (hle.trans zero_le_one)
        linarith
      have hbnd := eucl_iter_le (⇑τ) T f hfb n x u
      have hu0 : 0 < eucl u := by
        by_contra hle
        push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos
          (Real.exp_pos (∑ i ∈ Finset.range n, f ((⇑τ)^[i] x))).le hle
        linarith
      have hlog : Real.log (eucl (iter τ T n x *ᵥ u)) ≤ S n x + Real.log (eucl u) := by
        have := Real.log_le_log hE hbnd
        rwa [Real.log_mul (Real.exp_pos _).ne' hu0.ne', Real.log_exp] at this
      have key : t ≤ (n : ℝ)⁻¹ * S n x := by
        have e1 : Real.log (eucl (iter τ T n x *ᵥ u)) / n ≤ S n x / n + Real.log (eucl u) / n := by
          rw [← add_div]; exact div_le_div_of_nonneg_right hlog hnpos.le
        rw [inv_mul_eq_div]
        linarith
      rw [hgF, ← ENNReal.ofReal_toReal hct]
      exact ENNReal.ofReal_le_ofReal key
    exact absurd (le_liminf_of_le (by isBoundedDefault) hev3) (not_le.2 hcl)
  -- the integrals of the averages
  have hL : ∀ n, 1 ≤ n → ∫⁻ x, gF n x ∂ρ = ∫⁻ x, ENNReal.ofReal (f x) ∂ρ := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : ∀ x, gF n x = ENNReal.ofReal ((n : ℝ)⁻¹) *
        ∑ i ∈ Finset.range n, ENNReal.ofReal (f ((⇑τ)^[i] x)) := fun x => by
      show ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f ((⇑τ)^[i] x)) = _
      rw [ENNReal.ofReal_mul (inv_nonneg.2 hnpos.le),
        ENNReal.ofReal_sum_of_nonneg fun i _ => hf0 _]
    simp_rw [e1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum (s := Finset.range n)
        (f := fun i x => ENNReal.ofReal (f ((⇑τ)^[i] x))) fun i _ =>
        ENNReal.measurable_ofReal.comp (hfm.comp (τ.measurable.iterate i))]
    have e2 : ∀ i, ∫⁻ x, ENNReal.ofReal (f ((⇑τ)^[i] x)) ∂ρ = ∫⁻ x, ENNReal.ofReal (f x) ∂ρ :=
      fun i => (hτ.iterate i).lintegral_comp (ENNReal.measurable_ofReal.comp hfm)
    simp_rw [e2]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ENNReal.ofReal_inv_of_pos hnpos, ENNReal.ofReal_natCast,
      ENNReal.inv_mul_cancel (by exact_mod_cast (show n ≠ 0 by omega)) (ENNReal.natCast_ne_top n),
      one_mul]
  have hfI : Integrable f ρ := Integrable.of_bound hfm.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
  have hLt : ∫⁻ x, ENNReal.ofReal (f x) ∂ρ < 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfI (Eventually.of_forall hf0)]
    exact ENNReal.ofReal_lt_one.2 hfint
  have hFatou := lintegral_liminf_le (μ := ρ) (u := atTop) hgm
  have hlim : liminf (fun n => ∫⁻ x, gF n x ∂ρ) atTop = ∫⁻ x, ENNReal.ofReal (f x) ∂ρ := by
    rw [liminf_congr (eventually_ge_atTop 1 |>.mono fun n hn => hL n hn)]
    exact liminf_const _
  have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ x, liminf (fun n => gF n x) atTop ∂ρ := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂ρ := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono_ae hlow
  rw [hlim] at hFatou
  exact absurd (h1.trans hFatou) (not_le.2 hLt)

end Abstract
end TopExp
end Thm18
end RationalBilliards

namespace RationalBilliards
namespace Thm18
namespace TopExp

open Dynamics Moduli Ruelle79 Ruelle79.SpecBridge

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **The top exponent of the Kontsevich–Zorich cocycle on `𝒱_a` is `1`, with multiplicity one**
(`KZ.Inputs.top`; tex 499–503 "`1 > λ_1`", 785–791 "the exponents on the tautological plane are
`±1`"). Hypotheses:
* `hμ` (D: statement of Theorem 1.10), `G` (the marked cover), `Sp` (the chart spectrum,
  multiplicative ergodic theorem, `KZ.Spectrum`), `hc` (G: the chart comparison
  `Cover.ChartComparison`, proved from `RowSplit` and `ChartInputs` by `chartComparison_of`);
* `f, hfm, hf0, hf1, hfint, hfb` (G: **fact (b) of Section 3, its Hodge half**, tex 1036–1040:
  "equality in the one-step Hodge energy distortion on an absolute vector requires its harmonic
  form to have only one component in flat coordinates; closedness and co-closedness then make it
  tautological", i.e. the one-step norm of `A_B(a_1, ·)` is `e^{f}` with `f ≤ 1` and `f < 1` on a
  set of positive measure, `∫ f < 1`; `f ≥ 0` because the cocycle is symplectic). Proof: in the
  Hodge frame `(πx, πy, Ψ_B)` the cocycle is `blockT = diag(e^{-1}, e) ⊕ A_B(a_1, ·)`
  (`Cover.hodgeFrames`, by definition), so at almost every point the chart spectrum (`KZ.match_ae`)
  is the spectrum of `A_B` together with `±1` (`SpecBridge.block_spectrum`); the spectrum of `A_B`
  is therefore the same multiset at almost every point. "Integrate the strictly smaller logarithmic
  norm on `B`" (tex 1040–1041): if it contained an exponent `≥ 1`, almost every point would have
  one, which `not_ae_exponent_ge_one` excludes. So exactly one exponent (counted with multiplicity)
  is `≥ 1`, namely the tautological `1`. -/
theorem ktop_of_balanced (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (G : Cover (g := g) (κ := κ) μ) (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ)
    (hc : G.ChartComparison Sp) {f : unitAreaLocus A → ℝ} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hfint : ∫ x, f x ∂μ < 1)
    (hfb : ∀ x c, eucl (G.balCocycle (SL2.aSL 1) x *ᵥ c) ≤ Real.exp (f x) * eucl c) :
    ∃ h : 0 < Sp.p, Sp.χ ⟨0, h⟩ = 1 ∧ Sp.k ⟨0, h⟩ = 1 := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  set τ : unitAreaLocus A ≃ᵐ unitAreaLocus A := MeasurableEquiv.smul (SL2.aSL 1) with hτdef
  have hτ : MeasurePreserving τ μ μ :=
    ⟨τ.measurable, Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  set H := G.hodgeFrames Sp hc with hH
  obtain ⟨DT⟩ := hMET (unitAreaLocus A) μ τ hτ H.n H.T H.measurable_T H.det_T
    (integrable_logPlusNorm H.measurable_T H.bound)
    (integrable_logPlusNorm (measurable_inv_comp H.measurable_T) H.bound_inv)
  obtain ⟨DB⟩ := G.nonempty_metData hMET hμ
  have hΔT : ∀ᵐ x ∂μ, x ∈ DT.Δ := by rw [ae_iff]; exact DT.null_compl
  have hΔB : ∀ᵐ x ∂μ, x ∈ DB.Δ := by rw [ae_iff]; exact DB.null_compl
  have hmatch := KZ.match_ae hμ Sp H DT
  set e : Fin 2 ⊕ Fin (G.V.N - 2) ≃ Fin H.n := finSumFinEquiv with he
  have htie : ∀ y, H.T y = Matrix.reindex e e (Matrix.fromBlocks
      (Matrix.diagonal ![Real.exp (-1), Real.exp 1]) 0 0 (G.balCocycle (SL2.aSL 1) y)) :=
    fun _ => rfl
  have hdetA : ∀ y, IsUnit (G.balCocycle (SL2.aSL 1) y).det := fun y =>
    isUnit_det_of_symp' G.V.Jb_orth (G.balCocycle_symp _ y)
  have hP1 : ∀ y w, projB e (H.T y *ᵥ w) = G.balCocycle (SL2.aSL 1) y *ᵥ projB e w :=
    fun y w => by rw [htie]; exact projB_mulVec e _ _ w
  have hz1 : ∀ y j, H.T y *ᵥ tautVec e j = Real.exp (![-1, 1] j) • tautVec e j := by
    intro y j
    rw [htie, tautVec_mulVec]
    fin_cases j <;> simp
  have hdimn : H.n = (G.V.N - 2) + 2 := by
    show 2 + (G.V.N - 2) = _
    omega
  -- the identity of spectra at almost every point
  have hid : ∀ᵐ x ∂μ, ∀ φ : ℝ → ℝ, ∑ i, (Sp.k i : ℝ) * φ (Sp.χ i) =
      ∑ r ∈ Finset.range (DB.s x), (Module.finrank ℝ (DB.W x r) : ℝ) * φ (DB.lam x r) +
        φ (-1) + φ 1 := by
    filter_upwards [hΔT, hΔB, hmatch] with x hxT hxB ⟨hm1, hm2⟩ φ
    have hblk := block_spectrum DT DB hxT hxB H.det_T hdetA (projB e)
      (eucl_projB_le e) hP1 (tautVec e) (tautVec_dot e) (mem_span_tautVec e) ![-1, 1] hz1
      hdimn φ
    choose rT hrT hlT hkT using hm1
    have hTsum : ∑ r ∈ Finset.range (DT.s x),
        (Module.finrank ℝ (DT.W x r) : ℝ) * φ (DT.lam x r) =
          ∑ i, (Sp.k i : ℝ) * φ (Sp.χ i) := by
      symm
      refine Finset.sum_bij (fun i _ => rT i) (fun i _ => Finset.mem_range.2 (hrT i))
        (fun i _ j _ hij => Sp.χ_anti.injective (by rw [← hlT i, ← hlT j, hij]))
        (fun r hr => ?_) (fun i _ => by rw [hkT, hlT])
      obtain ⟨i, hi⟩ := hm2 r (Finset.mem_range.1 hr)
      exact ⟨i, Finset.mem_univ _, DT.lam_injOn hxT (hrT i) (Finset.mem_range.1 hr)
        (by rw [hlT, hi])⟩
    rw [hTsum, Fin.sum_univ_two] at hblk
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hblk
    linarith
  -- the count of exponents `≥ 1`
  set φ1 : ℝ → ℝ := fun v => if 1 ≤ v then 1 else 0 with hφ1
  set N : ℝ := ∑ i, (Sp.k i : ℝ) * φ1 (Sp.χ i) with hN
  have hφ1m : φ1 (-1) = 0 := by norm_num [hφ1]
  have hφ11 : φ1 1 = 1 := by simp [hφ1]
  have hφ1nn : ∀ v, 0 ≤ φ1 v := fun v => by simp only [hφ1]; split_ifs <;> norm_num
  have : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  have hBnn : ∀ x, 0 ≤ ∑ r ∈ Finset.range (DB.s x),
      (Module.finrank ℝ (DB.W x r) : ℝ) * φ1 (DB.lam x r) :=
    fun x => Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (hφ1nn _)
  -- at most one: otherwise almost every point has a balanced exponent `≥ 1`
  have hN1 : N ≤ 1 := by
    by_contra hlt
    push Not at hlt
    refine not_ae_exponent_ge_one hτ DB hfm hf0 hf1 hfint hfb ?_
    filter_upwards [hid, hΔB] with x hx hxB
    have h := hx φ1
    rw [hφ1m, hφ11] at h
    have hne : ∑ r ∈ Finset.range (DB.s x),
        (Module.finrank ℝ (DB.W x r) : ℝ) * φ1 (DB.lam x r) ≠ 0 := by
      intro h0; rw [h0] at h; rw [← hN] at h; linarith
    obtain ⟨r, hr, hr0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨r, Finset.mem_range.1 hr, ?_⟩
    by_contra hl
    push Not at hl
    apply hr0
    simp [hφ1, not_le.2 hl]
  -- the exponent `1` occurs
  obtain ⟨x0, hx0⟩ := hid.exists
  have hone : ∃ i, Sp.χ i = 1 := by
    by_contra hno
    push Not at hno
    have h := hx0 fun v => if v = 1 then 1 else 0
    have h0 : ∑ i, (Sp.k i : ℝ) * (if Sp.χ i = 1 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hno i]
    have hB0 : 0 ≤ ∑ r ∈ Finset.range (DB.s x0), (Module.finrank ℝ (DB.W x0 r) : ℝ) *
        (if DB.lam x0 r = 1 then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)
    rw [h0] at h
    simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at h
    linarith
  obtain ⟨i1, hi1⟩ := hone
  have hp : 0 < Sp.p := Fin.pos i1
  set i0 : Fin Sp.p := ⟨0, hp⟩ with hi0
  have hle0 : i0 ≤ i1 := by rw [Fin.le_def]; exact Nat.zero_le _
  have hge : 1 ≤ Sp.χ i0 := hi1 ▸ Sp.χ_anti.antitone hle0
  have hterm : ∀ i, 0 ≤ (Sp.k i : ℝ) * φ1 (Sp.χ i) :=
    fun i => mul_nonneg (Nat.cast_nonneg _) (hφ1nn _)
  have hk0 : (Sp.k i0 : ℝ) ≤ N :=
    calc (Sp.k i0 : ℝ) = (Sp.k i0 : ℝ) * φ1 (Sp.χ i0) := by simp [hφ1, hge]
      _ ≤ N := Finset.single_le_sum (f := fun i => (Sp.k i : ℝ) * φ1 (Sp.χ i))
          (fun i _ => hterm i) (Finset.mem_univ i0)
  refine ⟨hp, ?_, ?_⟩
  · show Sp.χ i0 = 1
    by_contra hne
    have hi10 : i1 ≠ i0 := fun h => hne (h ▸ hi1)
    have h2 : (Sp.k i0 : ℝ) * φ1 (Sp.χ i0) + (Sp.k i1 : ℝ) * φ1 (Sp.χ i1) ≤ N := by
      rw [← Finset.sum_pair (f := fun i => (Sp.k i : ℝ) * φ1 (Sp.χ i)) hi10.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hterm i
    have hk0' : (1 : ℝ) ≤ Sp.k i0 := by exact_mod_cast Sp.k_pos i0
    have hk1' : (1 : ℝ) ≤ Sp.k i1 := by exact_mod_cast Sp.k_pos i1
    simp only [hφ1, hge, hi1, le_refl, ↓reduceIte, mul_one] at h2
    linarith
  · show Sp.k i0 = 1
    have hk0' : 1 ≤ Sp.k i0 := Sp.k_pos i0
    have : (Sp.k i0 : ℝ) ≤ 1 := hk0.trans hN1
    have : Sp.k i0 ≤ 1 := by exact_mod_cast this
    omega

end TopExp
end Thm18
end RationalBilliards
