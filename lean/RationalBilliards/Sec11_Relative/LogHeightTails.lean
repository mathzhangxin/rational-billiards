/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.StarNormStratum
import RationalBilliards.Sec11_Relative.RelativeCocycle
import RationalBilliards.Sec11_Relative.PencilTailsStratum
import RationalBilliards.Sec11_Relative.FlagAtCentres
import RationalBilliards.Sec02_Criterion.LogInverseSystole

/-!
# The tails of Section 11 for the log-height `ℓ⁺ = max(log sys⁻¹, 0)`

The constants of Lemma 5.2 and of the star norm are powers of `e^{ℓ⁺}`. From the moment bound for
`sys^{-3/2}` their tails at the visits of a stage decay (`shearTailU`, tex 4640–4654), and the
integrability that the multiplicative ergodic theorem needs for the relative cocycle holds
(`oseledetsRelA`).
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat10Top

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelFlat RelFlat.RelBundle StratumInputs
open Sat8Rel Ruelle79

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)}

/-- the moment (2.2) with `1` added -/
lemma integral_one_add {𝔐 : SurfaceModel g κ A} (ν : Measure (unitAreaLocus A))
    [IsProbabilityMeasure ν] (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 1 + 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C := by
  obtain ⟨C, hC, h⟩ := hsys
  refine ⟨1 + C, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC⟩, fun j => ?_⟩
  have : IsProbabilityMeasure (ν.map fun x : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • x) :=
    backwardClass_prob measurable_smul_unitArea ν ⟨(j : ℝ), Nat.cast_nonneg _, rfl⟩
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
  exact add_le_add le_rfl (h j)

/-- **`ShearTailU`** (tex 4640–4654 at the start time) for a log-height with a uniform moment -/
theorem shearTailU {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {F : unitAreaLocus A → ℝ≥0∞} (hm : Measurable F) (hF : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, F y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (ℓr : unitAreaLocus A → ℝ) (hℓF : ∀ x, ENNReal.ofReal (Real.exp ((3 / 2) * ℓr x)) ≤ F x)
    {C₁ q₁ : ℝ} (hq₁ : 0 ≤ q₁)
    (hMg : ∀ (h : SL(2, ℝ)), ∀ z ∈ I.G.good, ∀ w : StageRelV6.Vrel I.G,
      ‖StageRelV6.relArel I.G h z w‖ ≤ C₁ * Real.exp (q₁ * ℓr z) * RelFlat.sz h ^ 3 * ‖w‖) :
    CocyclePinS.ShearTailU I.G ν := by
  obtain ⟨Cs, hCs, hCj⟩ := hF
  set K : ℝ := 8 * max C₁ 1 with hK
  have hK0 : 0 < K := by positivity
  set c : ℝ := 3 / (2 * (q₁ + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hcq : c * q₁ ≤ 3 / 2 := by
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hcq0 : 0 ≤ c * q₁ := mul_nonneg hc0.le hq₁
  refine ⟨(1 + Cs.toReal) * K ^ c, c, hc0, fun s T hT => ?_⟩
  set ρs := ν.map fun x => SL2.aSL (-(s : ℝ)) • x with hρs
  have : IsProbabilityMeasure ρs :=
    (Measure.isProbabilityMeasure_map_iff (measurable_smul_unitArea _).aemeasurable).2
      inferInstance
  -- the entries of the start shear on the good locus
  have hent : ∀ x ∈ I.G.good, ∀ σ ∈ Icc (-1 : ℝ) 1, ∀ p q,
      |I.G.relCocycle.M (SL2.uSL σ) x p q| ≤ K * Real.exp (q₁ * ℓr x) := by
    intro x hx σ hσ p q
    have h1 := hMg (SL2.uSL σ) x hx (Pi.single q 1)
    rw [StageRelV6.relArel_apply] at h1
    have h2 : |I.G.relCocycle.M (SL2.uSL σ) x p q| ≤
        ‖I.G.relCocycle.M (SL2.uSL σ) x *ᵥ Pi.single q 1‖ := by
      rw [Matrix.mulVec_single_one]
      have := norm_le_pi_norm ((I.G.relCocycle.M (SL2.uSL σ) x).col q) p
      rwa [Real.norm_eq_abs, Matrix.col_apply] at this
    have hsz : RelFlat.sz (SL2.uSL σ) ^ 3 ≤ 8 := by
      rw [RelFlat.sz_uSL]
      have : |σ| ≤ 1 := abs_le.2 ⟨hσ.1, hσ.2⟩
      have h0 : 0 ≤ 1 + |σ| := by positivity
      calc (1 + |σ|) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ h0 (by linarith) 3
        _ = 8 := by norm_num
    have hsz0 : 0 ≤ RelFlat.sz (SL2.uSL σ) ^ 3 := by
      rw [RelFlat.sz_uSL]; positivity
    have hn : ‖(Pi.single q (1 : ℝ) : Fin (I.G.V.N - 2 + I.G.V.r) → ℝ)‖ = 1 := by
      rw [Pi.norm_single, norm_one]
    rw [hn, mul_one] at h1
    have he := Real.exp_pos (q₁ * ℓr x)
    calc _ ≤ _ := h2
      _ ≤ C₁ * Real.exp (q₁ * ℓr x) * RelFlat.sz (SL2.uSL σ) ^ 3 := h1
      _ ≤ max C₁ 1 * Real.exp (q₁ * ℓr x) * 8 := by
          rw [mul_assoc, mul_assoc]
          refine (mul_le_mul_of_nonneg_right (le_max_left C₁ 1)
            (mul_nonneg he.le hsz0)).trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsz he.le)
            (by positivity)
      _ = K * Real.exp (q₁ * ℓr x) := by rw [hK]; ring
  set a : ℝ := (T / K) ^ c with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos (div_pos (by linarith) hK0) c
  have hsub : {x | ∃ σ ∈ Icc (-1 : ℝ) 1, ∃ p q, T < |I.G.relCocycle.M (SL2.uSL σ) x p q|} ⊆
      I.G.goodᶜ ∪ {x | ENNReal.ofReal a ≤ 1 + F x} := by
    rintro x ⟨σ, hσ, p, q, hT'⟩
    by_cases hx : x ∈ I.G.good
    · refine Or.inr ?_
      have h1 := hT'.trans_le (hent x hx σ hσ p q)
      have h2 : T / K < Real.exp (q₁ * ℓr x) := by
        rw [div_lt_iff₀ hK0]; linarith
      have h3 : a < Real.exp (c * q₁ * ℓr x) := by
        rw [ha, show c * q₁ * ℓr x = (q₁ * ℓr x) * c by ring, Real.exp_mul]
        exact Real.rpow_lt_rpow (div_pos (by linarith) hK0).le h2 hc0
      have h4 : Real.exp (c * q₁ * ℓr x) ≤ 1 + Real.exp ((3 / 2) * ℓr x) := by
        rcases le_or_gt 0 (ℓr x) with hl | hl
        · have : Real.exp (c * q₁ * ℓr x) ≤ Real.exp ((3 / 2) * ℓr x) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hcq hl)
          linarith
        · have : Real.exp (c * q₁ * ℓr x) ≤ 1 :=
            Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hcq0 hl.le)
          linarith [Real.exp_pos ((3 / 2) * ℓr x)]
      calc ENNReal.ofReal a ≤ ENNReal.ofReal (1 + Real.exp ((3 / 2) * ℓr x)) :=
            ENNReal.ofReal_le_ofReal (h3.le.trans h4)
        _ = 1 + ENNReal.ofReal (Real.exp ((3 / 2) * ℓr x)) := by
            rw [ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le, ENNReal.ofReal_one]
        _ ≤ 1 + F x := add_le_add le_rfl (hℓF x)
    · exact Or.inl hx
  have hgc : ρs I.G.goodᶜ = 0 := by
    rw [hρs, Measure.map_apply (measurable_smul_unitArea _) I.G.measurableSet_good.compl]
    have e : (fun x => SL2.aSL (-(s : ℝ)) • x) ⁻¹' I.G.goodᶜ = I.G.goodᶜ := by
      ext x
      simp only [mem_preimage, mem_compl_iff]
      rw [I.G.smul_mem_good_iff]
    rw [e]
    exact ae_iff.1 hgood
  have hmk := mul_meas_ge_le_lintegral₀ (μ := ρs)
    (f := fun x => 1 + F x) (measurable_const.add hm).aemeasurable
    (ENNReal.ofReal a)
  have hint : ∫⁻ x, 1 + F x ∂ρs ≤ 1 + Cs := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    exact add_le_add le_rfl (hCj s)
  have hmass : ρs {x | ∃ σ ∈ Icc (-1 : ℝ) 1, ∃ p q,
      T < |I.G.relCocycle.M (SL2.uSL σ) x p q|} * ENNReal.ofReal a ≤ 1 + Cs := by
    calc _ ≤ (ρs I.G.goodᶜ + ρs {x | ENNReal.ofReal a ≤ 1 + F x}) *
          ENNReal.ofReal a := by
          gcongr
          exact (measure_mono hsub).trans (measure_union_le _ _)
      _ = ENNReal.ofReal a * ρs {x | ENNReal.ofReal a ≤ 1 + F x} := by
          rw [hgc, zero_add, mul_comm]
      _ ≤ 1 + Cs := hmk.trans hint
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCs⟩) hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0.le,
    ENNReal.toReal_add ENNReal.one_ne_top hCs, ENNReal.toReal_one] at hreal
  have hTc : a = T ^ c / K ^ c := by
    rw [ha, Real.div_rpow (by linarith) hK0.le]
  have hTpos : 0 < T ^ c := Real.rpow_pos_of_pos (by linarith) c
  have hKpos : 0 < K ^ c := Real.rpow_pos_of_pos hK0 c
  change ρs.real _ ≤ _
  rw [measureReal_def]
  rw [← le_div_iff₀ ha0] at hreal
  refine hreal.trans (le_of_eq ?_)
  rw [hTc, Real.rpow_neg (by linarith)]
  field_simp

/-- **`CzMom`** for a log-height with a uniform moment -/
theorem czMom {G : Cover (g := g) (κ := κ) μ} (RW : RelWalk G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    {F : unitAreaLocus A → ℝ≥0∞} (hF : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, F y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (ℓr : unitAreaLocus A → ℝ) (hℓr : ∀ k : ℕ, Measurable fun x => ℓr (SL2.aSL k • x))
    (hℓF : ∀ x, ENNReal.ofReal (Real.exp ((3 / 2) * ℓr x)) ≤ F x)
    {C₀ qm : ℝ} (hC₀ : 0 < C₀) (hqm : 0 ≤ qm)
    (hCz : ∀ x, RW.SI.Cz x ≤ C₀ * Real.exp (qm * ℓr x)) : CzMom RW ν := by
  obtain ⟨C, hC, hCs⟩ := hF
  have hℓ : Measurable ℓr := by
    have h := hℓr 0
    simpa only [Nat.cast_zero, SL2.aSL_zero, one_smul] using h
  refine ⟨fun x => max (ℓr x) 0, C₀, qm + 1, 3 / 2, 1 + C, hℓ.max measurable_const, hC₀,
    by linarith, by norm_num, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC⟩, fun x => ?_,
    fun M => ?_⟩
  · refine (hCz x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀.le)
    have h1 : ℓr x ≤ max (ℓr x) 0 := le_max_left _ _
    have h2 : 0 ≤ max (ℓr x) 0 := le_max_right _ _
    nlinarith
  · have hpr : IsProbabilityMeasure (ν.map fun x : unitAreaLocus A => SL2.aSL (-(M : ℝ)) • x) :=
      backwardClass_prob measurable_smul_unitArea ν ⟨(M : ℝ), Nat.cast_nonneg _, rfl⟩
    refine le_trans (lintegral_mono (g := fun x => 1 + F x) fun x => ?_) ?_
    · rcases le_total (ℓr x) 0 with h | h
      · change ENNReal.ofReal (Real.exp (3 / 2 * max (ℓr x) 0)) ≤ _
        rw [max_eq_right h, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
        exact le_self_add
      · change ENNReal.ofReal (Real.exp (3 / 2 * max (ℓr x) 0)) ≤ _
        rw [max_eq_left h]
        exact (hℓF x).trans le_add_self
    · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact add_le_add le_rfl (hCs M)

/-- **the visit premises** for `e^{3ℓ/2} ≤ 1 + sys^{-3/2}` -/
theorem visitPrem {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hdr : 1 ≤ I.G.V.N - 2 + I.G.V.r)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : ∀ j : ℕ, I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl)
    (RW : RelWalk I.G) (BL : BaseLaw RW) (hBL : BL.ρ = ν)
    (ℓr : unitAreaLocus A → ℝ) (hℓr : ∀ k : ℕ, Measurable fun x => ℓr (SL2.aSL k • x))
    (hℓsys : ∀ x, ENNReal.ofReal (Real.exp ((3 / 2) * ℓr x)) ≤ 1 + 𝔐.sysInv (3 / 2) x)
    {C₀ qm : ℝ} (hC₀ : 0 < C₀) (hqm : 0 ≤ qm)
    (hCz : ∀ x, RW.SI.Cz x ≤ C₀ * Real.exp (qm * ℓr x)) :
    VisitPrem RW BL (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) where
  prob := by rw [hBL]; infer_instance
  good := by rw [hBL]; exact hgood
  CM := by rw [hBL]; exact czMom RW ν (integral_one_add ν hsys) ℓr hℓr hℓsys hC₀ hqm hCz
  LT := by
    rw [hBL]
    exact liftTail_stratum hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys hheight hgood
      Fl hFl _ le_rfl
  HI := by
    rw [hBL]
    exact invTail_stratum hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys hheight hgood hdr
  grow := by
    rw [hBL]
    exact Sat9Rel.growTail_stratum hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys hheight
      hgood hdr
  flag := by
    rw [hBL]
    have h0 : (ν.map fun y => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = ν := by
      simp only [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul, Measure.map_id']
    exact fun J => Sat9Rel.ae_flagAt hg hκ x₀ I FI ν hgood Fl (h0 ▸ hFl 0) J (hFl J)

/-! ### The log-height `ℓ⁺` -/

lemma ofReal_exp_logSys_le (𝔐 : SurfaceModel g κ A) {p : ℝ} (hp : 0 < p) (x : unitAreaLocus A) :
    ENNReal.ofReal (Real.exp (p * logSys 𝔐 x)) ≤ 1 + 𝔐.sysInv p x := by
  unfold logSys
  rcases le_total (𝔐.logSysInv x) 0 with h | h
  · rw [max_eq_right h, mul_zero, Real.exp_zero, ENNReal.ofReal_one]; exact le_self_add
  · rw [max_eq_left h]
    exact (SurfaceModel.ofReal_exp_logSysInv_le_rpow 𝔐 hp x).trans le_add_self

lemma measurable_logSys_smul (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) (k : ℕ) :
    Measurable fun x : unitAreaLocus A => logSys 𝔐 (SL2.aSL k • x) :=
  (𝔐.measurable_logSysInv_smul hg hκ k).max measurable_const

/-- the moment of `ℓ⁺` under the invariant measure ([NRW20, Theorem 2.3]) -/
theorem hmom_logSys (𝔐 : SurfaceModel g κ A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (1 * logSys 𝔐 (SL2.aSL k • x))) ∂μ ≤
      1 + ∫⁻ x, 𝔐.sysInv 1 x ∂μ := by
  have := hμ.isProbabilityMeasure
  have h1 : ∀ x : unitAreaLocus A, ENNReal.ofReal (Real.exp (1 * logSys 𝔐 (SL2.aSL k • x))) ≤
      1 + ENNReal.ofReal (Real.exp (1 * 𝔐.logSysInv (SL2.aSL k • x))) := fun x => by
    unfold logSys
    rcases le_total (𝔐.logSysInv (SL2.aSL k • x)) 0 with h | h
    · rw [max_eq_right h, mul_zero, Real.exp_zero, ENNReal.ofReal_one]; exact le_self_add
    · rw [max_eq_left h]; exact le_add_self
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
  exact add_le_add le_rfl (NRW20.hmom_of_axiom 𝔐 μ hμ k)

/-- **`OseledetsRelA`** from the spectrum of `𝓑` and the operator bound in terms of `ℓ⁺` -/
theorem oseledetsRelA {𝔐 : SurfaceModel g κ A} (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (G : Cover (g := g) (κ := κ) μ)
    {C₁ q₁ : ℝ} (hq₁ : 0 ≤ q₁)
    (hMg : ∀ (h : SL(2, ℝ)), ∀ z ∈ G.good, ∀ w : StageRelV6.Vrel G,
      ‖StageRelV6.relArel G h z w‖ ≤ C₁ * Real.exp (q₁ * logSys 𝔐 z) * RelFlat.sz h ^ 3 * ‖w‖)
    {Λ : ℝ} (hspec : RelSpectrum G ((G.V.N - 2) / 2) Λ) :
    OseledetsRelA G ((G.V.N - 2) / 2) ((G.V.N - 2) / 2 + G.V.r) Λ := by
  have hpos : ∀ h : SL(2, ℝ), Integrable (fun x => logPlusNorm (G.relCocycle.M h x)) μ := by
    intro h
    have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    refine Integrable.mono' ((integrable_const (Real.log (max 1
      (((G.V.N - 2 + G.V.r : ℕ) : ℝ) ^ 2 * (|C₁| * RelFlat.sz h ^ 3))))).add
      ((Sat6.integrable_logSysInv_pos hg hκ 𝔐 hμ herg).const_mul q₁))
      (measurable_logPlusNorm_comp (G.measurable_relM' h)).aestronglyMeasurable ?_
    filter_upwards [G.ae_Ωs, Measure.support_mem_ae (μ := μ)] with x h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ logPlusNorm (G.relCocycle.M h x) from
      Real.log_nonneg (le_max_left _ _))]
    refine (Sat6.logPlusNorm_rel_le hq₁ hMg h ⟨h1, h2⟩).trans (le_of_eq ?_)
    simp only [logSys, max_eq_left (le_max_right (𝔐.logSysInv x) 0), Pi.add_apply]
  refine { int_pos := hpos _, int_neg := ?_, spec := hspec, hdim₀ := Sat6.dim_count G.V }
  simp_rw [Sat6.relM_inv]
  have hmp : ∀ h : SL(2, ℝ), MeasurePreserving (fun x : unitAreaLocus A => h • x) μ μ := fun h =>
    ⟨(continuous_const_smul h).measurable, hinvR_of_affine μ hμ h⟩
  exact (hmp _).integrable_comp_of_integrable (hpos _)

end Sat10Top
end RationalBilliards
