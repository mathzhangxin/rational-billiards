/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec04_Lemmas41_42
import RationalBilliards.Sec04_Walks.TimeOneMap
import RationalBilliards.Sec01_Theorems.IntrinsicOrbitClosure

/-!
# Proposition 4.4 for the points of a stratum

* `Setting.μM`: the affine measure on the finite cover `M̃ / Γ` of `M`;
* `Setting.prop_4_4` (tex 1555–1564): individual backward averages, for `h ∈ C_c(M̃ / Γ)`;
* `Setting.lemma_12_1_box` (tex 4997–5024): Lemma 12.1 for the affine measure of an orbit closure.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) the affine probability measure on the finite cover `M̃ / Γ` of `M`: the lift of `μ`.  It is
the only measure on `M̃ / Γ` with image `μ` (`eq_μM`), since almost every point has one branch (tex
1006–1012). -/
noncomputable def μM : Measure S.Base := S.μ.map (τB S.FI)

theorem ae_good : ∀ᵐ x ∂S.μ, x ∈ S.I.G.good := by
  filter_upwards [S.I.G.ae_Ωs, Measure.support_mem_ae (μ := S.μ)] with x h1 h2 using ⟨h1, h2⟩

theorem isProb_μM : IsProbabilityMeasure S.μM :=
  haveI := S.isProb
  (Measure.isProbabilityMeasure_map_iff (measurable_τB S.FI).aemeasurable).2 inferInstance

/-- two points of `M̃ / Γ` over one point of the single-branch locus are equal -/
theorem base_inj {x : unitAreaLocus S.P.A} (hx : x ∈ S.I.G.good) {Y Y' : S.Base}
    (h : S.pr Y = x) (h' : S.pr Y' = x) : Y = Y' := by
  have h0 : ∀ Y : S.Base, S.pr Y = x → S.I.G.pr (secB S.FI Y) = x := fun Y h => by
    rw [← h]; conv_rhs => rw [← toBase_secB S.FI Y]
    rfl
  obtain ⟨γ, hγ⟩ := S.I.G.fiber (secB S.FI Y) (secB S.FI Y') (by rw [h0 Y h, h0 Y' h'])
    (by rw [h0 Y h]; exact hx.1)
  rw [← toBase_secB S.FI Y, ← toBase_secB S.FI Y', ← hγ, toBase_deck]

/-- **a measure on `M̃ / Γ` with image `μ` is `μM`** -/
theorem eq_μM {σ : Measure S.Base} (h : σ.map S.pr = S.μ) : σ = S.μM :=
  Sat20.measure_lift_unique (continuous_proj S.FI 0) (measurable_τB S.FI)
    (S.ae_good.mono fun _ hx => proj_τB S.FI hx)
    (S.ae_good.mono fun _ hx _ _ h1 h2 => S.base_inj hx h1 h2) h

/-- the time-one map is ergodic for the affine measure on `M̃ / Γ` -/
theorem ergodic_μM : Ergodic (fun Y : S.Base => SL2.aSL 1 • Y) S.μM := by
  have hprob := S.isProb
  have hs : IsQuadraticConeScaling S.P.A := S.P.str.periodManifold.isQuadraticConeScaling
  have hlc : LocallyCompactSpace (unitAreaLocus S.P.A) :=
    (isClosed_unitAreaLocus S.P.A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hmet : TopologicalSpace.MetrizableSpace (unitAreaLocus S.P.A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus S.P.A)
  have : S.μ.InnerRegularCompactLTTop := inferInstance
  have : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus S.P.A) S.μ :=
    S.hμ.affine.smulInvariantMeasure_sl2
  have := S.hμ.ergodic
  have he := ergodic_aSL_one S.μ
  have hτ := measurable_τB S.FI
  have hm : Measurable fun Y : S.Base => SL2.aSL 1 • Y := (continuous_const_smul _).measurable
  have hm' : Measurable fun x : unitAreaLocus S.P.A => SL2.aSL 1 • x :=
    (continuous_const_smul _).measurable
  have hcomm : ∀ᵐ x ∂S.μ, τB S.FI (SL2.aSL 1 • x) = SL2.aSL 1 • τB S.FI x :=
    S.ae_good.mono fun x hx => τB_smul S.FI _ hx
  have hmp : MeasurePreserving (fun Y : S.Base => SL2.aSL 1 • Y) S.μM S.μM := by
    refine ⟨hm, ?_⟩
    rw [μM, Measure.map_map hm hτ]
    have e : S.μ.map ((fun Y : S.Base => SL2.aSL 1 • Y) ∘ τB S.FI) =
        S.μ.map (τB S.FI ∘ fun x => SL2.aSL 1 • x) :=
      Measure.map_congr (hcomm.mono fun x hx => hx.symm)
    rw [e, ← Measure.map_map hτ hm', he.toMeasurePreserving.map_eq]
  refine ⟨hmp, ⟨fun C hC hinv => ?_⟩⟩
  have h0 : ∀ᵐ Y ∂S.μM, SL2.aSL 1 • Y ∈ C ↔ Y ∈ C := hinv
  have hC' : NullMeasurableSet (τB S.FI ⁻¹' C) S.μ :=
    hC.preimage ⟨hτ.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have h1 : (fun x => SL2.aSL 1 • x) ⁻¹' (τB S.FI ⁻¹' C) =ᵐ[S.μ] τB S.FI ⁻¹' C := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hcomm, ae_of_ae_map hτ.aemeasurable h0] with x hx hx'
    change τB S.FI (SL2.aSL 1 • x) ∈ C ↔ τB S.FI x ∈ C
    rw [hx]
    exact hx'
  have h2 := he.toPreErgodic.aeconst_set hC' h1
  rw [eventuallyEmptyOrUniv_iff'] at h2 ⊢
  rcases h2 with h2 | h2
  · refine Or.inl (ae_eq_empty.2 ?_)
    rw [μM, Measure.map_apply₀ hτ.aemeasurable hC]
    exact ae_eq_empty.1 h2
  · refine Or.inr (ae_eq_univ.2 ?_)
    rw [μM, Measure.map_apply₀ hτ.aemeasurable hC.compl]
    exact ae_eq_univ.1 h2

/-- **the mean of a test function under an invariant measure that avoids the loci** (tex 1500–1505,
1578–1586): a probability measure on `M̃ / Γ` that is invariant under `U` and `a_1` and gives no
mass to the loci of `𝒜_M` has the means of the affine measure -/
theorem mean_eq (σ : Measure S.Base) [IsProbabilityMeasure σ]
    (hU : ∀ t : ℝ, σ.map (fun z => SL2.uSL t • z) = σ) (hA : σ.map (fun z => SL2.aSL 1 • z) = σ)
    (hN : ∀ a, σ {z | S.ht a (S.pr z) = ∞} = 0) (h : S.Base → ℝ) (hh : Continuous h) {b : ℝ}
    (hb : ∀ y, |h y| ≤ b) : ∫ z, h z ∂σ = ∫ y, h y ∂S.μM := by
  have := S.coverFacts
  have := S.isProb_μM
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : S.Base => g • z := fun g =>
    (continuous_const_smul g).measurable
  have hact : Measurable fun p : ℝ × S.Base => SL2.aSL (-p.1) • p.2 :=
    ((SL2.continuous_aSL.comp continuous_fst.neg).smul continuous_snd).measurable
  have hprob := isProbabilityMeasure_avgBack σ
  have hNb : ∀ a, avgBack σ {z | S.ht a (S.pr z) = ∞} = 0 := by
    intro a
    have hme : MeasurableSet {z : S.Base | S.ht a (S.pr z) = ∞} :=
      ((S.ht_reg a).lsc.measurable.comp (continuous_proj S.FI 0).measurable)
        (measurableSet_singleton ∞)
    rw [avgBack_apply hact σ hme]
    have e : ∀ t : ℝ, (fun z : S.Base => SL2.aSL (-t) • z) ⁻¹' {z | S.ht a (S.pr z) = ∞} =
        {z | S.ht a (S.pr z) = ∞} := by
      intro t
      ext z
      simp only [mem_preimage, mem_ofPred_eq, proj_smul, (S.ht_reg a).eq_top_iff]
      exact excludedLoci_smul_iff a _ _
    simp only [e, hN a, lintegral_zero]
  have hproj := map_proj_eq S.FI 0 S.hg S.hκ S.P.𝔐 S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support
    S.hdec S.hdich S.huniq S.ht S.ht_reg (avgBack σ) (avgBack_map_u hact hmeas σ hU)
    (avgBack_map_a hact hmeas σ hA) hNb
  exact integral_eq_of_avgBack_eq S.ergodic_μM hA (S.eq_μM hproj) h hh hb

/-- the walk of Section 4 on `M̃ / Γ`, with the heights of `𝒜_M` -/
noncomputable abbrev gB : GrowthSetup S.Base S.Loci :=
  growthSetup S.FI 0 (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀

/-- the walk started at `X ∼ ρ_N` has bounded mean heights for `N` steps (tex 1306–1312): its
`j`-th point has the law `ρ_{N-j}` up to a horocyclic shear -/
theorem admissible_base {Cb : S.Loci → ℝ≥0∞} {ρ : Measure S.Base} (hρ : S.Law Cb ρ) (N : ℕ) :
    S.gB.toWalkSetup.Admissible Cb N (ρ.map fun z => SL2.aSL (-(N : ℝ)) • z) := by
  intro j hj a
  have hZ : ∀ g : SL(2, ℝ), Measurable fun z : S.Base => g • z := fun g =>
    (continuous_const_smul g).measurable
  have := hρ.prob
  have hinv := PlaneBundle.map_aSL_invariant hZ ρ hρ.uInv (-(N : ℝ))
  have : IsProbabilityMeasure (ρ.map fun z => SL2.aSL (-(N : ℝ)) • z) :=
    (Measure.isProbabilityMeasure_map_iff (hZ _).aemeasurable).2 inferInstance
  have hend := S.gB.map_endpoint_of_invariant _ hinv j
  have hfπ : Measurable fun z : S.Base => S.ht a (S.pr z) :=
    (S.ht_reg a).lsc.measurable.comp (continuous_proj S.FI 0).measurable
  have e : (j : ℝ) + -(N : ℝ) = -(((N - j : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hj]; ring
  calc ∫⁻ p, S.gB.toWalkSetup.f a (walk S.gB.toWalkSetup.T j p.1 p.2)
        ∂(S.gB.toWalkSetup.law (ρ.map fun z => SL2.aSL (-(N : ℝ)) • z))
      = ∫⁻ p, S.ht a (S.pr (stepProd j (fun i => clamp2 (p.1 i)) • p.2))
        ∂(S.gB.toWalkSetup.law (ρ.map fun z => SL2.aSL (-(N : ℝ)) • z)) := by
        refine lintegral_congr fun p => ?_
        rw [S.gB.walk_toWalkSetup]
        rfl
    _ = ∫⁻ z, S.ht a (S.pr z) ∂((ρ.map fun z => SL2.aSL (-(N : ℝ)) • z).map
          fun z => SL2.aSL (j : ℝ) • z) := by
        rw [← hend, lintegral_map hfπ (S.gB.measurable_endpoint j)]
    _ = ∫⁻ z, S.ht a (S.pr z) ∂(ρ.map fun z => SL2.aSL (-(((N - j : ℕ) : ℝ))) • z) := by
        rw [Measure.map_map (hZ _) (hZ _)]
        congr 2
        funext z
        simp only [Function.comp_apply]
        rw [← mul_smul, SL2.aSL_mul, e]
    _ ≤ Cb a := hρ.height (N - j) a

/-- **Proposition 4.4 (Individual backward averages)** (tex 1555–1564).  Let `h` be a real
continuous function of compact support on the finite cover `M̃ / Γ` of `M` (a function on `M` is one
that is constant on the fibres).  `ρ` runs through the measures of Section 4 with given bounds `Cb`
(`Law`), `ρ_i = (a_{-i})_* ρ`.

1. For `ε > 0` there are `C` and `c > 0` such that for all `ρ`, `i` and `N ≥ 1`, for `Y ∼ ρ_i`,
   `ℙ{|N⁻¹ ∑_{j=1}^N h(a_{-j} Y) - μ(h)| ≥ ε} ≤ C e^{-cN}`.
2. For `ρ_i`-almost every `Y` the backward empirical measures `N⁻¹ ∑_{j=1}^N δ_{a_{-j} Y}`, `N → ∞`,
   converge weakly to `μ`: `N⁻¹ ∑_{j=1}^N φ(a_{-j} Y) → μ(φ)` for **all** bounded continuous `φ` on
   `M̃ / Γ` at once; in particular their images in the stratum converge to `μ`. -/
theorem prop_4_4 (Cb : S.Loci → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    (∀ h : S.Base → ℝ, Continuous h → HasCompactSupport h → ∀ ε > 0,
      ∃ C c : ℝ, 0 < c ∧ ∀ ρ : Measure S.Base, S.Law Cb ρ → ∀ i N : ℕ, 1 ≤ N →
        (ρ.map fun x => SL2.aSL (-(i : ℝ)) • x).real
            {Y | ε ≤ |(N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • Y) -
              ∫ y, h y ∂S.μM|} ≤ C * Real.exp (-c * N)) ∧
    ∀ ρ : Measure S.Base, S.Law Cb ρ → ∀ i : ℕ,
      ∀ᵐ Y ∂(ρ.map fun x => SL2.aSL (-(i : ℝ)) • x), ∀ φ : S.Base →ᵇ ℝ,
        Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 N, φ (SL2.aSL (-(j : ℝ)) • Y)) atTop
          (𝓝 (∫ y, φ y ∂S.μM)) := by
  have := S.isProb_μM
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : S.Base => g • z := fun g =>
    (continuous_const_smul g).measurable
  have hmean : ∀ (h : S.Base → ℝ), Continuous h → ∀ b : ℝ, (∀ y, |h y| ≤ b) →
      ∀ ν : Measure S.Base, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | S.gB.f a z = ∞} = 0) → ∫ z, h z ∂ν = ∫ y, h y ∂S.μM :=
    fun h hh b hb ν hν hU hA hN => S.mean_eq ν hU hA hN h hh hb
  refine ⟨fun h hh hK ε hε => ?_, fun ρ hρ i => ?_⟩
  · obtain ⟨b, hb⟩ := hK.exists_bound_of_continuous hh
    obtain ⟨C, c, hc, H⟩ := S.gB.backward_averages_endpoint h hh hb
      (fun _ hε => Top2Gen.unif_uSL_of_compact hh hK
        (fun y hy => image_eq_zero_of_notMem_tsupport hy) hε) _ (hmean h hh b hb) hε Cb hCb
    refine ⟨C, c, hc, fun ρ hρ i N hN => ?_⟩
    have hi := hρ.earlier i
    refine le_of_eq_of_le ?_ (H N _ hi.prob hi.uInv (S.admissible_base hi N))
    congr 1
    ext Y
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [mem_ofPred_eq]
    rw [show (N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • Y) - ∫ y, h y ∂S.μM =
      (∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • Y) - N * ∫ y, h y ∂S.μM) / N by
        field_simp, abs_div, abs_of_pos hN0, le_div_iff₀ hN0]
  · have hi := hρ.earlier i
    have := hi.prob
    obtain ⟨V, hV, hVc⟩ := Top2Gen.exists_approx_relcompact (Z := S.Base)
    have key : ∀ s : Finset ℕ, ∀ j : ℕ, ∀ᵐ Y ∂(ρ.map fun x => SL2.aSL (-(i : ℝ)) • x),
        Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, approxIndicator (V s) j
          (SL2.aSL (-(k : ℝ)) • Y)) / N) atTop (𝓝 (∫ y, approxIndicator (V s) j y ∂S.μM)) := by
      intro s j
      have hcs : ∀ y ∉ closure (V s), approxIndicator (V s) j y = 0 := fun y hy =>
        approxIndicator_of_notMem j fun h => hy (subset_closure h)
      exact S.gB.ae_tendsto_backward_averages _ (continuous_approxIndicator _ _)
        (abs_approxIndicator_le _ _) (fun _ hε => Top2Gen.unif_uSL_of_compact
          (continuous_approxIndicator _ _) (hVc s) hcs hε) _
        (hmean _ (continuous_approxIndicator _ _) 1 (abs_approxIndicator_le _ _)) Cb hCb _
        hi.uInv (S.admissible_base hi)
    filter_upwards [ae_all_iff.2 fun s => ae_all_iff.2 (key s)] with Y hY φ
    -- the empirical measures
    let ρ' : ProbabilityMeasure S.Base := ⟨S.μM, inferInstance⟩
    have hem : ∀ N : ℕ, ∀ f : S.Base → ℝ, Continuous f →
        ∫ y, f y ∂(∑ k ∈ Finset.Icc 1 N, (N : ℝ≥0∞)⁻¹ • Measure.dirac (SL2.aSL (-(k : ℝ)) • Y)) =
          (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f (SL2.aSL (-(k : ℝ)) • Y) := by
      intro N f hf
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      rw [integral_finsetSum_measure fun k _ =>
        (integrable_dirac (by simp)).smul_measure (by simp [hN.ne']), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        smul_eq_mul]
    let P : ℕ → ProbabilityMeasure S.Base := fun N => if hN : 0 < N then
      ⟨∑ k ∈ Finset.Icc 1 N, (N : ℝ≥0∞)⁻¹ • Measure.dirac (SL2.aSL (-(k : ℝ)) • Y), ⟨by
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
          smul_eq_mul, mul_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (by simp [hN.ne']) (by simp)⟩⟩ else ρ'
    have hP : ∀ N, 0 < N → (P N : Measure S.Base) =
        ∑ k ∈ Finset.Icc 1 N, (N : ℝ≥0∞)⁻¹ • Measure.dirac (SL2.aSL (-(k : ℝ)) • Y) := by
      intro N hN
      simp [P, hN]
    have hlim : Tendsto P atTop (𝓝 ρ') := by
      refine tendsto_of_approx hV ρ' P fun s j => ((hY s j).congr' ?_)
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [hP N hN, hem N _ (continuous_approxIndicator _ _), div_eq_inv_mul]
    refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) φ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [hP N hN, hem N _ φ.continuous]

/-- "`h ∈ C_c(M)` read downstairs": a function of compact support on `M`, composed with the finite
map `M̃ / Γ → M`, has compact support, so that `prop_4_4` applies to it -/
theorem hasCompactSupport_comp_pr {h₀ : unitAreaLocus S.P.A → ℝ} (h : HasCompactSupport h₀) :
    HasCompactSupport fun Y : S.Base => h₀ (S.pr Y) :=
  HasCompactSupport.intro (isCompact_preimage_proj S.FI 0 h) fun _ hY =>
    image_eq_zero_of_notMem_tsupport fun hc => hY hc

/-- its mean on `M̃ / Γ` is the mean of `h₀` under `μ` -/
theorem integral_comp_pr {h₀ : unitAreaLocus S.P.A → ℝ} (hh : Continuous h₀) :
    ∫ Y, h₀ (S.pr Y) ∂S.μM = ∫ x, h₀ x ∂S.μ := by
  refine (integral_map (measurable_τB S.FI).aemeasurable (f := fun Y => h₀ (S.pr Y))
    (hh.comp (continuous_proj S.FI 0)).aestronglyMeasurable).trans ?_
  exact integral_congr_ae (S.ae_good.mono fun x hx => congrArg h₀ (proj_τB S.FI hx))

/-- **Lemma 12.1 for every orbit closure** (tex 4997–5024): a product box `B` for `μ` with the
properties of Section 12.2 exists, together with a lift to the marked cover, and for each such box
the functions `F_t(y) = ∫_O f(a_t Z(p, y)) dL_y(p)`, `t ≥ 0`, `f ∈ C_c`, are equicontinuous on `I`
and converge to `μ(f)` uniformly on every compact subset of `I`, as `t → ∞` through the real
numbers. -/
theorem lemma_12_1_box :
    (∃ (B : Theorem18Top.ProductBox (unitAreaLocus S.P.A)) (Wt : Set S.I.G.Mt),
      B.IsRegular S.μ ∧ SectionToBox.IsBoxLift S.I.G.toSectionData B Wt) ∧
    ∀ B : Theorem18Top.ProductBox (unitAreaLocus S.P.A), B.IsRegular S.μ →
      ∀ f : unitAreaLocus S.P.A → ℝ, Continuous f → HasCompactSupport f →
      (∀ y ∈ B.I, ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → ∀ y' ∈ B.I, dist y y' < δ →
        |B.leafAvg f t y - B.leafAvg f t y'| < ε) ∧
      ∀ K : Set B.T, IsCompact K → K ⊆ B.I →
        TendstoUniformlyOn (fun (t : ℝ) y => B.leafAvg f t y) (fun _ => ∫ x, f x ∂S.μ) atTop K :=
  have := S.coverFacts
  ⟨Sat9Box.exists_box (Sat10Top.rsys_lb S.hg S.hκ S.P.𝔐 S.hμ.affine S.hμ.ergodic) S.I.G
    S.FI.proper S.I.shear S.hμ.affine,
    fun _ hB _ hf hfs => lemma_12_1 S.hμ.affine S.hμ.ergodic hB hf hfs⟩

end Setting

end Sat21
end RationalBilliards
