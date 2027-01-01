/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.WedgeBound
import RationalBilliards.Sec11_Relative.PencilAtVisit

/-!
# The compact backward estimate of Section 10.3 from Lemma 5.5

"Since `P_Y` maps into `Y₂^⊥`, the compact backward estimate `d ‖T⁻¹|_{Y₂^⊥}‖ = o_P(1)` …" (tex
4254–4256; (5.3)).

* `BackGood G hd j ω d β`: `d = e^{-j}`; the backward relative cocycle over the segment has norm at
  most `e^R` in the `J` norms (Lemma 5.5 in degree one, `M₁ < 1`); the `J` norms and the rows at the
  two end lifts are bounded; `β` is at least the resulting bound;
* `back_mass`: with `R = (1 - δ) j` the event fails with mass `C e^{-cj}` for the measure of the top
  theorem.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Mix

open Thm18 Thm18.StratumInputs Dynamics Moduli FlatGr Thm18.Cover RelFlat MixedCase
  StageMixedV6 StageCodingV3 StageIncV3 StageDiscV7 Sat9Mix DiscreteAssembly StageMixRelV9

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section Back

variable (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- **The source is good for the backward estimate** (tex 1802–1812, 4254–4256) -/
structure BackGood (j : ℕ) (ω : unitAreaLocus A) (d β : ℝ) : Prop where
  good : ω ∈ G.good
  hdj : d = Real.exp (-(j : ℝ))
  /-- (Lemma 5.5 in degree one: `R = (1 - δ) j`, `back_mass`; G: compactness at the two ends) -/
  bd : ∃ R C₁ C₂ Cr : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ Cr ∧
    extNormSq 1 (G.relCocycle.M (SL2.aSL (-(j : ℝ))) ω) ≤ Real.exp R ^ 2 ∧
    (∀ w, ‖toEn G hd (Psi G (G.sec (SL2.aSL (-(j : ℝ)) • ω)) *ᵥ w)‖ ≤ C₁ * eucl w) ∧
    (∀ w, eucl w ≤ C₂ * ‖toEn G hd (Psi G (G.sec ω) *ᵥ w)‖) ∧
    ‖toEn G hd (rows G 0 ω).1‖ ≤ Cr ∧ ‖toEn G hd (rows G 0 ω).2‖ ≤ Cr ∧
    ‖toEn G hd (rows G j ω).2‖ ≤ Cr ∧
    d * (C₁ * (Real.exp R * (C₂ * (1 + ‖omCLM (omK G hd)‖ * Cr * Cr))) +
      ‖omCLM (omK G hd)‖ * Cr * (d * Cr)) ≤ β

/-- **The compact backward estimate** (tex 4254–4256) -/
theorem BackGood.back {j : ℕ} {ω : unitAreaLocus A} {d β : ℝ} (H : BackGood G hd j ω d β)
    {T : En K.d ≃L[ℝ] En K.d} (hT : ∀ v, T (toEn G hd v) = toEn G hd (G.ρ (γint G j 0 ω) v))
    {v : En K.d} (hv : omCLM (omK G hd) v (T (toEn G hd (rows G j ω).2)) = 0) :
    d * ‖T.symm v‖ ≤ β * ‖v‖ := by
  obtain ⟨R, C₁, C₂, Cr, h1, h2, h3, hE, hA, hB, hx0, hy0, hyj, hβ⟩ := H.bd
  set Ω := omCLM (omK G hd) with hΩ
  set x₀ := toEn G hd (rows G 0 ω).1 with hx₀
  set y₀ := toEn G hd (rows G 0 ω).2 with hy₀
  set yj := toEn G hd (rows G j ω).2 with hyj'
  have hdp : 0 < d := by rw [H.hdj]; exact Real.exp_pos _
  -- `T y = d⁻¹ Y₂`
  have hTy : y₀ = d • T yj := by
    have h := (rows_transport G j 0 H.good).1
    rw [hy₀, h, hyj', hT, map_smul, H.hdj]
    simp
  have e0 : SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := by simp [SL2.aSL_zero]
  have hxy : Ω x₀ y₀ = 1 := by
    rw [hΩ, hx₀, hy₀, form_toEn]
    exact G.dev_area _
  have halt : ∀ u, Ω u u = 0 := fun u => by
    obtain ⟨u', rfl⟩ := (toEn G hd).surjective u
    rw [hΩ, form_toEn, G.V.Ωf_self]
  have hyx : Ω y₀ x₀ = -1 := by rw [antisymm halt, hxy]
  have hvy : Ω v y₀ = 0 := by rw [hTy, map_smul, hv, smul_zero]
  set c := Ω v x₀ with hc
  set w := v + c • y₀ with hw
  have hwx : Ω w x₀ = 0 := by
    rw [hw, map_add, map_smul, _root_.add_apply, _root_.smul_apply, hyx, ← hc]; simp
  have hwy : Ω w y₀ = 0 := by
    rw [hw, map_add, map_smul, _root_.add_apply, _root_.smul_apply, halt, hvy]; simp
  obtain ⟨w', hw'⟩ := (toEn G hd).surjective w
  -- `w ∈ π⁻¹ B` at the terminal point
  have hin : G.inB (G.sec ω) (G.V.absP w') := by
    have key : ∀ u, G.V.Ωf w' u = 0 → G.V.absP u ⬝ᵥ (G.V.J *ᵥ G.V.absP w') = 0 := fun u hu => by
      have h := G.V.Ωf_self (u + w')
      simp only [map_add, LinearMap.add_apply, G.V.Ωf_self, zero_add, add_zero] at h
      rw [hu, zero_add] at h
      exact h
    have hr : rows G 0 ω = G.dev (G.sec ω) := by rw [rows, e0]
    constructor
    · refine key _ ?_
      rw [← hw', hx₀, hΩ, form_toEn, hr] at hwx
      exact hwx
    · refine key _ ?_
      rw [← hw', hy₀, hΩ, form_toEn, hr] at hwy
      exact hwy
  obtain ⟨b, hb⟩ := (mem_range_psiL G _ _).2 hin
  rw [← Psi_mulVec] at hb
  have hγ : γint G j 0 ω = G.deckElt (SL2.aSL (-(j : ℝ))) ω := by
    rw [γint, e0]; congr 2; simp
  have hTw : T.symm w = toEn G hd (Psi G (G.sec (SL2.aSL (-(j : ℝ)) • ω)) *ᵥ
      (G.relCocycle.M (SL2.aSL (-(j : ℝ))) ω *ᵥ b)) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, hT, Matrix.mulVec_mulVec, ← transport_Psi G _ H.good,
      ← Matrix.mulVec_mulVec, hb, ρV_mulVec, hγ, ← hw', map_inv]
    congr 1
    exact ((G.ρ (G.deckElt (SL2.aSL (-(j : ℝ))) ω)).apply_symm_apply w').symm
  have hcv : |c| ≤ ‖Ω‖ * Cr * ‖v‖ := by
    rw [hc, ← Real.norm_eq_abs]
    refine (Ω.le_opNorm₂ _ _).trans ?_
    calc ‖Ω‖ * ‖v‖ * ‖x₀‖ ≤ ‖Ω‖ * ‖v‖ * Cr := by gcongr
      _ = _ := by ring
  have hwn : ‖w‖ ≤ (1 + ‖Ω‖ * Cr * Cr) * ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc ‖v‖ + |c| * ‖y₀‖ ≤ ‖v‖ + ‖Ω‖ * Cr * ‖v‖ * Cr := by gcongr
      _ = _ := by ring
  have hTwn : ‖T.symm w‖ ≤ C₁ * (Real.exp R * (C₂ * ((1 + ‖Ω‖ * Cr * Cr) * ‖v‖))) := by
    rw [hTw]
    refine (hA _).trans (mul_le_mul_of_nonneg_left ?_ h1)
    refine (Sat8Rel.eucl_mulVec_le_ext _ _).trans ?_
    refine mul_le_mul ?_ ?_ (eucl_nonneg _) (Real.exp_pos _).le
    · exact Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, hE⟩
    · refine (hB b).trans (mul_le_mul_of_nonneg_left ?_ h2)
      rw [hb, hw']; exact hwn
  have hTy' : T.symm y₀ = d • yj := by
    rw [ContinuousLinearEquiv.symm_apply_eq, map_smul]; exact hTy
  have hv' : v = w - c • y₀ := by rw [hw, add_sub_cancel_right]
  have hfin : ‖T.symm v‖ ≤ C₁ * (Real.exp R * (C₂ * ((1 + ‖Ω‖ * Cr * Cr) * ‖v‖))) +
      ‖Ω‖ * Cr * ‖v‖ * (d * Cr) := by
    conv_lhs => rw [hv']
    rw [map_sub, map_smul, hTy']
    refine (norm_sub_le _ _).trans (add_le_add hTwn ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hdp]
    gcongr
  calc d * ‖T.symm v‖ ≤ d * _ := mul_le_mul_of_nonneg_left hfin hdp.le
    _ = d * (C₁ * (Real.exp R * (C₂ * (1 + ‖Ω‖ * Cr * Cr))) + ‖Ω‖ * Cr * (d * Cr)) * ‖v‖ := by ring
    _ ≤ β * ‖v‖ := mul_le_mul_of_nonneg_right hβ (norm_nonneg _)

end Back

/-- **The event of Lemma 5.5 in degree one, backward, fails with mass `C e^{-cj}`** (tex 1802–1816,
`M₁ < 1`), for the measure of the top theorem -/
theorem back_mass {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hdr : 1 ≤ I.G.V.N - 2 + I.G.V.r) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ j : ℕ,
      ν {ω | ¬ extNormSq 1 (I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) ω) ≤
        Real.exp ((1 - δ) * j) ^ 2} ≤ ENNReal.ofReal (C * Real.exp (-c * j)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  obtain ⟨C, hC, hCs⟩ := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  let Λ' : ℕ → ℝ := fun b => if b ≤ I.G.V.N - 2 then I.Λ b else 0
  have hΛ' : ∀ b, 0 ≤ Λ' b := fun b => by
    by_cases hb : b ≤ I.G.V.N - 2
    · simp only [Λ', hb, ↓reduceIte]; exact I.Λ_nonneg hb
    · simp only [Λ', hb, ↓reduceIte, le_refl]
  have hΛΛ' : ∀ b ≤ I.G.V.N - 2, I.Λ b = Λ' b := fun b hb => by simp only [Λ', hb, ↓reduceIte]
  have hnorm := RelCocycle.normRates_congr (Λ := I.Λ) (Λ' := Λ') _ _ hΛΛ'
    (Cover.normRates_backwardClass_of_oseledets I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F
      hF ⟨∅, Or.inl rfl⟩ O ν hU hgood Cb hCb (fun j a => hH a j))
  have hstep := I.stepTails_backwardClass hg hκ ν ⟨C, hC, hCs⟩
  have h0 : Λ' 0 < 1 := by
    simp only [Λ', Nat.zero_le, ↓reduceIte, I.Λ_zero]; exact one_pos
  have h1 : Λ' 1 < 1 := by
    by_cases h : 1 ≤ I.G.V.N - 2
    · simp only [Λ', h, ↓reduceIte]; exact I.Λ_one_lt
    · simp only [Λ', h, ↓reduceIte]; exact one_pos
  have hMr : RelCocycle.relRate Λ' (I.G.V.N - 2) I.G.V.r 1 < 1 := by
    unfold RelCocycle.relRate
    split_ifs with hne
    · refine (Finset.sup'_lt_iff _).2 fun b hb => ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Finset.mem_filter.1 hb).2.1 with rfl | rfl
      · exact h0
      · exact h1
    · exact one_pos
  set δ : ℝ := (1 - RelCocycle.relRate Λ' (I.G.V.N - 2) I.G.V.r 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨C', c', hc', hbd⟩ := I.G.relCocycle.ext_norm_bound measurable_smul_unitArea
    (backwardClass ν) (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) Λ' hΛ'
    hnorm hstep hdr hδ0
  refine ⟨δ, C', c', hδ0, hc', fun j => ?_⟩
  have hcl : backwardClass ν ν := by
    refine ⟨0, le_rfl, ?_⟩
    simp only [neg_zero, SL2.aSL_zero, one_smul, Measure.map_id']
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_ (measure_ne_top _ _)).trans (hbd j _ hcl))
  intro x hx
  have hx' := not_le.1 hx
  have hlog := Real.log_lt_log (pow_pos (Real.exp_pos _) 2) hx'
  rw [Real.log_pow, Real.log_exp] at hlog
  change δ * j < |Real.log (extNormSq 1 (I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) x)) / 2 -
    j * RelCocycle.relRate Λ' (I.G.V.N - 2) I.G.V.r 1|
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  have h3 : RelCocycle.relRate Λ' (I.G.V.N - 2) I.G.V.r 1 = 1 - 2 * δ := by rw [hδ]; ring
  rw [h3]
  push_cast at hlog
  linarith

end Sat10Mix
end RationalBilliards
