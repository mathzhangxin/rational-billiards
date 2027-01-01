/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.RetainedCentres

/-!
# The measures `Θ` of (7.7) up to a null set of centres

The coordinates (7.7) have a meaning where the frames of the stage are direct, that is at almost
every centre. `RayVersion`: a measurable family defined everywhere that agrees with `Θ` at almost
every centre ("Use one version", tex 2680–2705); Lemma 7.17 and the retention of the terminal
centres (tex 3353–3366) for it.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology CompactlySupported MatrixGroups

namespace RationalBilliards
namespace Sat13Disc

open Dynamics Moduli StratumCharts StageChartsV2 StratumExp Meas77 StratumDisc2 Thm18

section Retention

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]
  {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ}

/-- **The retention of the terminal centres** (tex 3353–3366) for rays which are measurable off a
null set (`Θ' = Θ` almost surely, `Θ'` measurable). -/
theorem exists_partner_retention_ae (D : ChartsR ρ W Bst) (Θt Θ' : X → Measure (ℝ × ℝ × Q))
    [∀ x, IsFiniteMeasureOnCompacts (Θ' x)]
    (hΘtm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun x => ∫ z, f z ∂(Θ' x))
    (he : ∀ᵐ x ∂ρ, Θt x = Θ' x)
    (hlocT : ∀ᵐ x ∂ρ, ∃ U ∈ 𝓝 (gOne : ℝ × ℝ × ℝ × Q), ∀ p ∈ U, p.2.1 ≠ 0 →
      PreservesRay (Θt x) (gAct p) → gAct p 0 = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ Bad : Set (D.𝒜 × D.Xs), MeasurableSet Bad ∧
      (∀ y : D.𝒜 × D.Xs, y ∉ Bad → LocSymBall (Θt (D.θ (D.tm y.1) y)) r) ∧
      ∀ j, ρ.map (D.ι j) Bad ≤ ε := by
  obtain ⟨r, hr0, Bad, hBm, hBl, hBj⟩ := Sat8Rays.exists_partner_retention_terminal D Θ' hΘtm
    (by filter_upwards [hlocT, he] with x h1 h2; rwa [← h2]) hε
  obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 he)
  set BadY : Set (D.𝒜 × D.Xs) := {y | D.θ (D.tm y.1) y ∈ N} with hBadY
  have hBadYm : MeasurableSet BadY := by
    have e : BadY = ⋃ j : ℕ, {y | D.tm y.1 = j} ∩ D.θ j ⁻¹' N := by
      ext y
      simp only [hBadY, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩
    rw [e]
    exact MeasurableSet.iUnion fun j =>
      (D.htm.comp measurable_fst (measurableSet_singleton j)).inter (D.hθm j hNm)
  refine ⟨r, hr0, Bad ∪ BadY, hBm.union hBadYm, fun y hy => ?_, fun j => ?_⟩
  · have h1 : D.θ (D.tm y.1) y ∉ N := fun h => hy (Or.inr h)
    have h2 : Θt (D.θ (D.tm y.1) y) = Θ' (D.θ (D.tm y.1) y) := by
      by_contra h
      exact h1 (hNs h)
    rw [h2]
    exact hBl y fun h => hy (Or.inl h)
  · have h0 : ρ.map (D.ι j) BadY = 0 := by
      rw [Measure.map_apply (D.hι j) hBadYm]
      refine measure_mono_null (t := N ∪ D.ι j ⁻¹' (D.Hc j)ᶜ) (fun ω hω => ?_)
        (measure_union_null hN0 (D.hHc_ae j))
      by_cases hH : D.ι j ω ∈ D.Hc j
      · left
        have h1 : D.θ (D.tm (D.ι j ω).1) (D.ι j ω) ∈ N := hω
        rwa [D.htmι j ω, D.hθ j ω hH] at h1
      · exact Or.inr hH
    exact (measure_union_le _ _).trans (by rw [h0, add_zero]; exact hBj j)

end Retention

section Transfer

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-- **A measurable property of almost every center of the labels of the stage holds at the marked
lift of almost every source of the stage** (`map_sec_le_bind_lift`; the lift of `lab z` sees only
the label `lab z`). -/
theorem ae_sec_of_ae_lift (ν : Measure (unitAreaLocus A)) (hνM : ν (μ.support)ᶜ = 0)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hL : LabelData ν lab)
    {S : Set (Measure (unitAreaLocus A))} (hS : MeasurableSet S)
    (hLκ : AEMeasurable (fun z => G.lift (lab z)) ν) {T₀ : Set G.Mt} (hT₀ : MeasurableSet T₀)
    (h : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(G.lift (lab z)), q ∈ T₀) :
    ∀ᵐ x ∂ν, lab x ∈ S → G.sec x ∈ T₀ := by
  set T : Set G.Mt := {q | lab (G.pr q) ∈ S → q ∈ T₀}
  have hTm : MeasurableSet T := by
    have e : T = (lab ∘ G.pr) ⁻¹' Sᶜ ∪ T₀ := by
      ext q
      simp only [T, mem_ofPred_eq, mem_union, mem_preimage, Function.comp, mem_compl_iff]
      tauto
    rw [e]
    exact ((hL.meas.comp G.pr_cont.measurable) hS.compl).union hT₀
  have hbind : ∀ᵐ q ∂(ν.bind fun z => G.lift (lab z)), q ∈ T := by
    refine ae_bind_of_ae ν _ hLκ hTm ?_
    filter_upwards [hL.atom, h] with z hz hs
    by_cases hzS : lab z ∈ S
    · filter_upwards [hs hzS] with q hq' _
      exact hq'
    · filter_upwards [ae_lift_lab_eq G lab hz] with q hq hqS
      exact absurd (hq ▸ hqS) hzS
  have hac : ν.map G.sec ≪ ν.bind fun z => G.lift (lab z) := by
    refine Measure.AbsolutelyContinuous.mk fun T' hT' h0 => ?_
    exact le_antisymm ((map_sec_le_bind_lift ν hνM hL.meas hL.bind hLκ hT').trans h0.le) bot_le
  have h := ae_of_ae_map G.sec_meas.aemeasurable (hac.ae_le hbind)
  filter_upwards [h, measure_eq_zero_iff_ae_notMem.1 hνM] with x hx hsupp hxS
  have hx' : x ∈ μ.support := by simpa using hsupp
  exact hx (by rw [G.pr_sec x hx']; exact hxS)

/-- **One version of the measures `Θ` of (7.7)** (tex 2680–2705, "Use one version on each fiber"):
a family measurable at every center which is `Θ` at almost every center of the labels of the stage,
and at the marked lift of almost every source of the stage. -/
def RayVersion (ν : Measure (unitAreaLocus A)) (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (S : Set (Measure (unitAreaLocus A))) {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [MeasurableSpace Q] (Θ : G.Mt → Measure (ℝ × ℝ × Q)) : Prop :=
  ∃ Θ' : G.Mt → Measure (ℝ × ℝ × Q), (∀ q, IsFiniteMeasureOnCompacts (Θ' q)) ∧
    (∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun q => ∫ z, f z ∂(Θ' q)) ∧
    (∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(G.lift (lab z)), Θ q = Θ' q) ∧
    ∀ᵐ x ∂ν, lab x ∈ S → Θ (G.sec x) = Θ' (G.sec x)

/-- **Lemma 7.17 at the marked terminal points whose label lies in `S`** from one version of the
measures `Θ`. -/
theorem ae_locSym_sec_of_version {B : Type*} {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] {w : ℕ}
    (ν : Measure (unitAreaLocus A)) (hνM : ν (μ.support)ᶜ = 0)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hL : LabelData ν lab)
    {S : Set (Measure (unitAreaLocus A))} (hS : MeasurableSet S)
    (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : G.Mt → (ℝ × ℝ × Q) × (Fin w → ℝ) → G.Mt) (qc : G.Mt → B)
    (lcL : Measure (unitAreaLocus A) → B → Measure G.Mt)
    (hV : RayVersion ν lab S (ThetaM G φ Ψ qc lcL lab))
    (hLκ : AEMeasurable (fun z => G.lift (lab z)) ν)
    (hsymS : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(G.lift (lab z)),
      LocSym (theta77 φ (Ψ q) (lcL (lab z) (qc q)))) :
    ∀ᵐ x ∂ν, lab x ∈ S → LocSym (ThetaM G φ Ψ qc lcL lab (G.sec x)) := by
  obtain ⟨Θ', hc, hm, h1, h2⟩ := hV
  have h := ae_sec_of_ae_lift ν hνM hL hS hLκ (measurableSet_locSym Θ' hm) (by
    filter_upwards [hL.atom, hsymS, h1] with z hz hs hv hzS
    filter_upwards [ae_lift_lab_eq G lab hz, hs hzS, hv hzS] with q hq hq' hq''
    change LocSym (Θ' q)
    rw [← hq'', ThetaM, hq]
    exact hq')
  filter_upwards [h, h2] with x h3 h4 hx
  rw [h4 hx]
  exact h3 hx

end Transfer

end Sat13Disc
end RationalBilliards
