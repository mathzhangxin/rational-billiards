/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.SectionVolume
import RationalBilliards.Sec10_Mixed.TerminalTruncations
import RationalBilliards.Sec11_Relative.StageMeasureBridge
import RationalBilliards.Sec10_Mixed.PlaqueLabelGeometry
import RationalBilliards.MarkedCover.RegularSectionForLaw

/-!
# The retained sources of a mixed stage

Paper, tex 2926–2933, 4137–4150, 4411–4414: "Choose the compact bounds … to meet their share of
this budget"; "At terminal hits truncate `v̂_Y` above, and its absolute quotient norm away from
zero."

* `exists_srcSet`: **the set `G_s` of the retained sources**, in a compact set of points, with the
  truncation of `v̂ + z₀` and its transversality, at arbitrarily small loss.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Mix

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat12Mix
  Sat13Mix Sat13Com Sat14Mix Sat10Inc GeomAtlas GeomCoords CoordData Sat15Com Sat16Mix
  StageIncV3 DiscreteAssembly MixedAssembly Sat8Rel
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

section Src
variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

/-- at a point with the geometric facts of the stage, a vector `v̂ + z₀` that is off `W + K` is off
`span(x, W)` (tex 4411–4414): both pair to zero with `y`, and `Ω(x, y) = 1` -/
theorem mixAt_ne {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Dl : Lbl I → I.CoordData dw dq} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {q : I.G.Mt} (H : PtGeo Dl Dq top Wst lab q) {C : ℝ}
    (hA : AlphaPin lab Dl Dq q (mixAt lab Dl Dq q) 1 C) (t : ℝ) (u : Fin (dw + 1) → ℝ) :
    mixAt lab Dl Dq q ≠ t • (I.G.dev q).1 + planeAt lab Dl q *ᵥ u := by
  intro h
  have h1 := H.mixU_y
  change I.G.V.Ωf (mixAt lab Dl Dq q) _ = 0 at h1
  rw [h, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, area_one H.hc] at h1
  have h2 := H.Mw_y u
  change I.G.V.Ωf (planeAt lab Dl q *ᵥ u) _ = 0 at h2
  rw [h2, add_zero, smul_eq_mul, mul_one] at h1
  have h3 := hA.low 0 I.G.V.K.zero_mem (-u)
  rw [h, h1, zero_smul, zero_add, zero_add, Matrix.mulVec_neg, add_neg_cancel] at h3
  have h4 : eucl (0 : Fin I.G.V.dV → ℝ) = 0 := by rw [eucl_eq_norm]; simp
  rw [h4, mul_zero] at h3
  exact absurd h3 (by norm_num)

/-- **The retained sources** (C; tex 2926–2933, 4137–4150, 4411–4414): a measurable set `G_s ⊆ G_d` in
a compact set of points, on which `v̂_Y + z₀` is bounded, off `W + K` and off `span(x, W)` with one
constant; its loss is at most `ε` -/
theorem exists_srcSet [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hgν : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hSecR : Sat15Com.SecRegAt I.G ν)
    (hFlm : ∀ k hk, Measurable (Fl k hk)) (hFl : I.IsCanonFlag FI ν Fl)
    {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (hℓl : ℓ = I.G.V.N - 2 - (l + 1 + 1))
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : IsLabelling ν lab) (hL : StratumDisc2.LabelData ν lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp (mixEarlier ν) lab s ℓ Pc.D)
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {Gd : Set (unitAreaLocus A)} (hGdm : MeasurableSet Gd) (hGd1 : ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ Gd)
    {top : Prop} {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (hGeo : ∀ ω ∈ Gd, PtGeo Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) top Wst
      lab (I.G.sec ω))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (Cs Gs : Set (unitAreaLocus A)) (Cp₀ δf : ℝ), IsCompact Cs ∧ Gs ⊆ Cs ∧ Gs ⊆ Gd ∧
      MeasurableSet Gs ∧ 0 < δf ∧
      (∀ ω ∈ Gs, AlphaPin lab Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq)
        (I.G.sec ω) (mixAt lab Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq)
          (I.G.sec ω)) 1 Cp₀) ∧
      (∀ ω ∈ Gs, TermFar lab Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) δf ω) ∧
      stageMeas ν lab S Gsᶜ ≤ ε := by
  have h0 : ν (lab ⁻¹' S) ≠ 0 := Fact.out
  have he3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  have hs1 : ν (lab ⁻¹' S) * (ε / 3) ≠ 0 := mul_ne_zero h0 he3
  have hF := ae_flagT (I := I) (FI := FI) (Fl := Fl) hg hκ x₀ ν hgν hU hheight hFl hl
  have hPc0 : Top38D.PosStageData FI Fl Kc Γm Γp ν lab s ℓ Pc.D :=
    Sat10Mix.posStageData_zero FI Fl Kc Γm Γp hlab.1 hPc
  obtain ⟨Ct, -, hCt, -, -, -, -, hCtm⟩ := hSecR.exists_compact hgν hs1
  have hpin := fun {ε : ℝ≥0∞} (hε : 0 < ε) => exists_termPin_mass I FI Fl Kc Γm Γp hl hℓl hℓ hFlm
    (K := ⟨I.G.V.dV, 0, 0, 0, 1, 1 / 4, 0, 0, 1, 0, 1, 0, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl
    ν hlab hL Pc hPc0 _ (measurable_lineJ Pc I7 GD) Bq hSm hSs hF hνC hε
  obtain ⟨Cp₀, hCp₀⟩ := hpin (pos_iff_ne_zero.2 hs1)
  have hne : ∀ᵐ ω ∂ν, lab ω ∈ S → ∃ C, AlphaPin lab Pc.D
      (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (I.G.sec ω)
      (mixAt lab Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (I.G.sec ω)) 1 C := by
    refine ae_iff.2 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le)
    obtain ⟨C, hC⟩ := hpin hε
    rw [zero_add]
    refine (measure_mono fun ω hω => ?_).trans hC
    simp only [mem_ofPred_eq, Classical.not_imp, not_exists] at hω ⊢
    exact ⟨hω.1, hω.2 C⟩
  obtain ⟨δf, hδf, hδm⟩ := exists_termFar_mass (Pc := Pc) (lq := lineJ Pc I7 GD) (hlq := measurable_lineJ Pc I7 GD) (Bq := Bq)
    hL.meas hSm (by
      filter_upwards [hne, hGd1] with ω h1 h2 h3 t u
      obtain ⟨C, hC⟩ := h1 h3
      exact mixAt_ne (hGeo ω (h2 h3)) hC t u) (pos_iff_ne_zero.2 hs1)
  set X : Set (unitAreaLocus A) := {ω | lab ω ∈ S ∧ ¬ AlphaPin lab Pc.D
      (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (I.G.sec ω)
      (mixAt lab Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (I.G.sec ω)) 1 Cp₀}
    with hX
  set Y : Set (unitAreaLocus A) := {ω | lab ω ∈ S ∧ ¬ TermFar lab Pc.D
      (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) δf ω} with hY
  set G : Set (unitAreaLocus A) := Gd ∩ Ct ∩ lab ⁻¹' S ∩ (toMeasurable ν X)ᶜ ∩ (toMeasurable ν Y)ᶜ
    with hG
  have hsum : ε / 3 + ε / 3 + ε / 3 = ε := ENNReal.add_thirds ε
  refine ⟨Ct, G, Cp₀, δf, hCt, fun ω h => h.1.1.1.2, fun ω h => h.1.1.1.1,
    (((hGdm.inter hCt.measurableSet).inter (hL.meas hSm)).inter
      (measurableSet_toMeasurable _ _).compl).inter (measurableSet_toMeasurable _ _).compl, hδf,
    fun ω h => ?_, fun ω h => ?_, ?_⟩
  · by_contra hn
    exact h.1.2 (subset_toMeasurable _ _ ⟨h.1.1.2, hn⟩)
  · by_contra hn
    exact h.2 (subset_toMeasurable _ _ ⟨h.1.1.2, hn⟩)
  · have hsub : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gᶜ → ω ∈ Ctᶜ ∪ toMeasurable ν X ∪ toMeasurable ν Y := by
      filter_upwards [ae_stageMeas_of_ae ν hGd1, ae_stageMeas_lab_mem ν hL.meas hSm] with ω k1 k2 hω
      by_contra hn
      simp only [mem_union, not_or, mem_compl_iff, not_not] at hn
      exact hω ⟨⟨⟨⟨k1 k2, hn.1.1⟩, k2⟩, hn.1.2⟩, hn.2⟩
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_).trans hsum.le))
    · exact Sat14Com.stage_share h0 _ hCtm.le
    · exact Sat14Com.stage_share h0 _ ((measure_toMeasurable _).trans_le hCp₀)
    · exact Sat14Com.stage_share h0 _ ((measure_toMeasurable _).trans_le hδm)

end Src

end Sat17Mix
end RationalBilliards
