/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.UsedLabels
import RationalBilliards.Sec08_Matching.PatchStageData
import RationalBilliards.Sec08_Matching.PlaqueAtlasCanonical
import RationalBilliards.Sec08_Matching.SourcesCarryScales
import RationalBilliards.Sec08_Matching.SourcesCarryScalesAE

/-!
# Facts at almost every source of a discrete stage, for the planes of the atlas

At almost every source of a positive or a negative stage the flags of the visits are those of the
labels (`ae_visitFlag_pos_pl`) and the source is genuine (`ae_srcPt_pos_pl`, `ae_srcPt_neg_pl`); of
the planes of the atlas only the properties `StagePl` are used. Paper: tex 1735–1754, 1945,
2457–2499, 2937–3041, 3634–3655.
-/

open MeasureTheory Set Filter Topology Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Disc

section FlagIn

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StageTestsV4 StratumDisc2 Sat8Depth FlatGr Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
open Sat10Inc GeomAtlas MixedCase Sat13Disc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {p : ℕ}

/-- the flags at the visits (positive stages) from the facts `StagePl` of the atlas -/
theorem ae_visitFlag_pos_pl [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    {s ℓ : ℕ} {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))}
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (H : StagePl FI Fl ℓ vPos D Wf ν S) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ, VisitFlag (atl D Wf) FI Fl
      (PlPos I7 GD FI Fl ν (atl D Wf) ℓ) (I.rkP_succ_le hℓ) j ω := by
  have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  have h2n := StageRelV6.two_mul_half_dimB I
  have ec := ae_visit_common FI Fl Kc Γm Γp hg hκ x₀ hU hheight hνM hνC hFl (atl D Wf)
    (I.rkP_succ_le hℓ)
  have hpr : ∀ j : ℕ, IsProbabilityMeasure (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (measurable_aSL j).aemeasurable).2 inferInstance
  have ef := H.frame
  have ep : ∀ᵐ ω ∂ν, ∀ j : ℕ, CanonPlanes.PplusC I7 GD FI Fl
      (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ℓ (CanonStage.cn I (secAtJ I.G j ω)) =
        CanonPlanes.ptWplus FI Fl ℓ (secAtJ I.G j ω) := ae_all_iff.2 fun j => by
    have := hpr j
    have hLj := labelData_of_isLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y)
      (fun s => BackwardMoments.map_uSL_bwd ν hU j s) lab (hE j)
    have hMj : (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) (μ.support)ᶜ = 0 := by
      rw [Measure.map_apply (measurable_aSL j)
        (Measure.isClosed_support (μ := μ)).measurableSet.compl]
      refine measure_mono_null (fun x hx => ?_) hνM
      exact fun h => hx ((I.G.smul_mem_support_iff _ _).2 h)
    exact ae_of_ae_map (measurable_aSL j).aemeasurable
      (ae_read_sec (I := I) I7 hMj hLj (CanonPlanes.measurable_PplusC I7 GD FI Fl hFl.1.1 _ ℓ)
        (measurable_projOf (CanonPlanes.measurable_WplusF FI Fl hFl.1.1 (ℓ + 1)))
        (CanonPlanes.ae_PplusC_eq I7 GD FI Fl hFl.1.1 Kc Γm Γp hRd hgap hLj.meas hLj.bind
          (hFl.2.2 j) (Sat8Rel.ae_complete_earlier ν hνC j) hℓ))
  filter_upwards [ec, ef, ep] with ω h1 h2 h3 hω j
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1 j
  obtain ⟨b1, b2⟩ := h2 hω j
  have hyg : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := a8.1.1
  have hprs : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω := I.G.pr_sec _ a3
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hW : LinearMap.range (PlPos I7 GD FI Fl ν (atl D Wf) ℓ
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
        I.G.V.K ⊔ LinearMap.range (I.relPl FI Fl (ℓ + 1) (secAtJ I.G j ω)).mulVecLin := by
    show LinearMap.range (CanonPlanes.PplusC I7 GD FI Fl
      (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ℓ _).mulVecLin = _
    rw [cn_label (atl D Wf) b1, h3 j, CanonPlanes.ptWplus,
      CanonFr.range_projOf (CanonPlanes.gramDet_WplusF_pos FI Fl (by omega) (by rw [hprs]; exact
          hyg)),
      CanonPlanes.range_WplusF]
  refine ⟨a1, a2, a4 _ _, a4 _ _, a5, a6, ?_, ?_⟩
  · rw [b2]
    have e : I.rkP ℓ + 1 = I.G.V.N - 2 - ℓ := by unfold StratumInputs.rkP; omega
    rw [e]
    exact annJ_pos (by omega) hyg a3 a7 (I.relStab_le_K _)
  · rw [b2, hW, ← Submodule.map_sup]
    have hle : LinearMap.range (I.relPl FI Fl ℓ (secAtJ I.G j ω)).mulVecLin ≤
        LinearMap.range (I.relPl FI Fl (ℓ + 1) (secAtJ I.G j ω)).mulVecLin :=
      I.range_relPl_le FI Fl (by rw [hprs]; exact a8.1.2.1) hℓ
    have hsup : Submodule.span ℝ {(rows I.G j ω).1} ⊔ (I.relStab (lab ω) ⊔
        LinearMap.range (I.relPl FI Fl ℓ (secAtJ I.G j ω)).mulVecLin) ⊔ (I.G.V.K ⊔
          LinearMap.range (I.relPl FI Fl (ℓ + 1) (secAtJ I.G j ω)).mulVecLin) =
        Submodule.span ℝ {(rows I.G j ω).1} ⊔ (I.G.V.K ⊔
          LinearMap.range (I.relPl FI Fl (ℓ + 1) (secAtJ I.G j ω)).mulVecLin) := by
      rw [sup_assoc]
      congr 1
      exact sup_eq_right.2 (sup_le_sup (I.relStab_le_K _) hle)
    have e : I.rkP ℓ = I.G.V.N - 2 - (ℓ + 1) := by unfold StratumInputs.rkP; omega
    rw [hsup, e]
    exact annJ_pos (by omega) hyg a3 a7 le_rfl

/-- the flags at the visits (negative stages) from the facts `StagePl` of the atlas -/
theorem ae_visitFlag_neg_pl [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    {k : ℕ} (hp : p = I.G.V.dV - (k + 1))
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) {s : ℕ}
    {S : Set (Measure (unitAreaLocus A))}
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (H : StagePl FI Fl k vNeg D Wf ν S) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ, VisitFlag (atl D Wf) FI Fl
      (PlNeg I7 GD FI Fl ν (atl D Wf) k) (I.rknP_succ_le hk1 hkn) j ω := by
  have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  have ec := ae_visit_common FI Fl Kc Γm Γp hg hκ x₀ hU hheight hνM hνC hFl (atl D Wf)
    (I.rknP_succ_le hk1 hkn)
  have hpr : ∀ j : ℕ, IsProbabilityMeasure (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (measurable_aSL j).aemeasurable).2 inferInstance
  have ef := H.frame
  have ep : ∀ᵐ ω ∂ν, ∀ j : ℕ, Sat6L717.PnegC I7 GD FI Fl
      (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) k (CanonStage.cn I (secAtJ I.G j ω)) =
        CanonPlanes.ptWneg FI Fl (I.dwn k + 2) (k - 1) (secAtJ I.G j ω) := ae_all_iff.2 fun j => by
    have := hpr j
    have hLj := labelData_of_isLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y)
      (fun s => BackwardMoments.map_uSL_bwd ν hU j s) lab (hE j)
    have hMj : (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) (μ.support)ᶜ = 0 := by
      rw [Measure.map_apply (measurable_aSL j)
        (Measure.isClosed_support (μ := μ)).measurableSet.compl]
      refine measure_mono_null (fun x hx => ?_) hνM
      exact fun h => hx ((I.G.smul_mem_support_iff _ _).2 h)
    exact ae_of_ae_map (measurable_aSL j).aemeasurable
      (ae_read_sec (I := I) I7 hMj hLj (Sat6L717.measurable_PnegC I7 GD FI Fl hFl.1.1 _ k)
        (CanonPlanes.measurable_ptWneg FI Fl hFl.1.1 _ _)
        (Sat6L717.ae_PnegC_eq I7 GD FI Fl hFl.1.1 Kc Γm Γp hRd hgap hLj.meas hLj.bind
          (hFl.2.2 j) (Sat8Rel.ae_complete_earlier ν hνC j) hk1 hkn))
  filter_upwards [ec, ef, ep] with ω h1 h2 h3 hω j
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1 j
  obtain ⟨b1, b2⟩ := h2 hω j
  have hyg : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := a8.1.1
  have hprs : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω := I.G.pr_sec _ a3
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hws := (Sat6L717.wneg_spec FI Fl hk1 hkn (q := secAtJ I.G j ω)
    (by rw [hprs]; exact hyg)).2
  have hW : LinearMap.range (PlNeg I7 GD FI Fl ν (atl D Wf) k
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl (k - 1) (secAtJ I.G j ω)).mulVecLin) := by
    show LinearMap.range (Sat6L717.PnegC I7 GD FI Fl
      (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) k _).mulVecLin = _
    rw [cn_label (atl D Wf) b1, h3 j, CanonPlanes.ptWneg, CanonFr.range_projOf hws.2, hws.1]
  have hrk : I.rknP k = k - 1 := I.rknP_eq hkn
  refine ⟨a1, a2, a4 _ _, a4 _ _, a5, a6, ?_, ?_⟩
  · rw [b2, show I.rknP k + 1 = k by omega]
    exact annJ_neg (by omega) hyg a3 a7
  · rw [b2, hW, ← Submodule.map_sup]
    have hle : ∀ n, n = k - 1 + 1 →
        LinearMap.range (I.relPl FI Fl (k - 1) (secAtJ I.G j ω)).mulVecLin ≤
          LinearMap.range (I.relPl FI Fl n (secAtJ I.G j ω)).mulVecLin := by
      rintro _ rfl
      exact I.range_relPl_le FI Fl (by rw [hprs]; exact a8.1.2.1) (by omega)
    have hle' : I.omegaPerp (LinearMap.range (I.relPl FI Fl k (secAtJ I.G j ω)).mulVecLin) ≤
        I.omegaPerp (LinearMap.range (I.relPl FI Fl (k - 1) (secAtJ I.G j ω)).mulVecLin) :=
      fun v hv f hf => hv f (hle k (by omega) hf)
    rw [sup_assoc, sup_eq_right.2 hle', hrk]
    exact annJ_neg (by omega) hyg a3 a7

include I7 GD in
/-- the flag data of the labels (positive stages) from the facts `StagePl` of the atlas -/
theorem exists_flagLabel_pos_pl [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    {s ℓ : ℕ} {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))}
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (H : StagePl FI Fl ℓ vPos D Wf ν S)
    (hSm : MeasurableSet S)
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin (1 + s + ℓ) → ℝ))} (hKr : Sat11Com.RetReg (atl D Wf) Kr) :
    ∃ T : FlagLabelIn I FI (Fl (I.rkP ℓ) (Nat.le_of_succ_le (I.rkP_succ_le hℓ))) (Fl (I.rkP ℓ + 1)
        (I.rkP_succ_le hℓ)) (atl D Wf) Kr,
      ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ T.H j :=
  exists_flagLabel_of FI Fl (atl D Wf) h₀.1 hFl.1 (measurable_PlPos I7 GD FI Fl hFl.1.1 _ ℓ) _ hSm
    (ae_visitFlag_pos_pl I7 GD FI Fl Kc Γm Γp hg hκ x₀ D Wf hU hheight h₀ hE hνM hνC hRd hgap hFl hℓ
        hSs H) hKr

include I7 GD in
/-- the flag data of the labels (negative stages) from the facts `StagePl` of the atlas -/
theorem exists_flagLabel_neg_pl [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    {k : ℕ} (hp : p = I.G.V.dV - (k + 1))
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) {s : ℕ}
    {S : Set (Measure (unitAreaLocus A))}
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (H : StagePl FI Fl k vNeg D Wf ν S)
    (hSm : MeasurableSet S)
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} (hKr : Sat11Com.RetReg (atl D Wf) Kr) :
    ∃ T : FlagLabelIn I FI (Fl (I.rknP k) (Nat.le_of_succ_le (I.rknP_succ_le hk1 hkn))) (Fl (I.rknP
        k + 1) (I.rknP_succ_le hk1 hkn)) (atl D Wf) Kr,
      ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ T.H j :=
  exists_flagLabel_of FI Fl (atl D Wf) h₀.1 hFl.1 (measurable_PlNeg I7 GD FI Fl hFl.1.1 _ k) _ hSm
    (ae_visitFlag_neg_pl I7 GD FI Fl Kc Γm Γp hg hκ x₀ hp D Wf hU hheight h₀ hE hνM hνC hRd hgap hFl
        hk1 hkn hSs H) hKr

end FlagIn

section ReadAE

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StageTestsV4 StratumDisc2 Sat8Depth FlatGr Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
open Sat10Inc GeomAtlas Sat13Disc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- almost every source reads the stage planes (positive stages), from the facts `StagePl` of the
atlas -/
theorem ae_stageReads_pos_pl (I7 : Sec7Inputs I.G) {s ℓ : ℕ}
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (H : StagePl FI Fl ℓ vPos D Wf ν S) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ StageReads I (atl D Wf) lab (ℓ ≠ 0) s := by
  filter_upwards [H.moves,
    H.frame] with ω h1 h2 hω
  refine ⟨h1 hω, fun j _ => ?_, fun hU0 => ⟨hSs _ hω, fun j _ c hc => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := h2 hω j
    rw [a2, labRow_visit _ a1]
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (dev_mem_relPl ℓ _))
  · obtain ⟨a1, a2⟩ := h2 hω j
    obtain rfl : ℓ = 0 := not_not.1 hU0
    have h3 : labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c ∈
        Submodule.span ℝ {(rows I.G j ω).1} ⊔ (I.relStab (lab ω) ⊔
          LinearMap.range (I.relPl FI Fl 0 (secAtJ I.G j ω)).mulVecLin) := by
      rw [← a2]; exact ⟨c, rfl⟩
    have h4 : LinearMap.range (I.relPl FI Fl 0 (secAtJ I.G j ω)).mulVecLin =
        Submodule.span ℝ {(I.G.dev (secAtJ I.G j ω)).2} := by
      rw [relPl, CD2.range_snocCol, sup_eq_right]
      rintro _ ⟨u, rfl⟩
      rw [Subsingleton.elim u 0, map_zero]
      exact Submodule.zero_mem _
    rw [h4] at h3
    exact mem_of_absP_zero (I.relStab_le_K _) h3 hc

/-- almost every source reads the stage planes (negative stages), from the facts `StagePl` of the
atlas -/
theorem ae_stageReads_neg_pl (I7 : Sec7Inputs I.G) {k p : ℕ} (hp : p = I.G.V.dV - (k + 1))
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hkn : k ≤ (I.G.V.N - 2) / 2) {s : ℕ}
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (H : StagePl FI Fl k vNeg D Wf ν S) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ StageReads I (atl D Wf) lab True s := by
  have hg := ae_all_iff.2 fun j : ℕ => ae_of_ae_map (measurable_aSL j).aemeasurable (hFl.2.2 j)
  filter_upwards [H.moves,
    H.frame, hg] with ω h1 h2 h3 hω
  refine ⟨h1 hω, fun j _ => ?_, fun hU0 => absurd trivial hU0⟩
  obtain ⟨a1, a2⟩ := h2 hω j
  rw [a2, labRow_visit _ a1]
  refine Submodule.mem_sup_right (I.dev_snd_mem_omegaPerp FI Fl k ?_)
  rw [show I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω from
    I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 a1.1)]
  exact (h3 j).1.1

end ReadAE

section Visit

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageTestsV4 Sat13Disc Sat10Inc
open Dynamics Moduli Thm18 Thm18.StratumInputs StageCodingV3 StageChartsV2 StratumCharts
  Thm18.Cover Thm18.Cover.FlatBundle GeomAtlas StratumDisc2 ChartRestStage Sat15Disc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- the labels at the visits (positive stages) from the facts `StagePl` of the atlas -/
theorem ae_lab_pos_pl (I7 : Sec7Inputs I.G) {s ℓ : ℕ}
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (H : StagePl FI Fl ℓ vPos D Wf ν S)
    {lbl : ℕ × (atl D Wf).𝒜 → Measure (unitAreaLocus A)}
    (hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      lbl (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω) :
    ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j,
      LabOK I.G (atl D Wf) lbl I.relStab (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 ∧
      ∀ c, I.G.V.absP (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c) = 0 →
        labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c ∈
          I.relStab (lbl (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) := by
  have hg := ae_all_iff.2 fun j : ℕ => ae_of_ae_map (measurable_aSL j).aemeasurable (hFl.2.2 j)
  filter_upwards [ae_stageMeas_of_ae ν H.frame,
    ae_stageMeas_lab_mem ν h₀.1 hSm, ae_stageMeas_of_ae ν hlblS,
    ae_stageMeas_of_ae ν (h₀.2.mono fun z hz => hz.1), ae_stageMeas_of_ae ν hg]
    with ω h1 h2 h3 h4 hg' j
  obtain ⟨a1, a2⟩ := h1 h2 j
  have hh := (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2
    (((atl D Wf).earlyPt_mem_iff j ω).2 a1)
  rw [LabOK, h3 j hh]
  have hN : ℓ ≤ I.G.V.N - 2 := hℓ.le.trans (Nat.div_le_self _ _)
  refine ⟨⟨hh.2, fun v hv => ?_, h4, ?_⟩, fun c hc => ?_⟩
  · have : v ∈ LinearMap.range (labFrame I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin := by
      rw [a2]
      exact Submodule.mem_sup_right (Submodule.mem_sup_left hv)
    exact this
  · have : labRow I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 ∈ LinearMap.range
        (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin := by
      rw [a2, labRow_visit _ a1]
      exact Submodule.mem_sup_right (Submodule.mem_sup_right (dev_mem_relPl ℓ _))
    exact this
  · refine mem_of_absP_zero' (FI := FI) (Fl := Fl) hN (q := secAtJ I.G j ω) ?_
      (I.relStab_le_K _) ?_ hc
    · rw [show I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω from
        I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 a1.1)]
      exact (hg' j).1.1
    · have h5 : labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c ∈
          LinearMap.range (labFrame I.G (atl D Wf)
            (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin := ⟨c, rfl⟩
      rw [a2] at h5
      exact h5

/-- the labels at the visits (negative stages) from the facts `StagePl` of the atlas -/
theorem ae_lab_neg_pl (I7 : Sec7Inputs I.G) {k p : ℕ} (hp : p = I.G.V.dV - (k + 1))
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = I.G.V.r)
    (H : StagePl FI Fl k vNeg D Wf ν S)
    {lbl : ℕ × (atl D Wf).𝒜 → Measure (unitAreaLocus A)}
    (hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      lbl (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω) :
    ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j,
      LabOK I.G (atl D Wf) lbl I.relStab (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 ∧
      ∀ c, I.G.V.absP (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c) = 0 →
        labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c ∈
          I.relStab (lbl (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) := by
  have hg := ae_all_iff.2 fun j : ℕ => ae_of_ae_map (measurable_aSL j).aemeasurable (hFl.2.2 j)
  filter_upwards [ae_stageMeas_of_ae ν H.frame,
    ae_stageMeas_lab_mem ν h₀.1 hSm, ae_stageMeas_of_ae ν hlblS,
    ae_stageMeas_of_ae ν (h₀.2.mono fun z hz => hz.1), ae_stageMeas_of_ae ν hg]
    with ω h1 h2 h3 h4 hg' j
  obtain ⟨a1, a2⟩ := h1 h2 j
  have hh := (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2
    (((atl D Wf).earlyPt_mem_iff j ω).2 a1)
  have hK : I.relStab (lab ω) = I.G.V.K :=
    Submodule.eq_of_le_of_finrank_eq (I.relStab_le_K _) ((hSs _ h2).trans I.finrank_K.symm)
  rw [LabOK, h3 j hh, hK]
  refine ⟨⟨hh.2, fun v hv => ?_, h4, ?_⟩, fun c hc => hc⟩
  · have : v ∈ LinearMap.range (labFrame I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin := by
      rw [a2]
      refine Submodule.mem_sup_right fun f _ => ?_
      rw [VModel.Ωf_apply, show I.G.V.absP v = 0 from hv, zero_dotProduct]
    exact this
  · have : labRow I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 ∈ LinearMap.range
        (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin := by
      rw [a2, labRow_visit _ a1]
      refine Submodule.mem_sup_right (I.dev_snd_mem_omegaPerp FI Fl k ?_)
      rw [show I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω from
        I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 a1.1)]
      exact (hg' j).1.1
    exact this

end Visit

section Low

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageTestsV4 Sat13Disc Sat10Inc
open Dynamics Moduli Thm18 Thm18.StratumInputs StageCodingV3 StageChartsV2 StratumCharts
  Thm18.Cover Thm18.Cover.FlatBundle GeomAtlas StratumDisc2 ChartRestStage MixedCase RelPins
open Sat15Disc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {p : ℕ}
variable {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- the set with bounded lifts (positive stages) from the facts `StagePl` of the atlas -/
theorem exists_lowSet_pos_pl (hι : Sat11Mix.SecIso I.G) (I7 : Sec7Inputs I.G) {s ℓ : ℕ}
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (LT : Sat8Rel.LiftTail I.G ν (I.canonFrames FI Fl ℓ)) (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hℓ : ℓ < (I.G.V.N - 2) / 2) (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (H : StagePl FI Fl ℓ vPos D Wf ν S)
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin (1 + s + ℓ) → ℝ))}
    (hKr : Sat11Com.RetReg (atl D Wf) Kr) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ κ₂ : ℝ, 1 ≤ κ₂ ∧ ∃ RL : Set ((ℕ × (atl D Wf).𝒜) × (Fin (1 + s + ℓ) → ℝ)),
      MeasurableSet RL ∧
      (∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' RLᶜ) ≤ ε) ∧
      ∀ j ω, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
        PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ RL → PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kr →
          LowBd I.G.V (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) κ₂ := by
  have h0 : ν (lab ⁻¹' S) ≠ 0 := Fact.out
  refine exists_lowSet hι D Wf (fun j => ae_stageMeas_of_ae ν
    (ae_iff.2 (PlaqueAtlasT.earlyPt_mem_ae (atl D Wf) ν hνM hνC j))) hKr fun L hL => ?_
  obtain ⟨C, hC, hloss⟩ := Sat11Com.exists_liftBd I.G (I.canonFrames FI Fl ℓ) LT
    (ε := ν (lab ⁻¹' S) * ε) (mul_ne_zero h0 hε)
  obtain ⟨a, b, ha, hb, hF⟩ := exists_harm_bd I.G hL
  obtain ⟨B, hB, hΩ⟩ := exists_pair_bd I.G.V
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn
    (f := fun q => max (eucl (I.G.dev q).1) (eucl (I.G.dev q).2))
    ((continuous_eucl.comp (continuous_fst.comp I.G.dev_cont)).max
      (continuous_eucl.comp (continuous_snd.comp I.G.dev_cont))).continuousOn
  set M := max M₀ 0 with hM
  set Pl : ℕ → Set (unitAreaLocus A) := fun j => {ω | ω ∈ I.G.good ∧
    LinearMap.range (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
      Submodule.span ℝ {(rows I.G j ω).1} ⊔ (I.relStab (lab ω) ⊔
        LinearMap.range (I.relPl FI Fl ℓ (secAtJ I.G j ω)).mulVecLin)} with hPl
  have hae : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j, ω ∈ Pl j := by
    filter_upwards [ae_stageMeas_of_ae ν H.frame,
      ae_stageMeas_lab_mem ν h₀.1 hSm, ae_stageMeas_of_ae ν hgood] with ω h1 h2 h3 j
    exact ⟨h3, (h1 h2 j).2⟩
  refine ⟨2 * (B * M * M) + a * (1 + C) * (b⁻¹ * (1 + 2 * (B * M * M))),
    fun j => Pl j ∩ (fun x : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • x) ⁻¹'
    Sat11Com.LiftBd I.G (I.canonFrames FI Fl ℓ) C, fun j => ?_, fun j ω hω hωL c => ?_⟩
  · refine (measure_mono_ae ?_).trans (Sat14Com.stage_share h0 _ (hloss j))
    filter_upwards [hae] with ω h1 h2
    exact fun h3 => h2 ⟨h1 j, h3⟩
  · obtain ⟨⟨hg, hr⟩, hs⟩ := hω
    have hgj : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hg
    have hpr : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω := I.G.pr_sec _ hgj.2
    have hbd := (le_abs_self _).trans (hM₀ _ hωL)
    have hv : labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c ∈
        LinearMap.range (labFrame I.G (atl D Wf)
          (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin := ⟨c, rfl⟩
    rw [hr] at hv
    obtain ⟨v', h1, h2, h3⟩ := lift_pos (q := secAtJ I.G j ω) (by rw [hpr]; exact hgj) ha.le hb hC
      hB
      (le_max_right M₀ 0) (hF _ hωL (by rw [hpr]; exact hgj)) (by rw [hpr]; exact hs)
      (((le_max_left _ _).trans hbd).trans (le_max_left _ _))
      (((le_max_right _ _).trans hbd).trans (le_max_left _ _)) hΩ (I.relStab_le_K _) hv
    have h4 : v' ∈ LinearMap.range (labFrame I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin := by rw [hr]; exact h1
    obtain ⟨c', rfl⟩ := h4
    exact ⟨c', h2, h3⟩

omit [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- the set with bounded lifts (negative stages) from the facts `StagePl` of the atlas -/
theorem exists_lowSet_neg_pl (hι : Sat11Mix.SecIso I.G) (I7 : Sec7Inputs I.G) {k : ℕ}
    (hp : p = I.G.V.dV - (k + 1))
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hkn : k ≤ (I.G.V.N - 2) / 2) (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = I.G.V.r)
    (H : StagePl FI Fl k vNeg D Wf ν S)
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    (hKr : Sat11Com.RetReg (atl D Wf) Kr) (ε : ℝ≥0∞) :
    ∃ κ₂ : ℝ, 1 ≤ κ₂ ∧ ∃ RL : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)),
      MeasurableSet RL ∧
      (∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' RLᶜ) ≤ ε) ∧
      ∀ j ω, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
        PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ RL → PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kr →
          LowBd I.G.V (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) κ₂ := by
  refine exists_lowSet hι D Wf (fun j => ae_stageMeas_of_ae ν
    (ae_iff.2 (PlaqueAtlasT.earlyPt_mem_ae (atl D Wf) ν hνM hνC j))) hKr fun L _ => ?_
  refine ⟨1, fun j => {ω | LinearMap.range (labFrame I.G (atl D Wf)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin = Submodule.span ℝ {(rows I.G j ω).1} ⊔
        I.omegaPerp (LinearMap.range (I.relPl FI Fl k (secAtJ I.G j ω)).mulVecLin)}, fun j => ?_,
    fun j ω hω _ c => ?_⟩
  · refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans_le zero_le
    filter_upwards [ae_stageMeas_of_ae ν H.frame,
      ae_stageMeas_lab_mem ν h₀.1 hSm] with ω h1 h2
    exact not_not.2 (h1 h2 j).2
  · have hr : LinearMap.range _ = _ := hω
    have hv : labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c ∈
        LinearMap.range (labFrame I.G (atl D Wf)
          (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin := ⟨c, rfl⟩
    rw [hr] at hv
    have h4 := lift_neg hv
    rw [← hr] at h4
    obtain ⟨c', hc'⟩ := h4
    have hc2 : labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c' = _ := hc'
    exact ⟨c', by rw [hc2, I.G.V.absP_incl], by rw [hc2, one_mul]⟩

end Low

section Kind

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat15Disc DiscreteAssembly StageDiscV7
open StageIncV3 Disc38AbsTest Sat12Disc Sat15Com Sat11Depth Sat10Inc Sat7DiscMsg StratumDisc2
open Thm18.Cover Thm18.Cover.FlatBundle Sat9Sec ChartRestStage Sat12Rel Sat9Box StratumDisc
  StratumSkel PatchCharts DiscreteBuilder24 Sat8Depth MixedCase Sat16Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- the case of the stage (positive stages) from the facts `StagePl` of the atlas -/
theorem stageKind_pos_pl [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (I7 : Sec7Inputs I.G) (hιs : Sat11Mix.SecIso I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {δ cy : {c : ℝ // 0 < c}} {Cy : ℝ≥0} (hY : YTail I ν δ cy Cy) (hδ1 : δ.1 ≤ 1)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (Cq : ℝ)
    (H : StagePl FI Fl ℓ vPos D Wf ν S) :
    StageKind FI Fl (I.rkP_succ_le hℓ) D Wf ν S True (PlnPos I FI Fl ℓ) (max Cq 0) δ.1 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have h2n := StageRelV6.two_mul_half_dimB I
  have hr : I.rkP ℓ + (ℓ + 1) = I.G.V.N - 2 := by unfold StratumInputs.rkP; omega
  refine ⟨fun hKr ε hε => ?_, fun hK hL κ₂ hκ₂ ε hε => ?_, ?_, fun _ ε hε => ?_⟩
  · exact exists_lowSet_pos_pl hιs I7 D Wf (Sat8Rel.liftTail_stratum hg hκ x₀ hμ herg hsupp hdich
      huniq
      hlen I FI O ν hU hsys hheight hgood Fl hFl.2.1 ℓ hℓ.le) hgood h₀ hE hνM hνC hRd hgap hFl hℓ
      hSm hSs H hKr hε
  · exact exists_supply_pos hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O hrow ν hU hsys hheight
      hgood hY hδ1 hRd hgap hFl (by omega) hr (I.rkP_succ_le hℓ) hK hL (le_max_right _ _) hκ₂ hε
  · filter_upwards [ae_stageMeas_of_ae ν H.frame,
      ae_stageMeas_lab_mem ν h₀.1 hSm] with ω h1 h2 j
    exact ⟨I.relStab (lab ω), I.relStab_le_K _, (h1 h2 j).2⟩
  · have hneg := Disc38Mesh.Λ_rkP_succ_sub_neg I hℓ
    obtain ⟨⟨C, c₀, hc₀, h1⟩, -⟩ := bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight
      hgood hFl.1 (I.rkP_succ_le hℓ) (neg_pos.2 hneg)
    have h2 : Tendsto (fun j : ℕ => ENNReal.ofReal (C * Real.exp (-c₀ * j))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun j : ℕ => C * Real.exp (-c₀ * j)) atTop (𝓝 (C * 0)) := by
        refine Tendsto.const_mul C (Real.tendsto_exp_atBot.comp ?_)
        exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
      rw [mul_zero] at h3
      simpa using ENNReal.tendsto_ofReal h3
    obtain ⟨jb, h3⟩ := eventually_atTop.1 (h2.eventually_le_const (pos_iff_ne_zero.2 hε))
    refine ⟨jb, fun j hj => (measure_mono fun ω hω => ?_).trans ((h1 j).trans (h3 j hj))⟩
    show Real.exp ((I.Λ (I.rkP ℓ + 1) - I.Λ (I.rkP ℓ) +
      -(I.Λ (I.rkP ℓ + 1) - I.Λ (I.rkP ℓ))) * j) < _
    rw [add_neg_cancel, zero_mul, Real.exp_zero]
    exact hω

/-- the case of the stage (negative stages) from the facts `StagePl` of the atlas -/
theorem stageKind_neg_pl [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (I7 : Sec7Inputs I.G) (hιs : Sat11Mix.SecIso I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {δ cy : {c : ℝ // 0 < c}} {Cy : ℝ≥0} (hY : YTail I ν δ cy Cy) (hδ1 : δ.1 ≤ 1)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) {k p : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    (hp : p = I.G.V.dV - (k + 1))
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = I.G.V.r)
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (Cq : ℝ)
    (H : StagePl FI Fl k vNeg D Wf ν S) :
    StageKind FI Fl (I.rknP_succ_le hk1 hkn) D Wf ν S False (PlnNeg I FI Fl k) (max Cq 0) δ.1 := by
  have hk : I.rknP k + 1 = k := by rw [I.rknP_eq hkn]; omega
  refine ⟨fun hKr ε hε => ?_, fun hK hL κ₂ hκ₂ ε hε => ?_, ?_, fun h => h.elim⟩
  · exact exists_lowSet_neg_pl hιs I7 hp D Wf h₀ hE hνM hνC hRd hgap hFl hkn hSm hSs H hKr ε
  · have h := exists_supply_neg hg hκ x₀ hμ herg hsupp hdich huniq I FI O hrow ν hU hheight
      hgood hY hδ1 hRd hgap hFl (r := I.rknP k) (by omega) (I.rknP_succ_le hk1 hkn) hK hL (max Cq 0)
      hκ₂ hε
    rwa [hk] at h
  · filter_upwards [ae_stageMeas_of_ae ν H.frame,
      ae_stageMeas_lab_mem ν h₀.1 hSm] with ω h1 h2 j
    exact (h1 h2 j).2

end Kind

section Hsec

open Sat10Inc Sat11Com
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 PatchCharts StageCodingV3 StageTestsV4 MixedCase
open Sat8Depth Thm18.Cover Thm18.Cover.FlatBundle Sat14Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} (I7 : Sec7Inputs I.G) (GD : GeomData I) {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

include I7 GD in
/-- the section between two visits (positive stages) from the facts `StagePl` of the atlas -/
theorem hsecAll_pos_pl [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (hdeck : I.G.DeckPermutesComponents) (hιs : Sat11Mix.SecIso I.G)
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0) (hνM' : ν (μ.support)ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {δ : ℝ} (hδ1 : δ ≤ 1) :
    ∀ {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
      (D : AtlasData I.G lab Wa (1 + s + ℓ))
        (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {S : Set (Measure (unitAreaLocus A))}
        [Fact (ν (lab ⁻¹' S) ≠ 0)], MeasurableSet S →
        (∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s) →
        (∀ η ∈ S, I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η) →
      ∀ {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin (1 + s + ℓ) → ℝ))}
        (T : FlagLabelIn I FI (Fl (I.rkP ℓ) (Nat.le_of_succ_le (I.rkP_succ_le hℓ)))
          (Fl (I.rkP ℓ + 1) (I.rkP_succ_le hℓ))
          (atl D Wf) Kr), (∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ T.H j) →
      ∀ D' : AtlasData I.G lab Wa (1 + s + ℓ),
        StagePl FI Fl ℓ vPos D' Wf ν S →
        HsecAll D' Wf ν S (T.depth hFl.1).L δ := by
  intro Wa D Wf S hS1 hSm hSs hSec Kr T hTH D' H
  have hgood := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  have hgen := ae_gen D' Wf (S := S) hgood hνM' hνC h₀ hE
    H.moves hSm
  have hF := flatOn_atl D' Wf I7 (labelData_of_isLabelling ν hU lab h₀) hSm
    H.facts
  exact hsecAll_of GD hrow hdeck hιs D' Wf hgen hF hδ1 fun j l x h1 h2 =>
    (T.depth hFl.1).hTmP (j + l) j (Nat.le_add_right j l) x h1 h2

include I7 GD in
/-- the section between two visits (negative stages) from the facts `StagePl` of the atlas -/
theorem hsecAll_neg_pl [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (hdeck : I.G.DeckPermutesComponents) (hιs : Sat11Mix.SecIso I.G)
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0) (hνM' : ν (μ.support)ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) {s k p : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ (I.G.V.N - 2) / 2) (hp : p = I.G.V.dV - (k + 1))
    {δ : ℝ} (hδ1 : δ ≤ 1) :
    ∀ {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
      (D : AtlasData I.G lab Wa p)
        (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {S : Set (Measure (unitAreaLocus A))}
        [Fact (ν (lab ⁻¹' S) ≠ 0)], MeasurableSet S →
        (∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s) →
        (∀ η ∈ S, I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η) →
      ∀ {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
        (T : FlagLabelIn I FI (Fl (I.rknP k) (Nat.le_of_succ_le (I.rknP_succ_le hk1 hkn)))
          (Fl (I.rknP k + 1) (I.rknP_succ_le hk1 hkn))
          (atl D Wf) Kr), (∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ T.H j) →
      ∀ D' : AtlasData I.G lab Wa p,
        StagePl FI Fl k vNeg D' Wf ν S →
        HsecAll D' Wf ν S (T.depth hFl.1).L δ := by
  intro Wa D Wf S hS1 hSm hSs hSec Kr T hTH D' H
  have hgood := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  have hgen := ae_gen D' Wf (S := S) hgood hνM' hνC h₀ hE
    H.moves hSm
  have hF := flatOn_atl D' Wf I7 (labelData_of_isLabelling ν hU lab h₀) hSm
    H.facts
  exact hsecAll_of GD hrow hdeck hιs D' Wf hgen hF hδ1 fun j l x h1 h2 =>
    (T.depth hFl.1).hTmP (j + l) j (Nat.le_add_right j l) x h1 h2

end Hsec

section Bridge

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  FlatGr RelPrefix58 Sat10Inc Thm18.Cover Thm18.Cover.FlatBundle StageIncV3 StageGoodBlocks
  StratumDisc2 StageTestsV4 Sat13Disc Sat14Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} (I7 : Sec7Inputs I.G) (GD : GeomData I) {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

include I7 GD in
set_option maxHeartbeats 800000 in
/-- the bridge of Lemma 4.2 (positive stages) from the facts `StagePl` of the atlas -/
theorem exists_goodBridge_pos_pl (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) (hιs : Sat11Mix.SecIso I.G)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2)
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : GeomAtlas.AtlasData I.G lab Wa (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (H : StagePl FI Fl ℓ vPos D Wf ν S) (h0 : ν (lab ⁻¹' S) ≠ 0)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ Cr : ℝ, ∀ (K : DiscreteAssembly.DiscreteConstants) (hd : K.d = I.G.V.dV),
      ∃ Bg : GoodBridge (Top10.rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq
          I FI O) (atl D Wf) hd (stageMeas ν lab S),
        Bg.kb = ℓ ∧ Bg.kr = ℓ ∧ Bg.Cr = Cr ∧ Bg.δK = δ := by
  -- the planes of the visits
  have hfr := H.frame
  exact goodBridge_of_frames GD hg hκ x₀ hμ herg hsupp hU hsys hheight hdich huniq hlen O hιs h₀.1
    hνM hRd hgap hFl hℓ D Wf hSm hSs h0 hfr hδ

include I7 GD in
set_option maxHeartbeats 800000 in
/-- the bridge of Lemma 4.2 (negative stages) from the facts `StagePl` of the atlas -/
theorem exists_goodBridge_neg_pl (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) (hιs : Sat11Mix.SecIso I.G)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) {s k p : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ (I.G.V.N - 2) / 2) (hp : p = I.G.V.dV - (k + 1))
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : GeomAtlas.AtlasData I.G lab Wa p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (H : StagePl FI Fl k vNeg D Wf ν S) (h0 : ν (lab ⁻¹' S) ≠ 0)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ Cr : ℝ, ∀ (K : DiscreteAssembly.DiscreteConstants) (hd : K.d = I.G.V.dV),
      ∃ Bg : GoodBridge (Top10.rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq
          I FI O) (atl D Wf) hd (stageMeas ν lab S),
        Bg.kb = k ∧ Bg.kr = k ∧ Bg.Cr = Cr ∧ Bg.δK = δ := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hkN : k ≤ I.G.V.N - 2 := hk.trans hNB
  have hgood : ∀ᵐ x ∂ν, x ∈ I.G.good := by
    have h1 := ae_of_ae_map (measurable_aSL 0).aemeasurable (hFl.2.2 0)
    filter_upwards [h1] with x hx using (I.G.smul_mem_good_iff _ _).1 hx.1.1
  have hRG : ∀ᵐ ω ∂ν, ∀ j : ℕ,
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (SL2.aSL (-(j : ℝ)) • ω) :=
    ae_all_iff.2 fun j => ae_of_ae_map (measurable_aSL j).aemeasurable (hFl.2.2 j)
  -- the planes of the visits
  have hfr := H.frame
  have hcom := ae_visit_common FI Fl Kc Γm Γp hg hκ x₀ hU hheight hνM hνC hFl (atl D Wf)
    (I.rknP_succ_le hk1 hk)
  have hdV : I.G.V.dV = I.G.V.N + I.G.V.r := by
    have h1 := I.G.V.adapt.finrank_eq
    rwa [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h1
  have hmov := H.moves
  -- the volume identity
  set Φ : ℕ → unitAreaLocus A → ℝ := fun j ω =>
    gd (negEq I FI Fl k (secAtJ I.G j ω)).transpose with hΦ
  have hvol : ∀ᵐ ω ∂ν, lab ω ∈ S →
      VolId (atl D Wf) (Fl k hkN) Φ ω ∧ ω ∈ PlaneMoves I.G (atl D Wf) := by
    filter_upwards [hgood, hRG, hfr, hmov, hcom] with ω a1 a2 a3 a4 a5 hω
    refine ⟨fun j l M hM0 hM => ?_, a4 hω⟩
    obtain ⟨-, -, b3, -, -, -, b7, -⟩ := a5 j
    refine vol_neg hkN a1 (hFl.1.2.1 k hkN) (range_relPl_visit hRd hgap hk a1.2 (a2 j) (a2 (j + l)))
      (by omega) M hM0 fun u v hv => ?_
    have h1 := hM u
    rw [visPl, (a3 hω j).2] at h1
    have hx : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 a1
    rw [← annJ_neg hkN hx b3 b7] at hv
    exact hv _ ⟨_, h1, rfl⟩
  -- the constants
  have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
  obtain ⟨Lc, hLc, hloss1⟩ := exists_compact_visits GD hg hκ x₀ ν hheight hνM h0 hδ2
  obtain ⟨B, hB⟩ := exists_cptB I.G hLc
  have hB0 : 0 < B := zero_lt_one.trans_le hB.one
  obtain ⟨c₃, hc₃, hb3⟩ := coneMat_bound hιs hB D Wf
  set c₂ : ℝ := (B ^ 2)⁻¹ ^ (2 * k) with hc2
  have hc₂ : 0 < c₂ := by positivity
  have hbd : ∀ j, stageMeas ν lab S (VolBd (atl D Wf) Φ (min c₂ c₃) ((B ^ 2) ^ (2 * k)) j)ᶜ ≤
      δ / 2 := fun j => by
    set Bd : Set (unitAreaLocus A) := {ω | secAtJ I.G j ω ∉ Lc} with hBd
    have h2 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Bd ∨
        ω ∈ VolBd (atl D Wf) Φ (min c₂ c₃) ((B ^ 2) ^ (2 * k)) j := by
      have h3 : ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ Bd ∨
          ω ∈ VolBd (atl D Wf) Φ (min c₂ c₃) ((B ^ 2) ^ (2 * k)) j := by
        filter_upwards [hgood, hfr] with ω a1 a3 hω
        by_cases hb : ω ∈ Bd
        · exact Or.inl hb
        have hx : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 a1
        obtain ⟨e1, e2⟩ := negEq_bounds (FI := FI) (Fl := Fl) hB hkN hx (not_not.1 hb)
        have e3 := hb3 _ (not_not.1 hb) (a3 hω j).1.2 _ (earlyPt_code (Wf := Wf) D (a3 hω j).1)
        exact Or.inr ⟨(min_le_left _ _).trans e1, e2, (min_le_right _ _).trans e3⟩
      have h4 := (ae_restrict_iff' (h₀.1 hSm)).2 h3
      exact Measure.ae_smul_measure h4 _
    refine (measure_mono_ae (h2.mono fun ω h hω => ?_)).trans (hloss1 j)
    exact h.resolve_right hω
  exact ⟨_, fun K hd => by
    obtain ⟨Bg, e1, e2, e3, -, e5⟩ := bridge_of_vol hg hκ x₀ hμ herg hsupp ν hheight hdich huniq O
      hνM hFl.1 hFl.2.1 hkN (atl D Wf) h₀.1 hSm h0 hvol (lt_min hc₂ hc₃) hbd K hd
    exact ⟨Bg, e1, e2, e3, e5⟩⟩

end Bridge

section Src

open Dynamics Moduli Thm18 Thm18.StratumInputs Meas77 StageForecastV3 StageChartsV2 WitnessLimits
open Thm18.CanonData Thm18.GeomCoords Thm18.Stage717 Thm18.MixedLine SheetInputs Sat10Geom
  Sat8Limit StratumCharts StageTestsV4 StageCodingV3 Sat8Depth Sat13Disc Sat16Disc StratumDisc2
open Thm18.CanonPlanes Thm18.Sat6L717 GeomAtlas Sat10Inc Cover Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

set_option maxHeartbeats 1600000 in
/-- the facts at almost every source (positive stages) from the facts `StagePl` of the atlas -/
theorem ae_srcPt_pos_pl [IsProbabilityMeasure μ] [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) {s ℓ : ℕ}
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (hL : LabelData ν lab)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (H : StagePl FI Fl ℓ vPos D Wf ν S)
    (hsec : ∀ η ∈ S, I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η)
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin (1 + s + ℓ) → ℝ))}
    (DL : FlagLabelIn I FI (Fl (I.rkP ℓ) (Nat.le_of_succ_le (I.rkP_succ_le hℓ)))
      (Fl (I.rkP ℓ + 1) (I.rkP_succ_le hℓ)) (atl D Wf) Kr)
    (hDH : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ DL.H j) :
    haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
    ∀ᵐ ω ∂ν, lab ω ∈ S → SrcPt (PfPos I7 GD FI Fl ν ℓ) (DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ) lab
      (bump (s + ℓ + 1)) (lcJ I I7 (measurable_qcP (measurable_PfPos I7 GD FI Fl hFl.1.1 ν ℓ)))
      DL ω := by
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hP : ∀ᵐ x ∂ν, IsProbabilityMeasure (lab x) := h₀.2.mono fun z hz => hz.1
  have hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x := by
    have h := hFl.2.2 0
    have e : (fun y : unitAreaLocus A => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = id := by
      funext y; simp [SL2.aSL_zero]
    rwa [e, Measure.map_id] at h
  obtain ⟨RF⟩ := rayFacts_pos I7 GD FI Fl hFl.1.1 Kc Γm Γp hRd hgap hνM hL hP hRν hνC (s := s) hℓ
    hSm hSs hsec (Sat14.sheetAtlas I I7)
  have hRl := ae_ae_of_bind ν lab hL.meas hL.bind hRν
  have hcl := ae_ae_of_bind ν lab hL.meas hL.bind hνC
  set ρ := ν.map fun z => codeL I (lab z) with hρ
  have hPD := posDataQ_DposC I7 ρ GD FI Fl hFl.1.1 Kc Γm Γp hRd hgap hL.meas hρ hP hRl hcl
    (s := s) hℓ
  have hSf := ae_SfrC I7 ρ hL.meas hρ hP
  have hrW : ∀ {η : Measure (unitAreaLocus A)} (k : ℕ) (q : I.G.Mt),
      LinearMap.range (SfrC I7 ρ s η).mulVecLin = I.relStab η →
      LinearMap.range (WposFC I7 ρ FI Fl s k (η, q)).mulVecLin =
        I.relStab η ⊔ LinearMap.range (I.relPl FI Fl k q).mulVecLin := fun {η} k q h => by
    rw [WposFC, I.range_WposG, h]
  set Pc := DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ with hPc
  have hZ0 := fun η q => DposC_Z0 FI Fl I7 ρ GD hFl.1.1 s ℓ η q
  -- the planes of the frames
  have hset : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)),
      q ∈ planeSet Pc lab (WposFC I7 ρ FI Fl s ℓ) (WposFC I7 ρ FI Fl s (ℓ + 1)) := by
    filter_upwards [hPD, hSf, hL.atom] with z h1 h2 h3 hz
    have h4 := (h1 (hSs _ hz)).2
    have h5 := (h2 s (hSs _ hz)).1.1
    filter_upwards [h4, ae_lift_lab_eq I.G lab h3] with q a1 a2
    refine ⟨fun k => ?_, ?_⟩
    · rw [a2, hrW ℓ q h5]
      refine Mw_mem (Submodule.mem_sup_right (dev_mem_relPl ℓ q)) (fun v => ?_) _
      have := a1.1.1 v
      rw [I.range_WposF FI Fl (hSs _ hz)] at this
      rw [(hZ0 (lab z) q).1]; exact this
    · rw [a2, hrW (ℓ + 1) q h5, (hZ0 (lab z) q).2]
      have := a1.1.2.2.2.1
      rwa [I.range_WposF FI Fl (hSs _ hz)] at this
  have hset' := ae_lifts_of_ae_lift I7 ν hνM hgood hL hSm (measurableSet_planeSet (Pc := Pc)
    hL.meas (measurable_WposFC I7 ρ FI Fl hFl.1.1 s ℓ)
      (measurable_WposFC I7 ρ FI Fl hFl.1.1 s (ℓ + 1))) hset
  have hpp : ∀ᵐ x ∂ν, ∀ k hk, PerpAt I FI Fl k hk x := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : k ≤ I.G.V.N - 2
    · exact (ae_perpAt hg hκ x₀ ν hgood hU hheight hFl.1 k hk).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hk
  have hN2 := StageRelV6.two_mul_half_dimB I
  filter_upwards [ae_deckAt I7 GD hdeck hνM hgood hL hP hνC hSm Pc
      (measurable_PfPos I7 GD FI Fl hFl.1.1 ν ℓ) RF, hgood, hDH, hset', hpp, hPD, hSf,
      H.frame,
      ae_stageReads_pos_pl I7 D Wf hU h₀ hE hνM hνC hRd hgap hFl hℓ hSm hSs H]
    with ω a1 a2 a3 a4 a5 a6 a7 a8 a9 hω
  have hpr : I.G.pr (I.G.sec ω) = ω := I.G.pr_sec ω a2.2
  have hs := hSs _ hω
  have hSr := (a7 s hs).1.1
  obtain ⟨b1, b2⟩ := a4 hω _ hpr
  rw [hpr] at b1 b2
  have c1 := (a8 hω 0).2
  have hrow : rows I.G 0 ω = I.G.dev (I.G.sec ω) := by
    show I.G.dev (secAtJ I.G 0 ω) = _
    rw [secAtJ_zero]
  rw [hrow, secAtJ_zero, vPos, ← hrW ℓ _ hSr] at c1
  refine srcPt_of DL (fun ω => hFl.1.2.1 _ _ ω) (fun ω => hFl.1.2.1 _ _ ω) a2
    (fun j => (a8 hω j).1) (a3 hω) (a1 hω) (a9 hω).1 c1 (range_Mw_le b1) ?_ ?_ ?_
  · refine (LinearMap.finrank_range_le _).trans ?_
    rw [Module.finrank_fin_fun]
  · intro u hu
    rw [Gp_eq_UB DL hFl.1.2.1 (a3 hω 0)] at hu
    have e1 : I.rkP ℓ = I.G.V.N - 2 - (ℓ + 1) := by unfold rkP; omega
    rw [e1, ← annJ_pos (i := ℓ + 1) (by omega) a2 a2.2 a5 (I.relStab_le_K (lab ω))] at hu
    refine hu _ ⟨_, Submodule.mem_sup_right ?_, rfl⟩
    rw [← hrW (ℓ + 1) _ hSr]
    exact b2
  · intro x hx
    obtain ⟨u, hu, q, rfl⟩ := Thm18.CaseQFree.exists_decomp_K hs (a6 hs).1 hx
    refine Submodule.add_mem_sup ?_ ⟨q, rfl⟩
    rw [hrW ℓ _ hSr]
    exact Submodule.mem_sup_left hu

set_option maxHeartbeats 1600000 in
/-- the facts at almost every source (negative stages) from the facts `StagePl` of the atlas -/
theorem ae_srcPt_neg_pl [IsProbabilityMeasure μ] [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) {k p : ℕ} (hp : p = I.G.V.dV - (k + 1))
    {Wa : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wa p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (hL : LabelData ν lab)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = I.G.V.r)
    (H : StagePl FI Fl k vNeg D Wf ν S)
    (hsec : ∀ η ∈ S, I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η)
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    (DL : FlagLabelIn I FI (Fl (I.rknP k) (Nat.le_of_succ_le (I.rknP_succ_le hk1 hkn)))
      (Fl (I.rknP k + 1) (I.rknP_succ_le hk1 hkn)) (atl D Wf) Kr)
    (hDH : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ DL.H j) :
    haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
    ∀ᵐ ω ∂ν, lab ω ∈ S → SrcPt (PfNeg I7 GD FI Fl ν k) (DlNeg I7 GD FI Fl hFl.1.1 k) lab
      (bump (I.dwn k + 1)) (lcJ I I7 (measurable_qcP (measurable_PfNeg I7 GD FI Fl hFl.1.1 ν k)))
      DL ω := by
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hP : ∀ᵐ x ∂ν, IsProbabilityMeasure (lab x) := h₀.2.mono fun z hz => hz.1
  have hfin : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) := hP.mono fun _ _ => inferInstance
  have hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x := by
    have h := hFl.2.2 0
    have e : (fun y : unitAreaLocus A => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = id := by
      funext y; simp [SL2.aSL_zero]
    rwa [e, Measure.map_id] at h
  obtain ⟨RF⟩ := rayFacts_neg I7 GD FI Fl hFl.1.1 Kc Γm Γp hRd hgap hνM hL hP hRν hνC hk1 hkn
    hSm hsec (Sat14.sheetAtlas I I7)
  have hgoodL := Top38D.ae_map_goodLabels hL.meas hL.bind hfin (hRν.and hνC)
  have hPD : ∀ᵐ z ∂ν, I.NegData FI Kc Γm Γp Fl k (lab z)
      ((Top38D.DnegC I7 GD FI Fl hFl.1.1 k).D (lab z)) :=
    ae_of_ae_map hL.meas.aemeasurable
      (Top38D.negStageData_DnegC I7 GD FI Fl hFl.1.1 Kc Γm Γp hRd hgap hgoodL hk1 hkn)
  have hgl := ae_ae_of_bind ν lab hL.meas hL.bind hgood
  set Pc := DlNeg I7 GD FI Fl hFl.1.1 k with hPc
  have hZ0 := fun η q => DnegC_Z0 FI Fl I7 GD hFl.1.1 k η q
  have hW := fun {q : I.G.Mt} (hq : I.G.pr q ∈ I.G.good) => (wneg_spec FI Fl hk1 hkn hq).1.1
  have hWp := fun {q : I.G.Mt} (hq : I.G.pr q ∈ I.G.good) => (wneg_spec FI Fl hk1 hkn hq).2.1
  -- the planes of the frames
  have hset : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)),
      q ∈ planeSet Pc lab (fun x => I.WnegF FI Fl (I.dwn k + 1) k x.2)
        (fun x => I.WnegF FI Fl (I.dwn k + 2) (k - 1) x.2) := by
    filter_upwards [hPD, hL.atom, hgl] with z h1 h3 h5 hz
    filter_upwards [h1, ae_lift_lab_eq I.G lab h3,
      I.ae_lift_of_ae (lab z) (h5.mono fun x hx p hp => hp ▸ hx)] with q a1 a2 a3
    refine ⟨fun j => ?_, ?_⟩
    · rw [a2]
      refine Mw_mem ?_ (fun v => ?_) _
      · rw [hW a3]; exact I.dev_snd_mem_omegaPerp FI Fl k a3
      · rw [(hZ0 (lab z) q).1]; exact a1.1.1 v
    · rw [a2, (hZ0 (lab z) q).2]
      exact a1.1.2.2.2.1
  have hset' := ae_lifts_of_ae_lift I7 ν hνM hgood hL hSm (measurableSet_planeSet (Pc := Pc)
    hL.meas ((I.measurable_WnegF FI Fl hFl.1.1 _ _).comp measurable_snd)
      ((I.measurable_WnegF FI Fl hFl.1.1 _ _).comp measurable_snd)) hset
  have hpp : ∀ᵐ x ∂ν, ∀ k hk, PerpAt I FI Fl k hk x := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : k ≤ I.G.V.N - 2
    · exact (ae_perpAt hg hκ x₀ ν hgood hU hheight hFl.1 k hk).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hk
  filter_upwards [ae_deckAt I7 GD hdeck hνM hgood hL hP hνC hSm Pc
      (measurable_PfNeg I7 GD FI Fl hFl.1.1 ν k) RF, hgood, hDH, hset', hpp,
      H.frame,
      ae_stageReads_neg_pl I7 hp D Wf hU h₀ hE hνM hνC hRd hgap hFl hkn hSm hSs H]
    with ω a1 a2 a3 a4 a5 a8 a9 hω
  have hpr : I.G.pr (I.G.sec ω) = ω := I.G.pr_sec ω a2.2
  have hgs : I.G.pr (I.G.sec ω) ∈ I.G.good := by rw [hpr]; exact a2
  obtain ⟨b1, b2⟩ := a4 hω _ hpr
  rw [hpr] at b1 b2
  have c1 := (a8 hω 0).2
  have hrow : rows I.G 0 ω = I.G.dev (I.G.sec ω) := by
    show I.G.dev (secAtJ I.G 0 ω) = _
    rw [secAtJ_zero]
  rw [hrow, secAtJ_zero, vNeg, ← hW hgs] at c1
  refine srcPt_of DL (fun ω => hFl.1.2.1 _ _ ω) (fun ω => hFl.1.2.1 _ _ ω) a2
    (fun j => (a8 hω j).1) (a3 hω) (a1 hω) (a9 hω).1 c1 (range_Mw_le b1) ?_ ?_ ?_
  · refine (LinearMap.finrank_range_le _).trans ?_
    rw [Module.finrank_fin_fun]
  · intro u hu
    rw [Gp_eq_UB DL hFl.1.2.1 (a3 hω 0)] at hu
    rw [I.rknP_eq hkn, ← annJ_neg (k := k - 1) (by omega) a2 a2.2 a5] at hu
    refine hu _ ⟨_, Submodule.mem_sup_right ?_, rfl⟩
    rw [← hWp hgs]
    exact b2
  · refine le_trans (fun v hv => ?_) le_sup_left
    rw [hW hgs]
    intro f _
    rw [VModel.Ωf_apply, show I.G.V.absP v = 0 from hv, zero_dotProduct]

end Src

end Sat17Disc
end RationalBilliards
