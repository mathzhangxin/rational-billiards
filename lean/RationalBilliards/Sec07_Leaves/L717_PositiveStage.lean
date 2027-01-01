/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_LabelData
import RationalBilliards.Sec07_Leaves.L717_DeckRules
import RationalBilliards.Sec07_Leaves.L717_Orthogonality

/-!
# Lemma 7.17 for the canonical data of a positive stage

`ae_stageIn3_DposC`: at almost every label with a given dimension of the stabilizer the canonical
frames of a positive stage satisfy all conditions under which Lemma 7.17 (tex 2709–2830) is proved;
the splitting is orthogonal (`ae_horth_DposC`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Thm18
namespace Sat6L717

open Dynamics Moduli StratumInputs StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr CanonStageData CaseQFree CD2 CanonPlanes
open Sheets717ModW Thm18.Sheets717Scalar Sheets717Orth
open LabelMeas hiding GPar
open SectionToBox
open Glue18 Meas77 RaysV3 Stage717 GeomIn717 Thm18.Sheets717Atlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- **`horth` for the parametric canonical data** (hypotheses as in
`CanonStageData.coordProps_pcoordOf`). -/
theorem ae_horth_pcoordOf {Λ : Type*} [MeasurableSpace Λ] (I7 : Sec7Inputs I.G)
    (GD : GeomData I) {L : Λ → Measure (unitAreaLocus A)} (hL : Measurable L) {dw dq : ℕ}
    {PtW PtWp : Λ → I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hW : Measurable fun x : Λ × I.G.Mt => PtW x.1 x.2)
    (hWp : Measurable fun x : Λ × I.G.Mt => PtWp x.1 x.2)
    {ιQ : Λ → Matrix (Fin I.G.V.dV) (Fin dq) ℝ} (hιQ : Measurable ιQ) (l : Λ)
    [IsFiniteMeasure (L l)] {G : Set I.G.Mt} (hGm : MeasurableSet G)
    (hG0 : I.G.lift (L l) Gᶜ = 0)
    (hcW : ∀ q ∈ G, ∀ q' ∈ G, cn I q = cn I q' → PtW l q = PtW l q')
    (hcWp : ∀ q ∈ G, ∀ q' ∈ G, cn I q = cn I q' → PtWp l q = PtWp l q')
    (hOW : ∀ q ∈ G, IsOrthProj (PtW l q)) (hOWp : ∀ q ∈ G, IsOrthProj (PtWp l q))
    {Wf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ}
    {Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ}
    (hlk : ∀ᵐ p ∂(I.G.lift (L l)), cn I p ∈ I.G.completeC ∧ PtW l p = projOf (Wf p) ∧
      PtWp l p = projOf (Wpf p) ∧ 0 < gramDet (Wf p) ∧ 0 < gramDet (Wpf p) ∧
      (I.G.dev p).2 ∈ LinearMap.range (Wf p).mulVecLin ∧
      LinearMap.range (Wf p).mulVecLin ≤ LinearMap.range (Wpf p).mulVecLin)
    (hF : ∀ᵐ p ∂(I.G.lift (L l)),
      NFrame ((pcoordOf I I7 GD hL dw dq PtW PtWp hW hWp ιQ hιQ).D l) p) :
    ∀ᵐ p ∂(I.G.lift (L l)),
      ∀ w ∈ WOf ((pcoordOf I I7 GD hL dw dq PtW PtWp hW hWp ιQ hιQ).D l) p,
        vcOf ((pcoordOf I I7 GD hL dw dq PtW PtWp hW hWp ιQ hιQ).D l) p ⬝ᵥ w = 0 := by
  refine ae_horth_coordOfProj GD
    ((measurable_cnProj I7 GD hL hW).comp (measurable_const.prodMk measurable_id))
    ((measurable_cnProj I7 GD hL hWp).comp (measurable_const.prodMk measurable_id)) (ιQ l)
    (Wf := Wf) (Wpf := Wpf) ?_ hF
  filter_upwards [ae_cnProj_eq I7 GD hL hW l hGm hG0 hcW hOW,
    ae_cnProj_eq I7 GD hL hWp l hGm hG0 hcWp hOWp, hlk] with p h1 h2 h3
  obtain ⟨hc, a, b, c, d, e, f⟩ := h3
  exact ⟨hc, h1.trans a, h2.trans b, c, d, e, f⟩

/-- the fields `QF`, `hQF` of the Lemma 7.17 bundles from the frame of `Q` of the stage data
(Definition 7.4) -/
noncomputable def qframe_of_QFrame {η : Measure (unitAreaLocus A)} {ι : Matrix (Fin I.G.V.dV)
    (Fin dq) ℝ}
    (h : QFrame I η ι) : QFrame717 I η dq where
  ιQ := ι.mulVecLin
  hιQ := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => h.2 q ?_
    have hq' : ι *ᵥ q = 0 := hq
    rw [hq']
    exact Submodule.zero_mem _
  hιQK := h.1
  hQS := by
    refine eq_bot_iff.2 fun w hw => ?_
    obtain ⟨⟨q, rfl⟩, hwS⟩ := hw
    rw [h.2 q hwS, map_zero]
    exact Submodule.zero_mem _

section Positive

variable [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
variable (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk))

/-- **`horth` for the canonical positive data at almost every label of dimension `s`**
(hypotheses as in `CanonPlanes.posDataQ_DposC`). -/
theorem ae_horth_DposC (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : Measurable lab) (hρ : ρ = ν.map (fun z => codeL I (lab z)))
    (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (hRν : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s →
      (∀ᵐ p ∂(I.G.lift (lab z)), NFrame ((DposC I7 ρ GD FI Fl hFl s ℓ).D (lab z)) p) →
      ∀ᵐ p ∂(I.G.lift (lab z)), ∀ w ∈ WOf ((DposC I7 ρ GD FI Fl hFl s ℓ).D (lab z)) p,
        vcOf ((DposC I7 ρ GD FI Fl hFl s ℓ).D (lab z)) p ⬝ᵥ w = 0 := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  filter_upwards [ae_SfrC I7 ρ hlab hρ hP, hP, hRν, hcν] with z hz hPz hRz hcz hs hF
  obtain ⟨⟨hSr, hSi⟩, hQ⟩ := hz s hs
  have : IsFiniteMeasure (id (lab z)) := by change IsFiniteMeasure (lab z); infer_instance
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp (lab z) hRz hcz
  have hGae : ∀ᵐ q ∂(I.G.lift (lab z)), q ∈ G := ae_iff.2 hG0
  have hr : ∀ k p, LinearMap.range (WposFC I7 ρ FI Fl s k (lab z, p)).mulVecLin =
      LinearMap.range (I.WposF FI Fl (lab z) s k p).mulVecLin := fun k p => by
    rw [WposFC, range_WposG, hSr, I.range_WposF FI Fl hs]
  have hfC : ∀ k, k ≤ I.G.V.N - 2 → ∀ q ∈ G,
      0 < gramDet (WposFC I7 ρ FI Fl s k (lab z, q)) := fun k hk q hq =>
    I.gramDet_WposG_pos FI Fl hSr hSi hk (hG q hq).1.1.1
  have hfP : ∀ k, k ≤ I.G.V.N - 2 → ∀ q ∈ G, 0 < gramDet (I.WposF FI Fl (lab z) s k q) :=
    fun k hk q hq => gramDet_pos_of_range_eq (hfC k hk q hq) (hr k q)
  have he : ∀ k, k ≤ I.G.V.N - 2 → ∀ q ∈ G, projOf (WposFC I7 ρ FI Fl s k (lab z, q)) =
      projOf (I.WposF FI Fl (lab z) s k q) := fun k hk q hq =>
    projI_eq_of_range_eq (hfC k hk q hq).ne' (hfP k hk q hq).ne' (hr k q)
  refine ae_horth_pcoordOf (L := id) (Wf := I.WposF FI Fl (lab z) s ℓ)
    (Wpf := fun p => (I.WposF FI Fl (lab z) s (ℓ + 1) p :
      Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 2)) ℝ)) I7 GD measurable_id
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s ℓ))
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s (ℓ + 1)))
    (measurable_ιQC I7 ρ s) (lab z) hGm hG0 ?_ ?_ ?_ ?_ ?_
    hF
  · intro q hq q' hq' hcn
    rw [he ℓ (by omega) q hq, he ℓ (by omega) q' hq']
    refine projI_eq_of_range_eq (hfP ℓ (by omega) q hq).ne' (hfP ℓ (by omega) q' hq').ne' ?_
    rw [I.range_WposF FI Fl hs ℓ q, I.range_WposF FI Fl hs ℓ q',
      range_relPl_eq_of_cn hRd hgap (i := ℓ) hℓ.le (hG q hq).1 (hG q' hq').1 hcn]
  · intro q hq q' hq' hcn
    rw [he (ℓ + 1) (by omega) q hq, he (ℓ + 1) (by omega) q' hq']
    refine projI_eq_of_range_eq (hfP (ℓ + 1) (by omega) q hq).ne'
      (hfP (ℓ + 1) (by omega) q' hq').ne' ?_
    rw [I.range_WposF FI Fl hs (ℓ + 1) q, I.range_WposF FI Fl hs (ℓ + 1) q',
      range_relPl_eq_of_cn hRd hgap (i := ℓ + 1) hℓ (hG q hq).1 (hG q' hq').1 hcn]
  · intro q hq
    exact isOrthProj_projI (hfC ℓ (by omega) q hq).ne'
  · intro q hq
    exact isOrthProj_projI (hfC (ℓ + 1) (by omega) q hq).ne'
  · filter_upwards [hGae] with p hp
    refine ⟨(hG p hp).2.2, he ℓ (by omega) p hp, he (ℓ + 1) (by omega) p hp,
      hfP ℓ (by omega) p hp, hfP (ℓ + 1) (by omega) p hp, ?_, ?_⟩
    · rw [I.range_WposF FI Fl hs, relPl, range_snocCol]
      exact Submodule.mem_sup_right (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _))
    · rw [I.range_WposF FI Fl hs, I.range_WposF FI Fl hs]
      exact sup_le_sup_left (I.range_relPl_le FI Fl (hG p hp).1.1.2.1 hℓ) _

include hFl in
/-- **An instance of `In717StageIn3`: the canonical data of a positive stage.**  At almost every
label `η = lab z` in a set `S` of labels with `dim S(η) = s`, the bundle holds for the canonical
coordinate data `DposC` and the canonical projection `1 - P_{W⁺}`, given the sheet atlas `𝒜` (G).
Other hypotheses: those of `CanonPlanes.stageFrames_DposC` (`hRd` (G); `hgap`, `hRν`, `hcomplν`;
labels (D)).  No hypothesis on the support of `μ`; `s = 0`, `s = r` (`Q = 0`) are allowed. -/
theorem ae_stageIn3_DposC (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (hρ : ρ = ν.map (fun z => codeL I (lab z)))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) {S : Set (Measure (unitAreaLocus A))}
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hatom : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ x ∂(lab z), lab x = lab z)
    (𝒜 : SheetAtlas I.G) (φ : (Fin (s + ℓ + 1) → ℝ) → ℝ≥0∞) :
    ∀ᵐ z ∂ν, lab z ∈ S →
      Nonempty (In717StageIn3 (pfOfCn fun b => 1 - PplusC I7 GD FI Fl ν ℓ b)
        (DposC I7 ρ GD FI Fl hFl s ℓ).D lab (lab z) φ) := by
  have H := stageFrames_DposC I7 ρ GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hP hρ hRν hcomplν hℓ
    hSs hatom
  have hRl := ae_ae_of_bind ν lab hlab hbind hRν
  have hcl := ae_ae_of_bind ν lab hlab hbind hcomplν
  filter_upwards [H.hF, H.hP, hRl,
    posDataQ_DposC I7 ρ GD FI Fl hFl Kc Γm Γp hRd hgap hlab hρ hP hRl hcl (s := s) hℓ,
    ae_horth_DposC I7 ρ GD FI Fl hFl Kc Γm Γp hRd hgap hlab hρ hP hRl hcl (s := s) hℓ,
    Top36.ae_peq_canon I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hRν hcomplν hRl hℓ]
    with z h1 h2 h3 h4 h5 h6 hzS
  have hs := hSs _ hzS
  have hD := h4 hs
  have hbase : ∀ᵐ p ∂(I.G.lift (lab z)), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae (lab z) (h3.mono fun x hx p hp => hp ▸ hx.1)
  obtain ⟨hW, he⟩ := hW_he_posQ FI Fl Kc Γm Γp hℓ hs hD hbase
    (fun q => (DposC_Z0 FI Fl I7 ρ GD hFl s ℓ (lab z) q).1)
    (fun q => (DposC_Z0 FI Fl I7 ρ GD hFl s ℓ (lab z) q).2) (h1 hzS)
  exact ⟨{ hG := by
             filter_upwards [h1 hzS, h2 hzS] with p a b
             exact ⟨a, b.1.trans b.2.symm⟩
           hQK := hD.1.1
           hW := hW
           he := he
           hPidem := Eventually.of_forall fun p => Top36.pidem_canon I7 GD FI Fl ν ℓ (Z0 I p)
           hPeq := h6
           QF := qframe_of_QFrame hD.1
           hQF := rfl
           𝒜 := 𝒜
           horth := h5 hs (h1 hzS) }⟩

end Positive

end Sat6L717
end Thm18
end RationalBilliards
