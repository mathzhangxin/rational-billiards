/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.FlatSplitting
import RationalBilliards.Sec10_Mixed.EarlierPointRestrictions

/-!
# The mixed stage over the constructed atlas

The planes of the plaque atlas are the stage planes at the earlier points of every visit, at almost
every source (`ae_stgPlane_early`), and the facts on the flags hold at the earlier points of every
visit (`ae_visFlagS`). Paper: tex 2457–2482, 2885–2890, 2936–2956, 4102–4132.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Centered Units2 CaseQFree CaseMeas
  CoordData Sat10Mix GeomCoords MixedCoset StageCodingV3 Sat10Inc StratumCharts Sat8Rel Sat12Mix
  StageChartsV2 StratumDisc2 CD2 Sat13Com MixedCase Sat14Mix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-- the facts `SrcGood` see the family of planes only at the earlier point -/
lemma SrcGood.congrW {dw dq dq' : ℕ} {Dl : Lbl I → I.CoordData dw dq}
    {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}
    {W W' : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ SrcGood Dl Dq top W lab j)
    (e : W' (lab (I.G.pr (secAtJ I.G j ω))) (I.G.comp (secAtJ I.G j ω)) =
      W (lab (I.G.pr (secAtJ I.G j ω))) (I.G.comp (secAtJ I.G j ω))) :
    ω ∈ SrcGood Dl Dq top W' lab j := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, { h4 with fr := ⟨h4.fr.1, h4.fr.2.1, e.trans h4.fr.2.2⟩ }, h5, h6⟩

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

/-- **The planes of the constructed atlas are the stage planes at the earlier point of every
visit** (tex 2457–2482 with Lemma 5.7) -/
theorem ae_stgPlane_early (hFl : ∀ k hk, Measurable (Fl k hk)) {ν : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure ν] (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ ω ∂ν, ∀ j : ℕ, Module.finrank ℝ (I.relStab (lab (SL2.aSL (-(j : ℝ)) • ω))) = s →
      ∀ q : I.G.Mt, I.G.pr q = SL2.aSL (-(j : ℝ)) • ω → I.G.comp q ∈ I.G.completeC →
        stgPlane I7 GD FI Fl ν lab s ℓ (lab (I.G.pr q)) (I.G.comp q) =
          I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab (I.G.pr q)) (I.G.comp q) := by
  have h1 : ∀ᵐ ω ∂ν, ∀ j : ℕ, _ := ae_all_iff.2 fun j =>
    ae_of_ae_map (measurable_aSL j).aemeasurable
      (Sat13Rel.ae_stgProj_point I7 GD FI ν hFl hU hlabE Kc Γm Γp hRd hgap hRν hνC (s := s) hℓ j)
  have h2 : ∀ᵐ ω ∂ν, ∀ j : ℕ, _ := ae_all_iff.2 fun j =>
    ae_of_ae_map (measurable_aSL j).aemeasurable (hRν j)
  filter_upwards [h1, h2] with ω k1 k2 j hs q hq hc
  rw [gWpos_eq_comap_of_good FI Fl Kc Γm Γp hRd hgap hℓ _ hc (by rw [hq]; exact k2 j), hq,
    ← k1 j hs q hq hc, Submodule.comap_map_eq_of_injective (I.G.sec_spec hc).1]

/-- `stgPlane = gWpos` at the labels of every visit, at the component of almost every point of the
lifted label (premise of `Sat10Inc.ae_enlFacts_mix`) -/
theorem ae_stgPlane_visit (hFl : ∀ k hk, Measurable (Fl k hk)) {ν : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure ν] (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (h₀ : IsLabelling ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) {S : Set (Measure (unitAreaLocus A))}
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s) :
    ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, ∀ᵐ q ∂(I.G.lift (bwd j (lab ζ))),
      I.G.comp q ∈ I.G.completeC →
        stgPlane I7 GD FI Fl ν lab s ℓ (bwd j (lab ζ)) (I.G.comp q) =
          I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (bwd j (lab ζ)) (I.G.comp q) := by
  have h1 : ∀ᵐ ζ ∂ν, ∀ j : ℕ, _ := ae_all_iff.2 fun j =>
    ae_of_ae_map (measurable_aSL j).aemeasurable (ae_stgPlane_eq_gWpos I7 GD FI ν hFl hU
      hlabE Kc Γm Γp hRd hgap hRν hνC (s := s) hℓ j)
  filter_upwards [h1, label_at_visit h₀ hlabE] with ζ h2 h3 hζ j
  have h4 := h2 j
  rw [h3 j] at h4
  exact h4 (by rw [bwd, FlagFlow.relStab_map_aSL]; exact hSs _ hζ)

/-- **The facts at the earlier points of every visit, over the constructed atlas**: `ae_visFlag`
with the planes `Sat8Rel.stgPlane` (tex 2457–2482, 4096–4119, 4408–4412) -/
theorem ae_visFlagS (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab)
    (hL : StratumDisc2.LabelData ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp (mixEarlier ν) lab s ℓ Pc.D)
    (hO : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthQ I η (Pc.D η))
    (hE : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthE I η (Pc.D η))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hst : ∀ᵐ z ∂ν, lab z ∈ S → ∀ j : ℕ, MixStage FI Fl Kc Γm Γp (lab (SL2.aSL (-(j : ℝ)) • z))
      (Pc.D (lab (SL2.aSL (-(j : ℝ)) • z))))
    (hRν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.comp p ∈ I.G.completeC)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hgν : ∀ᵐ x ∂ν, x ∈ I.G.good) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hRe : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hcF : I.IsCanonFlag FI ν Fl)
    (hcFE : ∀ j : ℕ, I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ, ω ∈ srcV I FI Fl lab (stgPlane I7 GD FI Fl ν lab s ℓ) Pc.D
      (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (¬ ℓ ≠ 0) (ℓ + 1) j := by
  have hSrc : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ,
      ω ∈ SrcGood Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (¬ ℓ ≠ 0)
        (stgPlane I7 GD FI Fl ν lab s ℓ) lab j ∧ VisFlag I FI Fl (ℓ + 1) lab Pc.D (secAtJ I.G j ω)
            := by
    filter_upwards [ae_visFlag I7 GD FI Fl Kc Γm Γp hdeck hRd hgap hℓ ν hlab hL hlabE Pc hPc hO hE
      Bq hSm hst hRν hcν hgν hFl hRe, ae_stgPlane_early I7 GD FI Fl Kc Γm Γp hFl hU hlabE hRd hgap
        hRe hνC (s := s) hℓ.le, label_at_visit hlab hlabE] with ω h1 h2 h3 hω j
    obtain ⟨h4, h5⟩ := h1 hω j
    have hpr : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω :=
      I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 h4.1.1)
    refine ⟨SrcGood.congrW h4 (h2 j ?_ _ hpr h4.1.2), h5⟩
    rw [h3 j, bwd, FlagFlow.relStab_map_aSL]
    exact hSs _ hω
  -- `W = S + ℝy + Ê_ℓ` at the earlier point
  have hpt : ∀ᵐ ω ∂ν, ∀ j : ℕ, _ := ae_all_iff.2 fun j =>
    ae_of_ae_map (measurable_aSL j).aemeasurable
      (Sat13Rel.ae_stgProj_point I7 GD FI ν hFl hU hlabE Kc Γm Γp hRd hgap hRe hνC (s := s) hℓ.le j)
  have hW : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ,
      LinearMap.range (Mw (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω)).mulVecLin =
        I.relStab (lab (I.G.pr (secAtJ I.G j ω))) ⊔
          LinearMap.range (I.relPl FI Fl (ℓ + 1 - 1) (secAtJ I.G j ω)).mulVecLin := by
    filter_upwards [hSrc, hpt, label_at_visit hlab hlabE] with ω h1 h2 h3 hω j
    obtain ⟨h4, -⟩ := h1 hω j
    have hpr : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω :=
      I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 h4.1.1)
    have h5 := h2 j (by rw [h3 j, bwd, FlagFlow.relStab_map_aSL]; exact hSs _ hω) _ hpr h4.1.2
    have H := h4.2.2.2.1
    have h6 := H.fr.2.2
    rw [hpr] at h6 ⊢
    refine Eq.trans ?_ h5
    rw [h6, Submodule.map_comap_eq]
    have h7 := H.fr.range_le h4.1.2
    rw [hpr] at h7
    exact (inf_eq_right.2 h7).symm
  filter_upwards [hSrc, ae_rowFl hg hκ x₀ hU hgν hheight hcF hcFE hW] with ω h1 h2 hω j
  exact ⟨(h1 hω j).1, (h1 hω j).2, h2 hω j⟩

/-- the function `q_n` of Corollary 5.9 depends on the rank only -/
lemma qnPin_congr (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) {r r' : ℕ}
    (e : r = r') (h : r + 1 ≤ I.G.V.N - 2) (h' : r' + 1 ≤ I.G.V.N - 2) :
    I.qnPin FI Fl h = I.qnPin FI Fl h' := by
  subst e; rfl

end Sat16Mix
end RationalBilliards
