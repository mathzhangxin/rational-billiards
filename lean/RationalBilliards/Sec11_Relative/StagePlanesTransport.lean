/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.MessagesAreCells

/-!
# The planes of the relative stage are transported by the return matrices

For almost every source of a relative stage the plane `span(x, y, Ê_n, S)` at a later visit is the
image of the plane at the earlier visit under the return matrix (`ae_trSet`), and it contains the
second row (`ae_row_mem`). Paper: tex 1886–1889.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat13Rel

open Dynamics Moduli Thm18 StratumCharts GeomAtlas StratumDisc StratumDisc2 StageChartsV2
open Thm18.StratumInputs Thm18.StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr CanonStageData CaseQFree CD2 CanonPlanes MeasFrames Sat8Rel LabelMeas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

section Proj

variable [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
  (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk)) (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

include hFl in
/-- **the canonical projection field reads the frame `[S(η) | Ê_ℓ | y]`** at almost every center of
almost every label (the first half of the proof of `CanonPlanes.ae_secPlane_PposSec`) -/
theorem ae_PposSec_eq (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : Measurable lab) (hρ : ρ = ν.map (fun z => codeL I (lab z)))
    (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (hRν : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s → ∀ᵐ p ∂(I.G.lift (lab z)),
      I.G.comp p ∈ I.G.completeC → PposSec I7 ρ GD FI Fl s ℓ (lab z, I.G.comp p) =
        projOf (WposFC I7 ρ FI Fl s ℓ (lab z, p)) := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  filter_upwards [ae_SfrC I7 ρ hlab hρ hP, hP, hRν, hcν] with z hz hPz hRz hcz hs
  obtain ⟨⟨hSr, hSi⟩, -⟩ := hz s hs
  have : IsFiniteMeasure (id (lab z)) := by change IsFiniteMeasure (lab z); infer_instance
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp (lab z) hRz hcz
  have hr : ∀ p, LinearMap.range (WposFC I7 ρ FI Fl s ℓ (lab z, p)).mulVecLin =
      LinearMap.range (I.WposF FI Fl (lab z) s ℓ p).mulVecLin := fun p => by
    rw [WposFC, range_WposG, hSr, I.range_WposF FI Fl hs]
  have hfC : ∀ q ∈ G, 0 < gramDet (WposFC I7 ρ FI Fl s ℓ (lab z, q)) := fun q hq =>
    I.gramDet_WposG_pos FI Fl hSr hSi (by omega) (hG q hq).1.1.1
  have hfP : ∀ q ∈ G, 0 < gramDet (I.WposF FI Fl (lab z) s ℓ q) := fun q hq =>
    gramDet_pos_of_range_eq (hfC q hq) (hr q)
  have he : ∀ q ∈ G, projOf (WposFC I7 ρ FI Fl s ℓ (lab z, q)) =
      projOf (I.WposF FI Fl (lab z) s ℓ q) := fun q hq =>
    projI_eq_of_range_eq (hfC q hq).ne' (hfP q hq).ne' (hr q)
  have hread := ae_cnProj_eq (L := id) I7 GD measurable_id
    (Pt := fun η p => projOf (WposFC I7 ρ FI Fl s ℓ (η, p)))
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s ℓ)) (lab z) hGm hG0
    (fun q hq q' hq' hcn => by
      rw [he q hq, he q' hq']
      refine projI_eq_of_range_eq (hfP q hq).ne' (hfP q' hq').ne' ?_
      rw [I.range_WposF FI Fl hs ℓ q, I.range_WposF FI Fl hs ℓ q',
        range_relPl_eq_of_cn hRd hgap (i := ℓ) hℓ (hG q hq).1 (hG q' hq').1 hcn])
    (fun q hq => isOrthProj_projI (hfC q hq).ne')
  filter_upwards [hread] with p hp hc
  rw [PposSec, onComp_comp _ _ hc, hp]

end Proj

section Transfer

variable {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- **from the lifts of the labels to the points**: a Borel set of marked points that is null for
the
lift of almost every label (with a property `Pr` of the label) misses every marked point over almost
every point -/
theorem ae_notMem_of_lift (I7 : Sec7Inputs I.G) [IsProbabilityMeasure ν] (hLD : LabelData ν lab)
    {Pr : Measure (unitAreaLocus A) → Prop} {B : Set I.G.Mt} (hB : MeasurableSet B)
    (h : ∀ᵐ z ∂ν, Pr (lab z) → I.G.lift (lab z) B = 0) :
    ∀ᵐ x ∂ν, Pr (lab x) → ∀ q : I.G.Mt, I.G.pr q = x → q ∉ B := by
  set N : Set (unitAreaLocus A) := {x | ∃ q ∈ B, I.G.pr q = x} with hNdef
  have hN : MeasurableSet N := measurableSet_image_pr I7 hB
  have h1 : ∀ᵐ z ∂ν, Pr (lab z) → lab z N = 0 := h.mono fun z hz hs =>
    ae_forall_fiber_of_lift I7 hB (hz hs)
  have hM : MeasurableSet {x | lab x N = 0} :=
    ((Measure.measurable_coe hN).comp hLD.meas) (measurableSet_singleton 0)
  have h2 : ν (N ∩ {x | lab x N = 0}) = 0 := by
    conv_lhs => rw [hLD.bind]
    rw [Measure.bind_apply (hN.inter hM) hLD.meas.aemeasurable]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hLD.atom] with z hz
    by_cases h : lab z N = 0
    · exact measure_mono_null inter_subset_left h
    · refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hz] with w hw hwN
      exact h (by have := hwN.2; rwa [mem_ofPred_eq, hw] at this)
  filter_upwards [h1, measure_eq_zero_iff_ae_notMem.1 h2] with x hx1 hx2 hs q hq hqB
  exact hx2 ⟨⟨q, hqB, hq⟩, hx1 hs⟩

end Transfer

section Stage

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- the projection onto `[S(η) | Ê_ℓ | y]` at a marked point -/
noncomputable def ptProj (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 →
      Cover.FlatBundle.bSub FI k) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (s ℓ : ℕ)
    (x : Measure (unitAreaLocus A) × I.G.Mt) : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  haveI := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  haveI : IsFiniteMeasure ((mixEarlier ν).map fun z => codeL I (lab z)) :=
    Measure.isFiniteMeasure_map _ _
  projOf (WposFC I7 ((mixEarlier ν).map fun z => codeL I (lab z)) FI Fl s ℓ x)

theorem measurable_ptProj (hFl : ∀ k hk, Measurable (Fl k hk)) (s ℓ : ℕ) :
    Measurable (ptProj I7 FI Fl ν lab s ℓ) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have : IsFiniteMeasure ((mixEarlier ν).map fun z => codeL I (lab z)) :=
    Measure.isFiniteMeasure_map _ _
  exact measurable_projOf (measurable_WposFC I7 _ FI Fl hFl s ℓ)

/-- **What holds at almost every point of every earlier law** (tex 2457–2490, Lemma 5.7): the
projection of the atlas at the component of every marked point `q` over `x` is the one onto
`S(η) + ℝy + Ê_ℓ` at `q`, and that frame has full rank with range `S(η) + (ℝy + Ê_ℓ)(q)` -/
theorem ae_stgProj_point (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (j : ℕ) :
    ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), Module.finrank ℝ (I.relStab (lab x)) = s →
      ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC →
        (stgPlane I7 GD FI Fl ν lab s ℓ (lab x) (I.G.comp q)).map (I.G.secι (I.G.comp q)) =
          I.relStab (lab x) ⊔ LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have : IsFiniteMeasure ((mixEarlier ν).map fun z => codeL I (lab z)) :=
    Measure.isFiniteMeasure_map _ _
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hprob : ∀ i : ℕ, IsProbabilityMeasure
      (ν.map fun y : unitAreaLocus A => SL2.aSL (-(i : ℝ)) • y) := fun i =>
    ⟨by rw [Measure.map_apply (continuous_const_smul _).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hLD : ∀ i : ℕ, LabelData (ν.map fun y => SL2.aSL (-(i : ℝ)) • y) lab := fun i =>
    labelData_of_isLabelling _ (fun s => BackwardMoments.map_uSL_bwd ν hU i s) lab (hlabE i)
  have hbind : ∀ i : ℕ, (ν.map fun y => SL2.aSL (-(i : ℝ)) • y) =
      (ν.map fun y => SL2.aSL (-(i : ℝ)) • y).bind lab := fun i => (hLD i).bind
  have hlab : Measurable lab := (hlabE 0).1
  have hPm : ∀ᵐ z ∂(mixEarlier ν), IsProbabilityMeasure (lab z) :=
    ae_mixEarlier_iff.2 fun i => (hlabE i).2.mono fun z hz => hz.1
  have h := ae_mixEarlier_iff.1 (ae_PposSec_eq I7 ((mixEarlier ν).map fun z => codeL I (lab z)) GD
    FI Fl hFl Kc Γm Γp hRd hgap (ν := mixEarlier ν) hlab rfl hPm
    (ae_mixEarlier_iff.2 fun i => ae_ae_of_bind _ lab hlab (hbind i) (hRν i))
    (ae_mixEarlier_iff.2 fun i => ae_ae_of_bind _ lab hlab (hbind i)
      (ae_complete_earlier ν hνC i)) (s := s) hℓ) j
  have hSfr := ae_mixEarlier_iff.1 (ae_SfrC I7 ((mixEarlier ν).map fun z => codeL I (lab z)) hlab
    rfl hPm) j
  -- the bad set of marked points
  set B : Set I.G.Mt := {q | I.G.comp q ∈ I.G.completeC ∧
    stgProj I7 GD FI Fl ν lab s ℓ (lab (I.G.pr q), I.G.comp q) ≠
      ptProj I7 FI Fl ν lab s ℓ (lab (I.G.pr q), q)} with hBdef
  have hBm : MeasurableSet B := by
    have h1 : Measurable fun q : I.G.Mt => stgProj I7 GD FI Fl ν lab s ℓ
        (lab (I.G.pr q), I.G.comp q) :=
      (measurable_stgProj I7 GD FI ν (lab := lab) s ℓ hFl).comp
        ((hlab.comp I.G.pr_cont.measurable).prodMk I.G.measurable_comp)
    have h2 : Measurable fun q : I.G.Mt => ptProj I7 FI Fl ν lab s ℓ (lab (I.G.pr q), q) :=
      (measurable_ptProj I7 FI ν hFl s ℓ).comp
        ((hlab.comp I.G.pr_cont.measurable).prodMk measurable_id)
    exact (I.G.measurable_comp I.G.measurableSet_completeC).inter
      (measurableSet_eq_fun h1 h2).compl
  have hB0 := ae_notMem_of_lift I7 (hLD j) (Pr := fun η => Module.finrank ℝ (I.relStab η) = s) hBm
    (by
      filter_upwards [h, (hLD j).atom] with z hz hat hs
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hz hs, I.ae_lift_of_ae (lab z) (hat.mono fun x hx p hp => hp ▸ hx)]
        with p hp1 hp2 hpB
      refine hpB.2 ?_
      rw [hp2]
      exact hp1 hpB.1)
  filter_upwards [hB0, hSfr, hRν j] with x hx1 hx2 hx3 hs q hq hqC
  obtain ⟨⟨hSr, hSi⟩, -⟩ := hx2 s hs
  have hg57 : I.Good57 FI Fl Kc Γm Γp q := hx3.2 q hq
  have hgood : I.G.pr q ∈ I.G.good := hg57.1.1
  have he : stgProj I7 GD FI Fl ν lab s ℓ (lab x, I.G.comp q) =
      projOf (WposFC I7 ((mixEarlier ν).map fun z => codeL I (lab z)) FI Fl s ℓ (lab x, q)) := by
    by_contra hne
    refine hx1 hs q hq ⟨hqC, ?_⟩
    rw [hq]; exact hne
  have hpos : 0 < gramDet
      (WposFC I7 ((mixEarlier ν).map fun z => codeL I (lab z)) FI Fl s ℓ (lab x, q)) :=
    I.gramDet_WposG_pos FI Fl hSr hSi (by omega) hgood
  have hr : LinearMap.range
      (WposFC I7 ((mixEarlier ν).map fun z => codeL I (lab z)) FI Fl s ℓ (lab x, q)).mulVecLin =
      I.relStab (lab x) ⊔ LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin := by
    rw [WposFC, range_WposG, hSr]
  have hmem := projOf_mem hpos
  have hy : ∀ v ∈ I.relStab (lab x) ⊔ LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin,
      I.G.V.Ωf v (I.G.secY (I.G.comp q)) = 0 := by
    intro v hv
    rw [secY_comp hqC]
    exact omega_y_of_mem FI Fl hgood ℓ (sup_le_sup_right (I.relStab_le_K _) _ hv)
  have hsp : stgPlane I7 GD FI Fl ν lab s ℓ (lab x) (I.G.comp q) =
      (I.relStab (lab x) ⊔ LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin).comap
        (I.G.secι (I.G.comp q)) := by
    rw [stgPlane, show 1 + s + ℓ = s + ℓ + 1 by omega, secPlane, he, span_secFr hqC hmem.1 hmem.2
      (by rw [range_projOf hpos, hr]; exact hy), range_projOf hpos, hr]
  rw [hsp, Submodule.map_comap_eq]
  refine inf_eq_right.2 fun v hv => ⟨I.G.secCoord (I.G.comp q) v, ?_⟩
  exact I.G.secι_secCoord hqC (hy v hv)

end Stage

/-! ## The plane of the plaque label of a point -/

section Cone

variable {G : Cover (g := g) (κ := κ) μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the two choices of the flat data of a component have the same linear part -/
lemma cmpData_eq_secι {b : G.Cmp} (hb : b ∈ G.completeC) :
    (StageIncV3.cmpData G b).2.2 = G.secι b := by
  obtain ⟨-, -, -, h4⟩ := StageIncV3.cmpData_spec G hb
  have h5 := (G.sec_spec hb).2.2.2
  refine LinearMap.ext fun w => ?_
  have e : ∀ w, (StageIncV3.cmpData G b).1 + (StageIncV3.cmpData G b).2.2 w =
      G.secX b + G.secι b w := fun w => congrArg Prod.fst ((h4 w).symm.trans (h5 w))
  have e0 := e 0
  rw [map_zero, map_zero, add_zero, add_zero] at e0
  have e1 := e w
  rw [e0] at e1
  exact add_left_cancel e1

open StageIncV3 in
/-- the range of the cone of a plaque from one of its points and the range of its frame -/
lemma range_coneV_eq {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} (P : PlaqueAtlas G Wf p)
    (a : P.𝒜) (z : Fin p → ℝ) :
    LinearMap.range (coneV G P a) = Submodule.span ℝ {coneV G P a (cone1 z)} ⊔
      (LinearMap.range (P.Lsec a)).map (cmpData G (P.cmp a)).2.2 := by
  have hl : ∀ z : Fin p → ℝ, lsec p (cone1 z) = 1 := fun z => by simp [lsec, cone1]
  have h0 : ∀ u, (cmpData G (P.cmp a)).2.2 (P.Lsec a u) =
      coneV G P a (cone1 u) - coneV G P a (cone1 0) := fun u => by
    rw [coneV_apply, coneV_apply, hl, hl, tailE_cone1, tailE_cone1, map_zero, map_zero]
    module
  apply le_antisymm
  · rintro _ ⟨e, rfl⟩
    have e1 : coneV G P a e = lsec p e • coneV G P a (cone1 z) +
        (cmpData G (P.cmp a)).2.2 (P.Lsec a (tailE e - lsec p e • z)) := by
      rw [coneV_apply, coneV_apply, hl, tailE_cone1]
      simp only [map_sub, map_smul]
      module
    rw [e1]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      ⟨_, ⟨_, rfl⟩, rfl⟩
  · refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, rfl⟩) ?_
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [h0]
    exact Submodule.sub_mem _ ⟨_, rfl⟩ ⟨_, rfl⟩

open StageIncV3 in
/-- **the plane of the plaque label of a complete point `q`** is `ℝ x + ι_b(W)` (tex 2510–2512) -/
theorem range_coneV_codeOf {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {q : I.G.Mt}
        (hq : I.G.comp q ∈ I.G.completeC)
    (hd : Module.finrank ℝ (Wst (lab (I.G.pr q)) (I.G.comp q)) = p) {a : (Sat10Inc.atl D Wf).𝒜}
    (ha : a = D.codeOf q) :
    LinearMap.range (coneV I.G (Sat10Inc.atl D Wf) a) = Submodule.span ℝ {(I.G.dev q).1} ⊔
      (Wst (lab (I.G.pr q)) (I.G.comp q)).map (I.G.secι (I.G.comp q)) := by
  have hc : (Sat10Inc.atl D Wf).cmp a = I.G.comp q := by rw [ha]; exact D.cmpOf_codeOf q
  have hc' : (Sat10Inc.atl D Wf).cmp a ∈ I.G.completeC := by rw [hc]; exact hq
  have hev : (Sat10Inc.atl D Wf).plaqueEv (a, D.zq q) = q := by rw [ha]; exact D.ev_codeOf hq
  have hr : LinearMap.range ((Sat10Inc.atl D Wf).Lsec a) =
      Wst (lab (I.G.pr q)) (I.G.comp q) := by
    have h2 : Wst (D.lbl (D.codeOf q)) (D.cmpOf (D.codeOf q)) =
        Wst (lab (I.G.pr q)) (I.G.comp q) := by
      rw [D.lbl_codeOf hq, D.cmpOf_codeOf]
    have h1 := D.toLabelAtlasL.hLrange (D.codeOf q) (by
      show Module.finrank ℝ (Wst (D.lbl (D.codeOf q)) (D.cmpOf (D.codeOf q))) = p
      rw [h2]; exact hd)
    rw [ha]
    exact h1.trans h2
  rw [range_coneV_eq _ _ (D.zq q), ← dev_plaqueEv_fst I.G _ hc', hev, hr, cmpData_eq_secι hc', hc]

end Cone

section Final

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

open StageCodingV3 in
/-- **The planes of the atlas are transported by the block matrices** at almost every source of the
stage, see the module docstring (tex 1886–1889, 2457–2490, 3719–3721) -/
theorem ae_trSet (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (hlab : IsLabelling ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (hp : 1 + s + ℓ ≤ I.G.V.dV - 1)
    (D : AtlasData I.G lab (stgPlane I7 GD FI Fl ν lab s ℓ) (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) :
    ∀ᵐ ω ∂ν, Module.finrank ℝ (I.relStab (lab ω)) = s →
      ω ∈ Rel24.TrSet I.G (Sat10Inc.atl D Wf) := by
  have hm : ∀ j : ℕ, Measurable fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y := fun j =>
    (continuous_const_smul _).measurable
  have h1 := ae_all_iff.2 fun j => ae_of_ae_map (hm j).aemeasurable
    (ae_stgProj_point I7 GD FI ν hFl hU hlabE Kc Γm Γp hRd hgap hRν hνC (s := s) hℓ j)
  have h2 := ae_all_iff.2 fun j => ae_of_ae_map (hm j).aemeasurable (hRν j)
  filter_upwards [h1, h2, Sat10Inc.label_at_visit hlab hlabE] with ω k1 k2 k3 hs j l hj hjl
  have hst : ∀ i : ℕ, I.relStab (lab (SL2.aSL (-(i : ℝ)) • ω)) = I.relStab (lab ω) := fun i => by
    rw [k3 i, Sat10Inc.bwd, FlagFlow.relStab_map_aSL]
  -- the plane of the plaque label of a hit
  have hpl : ∀ i : ℕ, PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω ∈
      PlaqueAtlasT.hitReg (Sat10Inc.atl D Wf) i →
      LinearMap.range (StageIncV3.coneV I.G (Sat10Inc.atl D Wf)
        (PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω).1.2) =
      Submodule.span ℝ {(rows I.G i ω).1} ⊔ (I.relStab (lab ω) ⊔ LinearMap.range
        (I.relPl FI Fl ℓ (I.G.sec (SL2.aSL (-(i : ℝ)) • ω))).mulVecLin) := fun i hi => by
    have hg : ω ∈ goodAt I.G i := ((Sat10Inc.atl D Wf).earlyPt_mem_iff i ω).1 hi.2
    have hpr : I.G.pr (I.G.sec (SL2.aSL (-(i : ℝ)) • ω)) = SL2.aSL (-(i : ℝ)) • ω :=
      I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 hg.1)
    have h3 : (Sat10Inc.atl D Wf).earlyPt i ω = D.rd (I.G.sec (SL2.aSL (-(i : ℝ)) • ω)) := by
      simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
    rw [D.rd_of_complete hg.2] at h3
    have h4 := k1 i (by rw [hst i]; exact hs) _ hpr hg.2
    rw [range_coneV_codeOf D Wf hg.2 (finrank_stgPlane I7 GD FI ν s ℓ hp _ _)
      (show (PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω).1.2 = _ from congrArg Prod.fst h3),
      hpr, h4, hst i]
    rfl
  have hgω : ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).1 (k2 0).1.1
  set q := I.G.sec (SL2.aSL (-(j : ℝ)) • ω) with hq
  set γ := γint I.G j (j + l) ω with hγ
  have hqj : I.G.pr q = SL2.aSL (-(j : ℝ)) • ω :=
    I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2
      (((Sat10Inc.atl D Wf).earlyPt_mem_iff j ω).1 hj.2).1)
  have hq1 : I.G.pr (SL2.aSL (-(l : ℝ)) • q) = SL2.aSL (-((j + l : ℕ) : ℝ)) • ω := by
    rw [I.G.pr_smul, hqj, smul_smul, SL2.aSL_mul]
    congr 2; push_cast; ring
  have hq' : I.G.sec (SL2.aSL (-((j + l : ℕ) : ℝ)) • ω) = γ • SL2.aSL (-(l : ℝ)) • q :=
    (Sat11Com.gint_smul hgω).symm
  rw [hpl j hj, hpl (j + l) hjl, hq', Submodule.map_sup, Submodule.map_sup]
  congr 1
  · -- the first row
    have h5 := (rows_transport I.G j (j + l) hgω).2
    rw [h5, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (Real.exp_pos _).ne'),
      Submodule.map_span, Set.image_singleton]
    rfl
  · congr 1
    · -- the stabilizer lies in `K`, which the deck group fixes
      ext v
      constructor
      · intro hv
        exact ⟨v, hv, I.G.ρ_K γ v (I.relStab_le_K _ hv)⟩
      · rintro ⟨v, hv, rfl⟩
        rw [show (I.G.ρ γ).toLinearMap v = v from I.G.ρ_K γ v (I.relStab_le_K _ hv)]
        exact hv
    · -- the lifted flag
      have h6 : I.G.pr (SL2.aSL (-(l : ℝ)) • q) ∈ I.G.good := by rw [hq1]; exact (k2 (j + l)).1.1
      rw [← Top34.map_range_of_deck γ _ _ (Top34.relPl_deck FI Fl ℓ γ h6)]
      congr 1
      exact FlagFlow.range_relPl_eq_of_diag I hRd hgap hℓ (-(l : ℝ)) ((k2 j).2 q hqj)
        ((k2 (j + l)).2 _ hq1) (by
          rw [neg_neg, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul])

open StageCodingV3 in
/-- **The planes of the atlas contain the second row** at almost every source (tex 2457–2490, 2821:
`W = [S(η) + ℝy + E]`) -/
theorem ae_row_mem (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hlab : IsLabelling ν lab)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (hp : 1 + s + ℓ ≤ I.G.V.dV - 1)
    (D : AtlasData I.G lab (stgPlane I7 GD FI Fl ν lab s ℓ) (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (i : ℕ) :
    ∀ᵐ ω ∂ν, Module.finrank ℝ (I.relStab (lab ω)) = s →
      PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω ∈
        PlaqueAtlasT.hitReg (Sat10Inc.atl D Wf) i →
      (rows I.G i ω).2 ∈ LinearMap.range (StageIncV3.coneV I.G (Sat10Inc.atl D Wf)
        (PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω).1.2) := by
  have hm : Measurable fun y : unitAreaLocus A => SL2.aSL (-(i : ℝ)) • y :=
    (continuous_const_smul _).measurable
  filter_upwards [ae_of_ae_map hm.aemeasurable (ae_stgProj_point I7 GD FI ν hFl hU hlabE Kc Γm Γp
    hRd hgap hRν hνC (s := s) hℓ i), Sat10Inc.label_at_visit hlab hlabE] with ω k1 k3 hs hi
  have hst : I.relStab (lab (SL2.aSL (-(i : ℝ)) • ω)) = I.relStab (lab ω) := by
    rw [k3 i, Sat10Inc.bwd, FlagFlow.relStab_map_aSL]
  have hg : ω ∈ goodAt I.G i := ((Sat10Inc.atl D Wf).earlyPt_mem_iff i ω).1 hi.2
  have hpr : I.G.pr (I.G.sec (SL2.aSL (-(i : ℝ)) • ω)) = SL2.aSL (-(i : ℝ)) • ω :=
    I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 hg.1)
  have h3 : (Sat10Inc.atl D Wf).earlyPt i ω = D.rd (I.G.sec (SL2.aSL (-(i : ℝ)) • ω)) := by
    simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
  rw [D.rd_of_complete hg.2] at h3
  have h4 := k1 (by rw [hst]; exact hs) _ hpr hg.2
  rw [range_coneV_codeOf D Wf hg.2 (finrank_stgPlane I7 GD FI ν s ℓ hp _ _)
    (show (PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω).1.2 = _ from congrArg Prod.fst h3),
    hpr, h4]
  refine Submodule.mem_sup_right (Submodule.mem_sup_right ⟨Fin.snoc 0 1, ?_⟩)
  rw [Matrix.mulVecLin_apply, StratumInputs.relPl, CD2.snocCol_mulVec, Fin.snoc_last, one_smul]
  have h5 : (fun k => (Fin.snoc (0 : Fin ℓ → ℝ) 1 : Fin (ℓ + 1) → ℝ) (Fin.castSucc k)) = 0 := by
    funext k; simp
  rw [h5, Matrix.mulVec_zero, zero_add]
  rfl

omit [IsProbabilityMeasure ν] in
open StageCodingV3 in
/-- the second row of an earlier point as the row of its plaque label, in the Euclidean model -/
lemma mem_colSp_of_rows {p : ℕ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {P : PlaqueAtlas I.G Wf p} {K : DiscreteAssembly.DiscreteConstants} (hd : K.d = I.G.V.dV)
        {i : ℕ}
    {ω : unitAreaLocus A} (hi : PlaqueAtlasT.earlyPt P i ω ∈ PlaqueAtlasT.hitReg P i)
    (h : (rows I.G i ω).2 ∈ LinearMap.range
      (StageIncV3.coneV I.G P (PlaqueAtlasT.earlyPt P i ω).1.2)) :
    Sat10Rel.cst I.G hd (StageTestsV4.labRow I.G P (PlaqueAtlasT.earlyPt P i ω).1) ∈
      StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G P hd (PlaqueAtlasT.earlyPt P i ω).1) := by
  have hg : ω ∈ goodAt I.G i := (P.earlyPt_mem_iff i ω).1 hi.2
  have h1 := StageTestsV4.labRow_eq I.G P (a := (PlaqueAtlasT.earlyPt P i ω).1) hi.2
    (PlaqueAtlasT.earlyPt P i ω).2
  have h2 : P.plaqueEv ((PlaqueAtlasT.earlyPt P i ω).1.2, (PlaqueAtlasT.earlyPt P i ω).2) =
      I.G.sec (SL2.aSL (-(i : ℝ)) • ω) := P.plaqueEv_earlyPt hg
  rw [h2] at h1
  obtain ⟨e, he⟩ := h
  refine StageGraphObjs.mem_colSp.2 ⟨WithLp.ofLp e, ?_⟩
  rw [StageDiscV7.coneMatK_mulVec7, ← h1]
  exact congrArg (StageCodingV3.rowCast I.G hd) he.symm

end Final

end Sat13Rel
end RationalBilliards
