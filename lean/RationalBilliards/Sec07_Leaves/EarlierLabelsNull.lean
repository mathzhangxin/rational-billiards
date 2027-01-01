/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.NullSetsCountingLift
import RationalBilliards.Sec08_Matching.StageAtlas

/-!
# The labels of the earlier laws, and Lemma 7.4 at every visit

Every visit `j` has its own label: a source with label `η = lab ζ` has the label `(a_{-j})_* η` at
the earlier point.  This file proves, for almost every source label simultaneously for all visits,
the facts about `(a_{-j})_* η` that Lemma 7.4 needs (tex 2280–2305: "The section hypothesis is
invariant under the diagonal flow"; Definition 2.4, tex 992–994), and derives the uniform law of
the cube coordinate on the boxes at every visit.

* `LabFacts`: probability, labelled by itself, section volume along the stage planes, dimension;
* `ae_labFacts_gWpos`, `ae_labFacts_gWneg` (discrete case), `ae_labFacts_stgPlane` (relative case,
  the planes of the constructed atlas `Sat8Rel.stageAtlas`): `LabFacts` at every visit, from
  `SecAt` at the label itself (the definition of the stage set) and the reading predicate at the
  earlier laws.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas Dynamics Moduli Thm18 StratumCharts StratumDisc2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the earlier law of a law at the visit `j` -/
noncomputable def bwd {Z : Type*} [MeasurableSpace Z] [MulAction SL(2, ℝ) Z] (j : ℕ)
    (η : Measure Z) : Measure Z :=
  η.map fun y => SL2.aSL (-(j : ℝ)) • y

lemma measurable_aSL (j : ℕ) :
    Measurable fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y :=
  (continuous_const_smul _).measurable

section Facts

variable (I : StratumInputs 𝔐 μ) (lab : unitAreaLocus A → Measure (unitAreaLocus A))
  (Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (p : ℕ)

/-- **What Lemma 7.4 needs of a label**: a probability measure (Definition 2.4) whose points have
it as their label, with section volume along the stage planes, of dimension `p` at almost every
complete component with nonzero leaf -/
def LabFacts (η : Measure (unitAreaLocus A)) : Prop :=
  IsProbabilityMeasure η ∧ (∀ᵐ x ∂η, lab x = η) ∧ I.SecAt (Wst η) η ∧
    ∀ (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt), SigmaFinite β →
      IsFiberDisintegration (I.G.lift η) I.G.comp β κ' →
      ∀ᵐ b ∂β, b ∈ I.G.completeC → κ' b ≠ 0 → Module.finrank ℝ (Wst η b) = p

variable {I lab Wst p}

/-- Lemma 7.4 on the counting lift, from the facts at the label -/
theorem LabFacts.rectS (I7 : Sec7Inputs I.G) (D : AtlasData I.G lab Wst p)
    {η : Measure (unitAreaLocus A)} (h : LabFacts I lab Wst p η) : RectS (liftC I.G η) D.rd := by
  have := h.1
  exact rectS_lift_atlas I7 D η h.2.1 h.2.2.1 h.2.2.2

end Facts

section Labels

variable {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

omit [IsProbabilityMeasure ν] in
/-- **the label at the visit `j` is `(a_{-j})_*` of the label of the source** -/
theorem label_at_visit (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab) :
    ∀ᵐ ω ∂ν, ∀ j : ℕ, lab (SL2.aSL (-(j : ℝ)) • ω) = bwd j (lab ω) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  filter_upwards [MixedLeaf.ae_hlab_all h₀ hE] with ω h j
  rw [bwd, ← h j, Measure.map_map (measurable_aSL j) (continuous_const_smul _).measurable]
  have e : ((fun x : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • x) ∘ fun x => SL2.aSL (j : ℝ) • x) =
      id := by
    funext x
    simp only [Function.comp_apply, smul_smul, SL2.aSL_mul]
    simp [SL2.aSL_zero]
  rw [e, Measure.map_id]

instance (j : ℕ) : IsProbabilityMeasure (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_aSL j).aemeasurable).2 inferInstance

/-- **Statements at the points of the earlier laws hold at the labels of all visits**: a predicate
that holds at almost every point of every earlier law holds, for almost every source label and
every `j`, almost surely under the label `(a_{-j})_* lab ζ` of the visit -/
theorem ae_visit_of_ae (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    {Pr : unitAreaLocus A → Prop}
    (h : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), Pr x) :
    ∀ᵐ ζ ∂ν, ∀ j : ℕ, ∀ᵐ x ∂(bwd j (lab ζ)), Pr x := by
  have h1 : ∀ᵐ ζ ∂ν, ∀ j : ℕ, ∀ᵐ x ∂(lab (SL2.aSL (-(j : ℝ)) • ζ)), Pr x := by
    refine ae_all_iff.2 fun j => ?_
    have hLD := labelData_of_isLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y)
      (fun s => BackwardMoments.map_uSL_bwd ν hU j s) lab (hE j)
    exact ae_of_ae_map (measurable_aSL j).aemeasurable (ae_ae_of_bind _ lab hLD.meas hLD.bind (h j))
  filter_upwards [h1, label_at_visit h₀ hE] with ζ h2 h3 j
  rw [← h3 j]; exact h2 j

/-- the labels of all visits label themselves -/
theorem ae_self_visit (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab) :
    ∀ᵐ ζ ∂ν, ∀ j : ℕ, IsProbabilityMeasure (bwd j (lab ζ)) ∧
      ∀ᵐ x ∂(bwd j (lab ζ)), lab x = bwd j (lab ζ) := by
  have h1 : ∀ᵐ ζ ∂ν, ∀ j : ℕ, ∀ᵐ x ∂(lab (SL2.aSL (-(j : ℝ)) • ζ)),
      lab x = lab (SL2.aSL (-(j : ℝ)) • ζ) := by
    refine ae_all_iff.2 fun j => ?_
    have hLD := labelData_of_isLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y)
      (fun s => BackwardMoments.map_uSL_bwd ν hU j s) lab (hE j)
    exact ae_of_ae_map (measurable_aSL j).aemeasurable hLD.atom
  filter_upwards [h1, label_at_visit h₀ hE, h₀.2] with ζ h2 h3 h4 j
  have := h4.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff
    (measurable_aSL j).aemeasurable).2 inferInstance, ?_⟩
  rw [← h3 j]; exact h2 j

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}

omit [IsProbabilityMeasure ν] in
/-- the reading predicate at the time-zero law from the one at the earlier law `j = 0` -/
lemma ae_zero_of_all {Pr : unitAreaLocus A → Prop}
    (h : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), Pr x) : ∀ᵐ x ∂ν, Pr x := by
  have h1 := h 0
  have e : (fun y : unitAreaLocus A => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = id := by
    funext y; simp [SL2.aSL_zero]
  rwa [e, Measure.map_id] at h1

/-- **The facts at every visit, positive stages** (tex 2280–2305, 2457–2482, 1886–1913): from the
section hypothesis at the label of the source.  `hRd` (G: diagonal return charts, Lemma 5.7),
`hgap` (Theorem 3.1), `hRν` (reading predicate at the earlier laws, Proposition 5.3), labellings
(D) -/
theorem ae_labFacts_gWpos (I7 : Sec7Inputs I.G)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ ζ ∂ν, I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab ζ)) (lab ζ) →
      Module.finrank ℝ (I.relStab (lab ζ)) = s →
      ∀ j : ℕ, LabFacts I lab (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ) (1 + s + ℓ)
        (bwd j (lab ζ)) := by
  have hLD := labelData_of_isLabelling ν hU lab h₀
  filter_upwards [ae_self_visit hU h₀ hE, ae_visit_of_ae hU h₀ hE hRν, h₀.2,
    ae_ae_of_bind ν lab hLD.meas hLD.bind (ae_zero_of_all hRν)] with ζ h1 h2 h3 h4 hs hd j
  have := h3.1
  refine ⟨(h1 j).1, (h1 j).2, ?_, fun β κ' _ hdis => ?_⟩
  · exact FlagFlow.secAt_gWpos_map_aSL I7 hRd hgap hℓ (lab ζ) (-(j : ℝ)) h4 (h2 j) hs
  · exact EarlierLaws.ae_finrank_gWpos I7 _ _ (h2 j)
      (by rw [bwd, FlagFlow.relStab_map_aSL]; exact hd) hℓ β κ' hdis

/-- **The facts at every visit, negative stages** (tex 2492–2499) -/
theorem ae_labFacts_gWneg (I7 : Sec7Inputs I.G)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {k : ℕ} (hk : k ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ ζ ∂ν, I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k (lab ζ)) (lab ζ) →
      ∀ j : ℕ, LabFacts I lab (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k) (I.G.V.dV - (k + 1))
        (bwd j (lab ζ)) := by
  have hLD := labelData_of_isLabelling ν hU lab h₀
  filter_upwards [ae_self_visit hU h₀ hE, ae_visit_of_ae hU h₀ hE hRν, h₀.2,
    ae_ae_of_bind ν lab hLD.meas hLD.bind (ae_zero_of_all hRν)] with ζ h1 h2 h3 h4 hs j
  have := h3.1
  refine ⟨(h1 j).1, (h1 j).2, ?_, fun β κ' _ hdis => ?_⟩
  · exact FlagFlow.secAt_gWneg_map_aSL I7 hRd hgap hk (lab ζ) (-(j : ℝ)) h4 (h2 j) hs
  · exact EarlierLaws.ae_finrank_gWneg I7 _ _ (h2 j) hk β κ' hdis

/-- the section hypothesis depends on the planes at almost every point of the lift only -/
theorem secAt_congr (I7 : Sec7Inputs I.G) {η : Measure (unitAreaLocus A)} [IsFiniteMeasure η]
    {W W' : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (h : ∀ᵐ q ∂(I.G.lift η), I.G.comp q ∈ I.G.completeC → W' (I.G.comp q) = W (I.G.comp q))
    (hs : I.SecAt W η) : I.SecAt W' η := by
  have := I7.measurableEq
  intro β κ' hβ hdis
  filter_upwards [hs β κ' hβ hdis, CosetSec.ae_base_of_ae_pts hdis
    (P := fun b => b ∈ I.G.completeC → W' b = W b) h] with b h1 h2 hb
  by_cases h0 : κ' b = 0
  · have hz : I.G.secLeaf κ' b = 0 := by rw [Cover.secLeaf, h0]; exact Measure.comap_zero _
    rw [hz]
    exact flatAlong_of_map_add_eq _ _ fun v _ => Measure.map_zero _
  · rw [h2 h0 hb]; exact h1 hb

/-- **The facts at every visit for the planes of the constructed atlas of a relative stage**
(`Sat8Rel.stageAtlas`; tex 4730–4780) -/
theorem ae_labFacts_stgPlane (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (hp : 1 + s + ℓ ≤ I.G.V.dV - 1) :
    ∀ᵐ ζ ∂ν, I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab ζ)) (lab ζ) →
      Module.finrank ℝ (I.relStab (lab ζ)) = s →
      ∀ j : ℕ, LabFacts I lab (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ) (1 + s + ℓ)
        (bwd j (lab ζ)) := by
  have hP : ∀ᵐ ζ ∂ν, ∀ j : ℕ, Module.finrank ℝ (I.relStab (bwd j (lab ζ))) = s →
      ∀ᵐ q ∂(I.G.lift (bwd j (lab ζ))), I.G.comp q ∈ I.G.completeC →
        Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ (bwd j (lab ζ)) (I.G.comp q) =
          I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (bwd j (lab ζ)) (I.G.comp q) := by
    have h1 : ∀ᵐ ζ ∂ν, ∀ j : ℕ, _ := ae_all_iff.2 fun j =>
      ae_of_ae_map (measurable_aSL j).aemeasurable (Sat8Rel.ae_stgPlane_eq_gWpos I7 GD FI ν hFl hU
        hE Kc Γm Γp hRd hgap hRν hνC (s := s) hℓ j)
    filter_upwards [h1, label_at_visit h₀ hE] with ζ h2 h3 j
    rw [← h3 j]; exact h2 j
  filter_upwards [ae_labFacts_gWpos I7 hU h₀ hE hRd hgap hRν (s := s) hℓ, hP] with ζ h1 h2 hs hd j
  obtain ⟨h3, h4, h5, -⟩ := h1 hs hd j
  have hd' : Module.finrank ℝ (I.relStab (bwd j (lab ζ))) = s := by
    rw [bwd, FlagFlow.relStab_map_aSL]; exact hd
  exact ⟨h3, h4, secAt_congr I7 (h2 j hd') h5, fun β κ' _ _ => Eventually.of_forall fun b _ _ =>
    Sat8Rel.finrank_stgPlane I7 GD FI ν s ℓ hp _ b⟩

end Labels

/-! ## The uniform law of the cube coordinate at every visit -/

section Flat

variable {I : StratumInputs 𝔐 μ} {𝒱 : Type*} [MeasurableSpace 𝒱] {p : ℕ}

/-- **the source law of a stage is the mixture of its labels, and the facts hold at every visit** -/
theorem ae_facts_stage {Z : Type} [MeasurableSpace Z] {lab : Z → Measure Z}
    {ν : Measure Z} (hL : LabelData ν lab) {S : Set (Measure Z)} (hSm : MeasurableSet S)
    {Q : Measure Z → Prop} (h : ∀ᵐ ζ ∂ν, lab ζ ∈ S → Q (lab ζ)) :
    ∀ᵐ ζ ∂(stageMeas ν lab S), labC lab ζ = lab ζ ∧ Q (labC lab ζ) := by
  filter_upwards [ae_stageMeas_of_ae ν (hL.atom.mono fun z hz => labC_eq_of lab hz),
    ae_stageMeas_of_ae ν h, ae_stageMeas_lab_mem ν hL.meas hSm] with ζ h1 h2 h3
  exact ⟨h1, by rw [h1]; exact h2 h3⟩

end Flat

end Sat10Inc
end RationalBilliards
