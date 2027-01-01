/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.NoAtomsAtlas

/-!
# The section laws of a stage have no atoms

The stage measures are horocycle invariant (`stageMeas_uSL`) and the stage planes contain the
second row (`vy_mem_gWpos`), so `Sec07_Leaves/NoAtomsAtlas.lean` applies (`hna_stage`); hence the
partner can
be drawn by a measurable coupling.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat6Charts

open Dynamics Moduli Thm18 StratumCharts GeomAtlas PlaqueLabel StratumDisc StratumDisc2
  StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **the stage measure is horocycle-invariant** -/
theorem stageMeas_uSL {ν : Measure (unitAreaLocus A)}
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (hlab : IsLabelling ν lab)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) (s : ℝ) :
    (stageMeas ν lab S).map (fun y => SL2.uSL s • y) = stageMeas ν lab S := by
  have hm : Measurable fun y : unitAreaLocus A => SL2.uSL s • y :=
    (continuous_const_smul _).measurable
  have hE : MeasurableSet (lab ⁻¹' S) := hlab.1 hSm
  have hinv := Theorem18Top.ae_lab_smul_eq hU lab (hlab.2.mono fun z hz => ⟨hz.1, hz.2.2⟩) s
  unfold stageMeas
  rw [Measure.map_smul _ hm.aemeasurable]
  congr 1
  ext B hB
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), Measure.restrict_apply hB]
  have h1 : ν ((fun y => SL2.uSL s • y) ⁻¹' B ∩ lab ⁻¹' S) =
      ν ((fun y => SL2.uSL s • y) ⁻¹' (B ∩ lab ⁻¹' S)) := by
    refine measure_congr ?_
    filter_upwards [hinv] with y hy
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · show lab (SL2.uSL s • y) ∈ S
      rw [hy]; exact h.2
    · show lab y ∈ S
      rw [← hy]; exact h.2
  rw [h1, ← Measure.map_apply hm (hB.inter hE), hU s]

/-- **the label is constant along almost every horocycle, at almost every time** -/
theorem ae_ae_lab_uSL (LC : LabelCode (unitAreaLocus A)) {ζ : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ζ] (hU : ∀ s : ℝ, ζ.map (fun y => SL2.uSL s • y) = ζ)
    (hlab : IsLabelling ζ lab) :
    ∀ᵐ z ∂ζ, lab z univ = 1 ∧ ∀ᵐ s : ℝ, lab (SL2.uSL s • z) = lab z := by
  have hc : Measurable fun q : ℝ × unitAreaLocus A => SL2.uSL q.1 • q.2 :=
    ((SL2.continuous_uSL.comp continuous_fst).smul continuous_snd).measurable
  have hm : ∀ s, Measurable fun y : unitAreaLocus A => SL2.uSL s • y := fun s =>
    (continuous_const_smul _).measurable
  have hset : MeasurableSet {q : ℝ × unitAreaLocus A |
      LC.code (lab (SL2.uSL q.1 • q.2)) = LC.code (lab q.2) ∧ lab (SL2.uSL q.1 • q.2) univ = 1} :=
    (measurableSet_eq_fun (LC.hcode.comp (hlab.1.comp hc))
      (LC.hcode.comp (hlab.1.comp measurable_snd))).inter
      (((Measure.measurable_coe MeasurableSet.univ).comp (hlab.1.comp hc))
        (measurableSet_singleton 1))
  have h1 : ∀ s : ℝ, ∀ᵐ z ∂ζ, LC.code (lab (SL2.uSL s • z)) = LC.code (lab z) ∧
      lab (SL2.uSL s • z) univ = 1 := fun s => by
    filter_upwards [Theorem18Top.ae_lab_smul_eq hU lab
      (hlab.2.mono fun z hz => ⟨hz.1, hz.2.2⟩) s, hlab.2]
      with z hz hz'
    have := hz'.1
    exact ⟨by rw [hz], by rw [hz]; exact measure_univ⟩
  have h2 : ∀ᵐ z ∂ζ, ∀ᵐ s : ℝ, LC.code (lab (SL2.uSL s • z)) = LC.code (lab z) ∧
      lab (SL2.uSL s • z) univ = 1 :=
    (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := ζ) hset).1 (Eventually.of_forall h1)
  filter_upwards [h2, hlab.2] with z hz hz'
  have hp := hz'.1
  refine ⟨measure_univ, hz.mono fun s hs => ?_⟩
  rw [← LC.dec_code _ ⟨hs.2⟩, ← LC.dec_code (lab z) hp, hs.1]

/-- **`hna` for the stage measures** (`ChartRestStage.ChartRestZ`), for a plaque atlas built from
`AtlasData`. `hlabE` (D, Definition 2.4): `lab` labels every earlier law; `hWE` (D): at almost
every earlier point the stage subspace of its label has dimension `p` and contains the direction of
the second row ("we include `y`", tex 2471–2472). No condition on `μ.support`. -/
theorem hna_stage (D : AtlasData G lab Wst p)
    (Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)) (ν : Measure (unitAreaLocus A))
    [IsFiniteMeasure ν] (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlab : IsLabelling ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνg : ∀ᵐ x ∂ν, x ∈ G.good)
    (hνC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (hWE : ∀ j : ℕ, ∀ᵐ x ∂(stageMeas ν lab S), ∀ q : G.Mt,
      G.pr q = SL2.aSL (-(j : ℝ)) • x →
        Module.finrank ℝ (Wst (lab (G.pr q)) (G.comp q)) = p ∧
          G.vy (G.comp q) ∈ Wst (lab (G.pr q)) (G.comp q)) (j : ℕ) :
    ∀ᵐ a ∂(outerLaw (stageMeas ν lab S)
        (PlaqueAtlasT.earlyPt (D.toLabelAtlasL.toPlaqueAtlas Wf) j) univ).fst,
      NullSingletonClass ((outerLaw (stageMeas ν lab S)
        (PlaqueAtlasT.earlyPt (D.toLabelAtlasL.toPlaqueAtlas Wf) j) univ).condKernel a) := by
  have hm : Measurable fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y :=
    (continuous_const_smul _).measurable
  have h1 := ae_ae_lab_uSL D.LC (ζ := ν.map fun y => SL2.aSL (-(j : ℝ)) • y)
    (fun s => BackwardMoments.map_uSL_bwd ν hU j s) (hlabE j)
  exact hna_of_atlasData D Wf (stageMeas ν lab S) (stageMeas_uSL hU hlab hSm)
    (ae_stageMeas_of_ae ν hνg) (ae_stageMeas_of_ae ν hνC) j
    (ae_stageMeas_of_ae ν (ae_of_ae_map hm.aemeasurable h1)) (hWE j)

/-- **`y ∈ W`**: the positive stage subspaces contain the direction of the second row, at every
label and component ("we include `y`", tex 2471–2472; `W_0 = span(y, S(η))`) -/
theorem vy_mem_gWpos {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) (ℓ : ℕ) (η : Measure (unitAreaLocus A)) (b : I.G.Cmp) :
    I.G.vy b ∈ I.gWpos FI Fl Gd ℓ η b := by
  unfold StratumInputs.gWpos
  induction ℓ with
  | zero =>
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  | succ ℓ ih => exact Submodule.mem_sup_left ih

end Sat6Charts
end RationalBilliards
