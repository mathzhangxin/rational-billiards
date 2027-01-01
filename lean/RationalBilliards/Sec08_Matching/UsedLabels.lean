/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.DiscreteMessages

/-!
# The used labels of a discrete stage

Paper, tex 2465, 2497 (the stage planes `D = ℝx + W`, `W ∩ K = S(η)`), 3687–3689 ("pulling the
conull sets back to the sources before selecting witnesses").

The partners of the experiment are plaque labels, and at the labels of a null set nothing is known.
The message code records a set `𝒢` of labels (`PixOK`), so that the partners of a visit with label
in `𝒢` are in `𝒢`:

* `IsUsed 𝒢` (`Sec09_Counting/DiscreteMessages.lean`): `𝒢` is Borel, and at its labels the component
  is complete,
`S(η) ⊆ D`, `η` is a
  probability measure (`LabOK`);
* `VisOK 𝒢` (there): the sources all of whose visits have a label in `𝒢` and a plane with `D ∩ K =
S(η)`;
* `exists_used`: for almost every source of the stage in `VisOK 𝒢`, such a set exists (`𝒢` is the
  complement of a Borel hull of the bad labels in the sum of the laws of the labels of the visits).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Disc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageTestsV4 Sat13Disc
open Dynamics Moduli Thm18 Thm18.StratumInputs StageCodingV3 StageChartsV2 StratumCharts
  Thm18.Cover Thm18.Cover.FlatBundle GeomAtlas StratumDisc2 ChartRestStage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ) {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas I.G Wf p) (lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A))
  (lab : unitAreaLocus A → Measure (unitAreaLocus A))

variable {I P lbl lab}

/-- a set whose preimage is null is null for the image measure, in standard Borel spaces -/
lemma map_null {Y Z : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] {ρ : Measure Y} [IsFiniteMeasure ρ] {f : Y → Z} (hf : Measurable f)
    {B : Set Z} (h : ρ (f ⁻¹' B) = 0) : ρ.map f B = 0 := by
  obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null h
  have h1 := Sat8OrigStrip.nullMeasurableSet_image_of_standardBorel hf htm.compl (ρ.map f)
  have h2 : B ⊆ (f '' tᶜ)ᶜ := by
    rintro _ hz ⟨y, hy, rfl⟩
    exact hy (ht hz)
  refine measure_mono_null h2 ?_
  rw [Measure.map_apply₀ hf.aemeasurable h1.compl]
  exact measure_mono_null (fun y hy => by
    by_contra h3
    exact hy ⟨y, h3, rfl⟩) ht0

/-- **a set of used labels exists** -/
theorem exists_used [StandardBorelSpace (unitAreaLocus A)] {ρ : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ρ]
    (h : ∀ᵐ ω ∂ρ, ∀ j, LabOK I.G P lbl I.relStab (PlaqueAtlasT.earlyPt P j ω).1 ∧
      ∀ c, I.G.V.absP (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) = 0 →
        labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c ∈
          I.relStab (lbl (PlaqueAtlasT.earlyPt P j ω).1))
    (hl : ∀ᵐ ω ∂ρ, ∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      lbl (PlaqueAtlasT.earlyPt P j ω).1 = lab ω) :
    ∃ 𝒢, IsUsed I P lbl 𝒢 ∧ ∀ᵐ ω ∂ρ, ω ∈ VisOK I P lbl lab 𝒢 := by
  have hm : ∀ j, Measurable fun ω => (PlaqueAtlasT.earlyPt P j ω).1 := fun j =>
    measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt P j)
  set lam : Measure (ℕ × P.𝒜) := Measure.sum fun j => ρ.map fun ω => (PlaqueAtlasT.earlyPt P j ω).1
    with hlam
  set B : Set (ℕ × P.𝒜) := {a | ¬ LabOK I.G P lbl I.relStab a} with hB
  have h0 : lam B = 0 := by
    rw [hlam, Measure.sum_apply_eq_zero]
    exact fun j => map_null (hm j) (ae_iff.1 (h.mono fun ω hω => (hω j).1))
  have h1 : lam (toMeasurable lam B) = 0 := by rw [measure_toMeasurable, h0]
  have h2 : ∀ᵐ ω ∂ρ, ∀ j, (PlaqueAtlasT.earlyPt P j ω).1 ∉ toMeasurable lam B := by
    refine ae_all_iff.2 fun j => ?_
    have h3 : (ρ.map fun ω => (PlaqueAtlasT.earlyPt P j ω).1) (toMeasurable lam B) = 0 :=
      Measure.sum_apply_eq_zero.1 h1 j
    exact ae_of_ae_map (hm j).aemeasurable (measure_eq_zero_iff_ae_notMem.1 h3)
  refine ⟨(toMeasurable lam B)ᶜ, ⟨(measurableSet_toMeasurable _ _).compl, fun a ha => ?_⟩, ?_⟩
  · by_contra h3
    exact ha (subset_toMeasurable _ _ h3)
  · filter_upwards [h, h2, hl] with ω a b c
    exact fun j hj => ⟨b j, c j hj, (a j).2⟩

/-! ## The visits of the stages -/

variable {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]

/-- `(ℝx + S + ℝy + Ê) ∩ K = S` for `S ⊆ K`: the lifts are injective over the absolute space (tex
2465, 1712–1713) -/
lemma mem_of_absP_zero' {i : ℕ} (hi : i ≤ I.G.V.N - 2) {q : I.G.Mt} (hq : I.G.pr q ∈ I.G.good)
    {T : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hT : T ≤ I.G.V.K) {v : Fin I.G.V.dV → ℝ}
    (hv : v ∈ Submodule.span ℝ {(I.G.dev q).1} ⊔
      (T ⊔ LinearMap.range (I.relPl FI Fl i q).mulVecLin)) (h0 : I.G.V.absP v = 0) : v ∈ T := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨t, ht, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hb
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 ha
  have h1 : I.G.V.absP t = 0 := hT ht
  have hy : I.G.V.Ωf (I.G.dev q).2 (I.relPl FI Fl i q *ᵥ u) = 0 :=
    I.dev_snd_mem_omegaPerp FI Fl i hq _ ⟨u, rfl⟩
  have hs : s = 0 := by
    have h2 : I.G.V.Ωf (I.G.dev q).2 (s • (I.G.dev q).1 + (t + I.relPl FI Fl i q *ᵥ u)) = 0 := by
      have e : I.G.V.absP (s • (I.G.dev q).1 + (t + I.relPl FI Fl i q *ᵥ u)) = 0 := h0
      rw [VModel.Ωf_apply, e, mulVec_zero, dotProduct_zero]
    have h3 : I.G.V.Ωf (I.G.dev q).2 t = 0 := by
      rw [VModel.Ωf_apply, h1, mulVec_zero, dotProduct_zero]
    have h4 : I.G.V.Ωf (I.G.dev q).2 (I.G.dev q).1 = -1 := by
      have h5 : I.G.V.Ωf (I.G.dev q).1 (I.G.dev q).2 = 1 := I.G.dev_area _
      have h6 := I.G.V.Ωf_self ((I.G.dev q).1 + (I.G.dev q).2)
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, I.G.V.Ωf_self,
        I.G.V.Ωf_self] at h6
      linarith
    rw [map_add, map_add, h3, hy, map_smul, h4] at h2
    simpa using h2
  rw [hs, zero_smul, zero_add, mulVecLin_apply, map_add, h1, zero_add] at h0
  have hu := I.relPl_absP_injective FI Fl i hi hq u h0
  rw [hs, zero_smul, zero_add, hu, map_zero, add_zero]
  exact ht

end Sat15Disc
end RationalBilliards
