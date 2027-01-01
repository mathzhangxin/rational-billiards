/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.MeasurableCoupling
import RationalBilliards.Sec10_Mixed.StageTestObjects

/-!
# The global charts of the mixed and the relative stages

"a single kernel suffices at each index, so Lemma 8.5 needs no comparison of selected depths" (tex
4084–4086): the record of the charts with one bin and partner depth `0`; the partner is drawn by a
measurable coupling of the section laws (`ChartRestZ.toV2`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace ChartRestStage

open Dynamics Moduli Thm18 StratumSkel StratumDisc StratumDisc2 StratumCharts ExperimentCore
  DiscreteAssembly StageChartsV2 StageCodingV3 StageMixedV6

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ}

/-- **The global charts of a single-kernel stage** (Sections 10 and 11, `W = 0`):
* `j₀` (D): late visits (tex 4068–4070);
* `qn, hqn, Cq` (D): the norm `‖q_j‖` at the visit and its bound (tex 3364);
* `Rg, hRg` (D): the retained compact, margin and operator bounds (tex 3355–3363, 4139–4150);
* `hqn1`: `‖q_j‖ ≥ dist(q_j, G) = 1` at the retained data (tex 3167);
* `ηq, hηq`: Corollary 5.9 for the stage measure (tex 3364);
* `εG, hεG`: the loss of the retained set (tex 3361–3363), at every visit; the paper asks its
  average (Convention 8.1, tex 2926–2933);
* `hna`: given the plaque label, the section coordinate of the earlier point has no atoms ("Given
  the label at a hit, `z` is uniform on `I`", tex 2945–2946; the sections contain the direction
  `y`, so `p ≥ 1`; read through the section of the cover, a fundamental domain, the law is uniform
  on a part of the cube). -/
structure ChartRestZ (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A))
    [IsFiniteMeasure ρ] where
  j₀ : ℕ
  qn : ℕ → unitAreaLocus A → ℝ
  hqn : ∀ j, Measurable (qn j)
  Cq : ℝ
  Rg : Set ((ℕ × P.𝒜) × (Fin p → ℝ))
  hRg : MeasurableSet Rg
  hqn1 : ∀ y ∈ Rg, 1 ≤ qn y.1.1 (PlaqueAtlasT.toZero P y.1.1 y)
  ηq : ℝ≥0∞
  hηq : ∀ j, ρ {ω | Cq < qn j ω} ≤ ηq
  εG : ℝ≥0∞
  hεG : ∀ j, ρ (PlaqueAtlasT.earlyPt P j ⁻¹' Rgᶜ) ≤ εG
  hna : ∀ j, ∀ᵐ a ∂(outerLaw ρ (PlaqueAtlasT.earlyPt P j) univ).fst,
    NullSingletonClass ((outerLaw ρ (PlaqueAtlasT.earlyPt P j) univ).condKernel a)

namespace ChartRestZ

variable {P : PlaqueAtlas G Wf p} {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ]

/-- **The record of the builders over the used part**: one bin, the partner row from a measurable
coupling of the section laws, one branch with constant `1`, partner depth `0`.  The matching
fields **carry no information** (the partner is not the corrected partner of Section 8.3): the
matching of the proof is that of the patches. -/
noncomputable def toV2 (Z : ChartRestZ P ρ) (Bst : ℝ) : ChartRestV2 P ρ (W0 A) Bst where
  𝒲 := Unit
  Outer := fun _ => univ
  hO := fun _ => MeasurableSet.univ
  hHO := fun _ => subset_univ _
  hW := fun _ => measurable_const
  ψ := fun _ _ _ _ => ()
  hψ := fun _ _ _ => measurable_const
  j₀ := Z.j₀
  Φp := fun _ j => Classical.choose (Sat6Coupling.exists_coupling
    (outerLaw ρ (PlaqueAtlasT.earlyPt P j) univ).condKernel)
  hΦp := fun _ j => (Classical.choose_spec (Sat6Coupling.exists_coupling
    (outerLaw ρ (PlaqueAtlasT.earlyPt P j) univ).condKernel)).1
  𝒯 := Unit
  C₁ := 1
  hC₁ := ENNReal.one_ne_top
  qn := Z.qn
  hqn := Z.hqn
  Cq := Z.Cq
  Rg := Z.Rg
  hRg := Z.hRg
  hbranch := fun N j m _ => by
    set O := outerLaw ρ (PlaqueAtlasT.earlyPt P j) univ with hO
    obtain ⟨hΨm, hΨ⟩ := Classical.choose_spec (Sat6Coupling.exists_coupling O.condKernel)
    set Ψ := Classical.choose (Sat6Coupling.exists_coupling O.condKernel)
    have e1 : ∀ᵐ q ∂(O.fst ⊗ₘ matchKernel O.fst
        (measurable_const : Measurable fun _ : ℕ × P.𝒜 => ())),
        NullSingletonClass (O.condKernel q.1) := by
      have hf : (O.fst ⊗ₘ matchKernel O.fst
          (measurable_const : Measurable fun _ : ℕ × P.𝒜 => ())).map Prod.fst = O.fst :=
        Measure.fst_compProd _ _
      exact ae_of_ae_map measurable_fst.aemeasurable (by rw [hf]; exact Z.hna j)
    filter_upwards [e1] with q hq
    have hm : Measurable fun x => Ψ ((q.1, x), q.2) :=
      hΨm.comp (measurable_prodMk_left.prodMk measurable_const)
    refine ⟨fun _ => univ, fun _ x => Ψ ((q.1, x), q.2), fun _ => univ,
      fun _ => MeasurableSet.univ, fun T T' hTT' => absurd (Subsingleton.elim T T') hTT',
      fun _ x _ => mem_univ _, fun _ E hE => ?_, fun x _ _ _ => ⟨(), mem_univ x, rfl⟩⟩
    rw [univ_inter, one_mul, ← hΨ q.1 q.2 hq, Measure.map_apply hm hE]
  β := fun _ _ _ => 0
  hβ := fun _ _ => measurable_const
  Nexc := fun _ _ => ∅
  hNexc := fun _ _ => measure_empty
  E₀ := ℝ
  E := ℝ
  depth := fun N j _ q hH hg _ _ _ => by
    have hj : q.1.1.1 = j := hH.1
    refine ⟨trivialDepthPre Z.Cq, 1, rfl, ?_, one_pos, ?_, ?_⟩
    · show ‖(1 : ℝ)‖ ≤ _
      rw [norm_one]; have h := Z.hqn1 _ hg; rwa [hj] at h
    · show (0 : ℝ) = -Real.log (1 * 1)
      simp
    · show (0 : ℝ) = Real.log (1 * 1)
      simp
  ηq := Z.ηq
  hηq := Z.hηq
  εG := Z.εG
  hεG := Z.hεG

/-- any two bins of the record are equal: the field `hbin` of the builders is trivial -/
theorem bin_eq (Z : ChartRestZ P ρ) (Bst : ℝ) (v v' : (Z.toV2 Bst).𝒲) : v = v' :=
  Subsingleton.elim (α := Unit) v v'

end ChartRestZ

end ChartRestStage
end RationalBilliards
