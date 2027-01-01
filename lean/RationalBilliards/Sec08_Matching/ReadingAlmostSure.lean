/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.FlagPlanesFromLabels

/-!
# Almost every source of a stage reads the stage planes

At almost every source the label of a visit has the second row of the marked earlier point
(`labRow_visit`), this row lies in the plane `ℝy + Ê_i` (`dev_mem_relPl`), and
`(ℝx + S + ℝy) ∩ K = S` for `S ⊂ K` (`mem_of_absP_zero`, tex 3484).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat13Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StageTestsV4 StratumDisc2 Sat8Depth FlatGr Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
open Sat10Inc GeomAtlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

/-- the second row of the label of a visit is that of the marked earlier point -/
lemma labRow_visit {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (P : PlaqueAtlas I.G Wf p) {j : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ goodAt I.G j) :
    labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1 = (rows I.G j ω).2 := by
  have h2 := P.plaqueEv_earlyPt hω
  have hc : P.cmp (P.earlyPt j ω).1 ∈ I.G.completeC := (P.earlyPt_mem_iff j ω).2 hω
  have h3 := P.comp_plaqueEv (y := ((P.earlyPt j ω).1, 0)) hc
  have h4 := P.comp_plaqueEv (y := P.earlyPt j ω) hc
  have h5 : I.G.comp (P.plaqueEv ((P.earlyPt j ω).1, 0)) =
      I.G.comp (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by rw [← h2, h3, h4]
  exact I.G.comp_fiber _ _ h5

/-- the second row is in the plane `ℝy + Ê_i` -/
lemma dev_mem_relPl {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} (i : ℕ) (q : I.G.Mt) :
    (I.G.dev q).2 ∈ LinearMap.range (I.relPl FI Fl i q).mulVecLin := by
  rw [relPl, CD2.range_snocCol]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

/-- `(ℝx + S + ℝy) ∩ K = S` for `S ⊂ K` (tex 3484) -/
lemma mem_of_absP_zero {q : I.G.Mt} {T : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hT : T ≤ I.G.V.K)
    {v : Fin I.G.V.dV → ℝ} (hv : v ∈ Submodule.span ℝ {(I.G.dev q).1} ⊔
      (T ⊔ Submodule.span ℝ {(I.G.dev q).2})) (h0 : I.G.V.absP v = 0) : v ∈ T := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hb
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨s', rfl⟩ := Submodule.mem_span_singleton.1 hc
  have h1 : I.G.V.absP t = 0 := hT ht
  rw [map_add, map_add, h1, zero_add, map_smul, map_smul] at h0
  have harea : I.G.V.absP (I.G.dev q).1 ⬝ᵥ (I.G.V.J *ᵥ I.G.V.absP (I.G.dev q).2) = 1 :=
    I.G.dev_area _
  have hself : ∀ w, w ⬝ᵥ (I.G.V.J *ᵥ w) = 0 := fun w => by
    have := dotJ_anti (I := I) w w; linarith
  have h2 := congrArg (fun w => I.G.V.absP (I.G.dev q).1 ⬝ᵥ (I.G.V.J *ᵥ w)) h0
  have h3 := congrArg (fun w => w ⬝ᵥ (I.G.V.J *ᵥ I.G.V.absP (I.G.dev q).2)) h0
  simp only [mulVec_add, dotProduct_add, mulVec_smul, dotProduct_smul, hself, harea, mulVec_zero,
    dotProduct_zero, smul_eq_mul, mul_zero, zero_add, mul_one] at h2
  simp only [add_dotProduct, smul_dotProduct, hself, harea, zero_dotProduct, smul_eq_mul, mul_zero,
    add_zero, mul_one] at h3
  rw [h2, h3, zero_smul, zero_smul, zero_add, add_zero]
  exact ht

variable {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

end Sat13Disc
end RationalBilliards
