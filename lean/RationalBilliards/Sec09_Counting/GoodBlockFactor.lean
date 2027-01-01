/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.DisplacementGroup
import RationalBilliards.Sec09_Counting.IncidenceSectionMap

/-!
# The factor of the good blocks and the late visits

"Use Lemma 7.17 at both terminal points. We may require a common identity neighborhood … with
arbitrarily small loss": the retention is chosen first. `ChartsR.Kg` is the factor of the good
blocks and of the late visits in the retained density, read on the earlier points; `PlaneFrames`
are the frames of "The discrete case with `k < 2n`" (tex 3792–3800).
-/

open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageLossV4

open StageChartsV2 StageForecastV3

/-! ## The good-block and late-visit factor on the earlier points -/

section GoodLate

namespace ChartsR

variable {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ}
  {Bst : ℝ} (D : StageChartsV2.ChartsR ρ W Bst)

/-- **The good-block and late-visit factor, read on the earlier points**: an earlier point
`y` of time `j = tm y` is kept if the visit is late (`j_l ≤ j`) and its source `θ_j y` is at a
good block (`θ_j y ∈ Gd j`).  On a hit the earlier point determines the source (`hθ`), so this
is the factor `1_{j_l ≤ j} 1_{Gd j}` of the retained density (`mem_Kg_iff`). -/
def Kg (Gd : ℕ → Set X) (jl : ℕ) : Set (D.𝒜 × D.Xs) :=
  {y | jl ≤ D.tm y.1 ∧ D.θ (D.tm y.1) y ∈ Gd (D.tm y.1)}

lemma measurableSet_Kg {Gd : ℕ → Set X} (hGd : ∀ j, MeasurableSet (Gd j)) (jl : ℕ) :
    MeasurableSet (Kg D Gd jl) := by
  have e : Kg D Gd jl = ⋃ j : ℕ, {y : D.𝒜 × D.Xs | D.tm y.1 = j} ∩
      ({_y | jl ≤ j} ∩ D.θ j ⁻¹' Gd j) := by
    ext y
    simp only [Kg, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩
  rw [e]
  exact MeasurableSet.iUnion fun j =>
    (D.htm.comp measurable_fst (measurableSet_singleton j)).inter
      ((MeasurableSet.const _).inter (D.hθm j (hGd j)))

/-- on a hit, the earlier point is kept iff the visit is late and the source is at a good
block -/
lemma mem_Kg_iff (Gd : ℕ → Set X) (jl : ℕ) {j : ℕ} {ω : X} (hH : ω ∈ D.Hs j) :
    D.ι j ω ∈ Kg D Gd jl ↔ jl ≤ j ∧ ω ∈ Gd j := by
  show jl ≤ D.tm (D.ι j ω).1 ∧ D.θ (D.tm (D.ι j ω).1) (D.ι j ω) ∈ Gd (D.tm (D.ι j ω).1) ↔ _
  rw [D.htmι j ω, D.hθ j ω hH]

/-- **the loss of the good-block factor at a late visit**: `ρ(τ_j ∉ K_g) ≤ ρ(Gd_jᶜ)` -/
theorem measure_not_Kg_le (Gd : ℕ → Set X) {jl j : ℕ} (hj : jl ≤ j) :
    ρ (D.ι j ⁻¹' (Kg D Gd jl)ᶜ) ≤ ρ (Gd j)ᶜ := by
  have hsub : D.ι j ⁻¹' (Kg D Gd jl)ᶜ ⊆ D.ι j ⁻¹' (D.Hc j)ᶜ ∪ (Gd j)ᶜ := by
    intro ω hω
    by_cases hH : D.ι j ω ∈ D.Hc j
    · right
      intro hG
      exact hω ((mem_Kg_iff D Gd jl hH).2 ⟨hj, hG⟩)
    · exact Or.inl hH
  calc ρ (D.ι j ⁻¹' (Kg D Gd jl)ᶜ) ≤ ρ (D.ι j ⁻¹' (D.Hc j)ᶜ) + ρ (Gd j)ᶜ :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = ρ (Gd j)ᶜ := by rw [D.hHc_ae j, zero_add]

/-- **the retained density with the good-block factor kills only non-good or early sources**:
a source with positive density `uOf (K ∩ K_g) G` is a hit at a late visit and a good block -/
theorem good_of_uOf_pos {K : Set (D.𝒜 × D.Xs)} {G : Set X} {Gd : ℕ → Set X} {jl N j : ℕ}
    {ω : X} (h : 0 < D.uOf (K ∩ Kg D Gd jl) G N j ω) : ω ∈ D.Hs j ∧ jl ≤ j ∧ ω ∈ Gd j := by
  have hH := D.mem_Hs_of_uOf_pos h
  have hω : ω ∈ D.ι j ⁻¹' ((K ∩ Kg D Gd jl) ∩ D.Rt) ∩ G ∩ D.Hs j := by
    by_contra hω
    simp only [StageChartsV2.ChartsR.uOf, indicator_of_notMem hω, lt_irrefl] at h
  exact ⟨hH, (mem_Kg_iff D Gd jl hH).1 hω.1.1.1.2⟩

/-- the source loss at one visit with the good-block factor: the compact and growth
restrictions, the good-block factor and the retained set -/
theorem lintegral_one_sub_uOfG_le (E : Set X) (K : Set (D.𝒜 × D.Xs)) (G : Set X)
    (Gd : ℕ → Set X) (hGd : ∀ j, MeasurableSet (Gd j)) (jl N j : ℕ) :
    ∫⁻ ω in E, ENNReal.ofReal (1 - D.uOf (K ∩ Kg D Gd jl) G N j ω) ∂ρ ≤
      ∫⁻ ω in E, ENNReal.ofReal (1 - (D.ι j ⁻¹' K ∩ G).indicator (fun _ => (1 : ℝ)) ω) ∂ρ +
        ρ (D.ι j ⁻¹' (Kg D Gd jl)ᶜ) + (D.ηq + D.εG) := by
  have hH : ∀ᵐ ω ∂ρ, ω ∈ D.Hs j :=
    measure_eq_zero_iff_ae_notMem.1 (D.hHc_ae j) |>.mono fun ω h => not_not.1 h
  have hRtm : MeasurableSet (D.ι j ⁻¹' D.Rtᶜ) := D.hι j D.measurableSet_Rt.compl
  have hKgm : MeasurableSet (D.ι j ⁻¹' (Kg D Gd jl)ᶜ) :=
    D.hι j (measurableSet_Kg D hGd jl).compl
  calc ∫⁻ ω in E, ENNReal.ofReal (1 - D.uOf (K ∩ Kg D Gd jl) G N j ω) ∂ρ
      ≤ ∫⁻ ω in E, (ENNReal.ofReal (1 - (D.ι j ⁻¹' K ∩ G).indicator (fun _ => (1 : ℝ)) ω) +
          (D.ι j ⁻¹' (Kg D Gd jl)ᶜ).indicator 1 ω + (D.ι j ⁻¹' D.Rtᶜ).indicator 1 ω) ∂ρ := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [hH] with ω hω
        have hle1 : ENNReal.ofReal (1 - D.uOf (K ∩ Kg D Gd jl) G N j ω) ≤ 1 := by
          rw [ENNReal.ofReal_le_one]; linarith [(D.uOf_mem (K ∩ Kg D Gd jl) G N j ω).1]
        by_cases h1 : ω ∈ D.ι j ⁻¹' K ∩ G
        · by_cases hg : D.ι j ω ∈ Kg D Gd jl
          · by_cases h2 : D.ι j ω ∈ D.Rt
            · have hu : D.uOf (K ∩ Kg D Gd jl) G N j ω = 1 := by
                simp only [StageChartsV2.ChartsR.uOf]
                rw [indicator_of_mem (show ω ∈ D.ι j ⁻¹' ((K ∩ Kg D Gd jl) ∩ D.Rt) ∩ G ∩
                  D.Hs j from ⟨⟨⟨⟨h1.1, hg⟩, h2⟩, h1.2⟩, hω⟩)]
              rw [hu, sub_self, ENNReal.ofReal_zero]
              exact bot_le
            · rw [indicator_of_mem (show ω ∈ D.ι j ⁻¹' D.Rtᶜ from h2), Pi.one_apply]
              exact hle1.trans le_add_self
          · rw [indicator_of_mem (show ω ∈ D.ι j ⁻¹' (Kg D Gd jl)ᶜ from hg), Pi.one_apply]
            exact hle1.trans (le_add_self.trans le_self_add)
        · rw [indicator_of_notMem h1, sub_zero, ENNReal.ofReal_one]
          exact hle1.trans (le_self_add.trans le_self_add)
    _ = ∫⁻ ω in E, ENNReal.ofReal (1 - (D.ι j ⁻¹' K ∩ G).indicator (fun _ => (1 : ℝ)) ω) ∂ρ +
          ∫⁻ ω in E, (D.ι j ⁻¹' (Kg D Gd jl)ᶜ).indicator 1 ω ∂ρ +
          ∫⁻ ω in E, (D.ι j ⁻¹' D.Rtᶜ).indicator 1 ω ∂ρ := by
        rw [lintegral_add_right _ (measurable_one.indicator hRtm),
          lintegral_add_right _ (measurable_one.indicator hKgm)]
    _ ≤ _ := by
        gcongr
        · rw [lintegral_indicator_one hKgm]
          exact Measure.restrict_apply_le E _
        · rw [lintegral_indicator_one hRtm]
          exact (Measure.restrict_apply_le E _).trans (D.measure_not_Rt_le j)

end ChartsR

end GoodLate

/-! ## Plane data from frames at good blocks -/

section Frames

open ExperimentCore StratumDisc DiscreteAssembly

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The frame data of "The discrete case with `k < 2n`"** (tex 3792–3800), asked **only at good
candidates** `Good` (the inputs of `planeData_of_frames`, same classification and quotes):
`Q₀, hQ₀` (D); `Pf, hPf` (G: frames of the planes `D_i`); `hyD` (D: `y_i ∈ D_i`); `Crad, hrad` (G:
"Current row membership gives the radius bound"); `gm, hgm0, hgap` (G: "The two graph cells give
`gap(D_i,R) ≪ cD_j + c_r d`"); `cl, hlate` (G at late visits: "restrict to late visits where this
bound is at most `ρ_b e^{-4h}`"); `Cn, hCn, hA, hAi` (G: chart norms, tex 3721–3723);
`hcl, hh1, hh2` (D: order of choices); `hjac` ("Require `Jac(A_i|_{D_i}) ≪ e^{(-Λ+ε)h}` at good
blocks, using the backward estimates", Lemma 4.2 / Theorem 1.11). -/
structure PlaneFrames (S : Skeleton K p₀) (h : ℕ) (lamJ γ : ℝ) (Good : ℕ → ℕ → S.X → Prop) where
  Q₀ : Matrix (Fin K.d) (Fin K.m) ℝ
  hQ₀ : Q₀.transpose * Q₀ = 1
  Pf : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin K.m) ℝ
  hPf : ∀ N j ω, Good N j ω → (Pf N j ω).transpose * Pf N j ω = 1
  hyD : ∀ N j ω, Good N j ω → S.y N j ω ∈ LinearMap.range (Pf N j ω).mulVecLin
  Crad : ℝ
  hrad : ∀ N j ω, Good N j ω → eucl (S.y N j ω) ≤ Crad
  gm : ℕ → ℕ → S.Msg → ℝ
  hgm0 : ∀ N j m, 0 ≤ gm N j m
  hgap : ∀ N j ω ω', Good N j ω → Good N j ω' → S.msg N j ω = S.msg N j ω' →
    ∀ v ∈ LinearMap.range (Pf N j ω).mulVecLin,
      distTo (LinearMap.range (Pf N j ω').mulVecLin) v ≤ gm N j (S.msg N j ω) * eucl v
  cl : ℝ
  hlate : ∀ N j ω, Good N j ω → gm N j (S.msg N j ω) ≤ cl * K.ρb * Real.exp (-(4 * h))
  Cn : ℝ
  hCn : 0 ≤ Cn
  hA : ∀ N j ω, Good N j ω → ∀ v : Fin K.d → ℝ,
    nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ (Cn * Real.exp h) ^ 2 * nsq v
  hAi : ∀ N j ω, Good N j ω → ∀ v : Fin K.d → ℝ,
    nsq v ≤ (Cn * Real.exp h) ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v)
  hcl : cl * Crad < K.C₀
  hh1 : cl * K.ρb * Real.exp (-(4 * h)) ≤ 1 / 2
  hh2 : 2 * Cn ^ 2 * cl * K.ρb * Real.exp (-(2 * h)) ≤ 1
  hjac : ∀ N j ω, Good N j ω →
    Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Pf N j ω)) ≤
      K.KJ * Real.exp ((-lamJ + γ) * h)

/-- **`PlaneData` from the frames at good candidates** (`planeData_of_frames`), given that the
retained candidates of a block are good (`hgood`, proved for the skeleton with the good-block
factor). -/
theorem PlaneFrames.planeData {S : Skeleton K p₀} {h : ℕ} {lamJ γ : ℝ}
    {Good : ℕ → ℕ → S.X → Prop} (Fr : PlaneFrames S h lamJ γ Good)
    (hgood : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → Good N j ω) :
    PlaneData S h lamJ γ :=
  planeData_of_frames S h lamJ γ Fr.Q₀ Fr.hQ₀ Good hgood Fr.Pf Fr.hPf Fr.hyD Fr.Crad Fr.hrad
    Fr.gm Fr.hgm0 Fr.hgap Fr.cl Fr.hlate Fr.Cn Fr.hCn Fr.hA Fr.hAi Fr.hcl Fr.hh1 Fr.hh2 Fr.hjac

end Frames

end StageLossV4
end RationalBilliards
