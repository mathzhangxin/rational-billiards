/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec08_Lemma82

/-!
# Lemma 8.7: occupied cells on a fixed fiber, for an event

* `occCells`: the cells having positive conditional mass of an event given the datum `V = v`;
* `lemma_8_7` (tex 3300–3310): the bound for one distribution, from an estimate of the total
  variation;
* `Setting.lemma_8_7`: the lemma for the visits of a stage, with the averaged distribution and the
  error of Lemma 8.2 (`FirstRow`).

No `sorry`, no axiom of its own.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace RationalBilliards
namespace Sat21

section Abstract

variable {Ω 𝒞 𝒱 : Type*} [MeasurableSpace Ω] [Fintype 𝒞] [Nonempty 𝒞] [MeasurableSpace 𝒞]
  [MeasurableSingletonClass 𝒞] [MeasurableSpace 𝒱]

/-- (D) the conditional mass, given `V = v`, of the part of the event `B` in the cell `c`: the
density of the distribution of `V` on `B ∩ {C = c}` with respect to the distribution of `V` -/
noncomputable def condMass (P : Measure Ω) (C : Ω → 𝒞) (V : Ω → 𝒱) (B : Set Ω) (c : 𝒞) :
    𝒱 → ℝ≥0∞ := ((P.restrict (B ∩ C ⁻¹' {c})).map V).rnDeriv (P.map V)

/-- (D) **`I(v)`**: "the cells having positive conditional mass of this event given `V_j = v`"
(tex 3303–3304) -/
def occCells (P : Measure Ω) (C : Ω → 𝒞) (V : Ω → 𝒱) (B : Set Ω) (v : 𝒱) : Set 𝒞 :=
  {c | condMass P C V B c v ≠ 0}

omit [Fintype 𝒞] [Nonempty 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞] in
/-- `condMass` is the conditional mass: its integral over a set `A` of data is the mass of the part
of `B` in the cell `c` with datum in `A` -/
theorem setLIntegral_condMass {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → 𝒞} {V : Ω → 𝒱}
    (hV : Measurable V) (B : Set Ω) (c : 𝒞) {A : Set 𝒱} (hA : MeasurableSet A) :
    ∫⁻ v in A, condMass P C V B c v ∂(P.map V) = P (V ⁻¹' A ∩ (B ∩ C ⁻¹' {c})) := by
  have hac : (P.restrict (B ∩ C ⁻¹' {c})).map V ≪ P.map V :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map hV
  rw [condMass, Measure.setLIntegral_rnDeriv hac, Measure.map_apply hV hA,
    Measure.restrict_apply (hV hA)]

/-- **Lemma 8.7 (Occupied cells on a fixed fiber)** for one distribution: if the joint distribution
of a cell `C` and the datum `V` is within `e` of `Unif ⊗ λ` in total variation, `λ` the distribution
of `V`, then every event `B` has mass at most `∫ #I(v)/#𝒞 dλ(v) + e`.  The event may depend
on more than `C` and `V`. -/
theorem lemma_8_7 {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → 𝒞} (hC : Measurable C) {V : Ω → 𝒱}
    (hV : Measurable V) {e : ℝ≥0∞}
    (h : TVLe (P.map fun ω => (C ω, V ω)) ((unifFin 𝒞).prod (P.map V)) e) (B : Set Ω) :
    P B ≤ (∫⁻ v, ((occCells P C V B v).encard : ℝ≥0∞) / (Fintype.card 𝒞 : ℝ≥0∞) ∂(P.map V)) +
      e := by
  classical
  have hm : ∀ c, Measurable (condMass P C V B c) := fun c => Measure.measurable_rnDeriv _ _
  set R : Set (𝒞 × 𝒱) := {z | z.1 ∈ occCells P C V B z.2} with hR
  have hRm : MeasurableSet R := by
    have e1 : R = ⋃ c : 𝒞, ({c} : Set 𝒞) ×ˢ {v | condMass P C V B c v ≠ 0} := by
      ext ⟨c, v⟩
      simp [hR, occCells]
    rw [e1]
    exact MeasurableSet.iUnion fun c => (measurableSet_singleton c).prod
      ((hm c) (measurableSet_singleton 0).compl)
  have hCV : Measurable fun ω => (C ω, V ω) := hC.prodMk hV
  -- the event lies in the relation almost surely
  have h1 : P B ≤ (P.map fun ω => (C ω, V ω)) R := by
    rw [Measure.map_apply hCV hRm]
    have h0 : ∀ c : 𝒞, P (V ⁻¹' {v | condMass P C V B c v = 0} ∩ (B ∩ C ⁻¹' {c})) = 0 := by
      intro c
      have hA : MeasurableSet {v | condMass P C V B c v = 0} := (hm c) (measurableSet_singleton 0)
      rw [← setLIntegral_condMass hV B c hA]
      exact (setLIntegral_congr_fun hA fun v hv => hv).trans lintegral_zero
    have h2 : B ⊆ (fun ω => (C ω, V ω)) ⁻¹' R ∪
        ⋃ c : 𝒞, V ⁻¹' {v | condMass P C V B c v = 0} ∩ (B ∩ C ⁻¹' {c}) := by
      intro ω hω
      by_cases h3 : condMass P C V B (C ω) (V ω) = 0
      · exact Or.inr (mem_iUnion.2 ⟨C ω, h3, hω, rfl⟩)
      · exact Or.inl h3
    refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
    rw [measure_iUnion_null h0, add_zero]
  refine h1.trans ((measure_le_lintegral_card_fiber _ _ h hRm).trans_eq ?_)
  congr 1
  refine lintegral_congr fun v => ?_
  congr 1
  have e2 : occCells P C V B v =
      ((Finset.univ.filter fun c : 𝒞 => (c, v) ∈ R : Finset 𝒞) : Set 𝒞) := by
    ext c; simp [hR]
  rw [e2, Set.encard_coe_eq_coe_finsetCard]
  rfl

/-- the composition of an image measure with a kernel is the image of the composition -/
theorem map_compProd_eq {Y E 𝒲 : Type*} [MeasurableSpace Y] [MeasurableSpace E] [MeasurableSpace 𝒲]
    (P : Measure Y) [SFinite P] {f : Y → E} (hf : Measurable f) (K : Kernel E 𝒲) [IsSFiniteKernel K]
        :
    (P.map f) ⊗ₘ K = (P ⊗ₘ K.comap f hf).map fun ω => (f ω.1, ω.2) := by
  have hm : Measurable fun ω : Y × 𝒲 => (f ω.1, ω.2) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext fun E hE => ?_
  rw [Measure.compProd_apply hE, Measure.map_apply hm hE, Measure.compProd_apply (hm hE),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hf]
  rfl

end Abstract

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10 Sat22
  Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ}
  {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
  {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- (D) **the cube-hit distribution at the visit `j`** (tex 3301): the law `ρ` of the source
restricted to the hit `H_j`, with its original mass, together with the data `R_j` drawn by the
kernel `K` from `(m_j, j, a_j)` (the partner label among them) -/
noncomputable def visitLaw (ρ : Measure (unitAreaLocus S.P.A)) (At : AtlasData S.I.G lab Wst p)
    (Ap : Set (Code S.I.G)) {W : ℕ → unitAreaLocus S.P.A → ℝ} (Bst : ℝ) {N j : ℕ}
    (hm : Measurable (rowData At W Bst Ap N j)) {𝒲 : Type} [MeasurableSpace 𝒲]
    (K : Kernel (ℤ × ℕ × Code S.I.G) 𝒲) : Measure (unitAreaLocus S.P.A × 𝒲) :=
  (ρ.restrict (patchHit At Ap j)) ⊗ₘ (K.comap (rowData At W Bst Ap N j) hm)

theorem measurable_rowCell (At : AtlasData S.I.G lab Wst p) (N j : ℕ) :
    Measurable (rowCell At N j) :=
  (measurable_cubeCells N).comp (measurable_snd.comp ((atlT At).measurable_earlyPt j))

theorem measurableSet_patchHit (At : AtlasData S.I.G lab Wst p) {Ap : Set (Code S.I.G)}
    (hAp : MeasurableSet Ap) (j : ℕ) : MeasurableSet (patchHit At Ap j) :=
  (measurableSet_goodAt S.I.G j).inter
    ((measurable_fst.comp ((atlT At).measurable_earlyPt j)) hAp)

theorem measurable_rowData (At : AtlasData S.I.G lab Wst p) {W : ℕ → unitAreaLocus S.P.A → ℝ}
    (hW : ∀ j, Measurable (W j)) (Bst : ℝ) {Ap : Set (Code S.I.G)} (hAp : MeasurableSet Ap)
    (N j : ℕ) : Measurable (rowData At W Bst Ap N j) :=
  (StratumSkel.measurable_mjOf hW Bst (fun i => measurableSet_patchHit At hAp i) N j).prodMk
    (measurable_const.prodMk (measurable_fst.comp ((atlT At).measurable_earlyPt j)))

/-- **Lemma 8.7 (Occupied cells on a fixed fiber)** (tex 3300–3310): "Let `ν_N` be the averaged,
unrestricted cube-hit distribution of Lemma 8.2, `λ_N` its marginal on `V_j` (including `j`), and
`e_N` the error in (8.3). For a measurable event `𝓑_N` let `I(v)` consist of the cells having
positive conditional mass of this event given `V_j = v`. Then `ν_N(𝓑_N) ≤ ∫ #I(v)/N^p dλ_N(v) +
e_N`. The event may test the corrected partner, the matrix and the terminal points."

`FirstRow ρ At Ap W Bst` is the assertion of Lemma 8.2 for a plaque atlas `At` and a patch `Ap`; it
is proved for every stage, atlas and patch (`Setting.lemma_8_2`).  `C log(N+2)/√N` is the bound of
(8.3) for the mean error `e_N`.  The average over `j` is written as `N⁻¹ ∑_{j ≤ N}`: the event `𝓑_N`
is given by its parts `B j`, the marginal `λ_N` by its parts, the laws of `V_j = (m_j, j, a_j,
R_j)`.  The event is a subset of the pairs of the source `Y` and the data `R_j`; the matrix, the
terminal point and the corrected partner are functions of these.

Difference: the cube has `(N + 1)^p` cells, as in `Setting.lemma_8_2`; the event need not be
measurable. -/
theorem lemma_8_7 {ρ : Measure (unitAreaLocus S.P.A)} [IsFiniteMeasure ρ]
    {At : AtlasData S.I.G lab Wst p} {Ap : Set (Code S.I.G)} (hAp : MeasurableSet Ap)
    {W : ℕ → unitAreaLocus S.P.A → ℝ} (hW : ∀ j, Measurable (W j)) {Bst : ℝ}
    (hFR : FirstRow ρ At Ap W Bst) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ (𝒲 : Type) [MeasurableSpace 𝒲]
      (K : ℕ → Kernel (ℤ × ℕ × Code S.I.G) 𝒲) [∀ j, IsMarkovKernel (K j)]
      (B : ℕ → Set (unitAreaLocus S.P.A × 𝒲)),
      (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.Icc 1 N,
          visitLaw ρ At Ap Bst (measurable_rowData At hW Bst hAp N j) (K j) (B j) ≤
        (N : ℝ≥0∞)⁻¹ * (∑ j ∈ Finset.Icc 1 N, ∫⁻ v,
          ((occCells (visitLaw ρ At Ap Bst (measurable_rowData At hW Bst hAp N j) (K j))
            (fun ω => rowCell At N j ω.1) (fun ω => (rowData At W Bst Ap N j ω.1, ω.2))
            (B j) v).encard : ℝ≥0∞) / ((N + 1 : ℕ) ^ p : ℕ)
          ∂((visitLaw ρ At Ap Bst (measurable_rowData At hW Bst hAp N j) (K j)).map
            fun ω => (rowData At W Bst Ap N j ω.1, ω.2))) +
        ENNReal.ofReal (C * (Real.log (N + 2) / Real.sqrt N)) := by
  obtain ⟨e, C, hC, he, hTV⟩ := hFR
  refine ⟨C, hC, fun N hN 𝒲 _ K _ B => ?_⟩
  have key : ∀ j, visitLaw ρ At Ap Bst (measurable_rowData At hW Bst hAp N j) (K j) (B j) ≤
      (∫⁻ v, ((occCells (visitLaw ρ At Ap Bst (measurable_rowData At hW Bst hAp N j) (K j))
            (fun ω => rowCell At N j ω.1) (fun ω => (rowData At W Bst Ap N j ω.1, ω.2))
            (B j) v).encard : ℝ≥0∞) / ((N + 1 : ℕ) ^ p : ℕ)
          ∂((visitLaw ρ At Ap Bst (measurable_rowData At hW Bst hAp N j) (K j)).map
            fun ω => (rowData At W Bst Ap N j ω.1, ω.2))) + e N j := by
    intro j
    have hm := measurable_rowData At hW Bst hAp N j
    have hc := measurable_rowCell At N j
    have hV : Measurable fun ω : unitAreaLocus S.P.A × 𝒲 => (rowData At W Bst Ap N j ω.1, ω.2) :=
      (hm.comp measurable_fst).prodMk measurable_snd
    have hfin : IsFiniteMeasure (visitLaw ρ At Ap Bst hm (K j)) := by
      unfold visitLaw; infer_instance
    have h1 := (hTV N j 𝒲 (K j)).map (f := MeasurableEquiv.prodAssoc)
      MeasurableEquiv.prodAssoc.measurable
    have e1 : ((((ρ.restrict (patchHit At Ap j)).map
        fun Y => (rowCell At N j Y, rowData At W Bst Ap N j Y)) ⊗ₘ
          ((K j).comap Prod.snd measurable_snd)).map MeasurableEquiv.prodAssoc) =
        (visitLaw ρ At Ap Bst hm (K j)).map
          fun ω => (rowCell At N j ω.1, (rowData At W Bst Ap N j ω.1, ω.2)) := by
      have h3 : Measurable fun ω : unitAreaLocus S.P.A × 𝒲 =>
          ((rowCell At N j ω.1, rowData At W Bst Ap N j ω.1), ω.2) :=
        ((hc.prodMk hm).comp measurable_fst).prodMk measurable_snd
      rw [map_compProd_eq _ (hc.prodMk hm), Measure.map_map MeasurableEquiv.prodAssoc.measurable h3]
      rfl
    have e2 : (visitLaw ρ At Ap Bst hm (K j)).map
        (fun ω => (rowData At W Bst Ap N j ω.1, ω.2)) =
        ((ρ.restrict (patchHit At Ap j)).map (rowData At W Bst Ap N j)) ⊗ₘ K j :=
      (map_compProd_eq _ hm (K j)).symm
    rw [e1, Measure.map_map MeasurableEquiv.prodAssoc.measurable
      MeasurableEquiv.prodAssoc.symm.measurable, MeasurableEquiv.self_comp_symm, Measure.map_id,
      ← e2] at h1
    have h2 := Sat21.lemma_8_7 (hc.comp measurable_fst) hV h1 (B j)
    have hcard : Fintype.card (Fin p → Fin (N + 1)) = (N + 1) ^ p := by simp
    rw [hcard] at h2
    exact h2
  calc _ ≤ (N : ℝ≥0∞)⁻¹ * (∑ j ∈ Finset.Icc 1 N, ((∫⁻ v, _ ∂_) + e N j)) := by
        gcongr with j; exact key j
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, mul_add]
        exact add_le_add le_rfl (he N hN)

end Setting

end Sat21
end RationalBilliards

