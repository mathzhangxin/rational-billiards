/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.GlobalCharts
import RationalBilliards.Sec08_Matching.GlobalChartsMixedRelative

/-!
# The chart layer of a stage (Sections 8.1 and 8.4)

`exists_compact_visit_loss`: by the moment bound of Theorem 1.10 there is one compact set of plaque
data with small loss at every visit. `exists_chartRestIn`: the global charts of a stage, with bins,
cells and depths, exist on the plaque atlas of a marked cover. Paper: tex 3361–3363, 2926–2933.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat6Charts

section Real

open Dynamics Moduli Thm18 StratumSkel StratumDisc StratumDisc2 StratumCharts ExperimentCore
  DiscreteAssembly StageChartsV2 StageCodingV3 GeomAtlas ChartRestStage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ}

/-! ## 1. The compact restrictions lose at most `ε` at every visit -/

/-- **One compact set of plaque data for all visits** (the estimate at one visit inside
`DiscreteBuilder.cesaroTight_of_moment`, which states only its Cesàro mean): from a uniform
backward moment of a proper function `F` (D: hypothesis of Theorem 1.10) and plaque charts of
compact closure (G, tex 2954–2955), for every `ε > 0` a compact set `K₀` of untimed plaque data
with `ν(ι_j ω ∉ K₀) ≤ ε` for **every** `j`. -/
theorem exists_compact_visit_loss (P : PlaqueAtlas G Wf p) (hPP : DiscreteBuilder.PlaqueProper P)
    (ν : Measure (unitAreaLocus A)) (F : unitAreaLocus A → ℝ≥0∞)
    (hFm : Measurable F) (hFc : ∀ ℓ : ℝ≥0∞, ℓ ≠ ⊤ → IsCompact {x | F x ≤ ℓ})
    (hmom : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      ∫⁻ y, F y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K₀ : Set (P.𝒜 × (Fin p → ℝ)), IsCompact K₀ ∧ ∀ j : ℕ,
      ν (PlaqueAtlasT.earlyPt P j ⁻¹' (PlaqueAtlasT.untime P ⁻¹' K₀)ᶜ) ≤ ε := by
  classical
  obtain ⟨C, hC, hCj⟩ := hmom
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε hC
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hn
    exact absurd hn (not_lt.2 bot_le)
  obtain ⟨K', hK', hK'mem⟩ := hPP {x | F x ≤ n} (hFc _ (ENNReal.natCast_ne_top n))
  refine ⟨K' ∪ {P.out}, hK'.union isCompact_singleton, fun j => ?_⟩
  have hsmul : Measurable fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y :=
    (continuous_const_smul _).measurable
  have hsub : PlaqueAtlasT.earlyPt P j ⁻¹' (PlaqueAtlasT.untime P ⁻¹' (K' ∪ {P.out}))ᶜ ⊆
      (fun y => SL2.aSL (-(j : ℝ)) • y) ⁻¹' {y | (n : ℝ≥0∞) ≤ F y} := by
    intro ω hω
    have he : PlaqueAtlasT.untime P (PlaqueAtlasT.earlyPt P j ω) = P.earlyPt j ω := rfl
    simp only [mem_preimage, mem_compl_iff, mem_union, mem_singleton_iff, not_or, he] at hω
    simp only [mem_preimage, mem_ofPred_eq]
    by_contra hlt
    push Not at hlt
    by_cases hg : ω ∈ goodAt G j
    · apply hω.1
      simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]
      exact hK'mem _ hlt.le ((G.smul_mem_support_iff _ _).2 hg.1) hg.2
    · apply hω.2
      simp [PlaqueAtlas.earlyPt, hg]
  calc _ ≤ ν ((fun y => SL2.aSL (-(j : ℝ)) • y) ⁻¹' {y | (n : ℝ≥0∞) ≤ F y}) := measure_mono hsub
    _ = (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) {y | (n : ℝ≥0∞) ≤ F y} :=
        (Measure.map_apply hsmul (measurableSet_le measurable_const hFm)).symm
    _ ≤ (∫⁻ y, F y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y)) / n :=
        meas_ge_le_lintegral_div hFm.aemeasurable hn0 (ENNReal.natCast_ne_top n)
    _ ≤ C / n := by gcongr; exact hCj j
    _ ≤ ε := ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hn.le)

/-! ## 2. The slim chart structure and its instances -/

/-- **The part of the global charts used by the proof of Theorem 1.10** (the fields of
`ChartRestV2`/`ChartRestIn` that some declaration below `backward_moment_criterion_top38` reads;
the branch cover `hbranch` with `𝒯, C₁`, the configuration `hdepthC`/`depth` with `E₀, E, Nexc`,
the outer sections and the corrected partner `Φp` of the **global** charts are read by none: Lemmas
8.4 and 8.5 are used patch by patch, `DiscreteBuilder24.PatchBranchIn`, tex 3683–3684).
* `hW` (D): the depth exponents are measurable (tex 2862);
* `j₀` (D): the first visit used ("deleting a fixed initial segment costs `o(1)`", tex 4068–4070);
* `qn, hqn, Cq` (D) and `ηq, hηq` (Corollary 5.9, tex 2065–2070, 3364): the bound on `q_j`;
* `Rg, hRg` (D) and `εG, hεG`: the other retained bounds, with their loss ("Their simultaneous
  retention costs arbitrarily little", tex 3361–3363).  Asked at every visit; the paper asks the
  average. -/
structure ChartRestS (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A))
    (W : ℕ → unitAreaLocus A → ℝ) where
  hW : ∀ i, Measurable (W i)
  j₀ : ℕ
  qn : ℕ → unitAreaLocus A → ℝ
  hqn : ∀ j, Measurable (qn j)
  Cq : ℝ
  Rg : Set ((ℕ × P.𝒜) × (Fin p → ℝ))
  hRg : MeasurableSet Rg
  ηq : ℝ≥0∞
  hηq : ∀ j, ρ {ω | Cq < qn j ω} ≤ ηq
  εG : ℝ≥0∞
  hεG : ∀ j, ρ (PlaqueAtlasT.earlyPt P j ⁻¹' Rgᶜ) ≤ εG

variable {P : PlaqueAtlas G Wf p} {ρ : Measure (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ}

/-- the timed data at which the norm `qn` of the visit is at least `1` -/
def geOne (P : PlaqueAtlas G Wf p) (qn : ℕ → unitAreaLocus A → ℝ) :
    Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
  {y | 1 ≤ qn y.1.1 (PlaqueAtlasT.toZero P y.1.1 y)}

lemma measurableSet_geOne (P : PlaqueAtlas G Wf p) {qn : ℕ → unitAreaLocus A → ℝ}
    (hqn : ∀ j, Measurable (qn j)) : MeasurableSet (geOne P qn) := by
  have e : geOne P qn = ⋃ j : ℕ, {y | y.1.1 = j} ∩ {y | 1 ≤ qn j (PlaqueAtlasT.toZero P j y)} := by
    ext y
    simp only [geOne, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩
  rw [e]
  exact MeasurableSet.iUnion fun j =>
    ((measurable_fst.comp measurable_fst) (measurableSet_singleton j)).inter
      (measurableSet_le measurable_const ((hqn j).comp (PlaqueAtlasT.measurable_toZero P j)))

/-- the restriction to `geOne` costs nothing when `qn ≥ 1` almost surely (the hits are almost sure
and recover the source) -/
lemma loss_geOne (P : PlaqueAtlas G Wf p) (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    {qn : ℕ → unitAreaLocus A → ℝ} (h1 : ∀ j, ∀ᵐ ω ∂ρ, 1 ≤ qn j ω) (j : ℕ) :
    ρ (PlaqueAtlasT.earlyPt P j ⁻¹' (geOne P qn)ᶜ) = 0 := by
  have hh := measure_eq_zero_iff_ae_notMem.1 (PlaqueAtlasT.earlyPt_mem_ae P ρ hρM hρC j)
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hh, h1 j] with ω h2 h3 h4
  refine h4 ?_
  have hH : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j := not_not.1 h2
  show 1 ≤ qn j (PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω))
  rwa [PlaqueAtlasT.toZero_earlyPt P j ω hH]

/-- **Instance on a real plaque atlas**: for every probability measure `ν` with a uniform backward
moment (hypothesis of Theorem 1.10), every stage measure of `ν`, every measurable depth `W`, every
family `qn` with a level `C_q` of loss `≤ η` (Corollary 5.9), every measurable timed set `R'` of
loss `≤ ε'` at every visit (the operator bounds of the stage, `R' = univ`, `ε' = 0` allowed) and
every share `ε > 0`: the slim structure with `η_q = η`, `ε_G = ε + ε'` and
`R_g = untime⁻¹ K₀ ∩ R' ∩ {qn ≥ 1}`, `K₀` **compact**. Nothing is assumed on `μ.support` (only
`ν(μ.support)ᶜ = 0`): the statement covers proper orbit closures. `hqn1`:
`‖q_j‖ ≥ dist(q_j, G) = 1` (tex 3167). -/
theorem exists_chartRestS (P : PlaqueAtlas G Wf p) (hPP : DiscreteBuilder.PlaqueProper P)
    (ν : Measure (unitAreaLocus A)) (F : unitAreaLocus A → ℝ≥0∞)
    (hFm : Measurable F) (hFc : ∀ ℓ : ℝ≥0∞, ℓ ≠ ⊤ → IsCompact {x | F x ≤ ℓ})
    (hmom : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      ∫⁻ y, F y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (h0 : ν (lab ⁻¹' S) ≠ 0) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (hW : ∀ i, Measurable (W i)) (qn : ℕ → unitAreaLocus A → ℝ)
    (hqn : ∀ j, Measurable (qn j)) (hqn1 : ∀ j, ∀ᵐ ω ∂ν, 1 ≤ qn j ω)
    {η : ℝ≥0∞} (Cq : ℝ) (hCq : ∀ j, stageMeas ν lab S {ω | Cq < qn j ω} ≤ η)
    (R' : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hR' : MeasurableSet R') {ε' : ℝ≥0∞}
    (hε' : ∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' R'ᶜ) ≤ ε') (j₀ : ℕ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (R : ChartRestS P (stageMeas ν lab S) W) (K₀ : Set (P.𝒜 × (Fin p → ℝ))), IsCompact K₀ ∧
      R.qn = qn ∧ R.Cq = Cq ∧ R.j₀ = j₀ ∧ R.ηq = η ∧ R.εG = ε + ε' ∧
      R.Rg = PlaqueAtlasT.untime P ⁻¹' K₀ ∩ R' ∩ geOne P qn ∧
      ∀ y ∈ R.Rg, 1 ≤ R.qn y.1.1 (PlaqueAtlasT.toZero P y.1.1 y) := by
  have hc : (ν (lab ⁻¹' S))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  obtain ⟨ε₁, hε₁, hlt⟩ := ENNReal.exists_pos_mul_lt hc hε.ne'
  obtain ⟨K₀, hK₀, hK⟩ := exists_compact_visit_loss P hPP ν F hFm hFc hmom hε₁.ne'
  have hKm : MeasurableSet (PlaqueAtlasT.untime P ⁻¹' K₀) :=
    PlaqueAtlasT.measurable_untime P hK₀.measurableSet
  refine ⟨⟨hW, j₀, qn, hqn, Cq, _, (hKm.inter hR').inter (measurableSet_geOne P hqn), η, hCq,
    ε + ε', fun j => ?_⟩, K₀, hK₀, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy => hy.2⟩
  have hz : stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' (geOne P qn)ᶜ) = 0 :=
    loss_geOne P (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC)
      (fun i => ae_stageMeas_of_ae ν (hqn1 i)) j
  rw [compl_inter, preimage_union]
  refine (measure_union_le _ _).trans ?_
  rw [hz, add_zero, compl_inter, preimage_union]
  refine (measure_union_le _ _).trans (add_le_add ?_ (hε' j))
  calc stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' (PlaqueAtlasT.untime P ⁻¹' K₀)ᶜ)
      ≤ ((ν (lab ⁻¹' S))⁻¹ • ν) (PlaqueAtlasT.earlyPt P j ⁻¹' (PlaqueAtlasT.untime P ⁻¹' K₀)ᶜ) :=
        Measure.le_iff'.1 (stageMeas_le ν) _
    _ = (ν (lab ⁻¹' S))⁻¹ * ν _ := by rw [smul_apply, smul_eq_mul]
    _ ≤ (ν (lab ⁻¹' S))⁻¹ * ε₁ := by gcongr; exact hK j
    _ ≤ ε := by rw [mul_comm]; exact hlt.le

/-! ## 3. `ChartRestV2` on a real plaque atlas -/

variable [IsFiniteMeasure ρ]

/-- **The chart input of the discrete builder from the slim structure**: the only further condition
is `1 ≤ qn` at the retained data (`‖q_j‖ ≥ dist(q_j, G) = 1`, tex 3167), which
`exists_chartRestS` provides. -/
def ChartRestS.toIn (R : ChartRestS P ρ W) (Bst : ℝ) (C : CodeIn P)
    (h1 : ∀ y ∈ R.Rg, 1 ≤ R.qn y.1.1 (PlaqueAtlasT.toZero P y.1.1 y)) :
    ChartRestIn P ρ W Bst C :=
  { hW := R.hW
    j₀ := R.j₀
    qn := R.qn
    hqn := R.hqn
    Cq := R.Cq
    Rg := R.Rg
    hRg := R.hRg
    hqn1 := h1
    ηq := R.ηq
    hηq := R.hηq
    εG := R.εG
    hεG := R.hεG }

omit [IsFiniteMeasure ρ] in
/-- **`ChartRestIn` on a real plaque atlas**, for every stage measure and any `μ`, in particular
proper orbit closures: from the plaque charts of compact closure (`hPP`), the uniform backward
moment (`hmom`, hypothesis of Theorem 1.10), a measurable depth, a family `qn` with `qn ≥ 1` almost
surely (`hqn1`, tex 3167) and **any** level `C_q` of loss `≤ η` (`hCq`, Corollary 5.9; this is the
order of choices of `hgeom`: first the share `η`, then every such level), and a timed set `R'` of
loss `≤ ε'` (operator bounds of the stage; `R' = univ` allowed), with any share `ε > 0`. -/
theorem exists_chartRestIn (P : PlaqueAtlas G Wf p) (hPP : DiscreteBuilder.PlaqueProper P)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (F : unitAreaLocus A → ℝ≥0∞)
    (hFm : Measurable F) (hFc : ∀ ℓ : ℝ≥0∞, ℓ ≠ ⊤ → IsCompact {x | F x ≤ ℓ})
    (hmom : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      ∫⁻ y, F y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [h0 : Fact (ν (lab ⁻¹' S) ≠ 0)] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (hW : ∀ i, Measurable (W i)) (qn : ℕ → unitAreaLocus A → ℝ)
    (hqn : ∀ j, Measurable (qn j)) (hqn1 : ∀ j, ∀ᵐ ω ∂ν, 1 ≤ qn j ω)
    {η : ℝ≥0∞} (Cq : ℝ) (hCq : ∀ j, stageMeas ν lab S {ω | Cq < qn j ω} ≤ η)
    (R' : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hR' : MeasurableSet R') {ε' : ℝ≥0∞}
    (hε' : ∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' R'ᶜ) ≤ ε') (j₀ : ℕ)
    {ε : ℝ≥0∞} (hε : 0 < ε) (Bst : ℝ) (C : CodeIn P) :
    ∃ (R : ChartRestIn P (stageMeas ν lab S) W Bst C) (K₀ : Set (P.𝒜 × (Fin p → ℝ))),
      IsCompact K₀ ∧ R.qn = qn ∧ R.Cq = Cq ∧ R.j₀ = j₀ ∧ R.ηq = η ∧ R.εG = ε + ε' ∧
      R.Rg = PlaqueAtlasT.untime P ⁻¹' K₀ ∩ R' ∩ geOne P qn := by
  obtain ⟨R, K₀, hK, h1, h2, h3, h4, h5, h6, h7⟩ := exists_chartRestS P hPP ν F hFm hFc hmom lab
    S h0.out hνM hνC hW qn hqn hqn1 Cq hCq R' hR' hε' j₀ hε
  exact ⟨R.toIn Bst C h7, K₀, hK, h1, h2, h3, h4, h5, h6⟩

/-- **The global charts of the single-kernel stages from the slim structure**
(`ChartRestStage.ChartRestZ`, Sections 10 and 11) with `hna`: the law of the section coordinate
given the plaque label has no atoms.  On the stratum it is, for almost every label, Lebesgue
measure on the part of the cube read by the section `sec`, normalized (`p ≥ 1` because the sections
contain the direction `y`; "Given the label at a hit, `z` is uniform on `I`", tex 2945–2946); by
reading, not derived in Lean. -/
def ChartRestS.toZ (R : ChartRestS P ρ W)
    (h1 : ∀ y ∈ R.Rg, 1 ≤ R.qn y.1.1 (PlaqueAtlasT.toZero P y.1.1 y))
    (hna : ∀ j, ∀ᵐ a ∂(outerLaw ρ (PlaqueAtlasT.earlyPt P j) univ).fst,
      NullSingletonClass ((outerLaw ρ (PlaqueAtlasT.earlyPt P j) univ).condKernel a)) :
    ChartRestZ P ρ :=
  { j₀ := R.j₀
    qn := R.qn
    hqn := R.hqn
    Cq := R.Cq
    Rg := R.Rg
    hRg := R.hRg
    hqn1 := h1
    ηq := R.ηq
    hηq := R.hηq
    εG := R.εG
    hεG := R.hεG
    hna := hna }

end Real

/-! ## 5. The patch layer -/

section Patch

open StratumSkel StratumDisc StageChartsV2 ExperimentCore

variable {X 𝒜 Xs Pt Y : Type} [MeasurableSpace X] [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] [MeasurableSpace Pt]
  [MeasurableSpace Y]

variable {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ} {ι : ℕ → X → 𝒜 × Xs}
  {Hc : ℕ → Set (𝒜 × Xs)} {θ : ℕ → 𝒜 × Xs → X} {κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt}
  {Φ : ℕ → ℕ → X × Pt → Y} {τ : ℕ → X → Y} {Rs : ℕ → Set X} {qd : ℕ → X → ℝ} {Cq : ℝ}
  {j₀ : ℕ}

/-- the configuration of Lemma 8.4 in dimension one with `b = b' = b₀` (`T` = multiplication by
`b₀`, `q = 1`, `G = G' = 0`, `H = 0`) -/
noncomputable def scaledDepthPre (C b₀ : ℝ) (hb₀ : 0 < b₀) : DepthPre ℝ ℝ where
  T := b₀ • ContinuousLinearMap.id ℝ ℝ
  H := 0
  lam := 0
  q := 1
  G := ⊥
  G' := ⊥
  LL := ⊥
  LL' := ⊥
  b := b₀
  b' := b₀
  hbpos := hb₀
  hq := by simp
  hb := by simp [abs_of_pos hb₀]
  hb' := by simp [abs_of_pos hb₀]
  hG' := fun x => by simp
  γ := 0
  η := 0
  hγ := fun g hg => by
    rw [Submodule.mem_bot] at hg
    simp [hg]
  hη := by simp
  hη0 := le_rfl
  hη1 := one_pos
  Cq := C
  Cp := 1
  g₀ := 0
  gL := 0
  ε := 0
  κ := 0
  hg₀ := le_rfl
  hgL := le_rfl
  hκ0 := le_rfl
  hCp := by simp [abs_of_pos hb₀]
  hε := by simp
  hG₀ := StratumCharts.trivialDepthConfig.hG₀
  hG₀' := StratumCharts.trivialDepthConfig.hG₀'
  hL := StratumCharts.trivialDepthConfig.hL
  hL' := StratumCharts.trivialDepthConfig.hL'
  hangle := fun u hu l hl => by
    simp only [Submodule.map_bot, Submodule.mem_bot] at hu hl
    simp [hu, hl]
  hsmall₁ := by norm_num
  hsmall₂ := by simp
  hsmall := by simp

end Patch

end Sat6Charts
end RationalBilliards
