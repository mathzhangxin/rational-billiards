/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.Birkhoff
import RationalBilliards.Basic.FiberDisintegration
import RationalBilliards.Sec04_Walks.FlatBundle
import RationalBilliards.Sec07_Leaves.LabelMeasurability
import RationalBilliards.Sec07_Leaves.SubspaceInvariant

/-!
# Section 7 on the stratum: the stages

Section coordinates (Lemma 7.2): the horocycle flow and the relative translations are translations
of `y^⊥` (`Cover.uSL_Φ`). "A scalar line advances the stage" (Lemmas 7.16 and 7.14, `hstep_label`),
and the final stage gives the leafwise section conclusion (`leafSectionConclusion_of_secAt_top`),
as Section 12.1 uses them. Paper: tex 2469.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

open Classical in
/-- The developed data `(x, y, ι)` of a complete component (Lemma 7.2), chosen once. -/
noncomputable def secX (b : G.Cmp) : Fin G.V.dV → ℝ :=
  if hb : b ∈ G.completeC then (G.dev_Φ b hb).choose else 0

open Classical in
/-- The second row `y` of a complete component (Lemma 7.2). -/
noncomputable def secY (b : G.Cmp) : Fin G.V.dV → ℝ :=
  if hb : b ∈ G.completeC then (G.dev_Φ b hb).choose_spec.choose else 0

open Classical in
/-- The injective linear map `ι_b : ℝ^{dV-1} → y^⊥` of the section parametrization. -/
noncomputable def secι (b : G.Cmp) : (Fin (G.V.dV - 1) → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  if hb : b ∈ G.completeC then (G.dev_Φ b hb).choose_spec.choose_spec.choose else 0

/-- The chosen developed data satisfy Lemma 7.2 (`dev_Φ`). -/
theorem sec_spec {b : G.Cmp} (hb : b ∈ G.completeC) :
    Function.Injective (G.secι b) ∧ G.V.Ωf (G.secX b) (G.secY b) = 1 ∧
      (∀ w, G.V.Ωf (G.secι b w) (G.secY b) = 0) ∧
      ∀ w, G.dev (G.Φ b w) = (G.secX b + G.secι b w, G.secY b) := by
  simp only [secX, secY, secι, hb, ↓reduceDIte]
  exact (G.dev_Φ b hb).choose_spec.choose_spec.choose_spec

open Classical in
/-- A linear left inverse of `ι_b` (section coordinates of a vector of `y^⊥`). -/
noncomputable def secCoord (b : G.Cmp) : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (G.V.dV - 1) → ℝ) :=
  if hb : b ∈ G.completeC then
    (LinearMap.exists_leftInverse_of_injective (G.secι b)
      (LinearMap.ker_eq_bot.2 (G.sec_spec hb).1)).choose
  else 0

/-- the coordinate map inverts `ι_b` on `y^⊥ = {v : Ω(v, y) = 0}` (`range_ι_eq`). -/
theorem secι_secCoord {b : G.Cmp} (hb : b ∈ G.completeC) {v : Fin G.V.dV → ℝ}
    (hv : G.V.Ωf v (G.secY b) = 0) : G.secι b (G.secCoord b v) = v := by
  obtain ⟨hι, hxy, hιy, -⟩ := G.sec_spec hb
  have hv' : v ∈ LinearMap.range (G.secι b) := by
    rw [G.range_ι_eq hι hxy hιy]
    exact hv
  obtain ⟨u, rfl⟩ := hv'
  have h := (LinearMap.exists_leftInverse_of_injective (G.secι b)
      (LinearMap.ker_eq_bot.2 hι)).choose_spec
  simp only [secCoord, hb, ↓reduceDIte]
  exact congrArg _ (LinearMap.congr_fun h u)

/-- The section vector of the second row: `ι_b (vy b) = y_b`. -/
noncomputable def vy (b : G.Cmp) : Fin (G.V.dV - 1) → ℝ := G.secCoord b (G.secY b)

theorem secι_vy {b : G.Cmp} (hb : b ∈ G.completeC) : G.secι b (G.vy b) = G.secY b :=
  G.secι_secCoord hb (G.V.Ωf_self _)

/-- `u_s` acts on the developed rows by `(x, y) ↦ (x + s y, y)`. -/
lemma dev_uSL (s : ℝ) (p : G.Mt) :
    G.dev (SL2.uSL s • p) = ((G.dev p).1 + s • (G.dev p).2, (G.dev p).2) := by
  rw [G.dev_smul]
  simp [SL2.uSL, SL2.u]

/-- **The horocycle flow in section coordinates**: `u_s Φ_b(w) = Φ_b(w + s·vy_b)`. -/
theorem uSL_Φ {b : G.Cmp} (hb : b ∈ G.completeC) (s : ℝ) (w : Fin (G.V.dV - 1) → ℝ) :
    SL2.uSL s • G.Φ b w = G.Φ b (w + s • G.vy b) := by
  obtain ⟨-, -, -, hd⟩ := G.sec_spec hb
  have hp : G.comp (G.Φ b (w + s • G.vy b)) ∈ G.completeC := by rw [G.comp_Φ b hb]; exact hb
  refine G.eq_of_dev_fst_eq hp ?_ ?_
  · rw [G.comp_u, G.comp_Φ b hb, G.comp_Φ b hb]
  · rw [G.dev_uSL, hd, hd, map_add, map_smul, G.secι_vy hb, add_assoc]

/-- **Relative translations in section coordinates**: `R_v Φ_b(w) = Φ_b(w + coord_b v)`,
`v ∈ K`. -/
theorem Rw_Φ {b : G.Cmp} (hb : b ∈ G.completeC) {v : Fin G.V.dV → ℝ} (hv : v ∈ G.V.K)
    (w : Fin (G.V.dV - 1) → ℝ) : G.Rw v (G.Φ b w) = G.Φ b (w + G.secCoord b v) := by
  obtain ⟨-, -, -, hd⟩ := G.sec_spec hb
  have hpb : G.comp (G.Φ b w) ∈ G.completeC := by rw [G.comp_Φ b hb]; exact hb
  obtain ⟨h1, h2⟩ := G.Rw_spec hpb hv
  have hp : G.comp (G.Φ b (w + G.secCoord b v)) ∈ G.completeC := by
    rw [G.comp_Φ b hb]; exact hb
  refine G.eq_of_dev_fst_eq hp ?_ ?_
  · rw [h1, G.comp_Φ b hb, G.comp_Φ b hb]
  · rw [h2, hd, hd, map_add, G.secι_secCoord hb ((G.V.mem_K_iff v).1 hv _), add_assoc]

/-! ### Measure-theoretic preliminaries on the cover -/

/-- The counting lift of a measure gives an injective patch `U` at most the total mass. -/
theorem lift_le_of_injOn (ρ : Measure (unitAreaLocus A)) {U : Set G.Mt} (hU : MeasurableSet U)
    (hinj : InjOn G.pr U) : G.lift ρ U ≤ ρ univ := by
  rw [G.lift_apply ρ U hU]
  calc ∫⁻ x, ((G.pr ⁻¹' {x} ∩ U).encard : ℝ≥0∞) ∂ρ ≤ ∫⁻ _, 1 ∂ρ := by
        refine lintegral_mono fun x => ?_
        have h1 : (G.pr ⁻¹' {x} ∩ U).encard ≤ 1 := by
          refine Set.encard_le_one_iff.2 fun p q hp hq => hinj hp.2 hq.2 ?_
          rw [hp.1, hq.1]
        exact (ENat.toENNReal_le.2 h1).trans_eq ENat.toENNReal_one
    _ = ρ univ := lintegral_one

/-- The leaf measure of a complete component, read in the section coordinates of Lemma 7.2:
`θ_b = Φ_b^* m_b`. -/
noncomputable def secLeaf (κ' : G.Cmp → Measure G.Mt) (b : G.Cmp) :
    Measure (Fin (G.V.dV - 1) → ℝ) :=
  (κ' b).comap (G.Φ b)

/-- The stage-`0` subspace `W = span(y, S)` in section coordinates (tex 2466–2469 with
`Ê_0 = 0`). -/
noncomputable def W0 (S : Submodule ℝ (Fin G.V.dV → ℝ)) (b : G.Cmp) :
    Submodule ℝ (Fin (G.V.dV - 1) → ℝ) :=
  Submodule.span ℝ {G.vy b} ⊔ S.map (G.secCoord b)

open Classical in
/-- The relative translation `R_v` on the complete locus, extended by the identity. -/
noncomputable def Rwc (v : Fin G.V.dV → ℝ) : G.Mt → G.Mt :=
  (G.comp ⁻¹' G.completeC).piecewise (G.Rw v) id

lemma comp_Rw (v : Fin G.V.dV → ℝ) (p : G.Mt) : G.comp (G.Rw v p) = G.comp p := by
  classical
  unfold Rw
  split_ifs with h
  · exact h.choose_spec.1
  · rfl

lemma comp_Rwc (v : Fin G.V.dV → ℝ) (p : G.Mt) : G.comp (G.Rwc v p) = G.comp p := by
  classical
  unfold Rwc
  by_cases hp : p ∈ G.comp ⁻¹' G.completeC
  · rw [Set.piecewise_eq_of_mem _ _ _ hp, G.comp_Rw]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hp]; rfl

lemma Rwc_of_complete {v : Fin G.V.dV → ℝ} {p : G.Mt} (hp : G.comp p ∈ G.completeC) :
    G.Rwc v p = G.Rw v p := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hp

lemma Rwc_of_not_complete {v : Fin G.V.dV → ℝ} {p : G.Mt} (hp : G.comp p ∉ G.completeC) :
    G.Rwc v p = p := by
  classical
  exact Set.piecewise_eq_of_notMem _ _ _ hp

lemma Rwc_zero : G.Rwc 0 = id := by
  funext p
  by_cases hp : G.comp p ∈ G.completeC
  · rw [G.Rwc_of_complete hp]
    obtain ⟨h1, h2⟩ := G.Rw_spec hp (G.V.K.zero_mem)
    refine G.eq_of_dev_fst_eq hp h1 ?_
    rw [h2, add_zero]; rfl
  · rw [G.Rwc_of_not_complete hp]; rfl

lemma Rwc_add {v v' : Fin G.V.dV → ℝ} (hv : v ∈ G.V.K) (hv' : v' ∈ G.V.K) :
    G.Rwc (v + v') = G.Rwc v ∘ G.Rwc v' := by
  funext p
  by_cases hp : G.comp p ∈ G.completeC
  · have hp' : G.comp (G.Rwc v' p) ∈ G.completeC := by rw [G.comp_Rwc]; exact hp
    simp only [Function.comp_apply]
    rw [G.Rwc_of_complete hp, G.Rwc_of_complete hp', G.Rwc_of_complete hp]
    obtain ⟨h1, h2⟩ := G.Rw_spec hp (G.V.K.add_mem hv hv')
    have hp'' : G.comp (G.Rw v' p) ∈ G.completeC := by rw [G.comp_Rw]; exact hp
    obtain ⟨h3, h4⟩ := G.Rw_spec hp'' hv
    obtain ⟨h5, h6⟩ := G.Rw_spec hp hv'
    have hq : G.comp (G.Rw v (G.Rw v' p)) ∈ G.completeC := by rw [G.comp_Rw, G.comp_Rw]; exact hp
    refine G.eq_of_dev_fst_eq hq ?_ ?_
    · rw [h1, h3, h5]
    · rw [h2, h4, h6, add_comm v v', add_assoc]
  · simp only [Function.comp_apply]
    have hp' : G.comp (G.Rwc v' p) ∉ G.completeC := by rw [G.comp_Rwc]; exact hp
    rw [G.Rwc_of_not_complete hp, G.Rwc_of_not_complete hp', G.Rwc_of_not_complete hp]

lemma Rwc_Φ {b : G.Cmp} (hb : b ∈ G.completeC) {v : Fin G.V.dV → ℝ} (hv : v ∈ G.V.K)
    (w : Fin (G.V.dV - 1) → ℝ) : G.Rwc v (G.Φ b w) = G.Φ b (w + G.secCoord b v) := by
  have hpb : G.comp (G.Φ b w) ∈ G.completeC := by rw [G.comp_Φ b hb]; exact hb
  rw [G.Rwc_of_complete hpb, G.Rw_Φ hb hv]

/-- The image of `Φ_b` is the component `b` (Lemma 7.2). -/
theorem range_Φ {b : G.Cmp} (hb : b ∈ G.completeC) : range (G.Φ b) = G.comp ⁻¹' {b} := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    exact G.comp_Φ b hb w
  · intro hp
    exact G.surj_Φ b hb p hp

end Cover

/-- **Extra geometric inputs for Section 7 on the stratum** (not in `StratumInputs`).  Each
field is a fact of flat geometry or covering theory, or a definition. -/
structure Sec7Inputs [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
    (G : Cover (g := g) (κ := κ) μ) : Prop where
  /-- (G) Lemma 7.2: `Φ` is "an injective local homeomorphism" (tex 2208–2209); `Cover` only
  records its measurability (`measurable_Φ`). -/
  continuous_Φ : ∀ b ∈ G.completeC, Continuous (G.Φ b)
  /-- (D) components are indexed by a Borel subset of a standard Borel space ("the component
  index is Borel", tex 2361–2362): the diagonal of the index space is measurable. -/
  measurableEq : MeasurableEq G.Cmp
  /-- (G) the marked cover is a standard Borel space: it is a Hausdorff second countable manifold
  (`dev_local`: "`M` is locally the set of pairs of rows in `V`", tex 768–769), hence Polish. -/
  standardBorel : StandardBorelSpace G.Mt

/-- "the counting lift is finite on compact sets by finite covering with injective patches" (tex
2373–2374): every point of the marked cover has an open neighbourhood on which the covering
projection is injective.  Proved from period coordinates (`Cover.pr_injPatch`). -/
theorem Sec7Inputs.pr_injPatch [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
    {G : Cover (g := g) (κ := κ) μ} (_ : Sec7Inputs G) (p : G.Mt) :
    ∃ U : Set G.Mt, IsOpen U ∧ p ∈ U ∧ InjOn G.pr U := G.pr_injPatch p

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-- **The leaf measures are Radon** (tex 2379–2381: "For almost every `b`, the measure `m_b` is
finite on each set of a compact exhaustion with interiors covering the marked space, by
integrating the formula"): for a finite measure `ρ` downstairs and any disintegration of its
counting lift over the components, almost every leaf is locally finite.  The injective patches
cover the marked cover; countably many suffice (second countability); each has finite lifted
mass, hence finite leaf mass for almost every component. -/
theorem ae_isLocallyFiniteMeasure_leaf (I7 : Sec7Inputs G) (ρ : Measure (unitAreaLocus A))
    [IsFiniteMeasure ρ] {β : Measure G.Cmp} {κ' : G.Cmp → Measure G.Mt}
    (hdis : IsFiberDisintegration (G.lift ρ) G.comp β κ') :
    ∀ᵐ b ∂β, IsLocallyFiniteMeasure (κ' b) := by
  choose U hUo hpU hinj using I7.pr_injPatch
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  have hfin : ∀ p, ∀ᵐ b ∂β, κ' b (U p) < ∞ := by
    intro p
    refine ae_lt_top (hdis.measurable_leaf _ (hUo p).measurableSet) ?_
    rw [← hdis.measure_eq _ (hUo p).measurableSet]
    exact ((G.lift_le_of_injOn ρ (hUo p).measurableSet (hinj p)).trans_lt
      (measure_lt_top ρ univ)).ne
  have : Countable T := hTc.to_subtype
  have hall : ∀ᵐ b ∂β, ∀ p : T, κ' b (U p) < ∞ := ae_all_iff.2 fun p => hfin p
  filter_upwards [hall] with b hb
  refine ⟨fun q => ?_⟩
  have hq : q ∈ ⋃ p ∈ T, U p := by rw [hTU]; exact mem_iUnion.2 ⟨q, hpU q⟩
  obtain ⟨p, hpT, hqp⟩ := mem_iUnion₂.1 hq
  exact ⟨U p, (hUo p).mem_nhds hqp, hb ⟨p, hpT⟩⟩

/-- `Φ_b` is a measurable embedding (continuous and injective on a Polish space). -/
theorem measurableEmbedding_Φ (I7 : Sec7Inputs G) {b : G.Cmp} (hb : b ∈ G.completeC) :
    MeasurableEmbedding (G.Φ b) :=
  (I7.continuous_Φ b hb).measurableEmbedding (G.injective_Φ b hb)

/-- A leaf of a complete component is the image of its section reading: `Φ_b(θ_b) = m_b`
(the leaf is carried by the component, which is the image of `Φ_b`). -/
theorem map_secLeaf (I7 : Sec7Inputs G) {ρ : Measure (unitAreaLocus A)} {β : Measure G.Cmp}
    {κ' : G.Cmp → Measure G.Mt} (hdis : IsFiberDisintegration (G.lift ρ) G.comp β κ')
    {b : G.Cmp} (hb : b ∈ G.completeC) : (G.secLeaf κ' b).map (G.Φ b) = κ' b := by
  rw [secLeaf, (G.measurableEmbedding_Φ I7 hb).map_comap, G.range_Φ hb]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  have := I7.measurableEq
  have h := hdis.fiber b {b}ᶜ (measurableSet_singleton b).compl (by simp)
  rw [ae_iff]
  rw [preimage_compl] at h
  convert h using 2

/-- The section reading of a locally finite leaf is locally finite (`Φ_b` is continuous). -/
theorem secLeaf_isLocallyFiniteMeasure (I7 : Sec7Inputs G) {κ' : G.Cmp → Measure G.Mt}
    {b : G.Cmp} (hb : b ∈ G.completeC) [IsLocallyFiniteMeasure (κ' b)] :
    IsLocallyFiniteMeasure (G.secLeaf κ' b) := by
  refine ⟨fun w => ?_⟩
  obtain ⟨s, hs, hfin⟩ := (κ' b).finiteAt_nhds (G.Φ b w)
  refine ⟨G.Φ b ⁻¹' s, (I7.continuous_Φ b hb).continuousAt.preimage_mem_nhds hs, ?_⟩
  rw [secLeaf, (G.measurableEmbedding_Φ I7 hb).comap_apply]
  exact (measure_mono (image_preimage_subset _ _)).trans_lt hfin

/-- **Invariance of a leaf passes to its section reading**: if a measurable map `τ` of the cover
acts on the component `b` as the translation by `v` in section coordinates, and preserves the
leaf `m_b`, then `θ_b` is invariant under translation by `v`. -/
theorem secLeaf_map_add_eq (I7 : Sec7Inputs G) {ρ : Measure (unitAreaLocus A)}
    {β : Measure G.Cmp} {κ' : G.Cmp → Measure G.Mt}
    (hdis : IsFiberDisintegration (G.lift ρ) G.comp β κ') {b : G.Cmp} (hb : b ∈ G.completeC)
    {τ : G.Mt → G.Mt} (hτ : Measurable τ) (v : Fin (G.V.dV - 1) → ℝ)
    (hcomm : ∀ w, τ (G.Φ b w) = G.Φ b (w + v)) (hinv : (κ' b).map τ = κ' b) :
    (G.secLeaf κ' b).map (· + v) = G.secLeaf κ' b := by
  have he := G.measurableEmbedding_Φ I7 hb
  have h1 : ((G.secLeaf κ' b).map (· + v)).map (G.Φ b) = (G.secLeaf κ' b).map (G.Φ b) := by
    rw [Measure.map_map he.measurable (measurable_add_const v)]
    have hc : G.Φ b ∘ (· + v) = τ ∘ G.Φ b := funext fun w => (hcomm w).symm
    rw [hc, ← Measure.map_map hτ he.measurable, G.map_secLeaf I7 hdis hb, hinv]
  have h2 := congrArg (fun ν => ν.comap (G.Φ b)) h1
  simpa only [he.comap_map] using h2

end Cover

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

/-- `R_v` (extended by the identity off the complete locus) is measurable for `v ∈ K`: it is
continuous on the complete locus (`R_cont`, tex 2266–2268), which is Borel. -/
theorem measurable_Rwc {v : Fin I.G.V.dV → ℝ} (hv : v ∈ I.G.V.K) : Measurable (I.G.Rwc v) := by
  classical
  have hc : ContinuousOn (I.G.Rw v) (I.G.comp ⁻¹' I.G.completeC) :=
    I.R_cont.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hv, hp⟩
  have h := hc.measurable_piecewise continuous_id.continuousOn
    (I.G.measurable_comp I.G.measurableSet_completeC)
  unfold Cover.Rwc
  convert h

/-- **The closed subgroup of `K` stabilizing a label by relative translation** (Definition 7.4,
tex 2296–2297), read on the counting lift: `v ∈ K` with `(R_v)_* m = m`, `m` the counting lift of
`η` (relative translations act on the sheets; "Each prescribed translation there preserves that
measure and has a bijective lift on the sheets by continuation", tex 2430–2431). -/
noncomputable def relStabGroup (η : Measure (unitAreaLocus A)) :
    AddSubgroup (Fin I.G.V.dV → ℝ) where
  carrier := {v | v ∈ I.G.V.K ∧ (I.G.lift η).map (I.G.Rwc v) = I.G.lift η}
  zero_mem' := ⟨I.G.V.K.zero_mem, by rw [I.G.Rwc_zero, Measure.map_id]⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨I.G.V.K.add_mem ha hb, ?_⟩
    rw [I.G.Rwc_add ha hb, ← Measure.map_map (I.measurable_Rwc ha) (I.measurable_Rwc hb), hb',
      ha']
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    have hna : -a ∈ I.G.V.K := I.G.V.K.neg_mem ha
    refine ⟨hna, ?_⟩
    have h0 : I.G.Rwc (-a) ∘ I.G.Rwc a = id := by
      rw [← I.G.Rwc_add hna ha, neg_add_cancel, I.G.Rwc_zero]
    calc (I.G.lift η).map (I.G.Rwc (-a))
        = ((I.G.lift η).map (I.G.Rwc a)).map (I.G.Rwc (-a)) := by rw [ha']
      _ = I.G.lift η := by
        rw [Measure.map_map (I.measurable_Rwc hna) (I.measurable_Rwc ha), h0, Measure.map_id]

/-- **The relative stabilizer `S(η)`** (Definition 7.4: "the identity component of the closed
subgroup of `K` stabilizing `η` by relative translation"): the largest linear subspace contained
in the stabilizer (for a closed subgroup of a finite-dimensional space, its identity
component). -/
noncomputable def relStab (η : Measure (unitAreaLocus A)) : Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  lineal (I.relStabGroup η)

theorem relStab_le_K (η : Measure (unitAreaLocus A)) : I.relStab η ≤ I.G.V.K := fun _ hv =>
  (lineal_le _ hv).1

theorem map_Rwc_of_mem_relStab {η : Measure (unitAreaLocus A)} {v : Fin I.G.V.dV → ℝ}
    (hv : v ∈ I.relStab η) : (I.G.lift η).map (I.G.Rwc v) = I.G.lift η :=
  (lineal_le _ hv).2

/-- The counting lift of a `U`-invariant measure is invariant under the lifted horocycle flow. -/
theorem lift_map_uSL {η : Measure (unitAreaLocus A)}
    (hU : ∀ s : ℝ, η.map (fun y => SL2.uSL s • y) = η) (s : ℝ) :
    (I.G.lift η).map (fun p => SL2.uSL s • p) = I.G.lift η := by
  rw [← I.G.lift_map_smul, hU]

/-- **Lemma 7.8 (genuine invariance) and the stage `ℓ = 0` on the stratum.**  Let `η` be a finite
`U`-invariant measure downstairs (a label), `m` its counting lift and `m = ∫ m_b dβ(b)` any
disintegration over the components (7.1).  For almost every complete component `b`, the leaf
read in section coordinates, `θ_b = Φ_b^* m_b`, is Radon and has flat volume along
`W_0 = span(y, S(η))` (tex 2466–2469: "The property holds for `ℓ = 0`, by Lemma 7.8").

Proof (tex 2427–2445): the countably many maps `u_q` (`q ∈ ℚ`) and `R_d` (`d` in a countable
dense subset of `S(η)`) preserve `m` (`U`-invariance of `η` and the definition of `S(η)`) and
the components, hence almost every leaf (`ae_leaf_map_eq`); in section coordinates they are the
translations by `q·vy_b` and `coord_b(d)` (`uSL_Φ`, `Rw_Φ`); invariance passes to the closures
(`map_add_eq_of_subset_closure`), i.e. to `ℝ y + S`; then `flatAlong_of_map_add_eq`.

Hypotheses: `I`, `I7` (G) geometric inputs; `η`, `hU` (D) a label is `U`-invariant
(Definition 2.4); `hdis` (D) formula (7.1). -/
theorem ae_flatAlong_W0 (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hU : ∀ s : ℝ, η.map (fun y => SL2.uSL s • y) = η) {β : Measure I.G.Cmp} [SigmaFinite β]
    {κ' : I.G.Cmp → Measure I.G.Mt} (hdis : IsFiberDisintegration (I.G.lift η) I.G.comp β κ') :
    ∀ᵐ b ∂β, b ∈ I.G.completeC → IsLocallyFiniteMeasure (I.G.secLeaf κ' b) ∧
      FlatAlong (I.G.W0 (I.relStab η) b) (I.G.secLeaf κ' b) := by
  set S := I.relStab η with hSdef
  -- a countable dense subset of `S`
  obtain ⟨s0, hs0c, hs0d⟩ := TopologicalSpace.exists_countable_dense S
  set D : Set (Fin I.G.V.dV → ℝ) := Subtype.val '' s0 with hD
  have hDc : D.Countable := hs0c.image _
  have hDS : ∀ d ∈ D, d ∈ S := by rintro _ ⟨d, -, rfl⟩; exact d.2
  have hSD : (S : Set (Fin I.G.V.dV → ℝ)) ⊆ closure D := fun v hv => by
    have h1 : (⟨v, hv⟩ : S) ∈ closure s0 := by rw [hs0d.closure_eq]; exact mem_univ _
    exact image_closure_subset_closure_image continuous_subtypeVal ⟨_, h1, rfl⟩
  have : Countable D := hDc.to_subtype
  -- the countably many maps
  let τ : ℚ ⊕ D → I.G.Mt → I.G.Mt :=
    Sum.elim (fun q p => SL2.uSL (q : ℝ) • p) (fun d => I.G.Rwc (d : Fin I.G.V.dV → ℝ))
  have hdK : ∀ d : D, (d : Fin I.G.V.dV → ℝ) ∈ I.G.V.K := fun d => I.relStab_le_K η (hDS _ d.2)
  have hτm : ∀ i, Measurable (τ i) := by
    rintro (q | d)
    · exact (I.G.continuous_smul_const _).measurable
    · exact I.measurable_Rwc (hdK d)
  have hπτ : ∀ i p, I.G.comp (τ i p) = I.G.comp p := by
    rintro (q | d) p
    · exact I.G.comp_u _ p
    · exact I.G.comp_Rwc _ p
  have hmτ : ∀ i, (I.G.lift η).map (τ i) = I.G.lift η := by
    rintro (q | d)
    · exact I.lift_map_uSL hU _
    · exact I.map_Rwc_of_mem_relStab (hDS _ d.2)
  have hloc := Cover.ae_isLocallyFiniteMeasure_leaf I7 η hdis
  have key := ae_leaf_map_eq hdis hloc τ hτm hπτ hmτ
  filter_upwards [key, hloc] with b hb hbloc hbc
  have hθloc := Cover.secLeaf_isLocallyFiniteMeasure I7 (κ' := κ') hbc
  refine ⟨hθloc, ?_⟩
  set θ := I.G.secLeaf κ' b
  -- invariance under the rational multiples of `vy_b` and the coordinates of `D`
  have h1 : ∀ v ∈ range (fun q : ℚ => (q : ℝ) • I.G.vy b), θ.map (· + v) = θ := by
    rintro _ ⟨q, rfl⟩
    exact Cover.secLeaf_map_add_eq I7 hdis hbc (hτm (Sum.inl q)) _
      (fun w => I.G.uSL_Φ hbc _ w) (hb (Sum.inl q))
  have h2 : ∀ v ∈ I.G.secCoord b '' D, θ.map (· + v) = θ := by
    rintro _ ⟨d, hd, rfl⟩
    exact Cover.secLeaf_map_add_eq I7 hdis hbc (hτm (Sum.inr ⟨d, hd⟩)) _
      (fun w => I.G.Rwc_Φ hbc (hdK ⟨d, hd⟩) w) (hb (Sum.inr ⟨d, hd⟩))
  -- closures
  have hT1 : range (fun t : ℝ => t • I.G.vy b) ⊆
      closure (range (fun q : ℚ => (q : ℝ) • I.G.vy b)) := by
    rintro _ ⟨t, rfl⟩
    have hc : Continuous fun t : ℝ => t • I.G.vy b := continuous_id.smul continuous_const
    have h := image_closure_subset_closure_image hc (s := range ((↑) : ℚ → ℝ))
    rw [Rat.denseRange_cast.closure_range, ← range_comp] at h
    exact h ⟨t, mem_univ t, rfl⟩
  have hT2 : I.G.secCoord b '' (S : Set (Fin I.G.V.dV → ℝ)) ⊆ closure (I.G.secCoord b '' D) :=
    (image_mono hSD).trans (image_closure_subset_closure_image
      (LinearMap.continuous_of_finiteDimensional _))
  have h1' := map_add_eq_of_subset_closure θ hT1 h1
  have h2' := map_add_eq_of_subset_closure θ hT2 h2
  refine flatAlong_of_map_add_eq _ θ fun v hv => ?_
  obtain ⟨y1, hy1, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy1
  obtain ⟨s', hs', rfl⟩ := Submodule.mem_map.1 hz
  have hc : (fun x => x + (a • I.G.vy b + I.G.secCoord b s')) =
      (fun x => x + I.G.secCoord b s') ∘ (fun x => x + a • I.G.vy b) := by
    funext x; simp [add_assoc]
  rw [hc, ← Measure.map_map (measurable_add_const _) (measurable_add_const _),
    h1' _ ⟨a, rfl⟩, h2' _ ⟨s', hs', rfl⟩]

end StratumInputs

/-! ### Constancy of the cases along `U` -/

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- Over a point of the good locus, all the points of the cover are deck translates of the
chosen one, so a deck-invariant property of points of the cover is a property of the base
point. -/
theorem mem_iff_sec_mem {T : Set G.Mt} (hdeck : ∀ (γ : G.Γ) p, γ • p ∈ T ↔ p ∈ T)
    {x : unitAreaLocus A} (hx : x ∈ G.good) {p : G.Mt} (hp : G.pr p = x) :
    p ∈ T ↔ G.sec x ∈ T := by
  have h1 : G.pr (G.sec x) = G.pr p := by rw [G.pr_sec x hx.2, hp]
  obtain ⟨γ, hγ⟩ := G.fiber (G.sec x) p h1 (by rw [G.pr_sec x hx.2]; exact hx.1)
  rw [← hγ, hdeck]

/-- **The alternatives are invariant under horocycles, hence can be treated on whole sets of
ergodic labels** (Corollary 7.15, tex 2617–2618).  For a `U`-ergodic measure `η` downstairs
carried by the good locus, a measurable set of points of the cover which is invariant under the
lifted horocycle flow and under the deck group is null or conull for the counting lift of `η`.
Proof: it is the preimage of the `U`-invariant set of base points whose chosen sheet lies in it
(deck invariance and transitivity of the deck group on the fibers over the single-branch
locus); ergodicity (`horocycleFlow_ergodic`); count the sheets (`lift_apply`). -/
theorem lift_ae_or_of_invariant (η : Measure (unitAreaLocus A))
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] (hgood : ∀ᵐ x ∂η, x ∈ G.good)
    {T : Set G.Mt} (hT : MeasurableSet T) (hu : ∀ (s : ℝ) p, SL2.uSL s • p ∈ T ↔ p ∈ T)
    (hdeck : ∀ (γ : G.Γ) p, γ • p ∈ T ↔ p ∈ T) :
    (∀ᵐ p ∂(G.lift η), p ∈ T) ∨ (∀ᵐ p ∂(G.lift η), p ∉ T) := by
  have hgm : MeasurableSet G.good :=
    G.measurableSet_Ωs.inter (Measure.isClosed_support (μ := μ)).measurableSet
  set Aset : Set (unitAreaLocus A) := {x | x ∈ G.good ∧ G.sec x ∈ T} with hAdef
  have hA : MeasurableSet Aset := hgm.inter (G.sec_meas hT)
  have hinv : ∀ t : ℝ, (fun y : unitAreaLocus A => SL2.uSL t • y) ⁻¹' Aset = Aset := by
    intro t
    ext x
    simp only [hAdef, mem_preimage, mem_ofPred_eq, G.smul_mem_good_iff]
    refine and_congr_right fun hx => ?_
    have hux : SL2.uSL t • x ∈ G.good := (G.smul_mem_good_iff _ x).2 hx
    rw [← G.mem_iff_sec_mem hdeck hux (p := SL2.uSL t • G.sec x)
      (by rw [G.pr_smul, G.pr_sec x hx.2]), hu]
  -- the counting lift of a set of points over a null set of base points
  have hnull : ∀ T' : Set G.Mt, MeasurableSet T' →
      (∀ᵐ x ∂η, ∀ p, G.pr p = x → p ∉ T') → G.lift η T' = 0 := by
    intro T' hT' h
    rw [G.lift_apply η T' hT']
    refine (lintegral_congr_ae (h.mono fun x hx => ?_)).trans lintegral_zero
    have he : G.pr ⁻¹' {x} ∩ T' = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      exact hx p
    simp [he]
  rcases horocycleFlow_ergodic η hA hinv with h | h
  · right
    refine measure_eq_zero_iff_ae_notMem.1 (hnull T hT ?_)
    filter_upwards [hgood, measure_eq_zero_iff_ae_notMem.1 h] with x hx hxA p hp hpT
    exact hxA ⟨hx, (G.mem_iff_sec_mem hdeck hx hp).1 hpT⟩
  · left
    have h' := hnull Tᶜ hT.compl (by
      filter_upwards [hgood, measure_eq_zero_iff_ae_notMem.1 h] with x hx hxA p hp hpT
      refine hpT ((G.mem_iff_sec_mem hdeck hx hp).2 ?_)
      by_contra hc
      exact hxA fun h2 => hc h2.2)
    rw [measure_eq_zero_iff_ae_notMem] at h'
    filter_upwards [h'] with p hp
    simpa using hp

end Cover

/-! ### Lemmas 7.16 (first half) and 7.14 on one leaf -/

section Leaf

/-- **Leaves of a locally finite measure are locally finite** (as in tex 2379–2381, "by
integrating the formula"): on a second countable space, for any fiber disintegration of a
locally finite measure, almost every leaf is locally finite. -/
theorem ae_isLocallyFiniteMeasure_of_disint {Y B : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableSpace B]
    {θ : Measure Y} [IsLocallyFiniteMeasure θ] {π : Y → B} {ν : Measure B}
    {θa : B → Measure Y} (h : IsFiberDisintegration θ π ν θa) :
    ∀ᵐ a ∂ν, IsLocallyFiniteMeasure (θa a) := by
  have hex : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ θ U < ∞ := fun y => by
    obtain ⟨U, hyU, hUo, hU⟩ := θ.exists_isOpen_measure_lt_top y
    exact ⟨U, hUo, hyU, hU⟩
  choose U hUo hyU hfinU using hex
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  have hfin : ∀ y, ∀ᵐ a ∂ν, θa a (U y) < ∞ := by
    intro y
    refine ae_lt_top (h.measurable_leaf _ (hUo y).measurableSet) ?_
    rw [← h.measure_eq _ (hUo y).measurableSet]
    exact (hfinU y).ne
  have : Countable T := hTc.to_subtype
  have hall : ∀ᵐ a ∂ν, ∀ y : T, θa a (U y) < ∞ := ae_all_iff.2 fun y => hfin y
  filter_upwards [hall] with a ha
  refine ⟨fun z => ?_⟩
  have hz : z ∈ ⋃ y ∈ T, U y := by rw [hTU]; exact mem_iUnion.2 ⟨z, hyU z⟩
  obtain ⟨y, hyT, hzy⟩ := mem_iUnion₂.1 hz
  exact ⟨U y, (hUo y).mem_nhds hzy, ha ⟨y, hyT⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **A scalar line advances the stage, on one leaf** (Lemma 7.16, first half, and Lemma 7.14;
tex 2629–2633, 2585–2612, 2659–2660: "By Lemmas 7.16 and 7.14, a pure scalar line advances the
induction immediately").

* `θ` Radon — tex 2380;
* `hdis` — (D) the disintegration of the leaf over the larger cosets (tex 2470: "Disintegrate over
  the larger cosets parallel to `W^+`"; nested partitions, tex 2407–2413);
* `hquasi` — (D) the scalar line lies in `J`: on almost every larger coset the leaf is moved by
  translation along `e` (the scalar direction, a representative of `Ê_{ℓ+1}/Ê_ℓ`) to a positive
  multiple of itself (Definition 7.12, `J_x`: "translations preserving the centered measure up to a
  positive scalar");
* `hlen` — Lemma 7.16, second half (tex 2634–2657, "We show that it is trivial"): an exponential
  multiplier along the line is trivial on almost every nonzero larger-coset leaf (the length
  argument).

Proof: "For a connected line the image multiplier is exponential, by continuity"
(`exists_exp_multiplier`); by `hlen` it is trivial, so each larger-coset leaf and hence `θ` is
genuinely invariant along `e`; with the old flat volume along `W` this is flat volume along
`W + ℝ e` (`flatAlong_sup_span_of_map_add`, the subspace form of Lemma 7.14). -/
theorem flatAlong_sup_of_scalar {W : Submodule ℝ E} {θ : Measure E} [IsLocallyFiniteMeasure θ]
    (hflat : FlatAlong W θ) (e : E) {B : Type*} [MeasurableSpace B] {qp : E → B}
    {ν : Measure B} {θa : B → Measure E} (hdis : IsFiberDisintegration θ qp ν θa)
    (hquasi : ∀ᵐ a ∂ν, θa a ≠ 0 → ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧
      (θa a).map (· + t • e) = ENNReal.ofReal c • θa a)
    (hlen : ∀ᵐ a ∂ν, θa a ≠ 0 → ∀ lam : ℝ,
      (∀ t : ℝ, (θa a).map (· + t • e) = ENNReal.ofReal (Real.exp (lam * t)) • θa a) →
        lam = 0) :
    FlatAlong (W ⊔ Submodule.span ℝ {e}) θ := by
  obtain ⟨q, β, κ', c, hW⟩ := hflat
  refine hW.flatAlong_sup_span_of_map_add e fun t => ?_
  -- genuine invariance of almost every larger-coset leaf
  have hinv : ∀ᵐ a ∂ν, (θa a).map (· + t • e) = θa a := by
    filter_upwards [hquasi, hlen, ae_isLocallyFiniteMeasure_of_disint hdis] with a ha hla hloc
    by_cases h0 : θa a = 0
    · rw [h0, Measure.map_zero]
    choose c hc hcθ using ha h0
    obtain ⟨lam, hlam⟩ := exists_exp_multiplier (θa a) h0 e c hc hcθ
    have hl0 : lam = 0 := hla h0 lam fun s => by rw [hcθ s, hlam s]
    rw [hcθ t, hlam t, hl0, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_smul]
  ext S hS
  rw [Measure.map_apply (measurable_add_const _) hS, hdis.measure_eq _ hS,
    hdis.measure_eq _ (measurable_add_const _ hS)]
  refine lintegral_congr_ae (hinv.mono fun a ha => ?_)
  change θa a ((· + t • e) ⁻¹' S) = θa a S
  rw [← Measure.map_apply (measurable_add_const _) hS, ha]

end Leaf

/-! ### The stages of Sections 7 and 12 on the stratum -/

namespace StratumInputs

open LabelMeas

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

/-- **The section hypothesis of a stage** (Section 7.4, tex 2462–2466: "The hypothesis at this
step is flat volume along `W`"): for every disintegration (7.1) of the counting lift of `η` over
the components, almost every complete leaf, read in the section coordinates of Lemma 7.2, has
flat volume along the subspace `Wf b` of the stage (`Wf b` is `span(y, Ê_ℓ, S)` at a positive
stage, `π⁻¹F^⊥ ∩ y^⊥` at a negative stage, in section coordinates; it is constant on the
component, tex 2470–2471). -/
def SecAt (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (η : Measure (unitAreaLocus A)) : Prop :=
  ∀ (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt), SigmaFinite β →
    IsFiberDisintegration (I.G.lift η) I.G.comp β κ' →
    ∀ᵐ b ∂β, b ∈ I.G.completeC → FlatAlong (Wf b) (I.G.secLeaf κ' b)

/-- A property of the centers holding at almost every complete center (for the counting lift of
`η`). -/
def CaseAt (C : I.G.Mt → Prop) (η : Measure (unitAreaLocus A)) : Prop :=
  ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → C p

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- The discrete case at a center: the identity component of `J` is zero. -/
def DiscC (ζ : I.G.Mt → Measure (ℝ × Q)) (p : I.G.Mt) : Prop :=
  lineal (rayStab (ℝ × Q) (ζ p)) = ⊥

/-- The scalar case at a center: the identity component of `J` is the scalar line. -/
def ScalC (ζ : I.G.Mt → Measure (ℝ × Q)) (p : I.G.Mt) : Prop :=
  lineal (rayStab (ℝ × Q) (ζ p)) = Submodule.span ℝ {((1 : ℝ), (0 : Q))}

/-- The mixed case at a center: the identity component of `J` is a line with both projections
nonzero. -/
def MixC (ζ : I.G.Mt → Measure (ℝ × Q)) (p : I.G.Mt) : Prop :=
  ∃ q : Q, q ≠ 0 ∧ lineal (rayStab (ℝ × Q) (ζ p)) = Submodule.span ℝ {((1 : ℝ), q)}

/-- **The larger-coset data of a stage** (hypothesis `hcoset` of `hstep_label`): for every
disintegration (7.1) of the counting lift of `η`, for almost every complete component `b`, a
disintegration of the section leaf over the larger cosets (D: tex 2470, "Disintegrate over the
larger cosets parallel to `W^+`"; nested partitions, tex 2407–2413) such that
* (D) on a larger coset almost all of whose centers lie in `ScalSet` (the scalar case), the leaf is
  moved by translation along `e_b` to a positive multiple of itself: in the coordinates (7.3) the
  scalar line of `W^+/W` is translation along `e_b` on the larger coset, and `J_x` is the group of
  translations preserving the centered measure up to a positive scalar (Definition 7.12);
* Lemma 7.16, second half (tex 2634–2657: "We show that it is trivial"): the exponential multiplier
  along `e_b` is trivial on almost every nonzero larger-coset leaf. This is the length argument;
  its data on the stratum (the bound (7.6) on transported leaves, tightness, (5.4)) are not
  constructed here. -/
def CosetData (η : Measure (unitAreaLocus A)) (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (ScalSet : Set I.G.Mt) : Prop :=
  ∀ (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt), SigmaFinite β →
    IsFiberDisintegration (I.G.lift η) I.G.comp β κ' →
    ∀ᵐ b ∂β, b ∈ I.G.completeC →
      ∃ (qp : (Fin (I.G.V.dV - 1) → ℝ) → (Fin (I.G.V.dV - 1) → ℝ))
        (ν : Measure (Fin (I.G.V.dV - 1) → ℝ))
        (θa : (Fin (I.G.V.dV - 1) → ℝ) → Measure (Fin (I.G.V.dV - 1) → ℝ)),
        IsFiberDisintegration (I.G.secLeaf κ' b) qp ν θa ∧
        (∀ a, θa a ≠ 0 → (∀ᵐ w ∂(θa a), I.G.Φ b w ∈ ScalSet) → ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧
          (θa a).map (· + t • e b) = ENNReal.ofReal c • θa a) ∧
        (∀ᵐ a ∂ν, θa a ≠ 0 → ∀ lam : ℝ, (∀ t : ℝ, (θa a).map (· + t • e b) =
          ENNReal.ofReal (Real.exp (lam * t)) • θa a) → lam = 0)

/-- **A scalar line advances the stage, on the stratum** (Lemmas 7.16 and 7.14 as used in
Section 12.1: "By Lemmas 7.16 and 7.14, a pure scalar line advances the induction
immediately").  `Wf` is the subspace of the current stage and `Wf' b = Wf b + ℝ e_b` that of the
next one, `e_b` the scalar direction (D: `W_{ℓ+1} = span(y, Ê_{ℓ+1}, S)` and
`Ê_{ℓ+1} = Ê_ℓ + ℝ e`, tex 2466–2482; at a negative stage `W^+ = W + ℝ e`, tex 2492–2499);
`ScalSet` the set of centers at which the case is scalar.

Hypotheses beyond the geometric inputs:
* `hScal` — (D) measurability of the scalar case (`measurable_rayStab_translations`);
* `hcoset` — for almost every complete component `b`, a disintegration of the section leaf over the
  larger cosets (D: tex 2470, nested partitions tex 2407–2413) such that (D) on a larger coset
  whose centers are almost all scalar, the leaf is moved by translation along `e_b` to a positive
  multiple of itself (the coordinates (7.3): the scalar line of `W^+/W` is translation along `e_b`
  on the larger coset, and `J_x` is the group of translations preserving the centered measure up to
  a positive scalar, Definition 7.12), and Lemma 7.16, second half: the exponential multiplier
  along the line is trivial on almost every nonzero larger-coset leaf;
* `hsec` — the section hypothesis of the current stage; `hscal` — the scalar case at almost every
  complete center. -/
theorem hstep_label (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (Wf Wf' : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (hWf' : ∀ b, Wf' b = Wf b ⊔ Submodule.span ℝ {e b})
    (ScalSet : Set I.G.Mt) (hScal : MeasurableSet ScalSet)
    (hcoset : I.CosetData η e ScalSet)
    (hsec : I.SecAt Wf η) (hscal : I.CaseAt (· ∈ ScalSet) η) : I.SecAt Wf' η := by
  intro β κ' hβ hdis
  set N : Set I.G.Mt := I.G.comp ⁻¹' I.G.completeC ∩ ScalSetᶜ with hNdef
  have hNm : MeasurableSet N :=
    (I.G.measurable_comp I.G.measurableSet_completeC).inter hScal.compl
  have hN0 : I.G.lift η N = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (hscal.mono fun p hp hpN => hpN.2 (hp hpN.1))
  have hNb : ∀ᵐ b ∂β, κ' b N = 0 := by
    rw [hdis.measure_eq N hNm] at hN0
    exact (lintegral_eq_zero_iff (hdis.measurable_leaf N hNm)).1 hN0
  filter_upwards [hsec β κ' hβ hdis, hcoset β κ' hβ hdis,
    Cover.ae_isLocallyFiniteMeasure_leaf I7 η hdis, hNb] with b hb1 hb2 hbloc hbN hbc
  obtain ⟨qp, ν, θa, hd, hq, hl⟩ := hb2 hbc
  have hθloc := Cover.secLeaf_isLocallyFiniteMeasure I7 (κ' := κ') hbc
  rw [hWf']
  refine flatAlong_sup_of_scalar (hb1 hbc) (e b) hd ?_ hl
  have hpre : MeasurableSet (I.G.Φ b ⁻¹' N) := (I.G.measurable_Φ b) hNm
  have hθN : I.G.secLeaf κ' b (I.G.Φ b ⁻¹' N) = 0 := by
    rw [Cover.secLeaf, (Cover.measurableEmbedding_Φ I7 hbc).comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) hbN
  have hνN : ∀ᵐ a ∂ν, θa a (I.G.Φ b ⁻¹' N) = 0 := by
    rw [hd.measure_eq _ hpre] at hθN
    exact (lintegral_eq_zero_iff (hd.measurable_leaf _ hpre)).1 hθN
  filter_upwards [hνN] with a ha h0
  refine hq a h0 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ha] with w hw
  by_contra hc
  exact hw ⟨by simp only [mem_preimage, I.G.comp_Φ b hbc]; exact hbc, hc⟩

/-- **The final stage gives the leafwise section conclusion** (end of Section 12.1: "the final
plane of first rows is all of `V`, and the conditional measure at fixed `y` is flat volume on
`{Ω(x, y) = 1}`"): the section hypothesis with the whole section (`W = y^⊥`) gives
`LeafSectionConclusion`, the hypothesis `hleaf` of `backward_moment_criterion_of_inputs`. `hcompl`
— Lemma 7.2, almost sure half (`StratumInputs.ae_complete`). -/
theorem leafSectionConclusion_of_secAt_top (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (h : I.SecAt (fun _ => ⊤) η) : LeafSectionConclusion I.G.toSectionData η := by
  have := I7.measurableEq
  have := I7.standardBorel
  -- the counting lift is σ-finite (locally finite on a second countable space)
  have hloc : IsLocallyFiniteMeasure (I.G.lift η) := by
    refine ⟨fun p => ?_⟩
    obtain ⟨U, hUo, hpU, hinj⟩ := I7.pr_injPatch p
    exact ⟨U, hUo.mem_nhds hpU,
      (I.G.lift_le_of_injOn η hUo.measurableSet hinj).trans_lt (measure_lt_top η univ)⟩
  obtain ⟨β, κ', hβ, -, hdis, -⟩ := exists_isFiberDisintegration (I.G.lift η) I.G.measurable_comp
  have hcm : MeasurableSet (I.G.comp ⁻¹' I.G.completeCᶜ) :=
    I.G.measurable_comp I.G.measurableSet_completeC.compl
  have hae : I.G.lift η (I.G.comp ⁻¹' I.G.completeCᶜ) = 0 := by
    rw [I.G.lift_apply η _ hcm]
    refine (lintegral_congr_ae (hcompl.mono fun x hx => ?_)).trans lintegral_zero
    have he : I.G.pr ⁻¹' {x} ∩ I.G.comp ⁻¹' I.G.completeCᶜ = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_compl_iff,
        mem_empty_iff_false, iff_false, not_and, not_not]
      exact hx p
    rw [he, Set.encard_empty]
    rfl
  have : MeasurableSingletonClass I.G.toSectionData.C :=
    inferInstanceAs (MeasurableSingletonClass I.G.Cmp)
  have : MeasurableSpace.CountablySeparated I.G.toSectionData.M :=
    inferInstanceAs (MeasurableSpace.CountablySeparated I.G.Mt)
  exact leafSectionConclusion_of_flatAlong_top I.G.toSectionData I.G.isRegular_toSectionData
    I.G.measurableSet_completeC (fun b hb p hp => I.G.surj_Φ b hb p hp) hdis hae
    (h β κ' inferInstance hdis)

/-- A `U`-ergodic measure is `U`-invariant. -/
theorem map_uSL_of_ergodic (η : Measure (unitAreaLocus A))
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] (s : ℝ) :
    η.map (fun y => SL2.uSL s • y) = η :=
  (measurePreserving_horocycleFlow η s).map_eq

end StratumInputs

end Thm18
end RationalBilliards
