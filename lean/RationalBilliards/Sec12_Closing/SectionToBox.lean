/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.CriterionFromSections
import RationalBilliards.Sec07_Leaves.LeafMeasures

/-!
# From the leafwise section conclusion to the box disintegration

The induction of Section 12.1 gives the leafwise form: "the conditional measure at fixed `y` is
flat volume on `{Ω(x, y) = 1}`". Section 12.2 needs the disintegration on a product box:
`LeafSectionConclusion.disintegrates`. The labels and their backward translates are carried by the
orbit closure (`ae_label_bwd_carried`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace SectionToBox

open BackwardMoments Theorem18Top Dynamics

/-- **The geometric objects of Section 7 on the marked cover** (data; their properties are the
fields of `SectionData.IsRegular`).

* `M`, `pr`: "for disintegration, a connected marked covering with globally defined period rows,
  for example a universal cover" (Section 7), with the covering projection to the finite cover
  `X` (the stratum; see the README's modelling choices).
* `lift`: the counting lift of measures, "Measures are lifted by counting sheets".
* `dev`, `Ω`: the developed rows `(x, y) ∈ V × V`, `V = ℝ^d`, and the area pairing ("Unit area
  means `Ω(x, y) = 1`").
* `C`, `comp`: the component index: "Recall that a *component* is a connected component of a fiber
  of the second row" (Section 7.1); "label a component by the first chart meeting it … the
  component index is Borel" (Section 7.3).  For a single label `η` the base `b` of Section 7.3,
  `b = (y, η, component index)`, is the component (the label is fixed, and the second row is
  constant on a component).
* `complete`, `Φ`: the complete components and, for each, the map
  `Φ_b : ℝ^{d-1} ≅ y^⊥ → component` of Lemma 7.2 ("an injective local homeomorphism
  `Φ : y^⊥ → {fiber of the second row through p}` … whose developed rows are exactly `(x + w, y)`,
  and whose image is the component of `p`"); `y^⊥` is identified with `ℝ^{d-1}` by a linear
  isomorphism, which changes Lebesgue measure only by a constant factor.
* `flow j`: the lift of `a_{-j}` to the marked cover ("Paths in the group lift by continuation",
  Section 2.4), and `τ j`: its action on components (Lemma 7.7: diagonal transport "takes
  complete components to complete components"). -/
structure SectionData (X : Type*) [MeasurableSpace X] (d : ℕ) where
  /-- The marked cover. -/
  M : Type
  [instM : MeasurableSpace M]
  /-- The covering projection. -/
  pr : M → X
  /-- The counting lift of measures. -/
  lift : Measure X → Measure M
  /-- The developed rows `(x, y)`. -/
  dev : M → PeriodSpace d
  /-- The area pairing `Ω`. -/
  Ω : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ
  /-- The component indices. -/
  C : Type
  [instC : MeasurableSpace C]
  /-- The component of a point. -/
  comp : M → C
  /-- The complete components. -/
  complete : Set C
  /-- The parametrization of a complete component by its section `y^⊥ ≅ ℝ^{d-1}`. -/
  Φ : C → (Fin (d - 1) → ℝ) → M
  /-- The lifted diagonal flow `a_{-j}`. -/
  flow : ℕ → M → M
  /-- The action of the lifted diagonal flow on components. -/
  τ : ℕ → C ≃ᵐ C

attribute [instance] SectionData.instM SectionData.instC

namespace SectionData

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (S : SectionData X d)

/-- **Flat volume on the section of the component `b`**: the image of Lebesgue measure on
`y^⊥ ≅ ℝ^{d-1}` under `Φ_b`, i.e. (for a complete component) Lebesgue measure on the whole
section `{x' : Ω(x', y) = 1}` in the developed first row, up to a constant factor. -/
noncomputable def flatVol (b : S.C) : Measure S.M :=
  (volume : Measure (Fin (d - 1) → ℝ)).map (S.Φ b)

variable [MulAction SL(2, ℝ) X]

/-- **The properties of the objects of Section 7** (inputs).  Classification: (D) definition of
the objects, (G) flat geometry on the marked cover. -/
structure IsRegular : Prop where
  /-- (D) the covering projection is measurable. -/
  measurable_pr : Measurable S.pr
  /-- (D) "the component index is Borel, by countable unions over chains" (Section 7.3). -/
  measurable_comp : Measurable S.comp
  /-- (G) Lemma 7.2: "the evaluation map `(p, w) ↦ Φ_p(w)` on it is Borel". -/
  measurable_Φ : ∀ b, Measurable (S.Φ b)
  /-- (G) Lemma 7.2: the image of `Φ_b` is the component `b` ("whose image is the component of
  `p`"; "The set of points with this property is a Borel union of entire components"). -/
  comp_Φ : ∀ b ∈ S.complete, ∀ w, S.comp (S.Φ b w) = b
  /-- (G) Lemma 7.2: "an injective local homeomorphism". -/
  injective_Φ : ∀ b ∈ S.complete, Function.Injective (S.Φ b)
  /-- (G) Lemma 7.2, the chart description of the section: "whose developed rows are exactly
  `(x + w, y)`", `w ∈ y^⊥`, with `Ω(x, y) = 1`; `y^⊥ ≅ ℝ^{d-1}` by an injective linear map into
  the `Ω`-annihilator of `y`.  (Specification of `Φ`; not used in the proofs of this file.) -/
  dev_Φ : ∀ b ∈ S.complete, ∃ (x y : Fin d → ℝ) (ι : (Fin (d - 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)),
    Function.Injective ι ∧ S.Ω x y = 1 ∧ (∀ w, S.Ω (ι w) y = 0) ∧
      ∀ w, S.dev (S.Φ b w) = (x + ι w, y)
  /-- (D) the lifted flow is measurable. -/
  measurable_flow : ∀ j, Measurable (S.flow j)
  /-- (D) `flow j` lifts `a_{-j}`: "Paths in the group lift by continuation".  (Specification;
  not used in the proofs of this file.) -/
  pr_flow : ∀ (j : ℕ) (z : S.M), S.pr (S.flow j z) = SL2.aSL (-(j : ℝ)) • S.pr z
  /-- (G) "Diagonal transport acts invertibly and linearly on the developed rows" (proof of
  Lemma 7.7).  (Specification; not used in the proofs of this file.) -/
  dev_flow : ∀ (j : ℕ) (z : S.M),
    S.dev (S.flow j z) = prodMatTwoRealAct (Fin d → ℝ) (SL2.aSL (-(j : ℝ))).val (S.dev z)
  /-- (G) the counting lift commutes with the lifted flow: the counting lift of
  `bwd ρ j = (a_{-j})_* ρ` is the image of the counting lift of `ρ` (sheets are counted with the
  same multiplicity along the lifted paths). -/
  lift_bwd : ∀ (ρ : Measure X) (j : ℕ), S.lift (bwd ρ (j : ℝ)) = (S.lift ρ).map (S.flow j)
  /-- (G) the lifted flow maps components to components (Lemma 7.7: diagonal transport "takes
  complete components to complete components"; it maps fibers of the second row to fibers). -/
  comp_flow : ∀ (j : ℕ) (z : S.M), S.comp (S.flow j z) = S.τ j (S.comp z)
  complete_τ : ∀ (j : ℕ), ∀ b ∈ S.complete, S.τ j b ∈ S.complete
  /-- (G) transport of flat volume: "`a_{-j}` maps the section at `y` onto the section at `e^{j} y`
  and flat volume onto a constant multiple of flat volume" (it acts linearly on the developed rows;
  Lemma 7.11: "The first row receives the common factor `e^{j}`"). -/
  flat_transport : ∀ (j : ℕ), ∀ b ∈ S.complete, ∃ D : ℝ≥0∞,
    (S.flatVol b).map (S.flow j) = D • S.flatVol (S.τ j b)

end SectionData

open SectionData

/-- **The leafwise section conclusion** (the final conclusion `Neg 0 η` of Section 12.1: "the final
plane of first rows is all of `V`, and the conditional measure at fixed `y` is flat volume on
`{Ω(x, y) = 1}`"), for one label `η`.  The counting lift `m` of `η` disintegrates over the
component map, `m = ∫ m_b dβ(b)` (formula (7.1), `IsFiberDisintegration`); for almost every `b`
the component `b` is complete and the leaf measure `m_b` is a constant multiple of flat volume on
its whole section (Section 7.4: "*Flat volume* along a subspace means that, given the coset in
the complete component, the restriction of the leaf measure is proportional to Lebesgue measure on
that whole coset"; at the last negative stage the subspace is `y^⊥`, so the coset is the whole
component).

Remarks.  The data constant on components (projected flags, positive lifts) "can be included in
`b` without changing the conditional measures" (Section 7.3), so the base is the component.  By
Lemma 7.2 almost every point is complete, so the leaves of incomplete components vanish
almost surely and can be dropped from `β`; this is why `b ∈ S.complete` is required almost
surely. -/
def LeafSectionConclusion {X : Type*} [MeasurableSpace X] {d : ℕ} (S : SectionData X d)
    (η : Measure X) : Prop :=
  ∃ (β : Measure S.C) (κ : S.C → Measure S.M) (c : S.C → ℝ≥0∞),
    IsFiberDisintegration (S.lift η) S.comp β κ ∧
      ∀ᵐ b ∂β, b ∈ S.complete ∧ κ b = c b • S.flatVol b

/-- **A lifted sheet `W̃` of the product box `B`** (inputs, Section 12.2: "Statements in a
particular box use the unique marked lift of that box", Section 7.4). -/
structure IsBoxLift {X : Type*} [MeasurableSpace X] {d : ℕ} (S : SectionData X d)
    (B : ProductBox X) (Wt : Set S.M) : Prop where
  /-- (D) the lifted box is measurable. -/
  measurableSet : MeasurableSet Wt
  /-- (D) the lifted box lies over the box. -/
  pr_mem : ∀ z ∈ Wt, S.pr z ∈ B.W
  /-- (G) "The counting lift restricts there to the given local measure" (tex 4998–4999): on one
  sheet over the box, the counting lift is the measure itself.  Asked only for the measures carried
  by the image of the covering projection (the orbit closure `M`; the measures of the paper live
  there).  Asked for every measure (Dirac masses off `M` included) it would give `B.W ⊆ M`, and
  with `isOpen_W` that `M` is the whole unit-area locus. -/
  lift_restrict : ∀ ρ : Measure X, (∀ᵐ x ∂ρ, x ∈ range S.pr) →
    ((S.lift ρ).restrict Wt).map S.pr = ρ.restrict B.W
  /-- (G) Lemma 7.2, as used in Section 12.2: "in a lifted chart the whole connected slice at a
  fixed `y` lies in one complete component whenever it meets the conull set". -/
  slice : ∀ z ∈ Wt, S.comp z ∈ S.complete → ∀ z' ∈ Wt, B.yc (S.pr z') = B.yc (S.pr z) →
    S.comp z' = S.comp z
  /-- (G) the radial Jacobian: if the lifted slice at `y` lies in the complete component `b`,
  then flat volume on the section of `b`, restricted to the lifted box and projected, is a
  constant multiple of the normalized section volume `L_y` ("Write `dL_y(p)` for normalized
  section volume.  Its density in `p` is proportional to `Ω(p, y)^{-dim V}`, by the radial
  Jacobian"; the component lies in the fiber of the second row `y`, so it meets the lifted box
  exactly in that slice). -/
  flat_slice : ∀ b ∈ S.complete, ∀ y ∈ B.I, (∀ z ∈ Wt, B.yc (S.pr z) = y → S.comp z = b) →
    ∃ D : ℝ≥0∞, ((S.flatVol b).restrict Wt).map S.pr = D • B.L y

/-! ### Transport -/

section Transport

variable {X : Type*} [MeasurableSpace X] [MulAction SL(2, ℝ) X] {d : ℕ} {S : SectionData X d}

/-- **Transport of the leafwise section conclusion** to the backward translates: if the counting
lift of `η` has flat leaf measures on complete components, so has the counting lift of
`bwd η j = (a_{-j})_* η`.  Proof: push the disintegration by the lifted flow and reindex by its
action on components (Lemma 7.7, "for a Borel isomorphism taking the measure to a new measure and
the partition bijectively to a new partition … diagonal transport at integer times, retaining
the original label"); flat volume goes to a multiple of flat volume (`flat_transport`). -/
theorem LeafSectionConclusion.transport (hS : S.IsRegular) {η : Measure X}
    (h : LeafSectionConclusion S η) (j : ℕ) :
    LeafSectionConclusion S (BackwardMoments.bwd η (j : ℝ)) := by
  obtain ⟨β, κ, c, hdis, hflat⟩ := h
  choose! D hD using hS.flat_transport j
  set τ := S.τ j with hτ
  set φ := S.flow j with hφ
  have hφm : Measurable φ := hS.measurable_flow j
  refine ⟨β.map τ, fun b => (κ (τ.symm b)).map φ, fun b => c (τ.symm b) * D (τ.symm b),
    ⟨hdis.measurable_proj, fun E hE => ?_, fun E hE => ?_, fun b A hA hb => ?_⟩, ?_⟩
  · simp_rw [Measure.map_apply hφm hE]
    exact (hdis.measurable_leaf _ (hφm hE)).comp τ.symm.measurable
  · have hm : Measurable fun b => ((κ (τ.symm b)).map φ) E := by
      simp_rw [Measure.map_apply hφm hE]
      exact (hdis.measurable_leaf _ (hφm hE)).comp τ.symm.measurable
    rw [hS.lift_bwd, Measure.map_apply hφm hE, hdis.measure_eq _ (hφm hE),
      lintegral_map hm τ.measurable]
    refine lintegral_congr fun b => ?_
    rw [Measure.map_apply hφm hE, MeasurableEquiv.symm_apply_apply]
  · have hpre : φ ⁻¹' (S.comp ⁻¹' A) = S.comp ⁻¹' (τ ⁻¹' A) := by
      ext z
      simp only [mem_preimage, hφ, hτ, hS.comp_flow]
    rw [Measure.map_apply hφm (hS.measurable_comp hA), hpre]
    refine hdis.fiber _ _ (τ.measurable hA) ?_
    simpa [mem_preimage] using hb
  · rw [τ.measurableEmbedding.ae_map_iff]
    filter_upwards [hflat] with b hb
    obtain ⟨hbc, hbκ⟩ := hb
    refine ⟨hS.complete_τ j b hbc, ?_⟩
    simp only [MeasurableEquiv.symm_apply_apply]
    rw [hbκ, Measure.map_smul _ hφm.aemeasurable, hD b hbc, smul_smul]

end Transport

/-! ### Restriction to the box -/

section Box

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [MulAction SL(2, ℝ) X]
  {B : ProductBox X} {μ : Measure X}

/-- On a section with `y ∈ I`, a function of the second row is constant: `∫ φ(yc) dL_y = φ(y)`
(the section volume is a probability measure carried by the slice at `y`). -/
lemma lintegral_L_comp_yc (hB : B.IsRegular μ) {y : B.T} (hy : y ∈ B.I) {φ : B.T → ℝ≥0∞}
    (hφ : Measurable φ) : ∫⁻ x, φ (B.yc x) ∂(B.L y) = φ y := by
  have h1 := hB.lintegral_L (hφ.comp hB.measurable_yc) y
  simp only [Function.comp_apply] at h1
  rw [h1]
  calc ∫⁻ p in B.O, (B.dens p y : ℝ≥0∞) * φ (B.yc (B.Z p y)) ∂B.vol
      = ∫⁻ p in B.O, (B.dens p y : ℝ≥0∞) * φ y ∂B.vol :=
        setLIntegral_congr_fun hB.measurableSet_O fun p hp => by
          rw [(hB.mapsTo y hy p hp).2]
    _ = φ y := by
      rw [lintegral_mul_const _ (hB.measurable_dens_left y).coe_nnreal_ennreal,
        hB.dens_normalized y hy, one_mul]

/-- **Mixtures of section volumes disintegrate on the box** (measure theory): if `ρ|_W` is a
mixture `∫ ν_b dβ(b)` of measures each of which is, for almost every `b`, a multiple of a
section volume `L_y` with `y ∈ I`, then the conditional measures of `ρ` on the box are the
`L_y`.  Proof: both sides of `Disintegrates` are mixtures over `β`, and for each `b` with
`ν_b = e • L_y` they agree, since `∫ F(yc) dL_y = F(y)` for `F(y') = ∫ g dL_{y'}`. -/
theorem _root_.RationalBilliards.Theorem18Top.ProductBox.IsRegular.disintegrates_of_restrict_eq_bind
    (hB : B.IsRegular μ) {ρ : Measure X} {Ξ : Type*} [MeasurableSpace Ξ] {β : Measure Ξ}
    {ν : Ξ → Measure X} (hν : Measurable ν) (hρ : ρ.restrict B.W = β.bind ν)
    (hae : ∀ᵐ b ∂β, ∃ y ∈ B.I, ∃ e : ℝ≥0∞, ν b = e • B.L y) : B.Disintegrates ρ := by
  intro g hg
  have hF : Measurable fun y => ∫⁻ x, g x ∂(B.L y) := hB.measurable_lintegral_L hg
  rw [ProductBox.marg, lintegral_map hF hB.measurable_yc, hρ,
    Measure.lintegral_bind hν.aemeasurable hg.aemeasurable,
    Measure.lintegral_bind hν.aemeasurable (f := fun x => ∫⁻ x', g x' ∂(B.L (B.yc x)))
      (hF.comp hB.measurable_yc).aemeasurable]
  refine lintegral_congr_ae (hae.mono fun b hb => ?_)
  obtain ⟨y, hy, e, hbe⟩ := hb
  simp only
  rw [hbe, lintegral_smul_measure, lintegral_smul_measure, lintegral_L_comp_yc hB hy hF]

variable {d : ℕ} {S : SectionData X d} {Wt : Set S.M}

/-- The restriction of a mixture to a measurable set is the mixture of the restrictions. -/
private lemma restrict_bind {Ξ Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Y]
    {β : Measure Ξ} {κ : Ξ → Measure Y} (hκ : Measurable κ) {T : Set Y} (hT : MeasurableSet T) :
    (β.bind κ).restrict T = β.bind fun b => (κ b).restrict T := by
  have hκT : Measurable fun b => (κ b).restrict T :=
    Measure.measurable_of_measurable_coe _ fun E hE => by
      simp_rw [Measure.restrict_apply hE]
      exact Measure.measurable_coe (hE.inter hT) |>.comp hκ
  ext E hE
  rw [Measure.restrict_apply hE, Measure.bind_apply (hE.inter hT) hκ.aemeasurable,
    Measure.bind_apply hE hκT.aemeasurable]
  simp_rw [Measure.restrict_apply hE]

/-- The geometric lemma behind the restriction: flat volume on a complete component, restricted
to the lifted box and projected, is a multiple of some section volume `L_y`, `y ∈ I`: either the
component meets the lifted box, then in the whole slice of some `y` (`slice`) and the radial
Jacobian applies (`flat_slice`), or it does not, and the restriction vanishes (`comp_Φ`). -/
lemma IsBoxLift.exists_flatVol_eq (hS : S.IsRegular) (hB : B.IsRegular μ)
    (hW : IsBoxLift S B Wt) {b : S.C} (hb : b ∈ S.complete) :
    ∃ y ∈ B.I, ∃ D : ℝ≥0∞, ((S.flatVol b).restrict Wt).map S.pr = D • B.L y := by
  by_cases hmeet : ∃ z ∈ Wt, S.comp z = b
  · obtain ⟨z, hz, hzb⟩ := hmeet
    have hy : B.yc (S.pr z) ∈ B.I := hB.yc_mem _ (hW.pr_mem z hz)
    refine ⟨_, hy, hW.flat_slice b hb _ hy fun z' hz' hz'y => ?_⟩
    rw [← hzb]
    exact hW.slice z hz (hzb ▸ hb) z' hz' hz'y
  · push Not at hmeet
    obtain ⟨y, hy⟩ := hB.nonempty_I₀
    refine ⟨y, hB.closure_I₀_subset (subset_closure hy), 0, ?_⟩
    have h0 : S.flatVol b Wt = 0 := by
      rw [SectionData.flatVol, Measure.map_apply (hS.measurable_Φ b) hW.measurableSet]
      have : S.Φ b ⁻¹' Wt = ∅ := by
        ext w
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro hw
        exact hmeet _ hw (hS.comp_Φ b hb w)
      rw [this, measure_empty]
    rw [Measure.restrict_eq_zero.2 h0, Measure.map_zero, zero_smul]

/-- **The leafwise section conclusion restricts to the box** (Section 12.2: "on any regular
product box their first-row conditional measures are the normalized flat volumes on the entire
local sections"): if the counting lift of `ρ` has flat leaf measures on complete components, then
the conditional measures of `ρ` on the box are the section volumes `L_y`.  Proof:
`ρ|_W = pr_*(m|_{W̃}) = ∫ pr_*(m_b|_{W̃}) dβ(b)`, and almost every `pr_*(m_b|_{W̃})` is
`c_b • pr_*(flat_b|_{W̃})`, a multiple of some `L_y` (`exists_flatVol_eq`); then
`disintegrates_of_restrict_eq_bind`. -/
theorem LeafSectionConclusion.disintegrates [OpensMeasurableSpace X] (hS : S.IsRegular)
    (hB : B.IsRegular μ) (hW : IsBoxLift S B Wt) {ρ : Measure X}
    (hρ : ∀ᵐ x ∂ρ, x ∈ range S.pr) (h : LeafSectionConclusion S ρ) : B.Disintegrates ρ := by
  obtain ⟨β, κ, c, hdis, hflat⟩ := h
  have hκ : Measurable κ := hdis.measurable_kappa
  have hm : S.lift ρ = β.bind κ := Measure.ext fun E hE => by
    rw [hdis.measure_eq E hE, Measure.bind_apply hE hκ.aemeasurable]
  have hν : Measurable fun b => ((κ b).restrict Wt).map S.pr := by
    have hκT : Measurable fun b => (κ b).restrict Wt :=
      Measure.measurable_of_measurable_coe _ fun E hE => by
        simp_rw [Measure.restrict_apply hE]
        exact Measure.measurable_coe (hE.inter hW.measurableSet) |>.comp hκ
    exact (Measure.measurable_map _ hS.measurable_pr).comp hκT
  refine hB.disintegrates_of_restrict_eq_bind (β := β) hν ?_ ?_
  · rw [← hW.lift_restrict ρ hρ, hm, restrict_bind hκ hW.measurableSet,
      Measure.map_bind ?_ hS.measurable_pr.aemeasurable]
    exact (Measure.measurable_of_measurable_coe _ fun E hE => by
      simp_rw [Measure.restrict_apply hE]
      exact Measure.measurable_coe (hE.inter hW.measurableSet) |>.comp hκ).aemeasurable
  · filter_upwards [hflat] with b hb
    obtain ⟨hbc, hbκ⟩ := hb
    obtain ⟨y, hy, D, hD⟩ := hW.exists_flatVol_eq hS hB hbc
    refine ⟨y, hy, c b * D, ?_⟩
    rw [hbκ, Measure.restrict_smul, Measure.map_smul _ hS.measurable_pr.aemeasurable, hD,
      smul_smul]

/-- **Leafwise section conclusion ⇒ box section conclusion at every backward time**: transport
(`LeafSectionConclusion.transport`) followed by restriction to the box
(`LeafSectionConclusion.disintegrates`).  This is the hypothesis `hsection` of
`backward_moment_criterion_of_sections`, per label. -/
theorem LeafSectionConclusion.disintegrates_bwd [OpensMeasurableSpace X] (hS : S.IsRegular)
    (hB : B.IsRegular μ) (hW : IsBoxLift S B Wt) {η : Measure X}
    (hη : ∀ j : ℕ, ∀ᵐ x ∂(BackwardMoments.bwd η (j : ℝ)), x ∈ range S.pr)
    (h : LeafSectionConclusion S η) : ∀ j : ℕ, B.Disintegrates (BackwardMoments.bwd η (j : ℝ)) :=
  fun j => (h.transport hS j).disintegrates hS hB hW (hη j)

end Box

/-! ### Theorem 1.10 from the leafwise section conclusion -/

section Main

open Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **The labels and their backward translates are carried by the orbit closure** (tex 990–992,
1308): if `ν` is carried by `M = closure (SL(2, ℝ) • x₀)`, then for `ν`-almost every `z` every
backward translate of the label of `z` is carried by `M`. -/
theorem ae_label_bwd_carried
    (x₀ : unitAreaLocus A) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hlabm : Measurable lab)
    (hlab : ∀ᵐ z ∂ν, IsLabel (lab z) z) :
    ∀ᵐ z ∂ν, ∀ j : ℕ, ∀ᵐ x ∂(BackwardMoments.bwd (lab z) (j : ℝ)),
      x ∈ closure (MulAction.orbit SL(2, ℝ) x₀) := by
  set M := closure (MulAction.orbit SL(2, ℝ) x₀) with hM
  have hMm : MeasurableSet M := isClosed_closure.measurableSet
  have hbind : ν = ν.bind lab := Theorem18Top.eq_bind_of_ae_generic ν hU lab hlabm
    (hlab.mono fun _ h => ⟨h.1, h.2.2⟩)
  have h0 : ∫⁻ z, lab z Mᶜ ∂ν = 0 := by
    rw [← Measure.bind_apply hMm.compl hlabm.aemeasurable, ← hbind]
    exact hνM
  have h1 := (lintegral_eq_zero_iff ((Measure.measurable_coe hMm.compl).comp hlabm)).1 h0
  filter_upwards [h1] with z hz j
  rw [ae_iff]
  change BackwardMoments.bwd (lab z) (j : ℝ) Mᶜ = 0
  rw [BackwardMoments.bwd, Measure.map_apply (measurable_smul_unit _) hMm.compl]
  have hsub : (fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y) ⁻¹' Mᶜ ⊆ Mᶜ :=
    fun x hx hxM => hx (BackwardMoments.smul_mem_orbitClosure x₀ _ x hxM)
  exact measure_mono_null hsub hz

end Main

end SectionToBox
end RationalBilliards
