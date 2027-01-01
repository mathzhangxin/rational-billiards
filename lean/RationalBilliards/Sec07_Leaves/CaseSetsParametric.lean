/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.JointDisintegration

/-!
# The case sets of the stages through a parametric disintegration

A disintegration that is jointly measurable in a parameter carrying the label and the coordinate
data of a stage: the leaves are an s-finite kernel in `(λ, b)`, for an index `π (λ, ·)` that
depends on the parameter. Hence "almost every" statements are measurable in the parameter, and the
sets of labels in the three cases of Corollary 7.15 are null measurable by a Souslin argument (tex
2401–2415, 2530–2570).
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace PDis

set_option linter.unusedSectionVars false

variable {Λ X B : Type*} [MeasurableSpace Λ] [MeasurableSpace X] [MeasurableSpace B]

/-- the total weight `∫ w dM λ` -/
noncomputable def cw (M : Λ → Measure X) (w : X → ℝ≥0∞) (l : Λ) : ℝ≥0∞ := ∫⁻ x, w x ∂(M l)

lemma measurable_cw {M : Λ → Measure X} (hM : Measurable M) {w : X → ℝ≥0∞} (hw : Measurable w) :
    Measurable (cw M w) :=
  (Measure.measurable_lintegral hw).comp hM

/-- the normalized weighted measures `(cw λ)⁻¹ w M λ` -/
noncomputable def nw (M : Λ → Measure X) (w : X → ℝ≥0∞) (l : Λ) : Measure X :=
  (cw M w l)⁻¹ • (M l).withDensity w

lemma nw_apply {M : Λ → Measure X} {w : X → ℝ≥0∞} (l : Λ) {E : Set X} (hE : MeasurableSet E) :
    nw M w l E = (cw M w l)⁻¹ * ∫⁻ x, E.indicator w x ∂(M l) := by
  rw [nw, smul_apply, withDensity_apply _ hE, lintegral_indicator hE, smul_eq_mul]

lemma measurable_nw {M : Λ → Measure X} (hM : Measurable M) {w : X → ℝ≥0∞}
    (hw : Measurable w) : Measurable (nw M w) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp_rw [nw_apply _ hE]
  exact (measurable_cw hM hw).inv.mul ((Measure.measurable_lintegral (hw.indicator hE)).comp hM)

lemma nw_univ_le {M : Λ → Measure X} {w : X → ℝ≥0∞} (l : Λ) : nw M w l univ ≤ 1 := by
  rw [nw_apply l MeasurableSet.univ, indicator_univ]
  change (cw M w l)⁻¹ * cw M w l ≤ 1
  rcases eq_or_ne (cw M w l) 0 with h | h
  · simp [h]
  rcases eq_or_ne (cw M w l) ∞ with h' | h'
  · simp [h']
  rw [ENNReal.inv_mul_cancel h h']

/-- the finite kernel of normalized weighted measures -/
noncomputable def nwK {M : Λ → Measure X} (hM : Measurable M) {w : X → ℝ≥0∞}
    (hw : Measurable w) : Kernel Λ X :=
  ⟨nw M w, measurable_nw hM hw⟩

instance {M : Λ → Measure X} (hM : Measurable M) {w : X → ℝ≥0∞}
    (hw : Measurable w) : IsFiniteKernel (nwK hM hw) :=
  ⟨⟨1, ENNReal.one_lt_top, fun l => nw_univ_le l⟩⟩

variable {M : Λ → Measure X} (hM : Measurable M) {w : X → ℝ≥0∞} (hw : Measurable w)
  {π : Λ × X → B} (hπ : Measurable π)

set_option linter.unusedVariables false in
/-- the kernel of the normalized weighted graph measures `λ ↦ (π(λ, ·), id)_* nw λ` -/
noncomputable def grK (hM : Measurable M) (hw : Measurable w) (hπ : Measurable π) :
    Kernel Λ (B × X) :=
  (Kernel.deterministic id measurable_id ×ₖ nwK hM hw).map fun z => (π z, z.2)

instance : IsFiniteKernel (grK hM hw hπ) := by unfold grK; infer_instance

include hπ in
lemma measurable_gmap : Measurable fun z : Λ × X => (π z, z.2) := hπ.prodMk measurable_snd

lemma grK_apply (l : Λ) :
    grK hM hw hπ l = (nw M w l).map fun x => (π (l, x), x) := by
  rw [grK, Kernel.map_apply _ (measurable_gmap hπ), Kernel.prod_apply,
    Kernel.deterministic_apply, Measure.dirac_prod, Measure.map_map (measurable_gmap hπ)
      measurable_prodMk_left]
  rfl

section Cond

variable [StandardBorelSpace X] [Nonempty X] [MeasurableSpace.CountablyGenerated B]
  [MeasurableEq B]

/-- the conditional kernel of the graph measures (Mathlib `condKernel`) -/
noncomputable def cK : Kernel (Λ × B) X := Kernel.condKernel (grK hM hw hπ)

instance : IsMarkovKernel (cK hM hw hπ) := by unfold cK; infer_instance

instance : (grK hM hw hπ).IsCondKernel (cK hM hw hπ) := by unfold cK; infer_instance

include hπ in
lemma measurableSet_offFiber :
    MeasurableSet {z : (Λ × B) × X | π (z.1.1, z.2) ≠ z.1.2} :=
  (measurableSet_eq_fun (hπ.comp (measurable_fst.fst.prodMk measurable_snd))
    (measurable_snd.comp measurable_fst)).compl

/-- the bad parameters: the conditional measure is not carried by the fiber -/
def badSet : Set (Λ × B) := {p | cK hM hw hπ p {x | π (p.1, x) ≠ p.2} ≠ 0}

lemma measurableSet_badSet : MeasurableSet (badSet hM hw hπ) := by
  have h := Kernel.measurable_kernel_prodMk_left (κ := cK hM hw hπ)
    (measurableSet_offFiber hπ)
  exact h (measurableSet_singleton 0).compl

open Classical in
/-- **the joint leaf kernel** with parameter-dependent index: `w⁻¹` times the conditional
kernel, `0` on the bad parameters -/
noncomputable def leafK : Kernel (Λ × B) X :=
  Kernel.piecewise (measurableSet_badSet hM hw hπ) 0
    (Kernel.withDensity (cK hM hw hπ) fun _ x => (w x)⁻¹)

include hw in
lemma measurable_winv : Measurable (Function.uncurry fun (_ : Λ × B) (x : X) => (w x)⁻¹) :=
  hw.inv.comp measurable_snd

lemma isSFiniteKernel_leafK (hw0 : ∀ x, w x ≠ 0) : IsSFiniteKernel (leafK hM hw hπ) := by
  have : IsSFiniteKernel (Kernel.withDensity (cK hM hw hπ) fun _ x => (w x)⁻¹) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ x => ENNReal.inv_ne_top.2 (hw0 x)
  unfold leafK
  infer_instance

lemma leafK_apply_of_not_bad {p : Λ × B} (hp : p ∉ badSet hM hw hπ) :
    leafK hM hw hπ p = (cK hM hw hπ p).withDensity fun x => (w x)⁻¹ := by
  classical
  rw [leafK, Kernel.piecewise_apply, Kernel.withDensity_apply _ (measurable_winv hw)]
  simp only [hp, ↓reduceIte]

lemma leafK_apply_of_bad {p : Λ × B} (hp : p ∈ badSet hM hw hπ) : leafK hM hw hπ p = 0 := by
  classical
  rw [leafK, Kernel.piecewise_apply]
  simp [hp]

/-- the transverse measure at the parameter `λ` -/
noncomputable def betaJ (l : Λ) : Measure B := cw M w l • (grK hM hw hπ).fst l

/-- **The parametric disintegration**: for every parameter `λ` with `∫ w dM λ < ∞`
(`0 < w < ∞`), the leaves `b ↦ leafK (λ, b)` disintegrate `M λ` over `π (λ, ·)`. -/
theorem isFiberDisintegration_leafK (hw0 : ∀ x, w x ≠ 0) (hwt : ∀ x, w x ≠ ∞) (l : Λ)
    (hl : cw M w l ≠ ∞) :
    IsFiberDisintegration (M l) (fun x => π (l, x)) (betaJ hM hw hπ l)
      fun b => leafK hM hw hπ (l, b) := by
  have := isSFiniteKernel_leafK hM hw hπ hw0
  have hπl : Measurable fun x => π (l, x) := hπ.comp measurable_prodMk_left
  refine ⟨hπl, fun E hE => ?_, fun E hE => ?_, fun b A hA hb => ?_⟩
  · exact (Kernel.measurable_coe _ hE).comp measurable_prodMk_left
  · set c := cw M w l with hc
    have hg : Measurable fun x => (π (l, x), x) := hπl.prodMk measurable_id
    rcases eq_or_ne c 0 with hc0 | hc0
    · have hM0 : M l = 0 := by
        have h1 : ∀ᵐ x ∂(M l), w x = 0 := (lintegral_eq_zero_iff hw).1 hc0
        have h2 : ∀ᵐ x ∂(M l), False := h1.mono fun x hx => hw0 x hx
        exact Measure.measure_univ_eq_zero.1 (by simpa using ae_iff.1 h2)
      rw [hM0, betaJ, ← hc, hc0, zero_smul]
      simp
    set S : Set (B × X) := {z | π (l, z.2) ≠ z.1} with hS
    have hSm : MeasurableSet S :=
      (measurableSet_eq_fun (hπl.comp measurable_snd) measurable_fst).compl
    have hgr0 : grK hM hw hπ l S = 0 := by
      rw [grK_apply, Measure.map_apply hg hSm]
      have : (fun x => (π (l, x), x)) ⁻¹' S = ∅ := by ext x; simp [hS]
      rw [this, measure_empty]
    have hdis := Kernel.disintegrate (grK hM hw hπ) (cK hM hw hπ)
    have hgrl : grK hM hw hπ l = ((grK hM hw hπ).fst ⊗ₖ cK hM hw hπ) l := by
      rw [hdis]
    have hnb : ∀ᵐ b ∂((grK hM hw hπ).fst l), (l, b) ∉ badSet hM hw hπ := by
      rw [hgrl, Kernel.compProd_apply hSm] at hgr0
      have hmS : Measurable fun b => cK hM hw hπ (l, b) {x | (b, x) ∈ S} := by
        have := Kernel.measurable_kernel_prodMk_left (κ := cK hM hw hπ)
          (measurableSet_offFiber hπ)
        exact this.comp measurable_prodMk_left
      have h1 := (lintegral_eq_zero_iff hmS).1 hgr0
      filter_upwards [h1] with b hb hbad
      exact hbad (by simpa [hS] using hb)
    have hwinv : Measurable fun x => (w x)⁻¹ := hw.inv
    have hf : Measurable fun z : B × X => E.indicator (fun x => (w x)⁻¹) z.2 :=
      (hwinv.indicator hE).comp measurable_snd
    calc M l E = ∫⁻ x, w x * E.indicator (fun x => (w x)⁻¹) x ∂(M l) := by
          rw [← lintegral_indicator_one hE]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ E
          · simp [hx, ENNReal.mul_inv_cancel (hw0 x) (hwt x)]
          · simp [hx]
      _ = ∫⁻ x, E.indicator (fun x => (w x)⁻¹) x ∂((M l).withDensity w) := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hw (hwinv.indicator hE)]
          rfl
      _ = c * ∫⁻ x, E.indicator (fun x => (w x)⁻¹) x ∂(nw M w l) := by
          rw [nw, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel hc0 hl, one_mul]
      _ = c * ∫⁻ z, E.indicator (fun x => (w x)⁻¹) z.2 ∂(grK hM hw hπ l) := by
          rw [grK_apply, lintegral_map hf hg]
      _ = c * ∫⁻ b, ∫⁻ x, E.indicator (fun x => (w x)⁻¹) x ∂(cK hM hw hπ (l, b))
            ∂((grK hM hw hπ).fst l) := by
          rw [hgrl, Kernel.lintegral_compProd _ _ _ hf]
      _ = c * ∫⁻ b, leafK hM hw hπ (l, b) E ∂((grK hM hw hπ).fst l) := by
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [hnb] with b hb
          rw [leafK_apply_of_not_bad hM hw hπ hb, withDensity_apply _ hE,
            lintegral_indicator hE]
      _ = ∫⁻ b, leafK hM hw hπ (l, b) E ∂(betaJ hM hw hπ l) := by
          rw [betaJ, lintegral_smul_measure, smul_eq_mul]
  · by_cases hp : (l, b) ∈ badSet hM hw hπ
    · rw [leafK_apply_of_bad hM hw hπ hp]; rfl
    · rw [leafK_apply_of_not_bad hM hw hπ hp]
      refine withDensity_absolutelyContinuous _ _ ?_
      have h0 : cK hM hw hπ (l, b) {x | π (l, x) ≠ b} = 0 := by
        by_contra h; exact hp h
      refine measure_mono_null (fun x hx => ?_) h0
      intro hxb
      exact hb (hxb ▸ hx)

end Cond

section AE

include hw in
lemma eq_zero_of_cw_eq_zero (hw0 : ∀ x, w x ≠ 0) {l : Λ} (h : cw M w l = 0) : M l = 0 := by
  have h1 : ∀ᵐ x ∂(M l), w x = 0 := (lintegral_eq_zero_iff hw).1 h
  have h2 : ∀ᵐ x ∂(M l), False := h1.mono fun x hx => hw0 x hx
  exact Measure.measure_univ_eq_zero.1 (by simpa using ae_iff.1 h2)

include hw in
lemma nw_eq_zero_iff (hw0 : ∀ x, w x ≠ 0) {l : Λ} (hl : cw M w l ≠ ∞) {E : Set X} :
    nw M w l E = 0 ↔ M l E = 0 := by
  rcases eq_or_ne (cw M w l) 0 with h0 | h0
  · have hM0 := eq_zero_of_cw_eq_zero hw hw0 h0
    simp [nw, hM0]
  rw [nw, smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero,
    withDensity_apply_eq_zero' hw.aemeasurable]
  have hu : {x | w x ≠ 0} = univ := eq_univ_of_forall hw0
  rw [hu, univ_inter]
  simp [hl]

/-- **Almost-everywhere statements are measurable in the parameter**: for a measurable `G` of
`Λ × X`, the parameters with finite weighted mass at which `(λ, x) ∈ G` for `M λ`-a.e. `x`
form a measurable set. -/
theorem measurableSet_ae_param (hM : Measurable M) (hw : Measurable w) (hw0 : ∀ x, w x ≠ 0)
    {G : Set (Λ × X)} (hG : MeasurableSet G) :
    MeasurableSet {l | cw M w l ≠ ∞ ∧ ∀ᵐ x ∂(M l), (l, x) ∈ G} := by
  have h1 : MeasurableSet {l | cw M w l ≠ ∞} :=
    (measurable_cw hM hw) (measurableSet_singleton ∞).compl
  have h2 : MeasurableSet {l | nwK hM hw l (Prod.mk l ⁻¹' Gᶜ) = 0} :=
    Kernel.measurable_kernel_prodMk_left hG.compl (measurableSet_singleton 0)
  convert h1.inter h2 using 1
  ext l
  simp only [mem_ofPred_eq, mem_inter_iff]
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · change nw M w l _ = 0
    rw [nw_eq_zero_iff hw hw0 h.1]
    exact ae_iff.1 h.2
  · have h3 : nw M w l (Prod.mk l ⁻¹' Gᶜ) = 0 := h.2
    rw [nw_eq_zero_iff hw hw0 h.1] at h3
    exact ae_iff.2 h3

end AE

end PDis

namespace LabelNullMeas

variable {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
  [BorelSpace α] {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]

/-- **The Souslin transfer with almost-everywhere hypotheses**: if for `ν`-almost every `z` the
measure `f z` is finite and lies in `S` exactly when `z` is in the image `p '' M` of a
measurable set of a standard Borel space, then `S` is null measurable for `ν.map f`.  (Reduction
to `nullMeasurableSet_map_of_preimage_eq_image` by changing `f` to `0` on a measurable null set
and removing the point `0` from `S`.) -/
theorem nullMeasurableSet_map_of_ae_iff_image {f : Z → Measure α} (hf : Measurable f)
    (ν : Measure Z) [IsFiniteMeasure ν]
    {W : Type*} [MeasurableSpace W] [StandardBorelSpace W] {M : Set W} (hM : MeasurableSet M)
    {p : W → Z} (hp : Measurable p) {S : Set (Measure α)}
    (hS : ∀ᵐ z ∂ν, IsFiniteMeasure (f z) ∧ (f z ∈ S ↔ z ∈ p '' M)) :
    NullMeasurableSet S (ν.map f) := by
  classical
  set N := toMeasurable ν {z | ¬ (IsFiniteMeasure (f z) ∧ (f z ∈ S ↔ z ∈ p '' M))} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ν N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hS
  set G := Nᶜ with hG
  have hGm : MeasurableSet G := hNm.compl
  have hGp : ∀ z ∈ G, IsFiniteMeasure (f z) ∧ (f z ∈ S ↔ z ∈ p '' M) := by
    intro z hz
    by_contra h
    exact hz (subset_toMeasurable ν _ h)
  set f' : Z → Measure α := G.piecewise f fun _ => 0 with hf'
  have hf'm : Measurable f' := Measurable.piecewise hGm hf measurable_const
  have hff' : f' =ᵐ[ν] f := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with z hz
    rw [hf', piecewise_eq_of_mem _ _ _ (show z ∈ G from hz)]
  have hmap : ν.map f' = ν.map f := Measure.map_congr hff'
  have hfin' : ∀ z, IsFiniteMeasure (f' z) := fun z => by
    by_cases hz : z ∈ G
    · rw [hf', piecewise_eq_of_mem _ _ _ hz]; exact (hGp z hz).1
    · rw [hf', piecewise_eq_of_notMem _ _ _ hz]; infer_instance
  have h0 : MeasurableSet {η : Measure α | η = 0} := measurableSet_eq α 0
  set S' := S ∩ {η : Measure α | η = 0}ᶜ with hS'
  have hpre : f' ⁻¹' S' = p '' (M ∩ p ⁻¹' (G ∩ f ⁻¹' {η : Measure α | η = 0}ᶜ)) := by
    ext z
    simp only [mem_preimage, hS', mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      have hz : z ∈ G := by
        by_contra hz
        rw [hf', piecewise_eq_of_notMem _ _ _ hz] at h2
        exact h2 rfl
      rw [hf', piecewise_eq_of_mem _ _ _ hz] at h1 h2
      obtain ⟨x, hx, rfl⟩ := (hGp _ hz).2.1 h1
      exact ⟨x, ⟨hx, hz, h2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hz, h2⟩, rfl⟩
      rw [hf', piecewise_eq_of_mem _ _ _ hz]
      exact ⟨(hGp _ hz).2.2 ⟨x, hx, rfl⟩, h2⟩
  have hS'n : NullMeasurableSet S' (ν.map f') :=
    nullMeasurableSet_map_of_preimage_eq_image hf'm hfin' ν
      (hM.inter (hp (hGm.inter (hf h0.compl)))) hp hpre
  rw [hmap] at hS'n
  have e : S = S' ∪ (S ∩ {η : Measure α | η = 0}) := by
    rw [hS', ← inter_union_distrib_left, compl_union_self, inter_univ]
  rw [e]
  refine hS'n.union ?_
  by_cases h : (0 : Measure α) ∈ S
  · have : S ∩ {η : Measure α | η = 0} = {η : Measure α | η = 0} := by
      ext η; simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h' => ⟨h' ▸ h, h'⟩⟩
    rw [this]; exact h0.nullMeasurableSet
  · have : S ∩ {η : Measure α | η = 0} = ∅ := by
      ext η; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, rfl⟩; exact h h1
    rw [this]; exact nullMeasurableSet_empty

/-- **Null measurability of `R ∩ T` from a parametric description over `R`**: let `R` be null
measurable for `ν.map f`, and suppose that for `ν`-almost every `z` with `f z ∈ R` there is a
parameter of the measurable set `Λ₀` over `z`, and every such parameter lies in the measurable
set `MC` exactly when `f z ∈ T`.  Then `R ∩ T` is null measurable for `ν.map f` (`R` is
replaced by a measurable version and the transfer `nullMeasurableSet_map_of_ae_iff_image` is
applied to `Λ₀ ∩ MC` over that version). -/
theorem nullMeasurableSet_inter_of_param {f : Z → Measure α} (hf : Measurable f)
    (ν : Measure Z) [IsFiniteMeasure ν] (hfin : ∀ᵐ z ∂ν, IsFiniteMeasure (f z))
    {R T : Set (Measure α)} (hR : NullMeasurableSet R (ν.map f))
    {W : Type*} [MeasurableSpace W] [StandardBorelSpace W] {q : W → Z} (hq : Measurable q)
    {Λ₀ MC : Set W} (hΛ₀ : MeasurableSet Λ₀) (hMC : MeasurableSet MC)
    (h : ∀ᵐ z ∂ν, f z ∈ R → (∃ l ∈ Λ₀, q l = z) ∧ ∀ l ∈ Λ₀, q l = z → (l ∈ MC ↔ f z ∈ T)) :
    NullMeasurableSet (R ∩ T) (ν.map f) := by
  set R' := toMeasurable (ν.map f) R with hR'
  have hR'm : MeasurableSet R' := measurableSet_toMeasurable _ _
  have hRR : ∀ᵐ η ∂(ν.map f), (η ∈ R' ↔ η ∈ R) := by
    filter_upwards [hR.toMeasurable_ae_eq] with η hη
    exact hη
  have hRRz : ∀ᵐ z ∂ν, (f z ∈ R' ↔ f z ∈ R) := ae_of_ae_map hf.aemeasurable hRR
  refine nullMeasurableSet_map_of_ae_iff_image hf ν
    (hΛ₀.inter (hMC.inter (hq (hf hR'm)))) hq ?_
  filter_upwards [hfin, hRRz, h] with z hz hzR hzh
  refine ⟨hz, ?_⟩
  constructor
  · rintro ⟨hR1, hT⟩
    obtain ⟨⟨l, hl, hlz⟩, hall⟩ := hzh hR1
    refine ⟨l, ⟨hl, (hall l hl hlz).2 hT, ?_⟩, hlz⟩
    change f (q l) ∈ R'
    rw [hlz]; exact hzR.2 hR1
  · rintro ⟨l, ⟨hl, hlMC, hlR⟩, hlz⟩
    have hlR' : f z ∈ R' := by rw [← hlz]; exact hlR
    have hR1 := hzR.1 hlR'
    exact ⟨hR1, ((hzh hR1).2 l hl hlz).1 hlMC⟩

end LabelNullMeas
end RationalBilliards

namespace RationalBilliards
namespace Thm18
namespace CaseParam

open Dynamics Moduli Centered Units2 StratumInputs StratumInputs.CoordData

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

variable (I) in
/-- **A parametric family of coordinate data** (D): coordinate data `D λ` of the stage for each
parameter `λ` of a measurable space, with the frames `A`, `e` jointly measurable in `(λ, p)`
and the `Q` frame measurable in `λ`. -/
structure PCoord (Λ : Type*) [MeasurableSpace Λ] (dw dq : ℕ) where
  /-- the coordinate data at the parameter `λ` -/
  D : Λ → I.CoordData dw dq
  /-- joint measurability of the `W` frames -/
  measurable_A : Measurable fun x : Λ × I.G.Mt => (D x.1).A x.2
  /-- joint measurability of the scalar directions -/
  measurable_e : Measurable fun x : Λ × I.G.Mt => (D x.1).e x.2
  /-- measurability of the `Q` frames -/
  measurable_ιQ : Measurable fun l => (D l).ιQ

namespace PCoord

variable {Λ : Type*} [MeasurableSpace Λ] (P : PCoord I Λ dw dq)

lemma measurable_Z : Measurable fun x : Λ × I.G.Mt => (P.D x.1).Z x.2 := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have hy : Measurable fun x : Λ × I.G.Mt => (I.G.dev x.2).2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp (I.G.dev_cont.measurable.comp measurable_snd))
  rcases j with (u | k) | (u | k)
  · exact hy
  · exact P.measurable_A.eval_matrix
  · exact (measurable_pi_apply i).comp P.measurable_e
  · exact (P.measurable_ιQ.comp measurable_fst).eval_matrix

lemma measurable_Lm : Measurable fun x : Λ × I.G.Mt => (P.D x.1).Lm x.2 :=
  measurable_matrix_mul (measurable_matrix_inv (measurable_matrix_mul
    (measurable_matrix_transpose P.measurable_Z) P.measurable_Z))
    (measurable_matrix_transpose P.measurable_Z)

lemma measurable_Mm : Measurable fun x : Λ × I.G.Mt => (P.D x.1).Mm x.2 :=
  measurable_const.sub (measurable_matrix_mul P.measurable_Z P.measurable_Lm)

/-- the larger-coset index, jointly in the parameter and the center -/
noncomputable def qcP (x : Λ × I.G.Mt) : I.G.Cmp × (Fin I.G.V.dV → ℝ) := (P.D x.1).qc x.2

lemma measurable_qcP : Measurable P.qcP :=
  (I.G.measurable_comp.comp measurable_snd).prodMk
    (CoordData.measurable_mulVec_gen P.measurable_Mm
      (measurable_fst.comp (I.G.dev_cont.measurable.comp measurable_snd)))

/-- the coordinates (7.3), jointly in the parameter, the center and the point -/
noncomputable def FP (z : (Λ × I.G.Mt) × I.G.Mt) : Ew dw × Tq dq := (P.D z.1.1).F (z.1.2, z.2)

lemma measurable_FP : Measurable P.FP := by
  have h1 : Measurable fun z : (Λ × I.G.Mt) × I.G.Mt => (I.G.dev z.2).1 - (I.G.dev z.1.2).1 :=
    (measurable_fst.comp (I.G.dev_cont.measurable.comp measurable_snd)).sub
      (measurable_fst.comp (I.G.dev_cont.measurable.comp measurable_fst.snd))
  exact (continuous_convL dw dq).measurable.comp
    (CoordData.measurable_mulVec_gen (P.measurable_Lm.comp measurable_fst) h1)

end PCoord

section Joint

variable [MeasurableSpace.CountablyGenerated I.G.Cmp] {Λ : Type*} [MeasurableSpace Λ]
  (P : PCoord I Λ dw dq) (I7 : Sec7Inputs I.G) {L : Λ → Measure (unitAreaLocus A)}
  (hL : Measurable L)

open Classical in
/-- **the joint larger-coset leaves** of the counting lifts `lift (L λ)` over the indices
`qc` of the coordinate data `D λ` (the parametric disintegration `PDis.leafK`, weight `wJ`);
`0` if the marked cover is empty -/
noncomputable def lK : Kernel (Λ × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) I.G.Mt :=
  if h : Nonempty I.G.Mt then
    haveI := h
    haveI := I7.standardBorel
    haveI := measurableEq_index I7
    PDis.leafK ((CanonData.measurable_lift I7).comp hL) (CanonData.measurable_wJ I7)
      P.measurable_qcP
  else 0

lemma isSFiniteKernel_lK : IsSFiniteKernel (lK P I7 hL) := by
  unfold lK
  split_ifs
  · have := I7.standardBorel
    have := measurableEq_index I7
    exact PDis.isSFiniteKernel_leafK _ _ _ (CanonData.wJ_ne_zero I7)
  · infer_instance

open Classical in
/-- the transverse measure of `lK` at a parameter -/
noncomputable def betaP (l : Λ) : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ)) :=
  if h : Nonempty I.G.Mt then
    haveI := h
    haveI := I7.standardBorel
    haveI := measurableEq_index I7
    PDis.betaJ ((CanonData.measurable_lift I7).comp hL) (CanonData.measurable_wJ I7)
      P.measurable_qcP l
  else 0

/-- **`lK` disintegrates the counting lift of every finite label `L λ` over the larger cosets of
the coordinate data `D λ`**, for every parameter `λ`. -/
theorem isFiberDisintegration_lK (l : Λ) [IsFiniteMeasure (L l)] :
    IsFiberDisintegration (I.G.lift (L l)) (P.D l).qc (betaP P I7 hL l)
      fun b => lK P I7 hL (l, b) := by
  by_cases h : Nonempty I.G.Mt
  · have := I7.standardBorel
    have := measurableEq_index I7
    have hfin : PDis.cw (fun l => I.G.lift (L l)) (CanonData.wJ I I7) l ≠ ∞ :=
      ne_top_of_le_ne_top (measure_ne_top (L l) univ) (CanonData.lintegral_wJ_le I7 (L l))
    have := PDis.isFiberDisintegration_leafK ((CanonData.measurable_lift I7).comp hL)
      (CanonData.measurable_wJ I7) P.measurable_qcP (CanonData.wJ_ne_zero I7)
      (CanonData.wJ_ne_top I7) l hfin
    simp only [lK, betaP, h, ↓reduceDIte]
    exact this
  · have he : IsEmpty I.G.Mt := not_nonempty_iff.1 h
    refine ⟨(P.D l).measurable_qc, fun E _ => ?_, fun E _ => by simp [Subsingleton.elim E ∅],
      fun b E _ _ => ?_⟩
    · simp only [lK, h, ↓reduceDIte]
      simp
    · simp [Subsingleton.elim ((P.D l).qc ⁻¹' E) ∅]

/-- **the joint leaf through `p` in the coordinates (7.3) of `D λ` at `p`** -/
noncomputable def thetaP (x : Λ × I.G.Mt) : Measure (Ew dw × Tq dq) :=
  (lK P I7 hL (x.1, P.qcP x)).map fun p' => P.FP (x, p')

lemma thetaP_eq (x : Λ × I.G.Mt) :
    thetaP P I7 hL x = CaseMeas.θk (P.D x.1) (fun b => lK P I7 hL (x.1, b)) x.2 := rfl

lemma measurable_thetaP : Measurable (thetaP P I7 hL) := by
  have := isSFiniteKernel_lK P I7 hL
  have hg : Measurable fun x : Λ × I.G.Mt => (x.1, P.qcP x) :=
    measurable_fst.prodMk P.measurable_qcP
  set κ' := Kernel.comap (lK P I7 hL) _ hg
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have h : ∀ x, thetaP P I7 hL x E = κ' x (Prod.mk x ⁻¹' (P.FP ⁻¹' E)) := fun x => by
    have hm : Measurable fun p' => P.FP (x, p') := P.measurable_FP.comp measurable_prodMk_left
    rw [thetaP, Measure.map_apply hm hE]; rfl
  simp_rw [h]
  exact Kernel.measurable_kernel_prodMk_left (P.measurable_FP hE)

/-- **the joint centered measure** (before discarding): the measure on `W⁺/W ≅ ℝ ⊕ Q` of the
joint leaf, normalized on the unit ball (as `CoordData.ζ₀`) -/
noncomputable def zetaP (x : Λ × I.G.Mt) : Measure (Tq dq) :=
  normalize (quotMeas (volume : Measure (Ew dw)) (thetaP P I7 hL x))

lemma measurable_zetaP : Measurable (zetaP P I7 hL) :=
  measurable_normalize.comp ((Measure.measurable_map _ measurable_snd).comp
    (CoordData.measurable_withDensity_family (measurable_thetaP P I7 hL)
      ((measurable_bump _).comp measurable_fst)))

open Classical in
/-- **the joint centered measure**, replaced by the point mass at `0` where it is not finite on
balls -/
noncomputable def zetaPF (x : Λ × I.G.Mt) : Measure (Tq dq) :=
  if ∀ n : ℕ, zetaP P I7 hL x (Metric.closedBall 0 n) < ∞ then zetaP P I7 hL x
  else Measure.dirac 0

lemma measurableSet_finBalls : MeasurableSet {x | ∀ n : ℕ,
    zetaP P I7 hL x (Metric.closedBall (0 : Tq dq) n) < ∞} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun n => measurableSet_lt
    ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp
      (measurable_zetaP P I7 hL)) measurable_const

lemma measurable_zetaPF : Measurable (zetaPF P I7 hL) := by
  classical
  have e : zetaPF P I7 hL = (piecewise {x | ∀ n : ℕ,
      zetaP P I7 hL x (Metric.closedBall (0 : Tq dq) n) < ∞} (zetaP P I7 hL)
      fun _ => Measure.dirac 0) := by
    funext x; simp only [zetaPF, piecewise, mem_ofPred_eq]
  rw [e]
  exact Measurable.piecewise (measurableSet_finBalls P I7 hL) (measurable_zetaP P I7 hL)
    measurable_const

lemma isFiniteMeasureOnCompacts_zetaPF (x : Λ × I.G.Mt) :
    IsFiniteMeasureOnCompacts (zetaPF P I7 hL x) := by
  classical
  by_cases hx : ∀ n : ℕ, zetaP P I7 hL x (Metric.closedBall 0 n) < ∞
  · simp only [zetaPF, hx, implies_true, ↓reduceIte]
    refine ⟨fun K hK => ?_⟩
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hn))).trans_lt (hx n)
  · simp only [zetaPF, hx, ↓reduceIte]
    infer_instance

end Joint

section Scale

variable {G T : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [NormedAddCommGroup T]
  [MeasurableSpace T]

lemma quotMeas_smul (μG : Measure G) (θ : Measure (G × T)) (r : ℝ≥0∞) :
    quotMeas μG (r • θ) = r • quotMeas μG θ := by
  rw [quotMeas, withDensity_smul_measure, Measure.map_smul _ measurable_snd.aemeasurable,
    ← quotMeas]

/-- normalization absorbs a positive finite factor up to a positive finite factor -/
lemma normalize_smul (ν : Measure T) {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrt : r ≠ ∞) :
    ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ∞ ∧ Centered.normalize (r • ν) = a • Centered.normalize ν := by
  classical
  set c := ν (Metric.closedBall (0 : T) 1) with hc
  have hrc : (r • ν) (Metric.closedBall (0 : T) 1) = r * c := by rw [smul_apply, smul_eq_mul]
  by_cases h : c ≠ 0 ∧ c ≠ ∞
  · have h' : r * c ≠ 0 ∧ r * c ≠ ∞ := ⟨mul_ne_zero hr0 h.1, ENNReal.mul_ne_top hrt h.2⟩
    refine ⟨1, one_ne_zero, ENNReal.one_ne_top, ?_⟩
    simp only [Centered.normalize, hrc, ← hc, h', h, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, smul_smul]
    congr 1
    rw [ENNReal.mul_inv (Or.inl hr0) (Or.inl hrt), mul_comm r⁻¹, mul_assoc,
      ENNReal.inv_mul_cancel hr0 hrt, mul_one, one_mul]
  · have h' : ¬ (r * c ≠ 0 ∧ r * c ≠ ∞) := by
      rintro ⟨h1, h2⟩
      refine h ⟨right_ne_zero_of_mul h1, ?_⟩
      intro hct; rw [hct, ENNReal.mul_top hr0] at h2; exact h2 rfl
    refine ⟨r, hr0, hrt, ?_⟩
    simp only [Centered.normalize, hrc, ← hc, h', h, ↓reduceIte]

end Scale

section Case

variable [MeasurableSpace.CountablyGenerated I.G.Cmp] {Λ : Type*} [MeasurableSpace Λ]
  (P : PCoord I Λ dw dq) (I7 : Sec7Inputs I.G) {L : Λ → Measure (unitAreaLocus A)}
  (hL : Measurable L)

/-- **the joint centered measures and the centered measures of `D λ` are in the same units** at
almost every center, for a finite label at which almost every center is good -/
theorem ae_sameUnits_zetaPF (l : Λ) [IsFiniteMeasure (L l)]
    (hg : ∀ᵐ p ∂(I.G.lift (L l)), (P.D l).Good (L l) p) :
    ∀ᵐ p ∂(I.G.lift (L l)), SameUnits ((P.D l).zetaU (L l) p) (zetaPF P I7 hL (l, p)) := by
  filter_upwards [(P.D l).ae_zetaU_eq (L l) hg,
    CaseMeas.ae_θk_eq_smul_θc I7 (L l) (P.D l) (isFiberDisintegration_lK P I7 hL l), hg]
    with p hz ⟨r, hr0, hrt, hθ⟩ hgp
  have hfin := fun n => (P.D l).ζ₀_fin_of_good (L l) hgp n
  obtain ⟨a, ha0, hat, ha⟩ := normalize_smul
    (quotMeas (volume : Measure (Ew dw)) ((P.D l).θc (L l) p)) hr0 hrt
  have hzP : zetaP P I7 hL (l, p) = a • (P.D l).ζ₀ (L l) p := by
    rw [zetaP, thetaP_eq, hθ, quotMeas_smul, ha]; rfl
  have hfinP : ∀ n : ℕ, zetaP P I7 hL (l, p) (Metric.closedBall 0 n) < ∞ := fun n => by
    rw [hzP, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hat) (hfin n)
  have hzPF : zetaPF P I7 hL (l, p) = zetaP P I7 hL (l, p) := by
    simp only [zetaPF, hfinP, implies_true, ↓reduceIte]
  rw [hz, hzPF, hzP]
  refine ⟨1, one_ne_zero, a, ha0, hat, ?_⟩
  have e : (dilS (Q := Fin dq → ℝ) 1 : Tq dq → Tq dq) = id := funext fun z => by
    rw [dilS_apply, one_mul]; rfl
  rw [e, Measure.map_id]
  rfl

/-- **the discrete case read through the joint centered measures** -/
def CaseDiscP (l : Λ) : Prop :=
  ∀ᵐ p ∂(I.G.lift (L l)), I.G.comp p ∈ I.G.completeC →
    I.DiscC (fun p => zetaPF P I7 hL (l, p)) p

/-- **the mixed case read through the joint centered measures** -/
def CaseMixP (l : Λ) : Prop :=
  ∀ᵐ p ∂(I.G.lift (L l)), I.G.comp p ∈ I.G.completeC →
    I.MixC (fun p => zetaPF P I7 hL (l, p)) p

/-- **The discrete case of the coordinate data `D λ` is the joint discrete case** (no choice of
disintegration), at a finite label at which almost every center is good. -/
theorem caseAt_disc_iff_P (l : Λ) [IsFiniteMeasure (L l)]
    (hg : ∀ᵐ p ∂(I.G.lift (L l)), (P.D l).Good (L l) p) :
    I.CaseAt (I.DiscC ((P.D l).zetaU (L l))) (L l) ↔ CaseDiscP P I7 hL l := by
  have hs := ae_sameUnits_zetaPF P I7 hL l hg
  constructor
  · intro h
    filter_upwards [h, hs] with p hp hsp hc
    exact hsp.disc (hp hc)
  · intro h
    filter_upwards [h, hs] with p hp hsp hc
    exact hsp.symm.disc (hp hc)

/-- **The mixed case of the coordinate data `D λ` is the joint mixed case.** -/
theorem caseAt_mix_iff_P (l : Λ) [IsFiniteMeasure (L l)]
    (hg : ∀ᵐ p ∂(I.G.lift (L l)), (P.D l).Good (L l) p) :
    I.CaseAt (I.MixC ((P.D l).zetaU (L l))) (L l) ↔ CaseMixP P I7 hL l := by
  have hs := ae_sameUnits_zetaPF P I7 hL l hg
  constructor
  · intro h
    filter_upwards [h, hs] with p hp hsp hc
    exact hsp.mix (hp hc)
  · intro h
    filter_upwards [h, hs] with p hp hsp hc
    exact hsp.symm.mix (hp hc)

/-- **The joint discrete case is measurable in the parameter** (on the parameters with finite
weighted mass, in particular at finite labels). -/
theorem measurableSet_caseDiscP :
    MeasurableSet {l | PDis.cw (fun l => I.G.lift (L l)) (CanonData.wJ I I7) l ≠ ∞ ∧
      CaseDiscP P I7 hL l} := by
  have hR := (LabelMeas.measurable_rayStab_translations (measurable_zetaPF P I7 hL)
    (isFiniteMeasureOnCompacts_zetaPF P I7 hL)).2.1
  have hG : MeasurableSet {x : Λ × I.G.Mt | x.2 ∈ I.G.comp ⁻¹' I.G.completeC →
      lineal (LabelMeas.rayStab (ℝ × (Fin dq → ℝ)) (zetaPF P I7 hL x)) = ⊥} := by
    simp only [imp_iff_not_or]
    exact (((I.G.measurable_comp I.G.measurableSet_completeC).preimage measurable_snd).compl).union
      hR
  exact PDis.measurableSet_ae_param ((CanonData.measurable_lift I7).comp hL)
    (CanonData.measurable_wJ I7) (CanonData.wJ_ne_zero I7) hG

/-- **The joint mixed case is measurable in the parameter.** -/
theorem measurableSet_caseMixP :
    MeasurableSet {l | PDis.cw (fun l => I.G.lift (L l)) (CanonData.wJ I I7) l ≠ ∞ ∧
      CaseMixP P I7 hL l} := by
  have hR := (LabelMeas.measurable_rayStab_translations (measurable_zetaPF P I7 hL)
    (isFiniteMeasureOnCompacts_zetaPF P I7 hL)).2.2.2
  have hG : MeasurableSet {x : Λ × I.G.Mt | x.2 ∈ I.G.comp ⁻¹' I.G.completeC →
      ∃ q : Fin dq → ℝ, q ≠ 0 ∧
        lineal (LabelMeas.rayStab (ℝ × (Fin dq → ℝ)) (zetaPF P I7 hL x)) =
          Submodule.span ℝ {((1 : ℝ), q)}} := by
    simp only [imp_iff_not_or]
    exact (((I.G.measurable_comp I.G.measurableSet_completeC).preimage measurable_snd).compl).union
      hR
  exact PDis.measurableSet_ae_param ((CanonData.measurable_lift I7).comp hL)
    (CanonData.measurable_wJ I7) (CanonData.wJ_ne_zero I7) hG

end Case

section Reduction

variable [PolishSpace (unitAreaLocus A)] [MeasurableSpace.CountablyGenerated I.G.Cmp]
  (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
  (hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z))
  {Λ : Type*} [MeasurableSpace Λ] [StandardBorelSpace Λ] {q : Λ → unitAreaLocus A}
  (hq : Measurable q) {Λ₀ : Set Λ} (hΛ₀ : MeasurableSet Λ₀)

/-- the finite labels have finite weighted mass -/
lemma cw_ne_top (L : Λ → Measure (unitAreaLocus A)) (l : Λ) [IsFiniteMeasure (L l)] :
    PDis.cw (fun l => I.G.lift (L l)) (CanonData.wJ I I7) l ≠ ∞ :=
  ne_top_of_le_ne_top (measure_ne_top (L l) univ) (CanonData.lintegral_wJ_le I7 (L l))

include I7 hlab hprob hq hΛ₀

/-- the generic reduction: a parametric family whose case at every parameter over a label of
`R` is the label's case `T` -/
private theorem nm_of_family {dw dq : ℕ} (P : PCoord I Λ dw dq) (isMix : Bool)
    {R T : Set (Measure (unitAreaLocus A))} (hR : NullMeasurableSet R (ν.map lab))
    (hfam : ∀ᵐ z ∂ν, lab z ∈ R → (∃ l ∈ Λ₀, q l = z) ∧ ∀ l ∈ Λ₀, q l = z →
      (∀ᵐ p ∂(I.G.lift (lab z)), (P.D l).Good (lab z) p) ∧
      ((if isMix then I.CaseAt (I.MixC ((P.D l).zetaU (lab z))) (lab z)
        else I.CaseAt (I.DiscC ((P.D l).zetaU (lab z))) (lab z)) ↔ lab z ∈ T)) :
    NullMeasurableSet (R ∩ T) (ν.map lab) := by
  have hL : Measurable (lab ∘ q) := hlab.comp hq
  set MC : Set Λ := {l | PDis.cw (fun l => I.G.lift ((lab ∘ q) l)) (CanonData.wJ I I7) l ≠ ∞ ∧
    (if isMix then CaseMixP P I7 hL l else CaseDiscP P I7 hL l)} with hMCdef
  have hMC : MeasurableSet MC := by
    cases isMix
    · exact measurableSet_caseDiscP P I7 hL
    · exact measurableSet_caseMixP P I7 hL
  refine LabelNullMeas.nullMeasurableSet_inter_of_param hlab ν hprob hR hq hΛ₀ hMC ?_
  filter_upwards [hprob, hfam] with z hz hzf hzR
  obtain ⟨hex, hall⟩ := hzf hzR
  refine ⟨hex, fun l hl hlz => ?_⟩
  subst hlz
  obtain ⟨hg, hiff⟩ := hall l hl rfl
  have : IsFiniteMeasure ((lab ∘ q) l) := hz
  rw [← hiff]
  simp only [hMCdef, mem_ofPred_eq, cw_ne_top I7 (lab ∘ q) l, ne_eq, not_false_eq_true,
    true_and]
  cases isMix
  · exact (caseAt_disc_iff_P P I7 hL l hg).symm
  · exact (caseAt_mix_iff_P P I7 hL l hg).symm

/-- **`hCF` of `hcase_disc_pos_of_choiceFree` from a parametric family of coordinate data.**
The null measurability of the choice-free discrete case set of the positive stage `ℓ` follows
from: the null measurability of the dimension set (`hLs`, proved:
`nullMeasurableSet_finrank_eq_lab`) and of the section set (`hSec`, proved:
`SecCaseMeas.nullMeasurableSet_secAt_gWpos`), and a measurable family of coordinate data
`P` over a standard Borel parameter space with a measurable map `q` to the points, such that
for `ν`-a.e. `z` whose label has `dim S = s` and satisfies the section hypothesis there is a
parameter of `Λ₀` over `z`, and at every such parameter almost every center is good and the
discrete case of `P.D λ` is the discrete case of every coordinate data of the paper (`hfam`).
Everything measure-theoretic is proved here: the joint disintegration, the joint measurability
of the case in the parameter, the Souslin transfer. -/
theorem hCF_disc_pos_of_family {s ℓ : ℕ} (P : PCoord I Λ (s + ℓ) (I.G.V.r - s))
    (hLs : NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s} (ν.map lab))
    (hSec : NullMeasurableSet {η | I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η}
      (ν.map lab))
    (hfam : ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s →
      I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab z)) (lab z) →
      (∃ l ∈ Λ₀, q l = z) ∧ ∀ l ∈ Λ₀, q l = z →
        (∀ᵐ p ∂(I.G.lift (lab z)), (P.D l).Good (lab z) p) ∧
        (I.CaseAt (I.DiscC ((P.D l).zetaU (lab z))) (lab z) ↔
          ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ (lab z) D →
            I.CaseAt (I.DiscC (D.zetaU (lab z))) (lab z))) :
    NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s ∧
      (I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.DiscC (D.zetaU η)) η)}
      (ν.map lab) := by
  have h := nm_of_family I7 hlab hprob hq hΛ₀ P false (hLs.inter hSec)
    (T := {η | ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.DiscC (D.zetaU η)) η})
    (by
      filter_upwards [hfam] with z hz hzR
      exact hz hzR.1 hzR.2)
  have e : {η | Module.finrank ℝ (I.relStab η) = s ∧
      (I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.DiscC (D.zetaU η)) η)} =
      ({η | Module.finrank ℝ (I.relStab η) = s} ∩
        {η | I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η}ᶜ) ∪
      (({η | Module.finrank ℝ (I.relStab η) = s} ∩
        {η | I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η}) ∩
        {η | ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.DiscC (D.zetaU η)) η}) := by
    ext η
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  rw [e]
  exact (hLs.inter hSec.compl).union h

/-- **`hCF` of `hcase_mix_pos_of_choiceFree` from a parametric family of coordinate data** (as
`hCF_disc_pos_of_family`, mixed case). -/
theorem hCF_mix_pos_of_family {s ℓ : ℕ} (P : PCoord I Λ (s + ℓ) (I.G.V.r - s))
    (hLs : NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s} (ν.map lab))
    (hSec : NullMeasurableSet {η | I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η}
      (ν.map lab))
    (hfam : ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s →
      I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab z)) (lab z) →
      (∃ l ∈ Λ₀, q l = z) ∧ ∀ l ∈ Λ₀, q l = z →
        (∀ᵐ p ∂(I.G.lift (lab z)), (P.D l).Good (lab z) p) ∧
        (I.CaseAt (I.MixC ((P.D l).zetaU (lab z))) (lab z) ↔
          ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ (lab z) D →
            I.CaseAt (I.MixC (D.zetaU (lab z))) (lab z))) :
    NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s ∧
      (I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.MixC (D.zetaU η)) η)}
      (ν.map lab) := by
  have h := nm_of_family I7 hlab hprob hq hΛ₀ P true (hLs.inter hSec)
    (T := {η | ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.MixC (D.zetaU η)) η})
    (by
      filter_upwards [hfam] with z hz hzR
      exact hz hzR.1 hzR.2)
  have e : {η | Module.finrank ℝ (I.relStab η) = s ∧
      (I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.MixC (D.zetaU η)) η)} =
      ({η | Module.finrank ℝ (I.relStab η) = s} ∩
        {η | I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η}ᶜ) ∪
      (({η | Module.finrank ℝ (I.relStab η) = s} ∩
        {η | I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η}) ∩
        {η | ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.MixC (D.zetaU η)) η}) := by
    ext η
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  rw [e]
  exact (hLs.inter hSec.compl).union h

/-- **`hCF` of `hcase_neg_of_choiceFree` from a parametric family of coordinate data** (as
`hCF_disc_pos_of_family`, negative stage `k`; no dimension condition). -/
theorem hCF_neg_of_family {k : ℕ} (P : PCoord I Λ (I.dwn k) 0)
    (hSec : NullMeasurableSet {η | I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η}
      (ν.map lab))
    (hfam : ∀ᵐ z ∂ν, I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k (lab z)) (lab z) →
      (∃ l ∈ Λ₀, q l = z) ∧ ∀ l ∈ Λ₀, q l = z →
        (∀ᵐ p ∂(I.G.lift (lab z)), (P.D l).Good (lab z) p) ∧
        (I.CaseAt (I.DiscC ((P.D l).zetaU (lab z))) (lab z) ↔
          ∀ D, I.NegData FI Kc Γm Γp Fl k (lab z) D →
            I.CaseAt (I.DiscC (D.zetaU (lab z))) (lab z))) :
    NullMeasurableSet {η | I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η →
      ∀ D, I.NegData FI Kc Γm Γp Fl k η D → I.CaseAt (I.DiscC (D.zetaU η)) η} (ν.map lab) := by
  have h := nm_of_family I7 hlab hprob hq hΛ₀ P false hSec
    (T := {η | ∀ D, I.NegData FI Kc Γm Γp Fl k η D → I.CaseAt (I.DiscC (D.zetaU η)) η}) hfam
  have e : {η | I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η →
      ∀ D, I.NegData FI Kc Γm Γp Fl k η D → I.CaseAt (I.DiscC (D.zetaU η)) η} =
      {η | I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η}ᶜ ∪
      ({η | I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η} ∩
        {η | ∀ D, I.NegData FI Kc Γm Γp Fl k η D → I.CaseAt (I.DiscC (D.zetaU η)) η}) := by
    ext η
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  rw [e]
  exact hSec.compl.union h

end Reduction

end CaseParam
end Thm18
end RationalBilliards
