/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.F77_FromSectionVolume
import RationalBilliards.Sec07_Leaves.GoodCenters
import RationalBilliards.Sec07_Leaves.MixedLineOnStratum
import RationalBilliards.Sec07_Leaves.L717_CompactFrames

/-!
# The slicing identity (7.8) and the global lift `P_L` of (7.10)

Paper, §7.4–7.5 (tex 2662–2800): (7.7) `eq:Theta` (2687), (7.8) `eq:recenter` (2697),
(7.10) `eq:PL` (2768).

**1. Measure theory (proved, abstract).**
* `nested_disint` — nested disintegrations: if the coarse index is a.e. a measurable function of
  the fine one, a.e. coarse leaf is disintegrated by the fine leaves ("Slicing first at `h` and
  then at `(t, z)` gives precisely the previous cosets", tex 2686).
* `ae_leaf_eq_fibMeas`, `ae_leaf_eq_map_fibMeas` — uniqueness of the time slices of the product
  structure (7.7): any disintegration over the time `h` (in particular the larger-coset leaves,
  carried by single time slices) is a.e. a positive finite multiple of `δ_h ⊗ σ_h ⊗ du`, where
  `σ_h` are the slices of `Θ`.  Only rectangles are tested, so no σ-finiteness of the individual
  slices `sliceK` is needed.
* `quotMeas_affine` — the quotient measure on `W⁺/W` of an affine image of `σ ⊗ du`.
* `measure_image_of_fiberwise(')` — (7.10) assembled from fiber identities.

**2. The stratum.**
* `FrameConst`, `qc_PsiN`, `mem_range_PsiN_of_qc`, `F_PsiN_affine`, `recB_injective`,
  `recQ_injective` — the coordinates `a_h H_{tv+z+Mu} Z₀` map each time slice onto one larger
  coset, and the coordinates (7.3) at a point of the slice are an affine function of `(t, z, u)`
  with invertible blocks (the content of (7.8) within a slice).
* **`sliceLink0_of_frames`, `sliceLink0_lcOf`** — `MixedLine714.SliceLink0` derived.
* `Zs_eq_of_qcP`, `PsiN_eq_of_qcP` — the canonical coordinates are independent of the centre.
* `PLglob`, `qcP_PLglob`, `PLglob_eq_chartConj`, `PLglob_aSL` — the global lift `P_L`.
* **`PLm0_of_fibers`, `PLm_of_fibers`** — (7.10), first formula, derived for `P_L = PLglob`.
-/

open MeasureTheory Filter Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace SlicePL

section Nested

variable {X B B' : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace B']

/-- a leaf of a fiber disintegration is carried by its fiber -/
lemma ae_fiber {m : Measure X} {π : X → B'} {β : Measure B'} {κ : B' → Measure X}
    [MeasurableSingletonClass B'] (h : IsFiberDisintegration m π β κ) (b : B') :
    ∀ᵐ x ∂(κ b), π x = b := by
  have h0 := h.fiber b {b}ᶜ (measurableSet_singleton b).compl (by simp)
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h0
  simpa using hx

/-- integral of a function of the label against a leaf -/
lemma lintegral_comp_mul {m : Measure X} {π : X → B'} {β : Measure B'} {κ : B' → Measure X}
    [MeasurableSingletonClass B'] (h : IsFiberDisintegration m π β κ) (F : B' → ℝ≥0∞)
    {v : X → ℝ≥0∞} (hv : Measurable v) (b : B') :
    ∫⁻ x, F (π x) * v x ∂(κ b) = F b * ∫⁻ x, v x ∂(κ b) := by
  rw [← lintegral_const_mul _ hv]
  exact lintegral_congr_ae ((ae_fiber h b).mono fun x hx => by simp only [hx])

/-- **Nested disintegrations** ("Slicing first at `h` and then at `(t, z)` gives precisely the
previous cosets", tex 2686: the leaves of a coarser partition are disintegrated by the leaves of a
finer one).  Let `(β, κ)` and `(β', κ')` be fiber disintegrations of the same measure `m` over
`π` and `π'`, where `π` is almost everywhere a measurable function `f` of `π'` (the `π`-fibers
are unions of `π'`-fibers).  Then for almost every `b`, the leaf `κ b` is disintegrated over `π'`
by the leaves `κ'` of the finer disintegration, with some transverse measure `ν`.  The weight `w`
(positive, finite, integrable) exists for σ-finite `m`.  Proof: the candidate
`ν_b = π'_* ((c' ∘ π')⁻¹ w κ_b)`, `c' = ∫ w dκ'`, gives a second family with the same weighted
set integrals over all `π`-saturated sets; uniqueness on a countable generating π-system. -/
theorem nested_disint [MeasurableSpace.CountablyGenerated X] [MeasurableSingletonClass B']
    {m : Measure X} {π : X → B} {π' : X → B'} {β : Measure B} {κ : B → Measure X}
    {β' : Measure B'} {κ' : B' → Measure X}
    (h : IsFiberDisintegration m π β κ) (h' : IsFiberDisintegration m π' β' κ')
    {f : B' → B} (hf : Measurable f) (hfac : ∀ᵐ x ∂m, π x = f (π' x))
    {w : X → ℝ≥0∞} (hw : Measurable w) (hw0 : ∀ x, w x ≠ 0) (hwtop : ∀ x, w x ≠ ∞)
    (hwm : ∫⁻ x, w x ∂m ≠ ∞) :
    ∀ᵐ b ∂β, ∃ ν : Measure B', IsFiberDisintegration (κ b) π' ν κ' := by
  set c' : B' → ℝ≥0∞ := fun y => ∫⁻ x, w x ∂(κ' y) with hc'
  have hc'm : Measurable c' := (Measure.measurable_lintegral hw).comp h'.measurable_kappa
  set dens : X → ℝ≥0∞ := fun x => (c' (π' x))⁻¹ * w x with hdens
  have hdm : Measurable dens := (hc'm.comp h'.measurable_proj).inv.mul hw
  set ν : B → Measure B' := fun b => ((κ b).withDensity dens).map π' with hν
  set κt : B → Measure X := fun b => (ν b).bind κ' with hκt
  -- the weighted set integrals of the candidate leaves
  have hκtw : ∀ b E, MeasurableSet E → ∫⁻ x in E, w x ∂(κt b) =
      ∫⁻ x, dens x * ∫⁻ y in E, w y ∂(κ' (π' x)) ∂(κ b) := fun b E hE => by
    have hg : Measurable fun z => ∫⁻ y in E, w y ∂(κ' z) := by
      simp_rw [← lintegral_indicator hE]
      exact (Measure.measurable_lintegral (hw.indicator hE)).comp h'.measurable_kappa
    simp only [hκt, hν]
    rw [← lintegral_indicator hE, Measure.lintegral_bind h'.measurable_kappa.aemeasurable
      (hw.indicator hE).aemeasurable]
    simp_rw [lintegral_indicator hE]
    rw [lintegral_map hg h'.measurable_proj,
      lintegral_withDensity_eq_lintegral_mul _ hdm
        (g := fun a => ∫⁻ y in E, w y ∂(κ' (π' a))) (hg.comp h'.measurable_proj)]
    rfl
  have hint : ∫⁻ y, c' y ∂β' = ∫⁻ x, w x ∂m := (h'.lintegral_eq hw).symm
  have hc'top : ∀ᵐ y ∂β', c' y ≠ ∞ :=
    (ae_lt_top hc'm (hint ▸ hwm)).mono fun y hy => hy.ne
  -- the key identity: equal weighted set integrals over all `π`-saturated sets
  have key : ∀ E, MeasurableSet E → ∀ A, MeasurableSet A →
      ∫⁻ b in A, ∫⁻ x in E, w x ∂(κt b) ∂β = ∫⁻ b in A, ∫⁻ x in E, w x ∂(κ b) ∂β := by
    intro E hE A hA
    set gE : B' → ℝ≥0∞ := fun z => ∫⁻ y in E, w y ∂(κ' z) with hgE
    have hg : Measurable gE := by
      simp_rw [hgE, ← lintegral_indicator hE]
      exact (Measure.measurable_lintegral (hw.indicator hE)).comp h'.measurable_kappa
    set G : X → ℝ≥0∞ := fun x => dens x * gE (π' x) with hG
    have hGm : Measurable G := hdm.mul (hg.comp h'.measurable_proj)
    have hset : ∀ S : Set X, (S ∩ π ⁻¹' A : Set X) =ᵐ[m] (S ∩ π' ⁻¹' (f ⁻¹' A) : Set X) :=
      fun S => hfac.mono fun x hx => by
        show (x ∈ S ∩ π ⁻¹' A) ↔ (x ∈ S ∩ π' ⁻¹' (f ⁻¹' A))
        simp only [mem_inter_iff, mem_preimage, hx]
    have e1 : ∫⁻ b in A, ∫⁻ x in E, w x ∂(κt b) ∂β = ∫⁻ x in univ ∩ π ⁻¹' A, G x ∂m := by
      rw [h.setLIntegral_eq hGm MeasurableSet.univ hA]
      refine lintegral_congr fun b => ?_
      rw [hκtw b E hE, Measure.restrict_univ]
    have e2 : ∫⁻ x in univ ∩ π' ⁻¹' (f ⁻¹' A), G x ∂m =
        ∫⁻ y in f ⁻¹' A, gE y ∂β' := by
      rw [h'.setLIntegral_eq hGm MeasurableSet.univ (hf hA)]
      refine setLIntegral_congr_fun_ae (hf hA) (hc'top.mono fun y hy _ => ?_)
      rw [Measure.restrict_univ]
      have : ∫⁻ x, G x ∂(κ' y) = ((c' y)⁻¹ * gE y) * c' y := by
        rw [← lintegral_comp_mul h' (fun z => (c' z)⁻¹ * gE z) hw y]
        refine lintegral_congr fun x => ?_
        simp only [hG, hdens]
        ring
      rw [this]
      by_cases h0 : c' y = 0
      · have : gE y = 0 := le_antisymm (h0 ▸ setLIntegral_le_lintegral E (fun x => w x)) zero_le
        rw [this, h0]; simp
      · rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 hy, one_mul]
    rw [e1, setLIntegral_congr (hset univ), e2, ← h'.setLIntegral_eq hw hE (hf hA),
      ← setLIntegral_congr (hset E), h.setLIntegral_eq hw hE hA]
  -- uniqueness on a countable generating π-system
  set 𝒞 := Centered.finInter (MeasurableSpace.countableGeneratingSet X) with h𝒞
  have h𝒞m : ∀ S ∈ 𝒞, MeasurableSet S := fun S hS => Centered.measurableSet_of_mem_finInter
    (fun F hF => MeasurableSpace.measurableSet_countableGeneratingSet hF) hS
  have h𝒞c : 𝒞.Countable :=
    Centered.countable_finInter MeasurableSpace.countable_countableGeneratingSet
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom 𝒞 := by
    apply le_antisymm
    · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := X)]
      exact MeasurableSpace.generateFrom_mono (Centered.subset_finInter _)
    · exact MeasurableSpace.generateFrom_le h𝒞m
  have huniv : univ ∈ 𝒞 := ⟨∅, by simp⟩
  have hu : ∀ E, MeasurableSet E →
      ∀ᵐ b ∂β, ∫⁻ x in E, w x ∂(κ b) = ∫⁻ x in E, w x ∂(κt b) := by
    intro E hE
    have hm1 : Measurable fun b => ∫⁻ x in E, w x ∂(κ b) := by
      simp_rw [← lintegral_indicator hE]
      exact (Measure.measurable_lintegral (hw.indicator hE)).comp h.measurable_kappa
    have hm2 : Measurable fun b => ∫⁻ x in E, w x ∂(κt b) := by
      simp_rw [hκtw _ E hE]
      have hg : Measurable fun z => ∫⁻ y in E, w y ∂(κ' z) := by
        simp_rw [← lintegral_indicator hE]
        exact (Measure.measurable_lintegral (hw.indicator hE)).comp h'.measurable_kappa
      exact (Measure.measurable_lintegral (hdm.mul (hg.comp h'.measurable_proj))).comp
        h.measurable_kappa
    have hfin : ∫⁻ b, ∫⁻ x in E, w x ∂(κ b) ∂β ≠ ∞ := by
      refine ne_top_of_le_ne_top hwm ?_
      rw [h.lintegral_eq hw]
      exact lintegral_mono fun b => setLIntegral_le_lintegral E _
    refine (withDensity_eq_iff hm1.aemeasurable hm2.aemeasurable hfin).1 ?_
    ext A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA, key E hE A hA]
  have hall : ∀ᵐ b ∂β, ∀ E ∈ 𝒞, ∫⁻ x in E, w x ∂(κ b) = ∫⁻ x in E, w x ∂(κt b) :=
    (ae_ball_iff h𝒞c).2 fun E hE => hu E (h𝒞m E hE)
  have hctop : ∀ᵐ b ∂β, ∫⁻ x, w x ∂(κ b) ≠ ∞ := by
    have hm : Measurable fun b => ∫⁻ x, w x ∂(κ b) :=
      (Measure.measurable_lintegral hw).comp h.measurable_kappa
    have : ∫⁻ b, ∫⁻ x, w x ∂(κ b) ∂β ≠ ∞ := by rw [← h.lintegral_eq hw]; exact hwm
    exact (ae_lt_top hm this).mono fun b hb => hb.ne
  have hwinv : ∀ μ' : Measure X, (μ'.withDensity w).withDensity (fun x => (w x)⁻¹) = μ' := by
    intro μ'
    have hinv : (fun x => (w x)⁻¹) = w⁻¹ := rfl
    rw [hinv, ← withDensity_mul _ hw hw.inv]
    have : (w * w⁻¹) = 1 := funext fun x => by
      simp [ENNReal.mul_inv_cancel (hw0 x) (hwtop x)]
    rw [this, withDensity_one]
  filter_upwards [hall, hctop] with b hb hbt
  have hfinb : IsFiniteMeasure ((κ b).withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hbt.lt_top⟩
  have heq : (κ b).withDensity w = (κt b).withDensity w := by
    refine ext_of_generate_finite 𝒞 hgen (Centered.isPiSystem_finInter _) (fun S hS => ?_) ?_
    · rw [withDensity_apply _ (h𝒞m S hS), withDensity_apply _ (h𝒞m S hS)]
      exact hb S hS
    · rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ]
      exact hb univ huniv
  have hκb : κ b = κt b := by rw [← hwinv (κ b), heq, hwinv]
  refine ⟨ν b, ⟨h'.measurable_proj, h'.measurable_leaf, fun E hE => ?_, h'.fiber⟩⟩
  rw [hκb]
  exact Measure.bind_apply hE h'.measurable_kappa.aemeasurable

end Nested

section Rect

/-- the product σ-algebra is generated by rectangles of generating families -/
lemma prod_eq_generateFrom {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {C : Set (Set α)} {D : Set (Set β)} (hC : mα = MeasurableSpace.generateFrom C)
    (hD : mβ = MeasurableSpace.generateFrom D) (hCs : IsCountablySpanning C)
    (hDs : IsCountablySpanning D) :
    (Prod.instMeasurableSpace : MeasurableSpace (α × β)) =
      MeasurableSpace.generateFrom (image2 (· ×ˢ ·) C D) := by
  subst hC; subst hD
  exact generateFrom_prod_eq hCs hDs

/-- the countable generating π-system of a countably generated space -/
noncomputable def gen (α : Type*) [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] : Set (Set α) :=
  Centered.finInter (MeasurableSpace.countableGeneratingSet α)

lemma measurableSet_of_mem_gen {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] {S : Set α} (hS : S ∈ gen α) :
    MeasurableSet S :=
  Centered.measurableSet_of_mem_finInter (𝒞 := MeasurableSpace.countableGeneratingSet α)
    (fun _ hF => MeasurableSpace.measurableSet_countableGeneratingSet hF) hS

lemma countable_gen (α : Type*) [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] :
    (gen α).Countable :=
  Centered.countable_finInter MeasurableSpace.countable_countableGeneratingSet

lemma univ_mem_gen (α : Type*) [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] :
    univ ∈ gen α := ⟨∅, by simp⟩

lemma eq_generateFrom_gen (α : Type*) [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] :
    ‹MeasurableSpace α› = MeasurableSpace.generateFrom (gen α) := by
  apply le_antisymm
  · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := α)]
    exact MeasurableSpace.generateFrom_mono
      (Centered.subset_finInter (MeasurableSpace.countableGeneratingSet α))
  · exact MeasurableSpace.generateFrom_le fun _ => measurableSet_of_mem_gen

lemma isCountablySpanning_of_univ {α : Type*} {C : Set (Set α)} (h : univ ∈ C) :
    IsCountablySpanning C :=
  ⟨fun _ => univ, fun _ => h, iUnion_const _⟩

/-- the rectangles `(A × B) × C` with sides in the generating π-systems -/
noncomputable def rect3 (α β γ : Type*) [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace.CountablyGenerated α] [MeasurableSpace.CountablyGenerated β]
    [MeasurableSpace.CountablyGenerated γ] :
    Set (Set ((α × β) × γ)) :=
  image2 (· ×ˢ ·) (image2 (· ×ˢ ·) (gen α) (gen β)) (gen γ)

section MR
variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- measurable rectangles `(A × B) × C` -/
def MRect (T : Set ((α × β) × γ)) : Prop :=
  ∃ A B C, MeasurableSet A ∧ MeasurableSet B ∧ MeasurableSet C ∧ T = (A ×ˢ B) ×ˢ C

lemma MRect.inter {T T' : Set ((α × β) × γ)} (h : MRect T) (h' : MRect T') : MRect (T ∩ T') := by
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := h
  obtain ⟨A', B', C', hA', hB', hC', rfl⟩ := h'
  exact ⟨A ∩ A', B ∩ B', C ∩ C', hA.inter hA', hB.inter hB', hC.inter hC',
    by rw [prod_inter_prod, prod_inter_prod]⟩

lemma MRect.measurableSet {T : Set ((α × β) × γ)} (h : MRect T) : MeasurableSet T := by
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := h
  exact (hA.prod hB).prod hC

end MR

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace.CountablyGenerated α] [MeasurableSpace.CountablyGenerated β]
  [MeasurableSpace.CountablyGenerated γ]

lemma rect3_generate :
    (inferInstance : MeasurableSpace ((α × β) × γ)) =
      MeasurableSpace.generateFrom (rect3 α β γ) := by
  have h1 : (Prod.instMeasurableSpace : MeasurableSpace (α × β)) =
      MeasurableSpace.generateFrom (image2 (· ×ˢ ·) (gen α) (gen β)) :=
    prod_eq_generateFrom (eq_generateFrom_gen α) (eq_generateFrom_gen β)
      (isCountablySpanning_of_univ (univ_mem_gen α))
      (isCountablySpanning_of_univ (univ_mem_gen β))
  exact prod_eq_generateFrom h1 (eq_generateFrom_gen γ)
    (isCountablySpanning_of_univ ⟨univ, univ_mem_gen α, univ, univ_mem_gen β, univ_prod_univ⟩)
    (isCountablySpanning_of_univ (univ_mem_gen γ))

lemma isPiSystem_rect3 : IsPiSystem (rect3 α β γ) :=
  (IsPiSystem.prod (Centered.isPiSystem_finInter _) (Centered.isPiSystem_finInter _)).prod
    (Centered.isPiSystem_finInter _)

lemma countable_rect3 : (rect3 α β γ).Countable :=
  ((countable_gen α).image2 (countable_gen β) _).image2 (countable_gen γ) _

lemma univ_mem_rect3 : (univ : Set ((α × β) × γ)) ∈ rect3 α β γ :=
  ⟨univ, ⟨univ, univ_mem_gen α, univ, univ_mem_gen β, univ_prod_univ⟩, univ, univ_mem_gen γ,
    univ_prod_univ⟩

lemma mRect_of_mem_rect3 {T : Set ((α × β) × γ)} (h : T ∈ rect3 α β γ) : MRect T := by
  obtain ⟨_, ⟨A, hA, B, hB, rfl⟩, C, hC, rfl⟩ := h
  exact ⟨A, B, C, measurableSet_of_mem_gen hA, measurableSet_of_mem_gen hB,
    measurableSet_of_mem_gen hC, rfl⟩

end Rect

section SliceUnique

variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]

/-- the measure `δ_h ⊗ σ ⊗ λ` on `(ℝ × S) × U` -/
noncomputable def fibMeas (h : ℝ) (σ : Measure S) (lamU : Measure U) : Measure ((ℝ × S) × U) :=
  (σ.prod lamU).map fun z => ((h, z.1), z.2)

lemma measurable_fibMk (h : ℝ) : Measurable fun z : S × U => ((h, z.1), z.2) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

lemma fibMeas_rect (h : ℝ) (σ : Measure S) (lamU : Measure U) [SFinite lamU] {A : Set ℝ}
    {B : Set S} {C : Set U} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) :
    fibMeas h σ lamU ((A ×ˢ B) ×ˢ C) = A.indicator 1 h * (σ B * lamU C) := by
  rw [fibMeas, Measure.map_apply (measurable_fibMk h) ((hA.prod hB).prod hC)]
  by_cases hh : h ∈ A
  · have : (fun z : S × U => ((h, z.1), z.2)) ⁻¹' ((A ×ˢ B) ×ˢ C) = B ×ˢ C := by
      ext z; simp [hh]
    rw [this, Measure.prod_prod, indicator_of_mem hh, Pi.one_apply, one_mul]
  · have : (fun z : S × U => ((h, z.1), z.2)) ⁻¹' ((A ×ˢ B) ×ˢ C) = ∅ := by
      ext z; simp [hh]
    rw [this, measure_empty, indicator_of_notMem hh, zero_mul]

/-- the set integral of a weight `∑ εₙ 1_{Rₙ}` -/
lemma setLIntegral_wsum {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (ε : ℕ → ℝ≥0∞)
    {R : ℕ → Set Y} (hR : ∀ n, MeasurableSet (R n)) (T : Set Y) :
    ∫⁻ y in T, ∑' n, ε n * (R n).indicator 1 y ∂μ = ∑' n, ε n * μ (T ∩ R n) := by
  rw [lintegral_tsum (f := fun n y => ε n * (R n).indicator 1 y)
    fun n => ((measurable_const.indicator (hR n)).const_mul _).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (hR n)), lintegral_indicator_one (hR n),
    Measure.restrict_apply (hR n), inter_comm]

lemma exists_eventually_ne_zero {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (I : ℕ → Set Z)
    (hI : Monotone I) (hIu : ⋃ n, I n = univ) (hμ : μ ≠ 0) :
    ∃ a, ∀ n, a ≤ n → μ (I n) ≠ 0 := by
  by_contra hc
  push Not at hc
  have : ∀ n, μ (I n) = 0 := fun n => by
    obtain ⟨k, hk, hk0⟩ := hc n
    exact measure_mono_null (hI hk) hk0
  exact hμ (Measure.measure_univ_eq_zero.1 (by rw [← hIu]; exact measure_iUnion_null this))

/-- **Uniqueness of the time slices in the coordinates (7.7)** (abstract form of "Slicing first
at `h` and then at `(t, z)` gives precisely the previous cosets", tex 2686).  Let `ℓ` be a
measure on `(ℝ × S) × U` whose values on rectangles are given by a family of slices `σ_h`
(`ℓ((A × B) × C) = ∫_A σ_h(B) dm_S · λ(C)`, the product structure (7.7) with the slicing of `Θ`
at time `h`), and let `(ν₁, lam)` be any fiber disintegration of `ℓ` over the time `h`.  If `ℓ`
is finite on an exhausting sequence of rectangles, then for `m_S`-almost every `h` with
`σ_h ≠ 0`, the leaf `lam h` is a positive finite multiple of `δ_h ⊗ σ_h ⊗ λ`.  No
σ-finiteness of the individual slices is used: only rectangles are tested. -/
theorem ae_leaf_eq_fibMeas [MeasurableSpace.CountablyGenerated S]
    [MeasurableSpace.CountablyGenerated U]
    (mS : Measure ℝ) (σ : ℝ → Measure S) (hσm : ∀ B, MeasurableSet B → Measurable fun h => σ h B)
    (lamU : Measure U) [SFinite lamU] (hU : lamU ≠ 0) (ℓ : Measure ((ℝ × S) × U))
    (hrect : ∀ A B C, MeasurableSet A → MeasurableSet B → MeasurableSet C →
      ℓ ((A ×ˢ B) ×ˢ C) = (∫⁻ h in A, σ h B ∂mS) * lamU C)
    {ν₁ : Measure ℝ} {lam : ℝ → Measure ((ℝ × S) × U)}
    (hd : IsFiberDisintegration ℓ (fun y => y.1.1) ν₁ lam)
    (Ia : ℕ → Set ℝ) (Ib : ℕ → Set S) (Ic : ℕ → Set U) (hIa : ∀ n, MeasurableSet (Ia n))
    (hIb : ∀ n, MeasurableSet (Ib n)) (hIc : ∀ n, MeasurableSet (Ic n)) (hma : Monotone Ia)
    (hmb : Monotone Ib) (hmc : Monotone Ic) (hua : ⋃ n, Ia n = univ) (hub : ⋃ n, Ib n = univ)
    (huc : ⋃ n, Ic n = univ) (hfin : ∀ n, ℓ ((Ia n ×ˢ Ib n) ×ˢ Ic n) ≠ ∞) :
    ∀ᵐ h ∂mS, σ h ≠ 0 → ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧ lam h = r • fibMeas h (σ h) lamU := by
  set Y := (ℝ × S) × U
  set R : ℕ → Set Y := fun n => (Ia n ×ˢ Ib n) ×ˢ Ic n with hRdef
  have hRm : ∀ n, MeasurableSet (R n) := fun n => ((hIa n).prod (hIb n)).prod (hIc n)
  have hRr : ∀ n, MRect (R n) := fun n => ⟨_, _, _, hIa n, hIb n, hIc n, rfl⟩
  set ε : ℕ → ℝ≥0∞ := fun n => 2⁻¹ ^ n * (ℓ (R n) + 1)⁻¹ with hε
  set W : Y → ℝ≥0∞ := fun y => ∑' n, ε n * (R n).indicator 1 y with hW
  set μt : ℝ → Measure Y := fun h => fibMeas h (σ h) lamU with hμt
  set Φ : Measure Y → Set Y → ℝ≥0∞ := fun μ T => ∑' n, ε n * μ (T ∩ R n) with hΦ
  have hWm : Measurable W :=
    Measurable.tsum fun n => (measurable_const.indicator (hRm n)).const_mul _
  have hΦW : ∀ μ T, MeasurableSet T → ∫⁻ y in T, W y ∂μ = Φ μ T := fun μ T hT =>
    setLIntegral_wsum μ ε hRm T
  have hε0 : ∀ n, ε n ≠ 0 := fun n => mul_ne_zero (pow_ne_zero _ (by simp))
    (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨hfin n, ENNReal.one_ne_top⟩))
  have hεle1 : ∀ n, ε n ≤ 2⁻¹ ^ n := fun n =>
    mul_le_of_le_one_right zero_le (ENNReal.inv_le_one.2 le_add_self)
  have hεle : ∀ n, ε n * ℓ (R n) ≤ 2⁻¹ ^ n := fun n => by
    rw [hε, mul_assoc]
    refine mul_le_of_le_one_right zero_le ?_
    rw [mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_right le_rfl)
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n ≠ ∞ := by
    rw [ENNReal.tsum_geometric]
    rw [ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  -- every point lies in some `R n`
  have hmemR : ∀ y : Y, ∃ n, y ∈ R n := fun y => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hua.symm ▸ mem_univ y.1.1 : y.1.1 ∈ ⋃ n, Ia n)
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hub.symm ▸ mem_univ y.1.2 : y.1.2 ∈ ⋃ n, Ib n)
    obtain ⟨c, hc⟩ := mem_iUnion.1 (huc.symm ▸ mem_univ y.2 : y.2 ∈ ⋃ n, Ic n)
    refine ⟨max a (max b c), ⟨⟨hma (le_max_left _ _) ha, hmb ?_ hb⟩, hmc ?_ hc⟩⟩
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hW0 : ∀ y, W y ≠ 0 := fun y => by
    obtain ⟨n, hn⟩ := hmemR y
    have h1 := le_tsum (f := fun n => ε n * (R n).indicator 1 y) n
    simp only [indicator_of_mem hn, Pi.one_apply, mul_one] at h1
    exact (lt_of_lt_of_le (pos_iff_ne_zero.2 (hε0 n)) h1).ne'
  have hWtop : ∀ y, W y ≠ ∞ := fun y => by
    refine ne_top_of_le_ne_top hgeom (tsum_le_tsum fun n => ?_)
    refine (mul_le_of_le_one_right zero_le ?_).trans (hεle1 n)
    by_cases hy : y ∈ R n
    · rw [indicator_of_mem hy, Pi.one_apply]
    · rw [indicator_of_notMem hy]; exact zero_le
  -- measurability
  have hlamm : ∀ T, MeasurableSet T → Measurable fun h => Φ (lam h) T := fun T hT =>
    Measurable.tsum fun n => (hd.measurable_leaf _ (hT.inter (hRm n))).const_mul _
  have hμtm0 : ∀ T, MRect T → Measurable fun h => μt h T := by
    rintro _ ⟨A, B, C, hA, hB, hC, rfl⟩
    simp only [hμt]
    simp_rw [fibMeas_rect _ _ _ hA hB hC]
    exact (measurable_const.indicator hA).mul ((hσm B hB).mul_const _)
  have hμtm : ∀ T, MRect T → Measurable fun h => Φ (μt h) T := fun T hT =>
    Measurable.tsum fun n => (hμtm0 _ (hT.inter (hRr n))).const_mul _
  -- the key identity on rectangles
  have keyR : ∀ T, MRect T → ∀ A', MeasurableSet A' →
      ∫⁻ h in A', lam h T ∂ν₁ = ∫⁻ h in A', μt h T ∂mS := by
    rintro _ ⟨A, B, C, hA, hB, hC, rfl⟩ A' hA'
    rw [hd.setLIntegral_leaf ((hA.prod hB).prod hC) hA']
    have hset : (A ×ˢ B) ×ˢ C ∩ (fun y : Y => y.1.1) ⁻¹' A' = ((A' ∩ A) ×ˢ B) ×ˢ C := by
      ext y; simp only [mem_inter_iff, mem_prod, mem_preimage]; tauto
    rw [hset, hrect _ _ _ (hA'.inter hA) hB hC]
    simp only [hμt]
    simp_rw [fibMeas_rect _ _ _ hA hB hC]
    have : ∀ h, A.indicator (1 : ℝ → ℝ≥0∞) h * (σ h B * lamU C) =
        A.indicator (fun h => σ h B * lamU C) h := fun h => by
      by_cases hh : h ∈ A <;> simp [hh]
    simp_rw [this]
    rw [setLIntegral_indicator hA, lintegral_mul_const _ (hσm B hB), inter_comm A A']
  have keyW : ∀ T, MRect T → ∀ A', MeasurableSet A' →
      ∫⁻ h in A', Φ (lam h) T ∂ν₁ = ∫⁻ h in A', Φ (μt h) T ∂mS := by
    intro T hT A' hA'
    simp only [hΦ]
    rw [lintegral_tsum fun n => ((hd.measurable_leaf _
        (hT.measurableSet.inter (hRm n))).const_mul _).aemeasurable,
      lintegral_tsum fun n => ((hμtm0 _ (hT.inter (hRr n))).const_mul _).aemeasurable]
    refine tsum_congr fun n => ?_
    rw [lintegral_const_mul _ (hd.measurable_leaf _ (hT.measurableSet.inter (hRm n))),
      lintegral_const_mul _ (hμtm0 _ (hT.inter (hRr n))), keyR _ (hT.inter (hRr n)) A' hA']
  have hUr : MRect (univ : Set Y) :=
    ⟨univ, univ, univ, MeasurableSet.univ, MeasurableSet.univ, MeasurableSet.univ,
      by rw [univ_prod_univ, univ_prod_univ]⟩
  set M : ℝ → ℝ≥0∞ := fun h => Φ (lam h) univ with hM
  set Mt : ℝ → ℝ≥0∞ := fun h => Φ (μt h) univ with hMt
  have hMm : Measurable M := hlamm univ MeasurableSet.univ
  have hMtm : Measurable Mt := hμtm univ hUr
  have hρ : ν₁.withDensity M = mS.withDensity Mt := by
    ext A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA]
    exact keyW univ hUr A hA
  have hMint : ∫⁻ h, M h ∂ν₁ ≠ ∞ := by
    simp only [hM, hΦ, univ_inter]
    rw [lintegral_tsum fun n => ((hd.measurable_leaf _ (hRm n)).const_mul _).aemeasurable]
    refine ne_top_of_le_ne_top hgeom (tsum_le_tsum fun n => ?_)
    rw [lintegral_const_mul _ (hd.measurable_leaf _ (hRm n)), ← hd.measure_eq _ (hRm n)]
    exact hεle n
  have hMtint : ∫⁻ h, Mt h ∂mS ≠ ∞ := by
    have := congrArg (fun ρ : Measure ℝ => ρ univ) hρ
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [← this]; exact hMint
  set ρ := ν₁.withDensity M with hρdef
  have hρfin : IsFiniteMeasure ρ := ⟨by
    rw [hρdef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hMint.lt_top⟩
  have hMfin : ∀ᵐ h ∂ν₁, M h ≠ ∞ := (ae_lt_top hMm hMint).mono fun h hh => hh.ne
  have hMtfin : ∀ᵐ h ∂mS, Mt h ≠ ∞ := (ae_lt_top hMtm hMtint).mono fun h hh => hh.ne
  have hΦle : ∀ μ : Measure Y, ∀ T, Φ μ T ≤ Φ μ univ := fun μ T =>
    tsum_le_tsum fun n => mul_le_mul' le_rfl (measure_mono (inter_subset_inter_left _
      (subset_univ T)))
  -- the normalized masses agree `ρ`-almost everywhere
  have hu : ∀ T ∈ rect3 ℝ S U,
      (fun h => Φ (lam h) T / M h) =ᵐ[ρ] fun h => Φ (μt h) T / Mt h := by
    intro T hT
    have hTr := mRect_of_mem_rect3 hT
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((hlamm T hTr.measurableSet).div hMm)
      ((hμtm T hTr).div hMtm) fun A hA _ => ?_
    have e1 : ∫⁻ h in A, Φ (lam h) T / M h ∂ρ = ∫⁻ h in A, Φ (lam h) T ∂ν₁ := by
      change ∫⁻ h in A, ((fun h => Φ (lam h) T) / M) h ∂(ν₁.withDensity M) = _
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hMm
        ((hlamm T hTr.measurableSet).div hMm) hA]
      refine setLIntegral_congr_fun_ae hA (hMfin.mono fun h hh _ => ?_)
      simp only [Pi.mul_apply, Pi.div_apply]
      by_cases h0 : M h = 0
      · have : Φ (lam h) T = 0 := le_antisymm (h0 ▸ hΦle (lam h) T) zero_le
        simp [h0, this]
      · rw [mul_comm, ENNReal.div_mul_cancel h0 hh]
    have e2 : ∫⁻ h in A, Φ (μt h) T / Mt h ∂ρ = ∫⁻ h in A, Φ (μt h) T ∂mS := by
      rw [hρ]
      change ∫⁻ h in A, ((fun h => Φ (μt h) T) / Mt) h ∂(mS.withDensity Mt) = _
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hMtm
        ((hμtm T hTr).div hMtm) hA]
      refine setLIntegral_congr_fun_ae hA (hMtfin.mono fun h hh _ => ?_)
      simp only [Pi.mul_apply, Pi.div_apply]
      by_cases h0 : Mt h = 0
      · have : Φ (μt h) T = 0 := le_antisymm (h0 ▸ hΦle (μt h) T) zero_le
        simp [h0, this]
      · rw [mul_comm, ENNReal.div_mul_cancel h0 hh]
    rw [e1, e2, keyW T hTr A hA]
  have hall : ∀ᵐ h ∂ρ, ∀ T ∈ rect3 ℝ S U, Φ (lam h) T / M h = Φ (μt h) T / Mt h :=
    (ae_ball_iff countable_rect3).2 fun T hT => hu T hT
  have hpos : ∀ᵐ h ∂ρ, M h ≠ 0 ∧ M h ≠ ∞ := by
    have h1 : ρ (M ⁻¹' {0}) = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton 0 |>.preimage hMm)]
      exact setLIntegral_eq_zero_iff (measurableSet_singleton 0 |>.preimage hMm) hMm |>.2
        (ae_of_all _ fun h hh => hh)
    have h2 : ∀ᵐ h ∂ρ, M h ≠ ∞ := (withDensity_absolutelyContinuous _ _).ae_le hMfin
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, h2] with h hh1 hh2
    exact ⟨by simpa using hh1, hh2⟩
  have hpost : ∀ᵐ h ∂ρ, Mt h ≠ ∞ := by
    rw [hρ]
    exact (withDensity_absolutelyContinuous _ _).ae_le hMtfin
  have hgood : ∀ᵐ h ∂(mS.withDensity Mt), (∀ T ∈ rect3 ℝ S U,
      Φ (lam h) T / M h = Φ (μt h) T / Mt h) ∧ (M h ≠ 0 ∧ M h ≠ ∞) ∧ Mt h ≠ ∞ := by
    rw [← hρ]
    exact hall.and (hpos.and hpost)
  rw [ae_withDensity_iff hMtm] at hgood
  filter_upwards [hgood] with h hh hσ
  -- `σ_h ≠ 0` forces `Mt h ≠ 0`
  have hMt0 : Mt h ≠ 0 := by
    obtain ⟨b, hb⟩ := exists_eventually_ne_zero (σ h) Ib hmb hub hσ
    obtain ⟨c, hc⟩ := exists_eventually_ne_zero lamU Ic hmc huc hU
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hua.symm ▸ mem_univ h : h ∈ ⋃ n, Ia n)
    set n := max a (max b c)
    have hn : μt h (univ ∩ R n) ≠ 0 := by
      rw [univ_inter]
      simp only [hμt, hRdef]
      rw [fibMeas_rect _ _ _ (hIa n) (hIb n) (hIc n), indicator_of_mem (hma (le_max_left _ _) ha),
        Pi.one_apply, one_mul]
      exact mul_ne_zero (hb n ((le_max_left _ _).trans (le_max_right _ _)))
        (hc n ((le_max_right _ _).trans (le_max_right _ _)))
    have h1 := le_tsum (f := fun n => ε n * μt h (univ ∩ R n)) n
    exact (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero (hε0 n) hn)) h1).ne'
  obtain ⟨hT, ⟨hM0, hMtop⟩, hMttop⟩ := hh hMt0
  refine ⟨M h / Mt h, (ENNReal.div_pos hM0 hMttop).ne', ENNReal.div_ne_top hMtop hMt0, ?_⟩
  have hfinb : IsFiniteMeasure ((lam h).withDensity W) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← setLIntegral_univ,
      hΦW _ _ MeasurableSet.univ]
    exact hMtop.lt_top⟩
  have hTeq : ∀ T ∈ rect3 ℝ S U, Φ (lam h) T = M h / Mt h * Φ (μt h) T := fun T hTm => by
    calc Φ (lam h) T = Φ (lam h) T / M h * M h := (ENNReal.div_mul_cancel hM0 hMtop).symm
      _ = _ := by rw [hT T hTm, div_eq_mul_inv, div_eq_mul_inv]; ring
  have heq : (lam h).withDensity W = ((M h / Mt h) • μt h).withDensity W := by
    refine ext_of_generate_finite (rect3 ℝ S U) rect3_generate isPiSystem_rect3
      (fun T hTm => ?_) ?_
    · have hTms := (mRect_of_mem_rect3 hTm).measurableSet
      rw [withDensity_apply _ hTms, withDensity_apply _ hTms, Measure.restrict_smul,
        lintegral_smul_measure, hΦW _ _ hTms, hΦW _ _ hTms, smul_eq_mul]
      exact hTeq T hTm
    · rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_smul, lintegral_smul_measure, hΦW _ _ MeasurableSet.univ,
        hΦW _ _ MeasurableSet.univ, smul_eq_mul]
      exact hTeq univ univ_mem_rect3
  have hwinv : ∀ μ' : Measure Y, (μ'.withDensity W).withDensity (fun y => (W y)⁻¹) = μ' := by
    intro μ'
    have hinv : (fun y => (W y)⁻¹) = W⁻¹ := rfl
    rw [hinv, ← withDensity_mul _ hWm hWm.inv]
    have : (W * W⁻¹) = 1 := funext fun y => by
      simp [ENNReal.mul_inv_cancel (hW0 y) (hWtop y)]
    rw [this, withDensity_one]
  rw [← hwinv (lam h), heq, hwinv]

end SliceUnique

section Combine

variable {X B' S U : Type*} [MeasurableSpace X] [MeasurableSpace B'] [MeasurableSpace S]
  [MeasurableSpace U]

/-- **The larger-coset leaves along the slices of the coordinates (7.7)**: if `ℓ = lt ∘ Ψ⁻¹` for
a measurable embedding `Ψ` of the coordinates, `(ν, κ')` disintegrates `ℓ` over the larger-coset
index `π'`, the slice `h = const` of the coordinates is mapped into the single larger coset `g h`
(`π' ∘ Ψ = g ∘ h`, `g` a measurable embedding: different times give different cosets) and the
larger cosets `g h` lie in the range of `Ψ`, then for almost every time `h` with `σ_h ≠ 0` the
larger-coset leaf `κ' (g h)` is a positive finite multiple of the image of `δ_h ⊗ σ_h ⊗ λ`. -/
theorem ae_leaf_eq_map_fibMeas [MeasurableSingletonClass B'] [MeasurableSpace.CountablyGenerated S]
    [MeasurableSpace.CountablyGenerated U] (ℓ : Measure X) {π' : X → B'} {ν : Measure B'}
    {κ' : B' → Measure X} (hd : IsFiberDisintegration ℓ π' ν κ') {Ψ : (ℝ × S) × U → X}
    (hΨ : MeasurableEmbedding Ψ) (lt : Measure ((ℝ × S) × U)) (hℓ : ℓ = lt.map Ψ) {g : ℝ → B'}
    (hg : MeasurableEmbedding g) (hπΨ : ∀ y, π' (Ψ y) = g y.1.1)
    (hfib : ∀ h x, π' x = g h → x ∈ range Ψ)
    (mS : Measure ℝ) (σ : ℝ → Measure S) (hσm : ∀ B, MeasurableSet B → Measurable fun h => σ h B)
    (lamU : Measure U) [SFinite lamU] (hU : lamU ≠ 0)
    (hrect : ∀ A B C, MeasurableSet A → MeasurableSet B → MeasurableSet C →
      lt ((A ×ˢ B) ×ˢ C) = (∫⁻ h in A, σ h B ∂mS) * lamU C)
    (Ia : ℕ → Set ℝ) (Ib : ℕ → Set S) (Ic : ℕ → Set U) (hIa : ∀ n, MeasurableSet (Ia n))
    (hIb : ∀ n, MeasurableSet (Ib n)) (hIc : ∀ n, MeasurableSet (Ic n)) (hma : Monotone Ia)
    (hmb : Monotone Ib) (hmc : Monotone Ic) (hua : ⋃ n, Ia n = univ) (hub : ⋃ n, Ib n = univ)
    (huc : ⋃ n, Ic n = univ) (hfin : ∀ n, lt ((Ia n ×ˢ Ib n) ×ˢ Ic n) ≠ ∞) :
    ∀ᵐ h ∂mS, σ h ≠ 0 → ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
      κ' (g h) = r • (fibMeas h (σ h) lamU).map Ψ := by
  classical
  set ginv : B' → ℝ := Function.extend g id fun _ => 0 with hginv
  have hginvm : Measurable ginv := hg.measurable_extend measurable_id measurable_const
  have hginv_g : ∀ h, ginv (g h) = h := fun h => hg.injective.extend_apply _ _ h
  set ν₁ : Measure ℝ := (ν.restrict (range g)).map ginv with hν₁
  set lam : ℝ → Measure ((ℝ × S) × U) := fun h => (κ' (g h)).comap Ψ with hlam
  have hlamE : ∀ h E, MeasurableSet E → lam h E = κ' (g h) (Ψ '' E) := fun h E hE =>
    hΨ.comap_apply _ E
  have hlt : lt = ℓ.comap Ψ := by rw [hℓ, hΨ.comap_map]
  have hdis : IsFiberDisintegration lt (fun y => y.1.1) ν₁ lam := by
    refine ⟨measurable_fst.comp measurable_fst, fun E hE => ?_, fun E hE => ?_,
      fun h A hA hh => ?_⟩
    · simp_rw [hlamE _ E hE]
      exact (hd.measurable_leaf _ (hΨ.measurableSet_image' hE)).comp hg.measurable
    · have hIm := hΨ.measurableSet_image' hE
      rw [hlt, hΨ.comap_apply, hd.measure_eq _ hIm]
      simp_rw [hlamE _ E hE]
      rw [hν₁, lintegral_map (f := fun h => κ' (g h) (Ψ '' E))
        ((hd.measurable_leaf _ hIm).comp hg.measurable) hginvm]
      have hrg := hg.measurableSet_range
      rw [← lintegral_add_compl _ hrg]
      have h0 : ∫⁻ y in (range g)ᶜ, κ' y (Ψ '' E) ∂ν = 0 := by
        refine (setLIntegral_congr_fun hrg.compl fun y hy => ?_).trans (lintegral_zero)
        refine measure_mono_null ?_ (hd.fiber y (range g) hrg hy)
        rintro _ ⟨z, -, rfl⟩
        exact ⟨z.1.1, (hπΨ z).symm⟩
      rw [h0, add_zero]
      refine setLIntegral_congr_fun hrg fun y hy => ?_
      obtain ⟨h, rfl⟩ := hy
      simp only [hginv_g]
    · have hAm : MeasurableSet ((fun y : (ℝ × S) × U => y.1.1) ⁻¹' A) :=
        (measurable_fst.comp measurable_fst) hA
      rw [hlamE h _ hAm]
      refine measure_mono_null ?_ (hd.fiber (g h) (g '' A) (hg.measurableSet_image' hA) ?_)
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨z.1.1, hz, (hπΨ z).symm⟩
      · rintro ⟨h', hh', he⟩
        exact hh (hg.injective he ▸ hh')
  filter_upwards [ae_leaf_eq_fibMeas mS σ hσm lamU hU lt hrect hdis Ia Ib Ic hIa hIb hIc hma hmb
    hmc hua hub huc hfin] with h hh hσ
  obtain ⟨r, hr0, hrt, hr⟩ := hh hσ
  refine ⟨r, hr0, hrt, ?_⟩
  have hsupp : κ' (g h) (range Ψ)ᶜ = 0 := by
    refine measure_mono_null (fun x hx => ?_)
      (hd.fiber (g h) {g h}ᶜ (measurableSet_singleton _).compl (by simp))
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
    exact fun he => hx (hfib h x he)
  have : κ' (g h) = (lam h).map Ψ := by
    rw [hlam]; simp only
    rw [hΨ.map_comap, Measure.restrict_eq_self_of_ae_mem]
    exact measure_eq_zero_iff_ae_notMem.1 hsupp |>.mono fun x hx => by simpa using hx
  rw [this, hr, Measure.map_smul _ hΨ.measurable.aemeasurable]

/-- from "almost every time with nonzero slice" to almost every point of `Θ` -/
theorem ae_of_ae_slice {S : Type*} [MeasurableSpace S] {Θ : Measure (ℝ × S)} {mS : Measure ℝ}
    {σ : ℝ → Measure S} (hσm : ∀ B, MeasurableSet B → Measurable fun h => σ h B)
    (hΘ : ∀ A B, MeasurableSet A → MeasurableSet B → Θ (A ×ˢ B) = ∫⁻ h in A, σ h B ∂mS)
    {P : ℝ → Prop} (hP : ∀ᵐ h ∂mS, σ h ≠ 0 → P h) : ∀ᵐ x ∂Θ, σ x.1 ≠ 0 ∧ P x.1 := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  set Z := {h : ℝ | σ h univ = 0} with hZ
  have hZm : MeasurableSet Z := measurableSet_eq_fun (hσm univ MeasurableSet.univ)
    measurable_const
  have h1 : Θ (N ×ˢ univ) = 0 := by
    rw [hΘ _ _ hNm MeasurableSet.univ]; exact setLIntegral_measure_zero _ _ hN0
  have h2 : Θ (Z ×ˢ univ) = 0 := by
    rw [hΘ _ _ hZm MeasurableSet.univ]
    exact (setLIntegral_congr_fun hZm fun h hh => hh).trans lintegral_zero
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) (measure_union_null h1 h2)
  by_cases hσ : σ x.1 = 0
  · exact Or.inr ⟨by simp [hZ, hσ], mem_univ _⟩
  · refine Or.inl ⟨hNsub fun hc => hx ⟨hσ, hc hσ⟩, mem_univ _⟩

end Combine

section Quot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Lebesgue measure under an affine isomorphism** is a fixed positive finite multiple of
Lebesgue measure (uniqueness of Haar measure): `λ_E ∘ (u ↦ e u + c)⁻¹ = k λ_F` with `k`
independent of the translation `c`. -/
theorem map_affine_haar (μE : Measure E) [μE.IsAddHaarMeasure] (μF : Measure F)
    [μF.IsAddHaarMeasure] (e : E ≃ₗ[ℝ] F) :
    ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧ ∀ c : F, μE.map (fun u => e u + c) = k • μF := by
  refine ⟨(Measure.addHaarScalarFactor (μE.map e) μF : ℝ≥0∞),
    ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne',
    ENNReal.coe_ne_top, fun c => ?_⟩
  have he : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have h1 : μE.map (fun u => e u + c) = (μE.map e).map (· + c) := by
    rw [Measure.map_map (measurable_add_const c) he]; rfl
  rw [h1, map_add_right_eq_self]
  exact Measure.isAddLeftInvariant_eq_smul _ _

end Quot

section QuotMeas

open Thm18.StratumInputs

/-- **The quotient measure of an affine image of `σ ⊗ du`** (the computation behind "Slicing
first at `h` and then at `(t, z)` gives precisely the previous cosets", tex 2686, and "Only a
constant Jacobian comes from `u`", tex 2702): if the larger-coset leaf in the coordinates (7.3)
is the image of `σ ⊗ du` under `(s, u) ↦ (B u + R s + w₀, L s + v₀)` (`B` an isomorphism onto the
`W` coordinates, `L` an isomorphism of `W⁺/W`), then its quotient measure on `W⁺/W`
("recover the latter measure using a compact bump function of integral one in the `W`
coordinate", tex 2473–2474) is a positive finite multiple of the image of `σ` under
`s ↦ L s + v₀`. -/
theorem quotMeas_affine {dw dq : ℕ} (σ : Measure (Tq dq))
    (Bm : (Fin (dw + 1) → ℝ) ≃ₗ[ℝ] Ew dw) (Rm : Tq dq →ₗ[ℝ] Ew dw) (w0 : Ew dw)
    (Lm : Tq dq ≃ₗ[ℝ] Tq dq) (v0 : Tq dq) :
    ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧
      Centered.quotMeas (volume : Measure (Ew dw))
        ((σ.prod (volume : Measure (Fin (dw + 1) → ℝ))).map
          (fun z => (Bm z.2 + (Rm z.1 + w0), Lm z.1 + v0))) =
        k • σ.map (fun s => Lm s + v0) := by
  obtain ⟨k, hk0, hkt, hk⟩ := map_affine_haar (volume : Measure (Fin (dw + 1) → ℝ))
    (volume : Measure (Ew dw)) Bm
  refine ⟨k, hk0, hkt, ?_⟩
  have hBm : Measurable Bm := Bm.toContinuousLinearEquiv.continuous.measurable
  have hRm : Measurable Rm := Rm.continuous_of_finiteDimensional.measurable
  have hLm : Measurable Lm := Lm.toContinuousLinearEquiv.continuous.measurable
  have hLv : Measurable fun s : Tq dq => Lm s + v0 := hLm.add_const v0
  have hφ : Measurable fun z : Tq dq × (Fin (dw + 1) → ℝ) =>
      (Bm z.2 + (Rm z.1 + w0), Lm z.1 + v0) :=
    ((hBm.comp measurable_snd).add ((hRm.comp measurable_fst).add_const w0)).prodMk
      (hLv.comp measurable_fst)
  have hb := Centered.measurable_bump (volume : Measure (Ew dw))
  ext T hT
  have hTs : MeasurableSet (Prod.snd ⁻¹' T : Set (Ew dw × Tq dq)) := measurable_snd hT
  rw [Centered.quotMeas, Measure.map_apply measurable_snd hT, withDensity_apply _ hTs,
    ← lintegral_indicator hTs, lintegral_map
      (f := (Prod.snd ⁻¹' T).indicator fun a : Ew dw × Tq dq => Centered.bump volume a.1)
      ((hb.comp measurable_fst).indicator hTs) hφ,
    lintegral_prod (fun a : Tq dq × (Fin (dw + 1) → ℝ) => (Prod.snd ⁻¹' T).indicator
      (fun a : Ew dw × Tq dq => Centered.bump volume a.1) (Bm a.2 + (Rm a.1 + w0), Lm a.1 + v0))
      (((hb.comp measurable_fst).indicator hTs).comp hφ).aemeasurable,
    smul_apply, Measure.map_apply hLv hT, smul_eq_mul, ← lintegral_indicator_one (hLv hT),
    ← lintegral_const_mul _ (measurable_one.indicator (hLv hT))]
  refine lintegral_congr fun s => ?_
  by_cases hs : Lm s + v0 ∈ T
  · have h1 : ∀ u : Fin (dw + 1) → ℝ, (Prod.snd ⁻¹' T).indicator
        (fun z : Ew dw × Tq dq => Centered.bump volume z.1) (Bm u + (Rm s + w0), Lm s + v0) =
        Centered.bump volume (Bm u + (Rm s + w0)) := fun u =>
      indicator_of_mem (show (Bm u + (Rm s + w0), Lm s + v0) ∈ Prod.snd ⁻¹' T from hs) _
    simp_rw [h1]
    have h2 : ∫⁻ u, Centered.bump (volume : Measure (Ew dw)) (Bm u + (Rm s + w0)) =
        ∫⁻ x, Centered.bump (volume : Measure (Ew dw)) x
          ∂((volume : Measure (Fin (dw + 1) → ℝ)).map fun u => Bm u + (Rm s + w0)) :=
      (lintegral_map hb (hBm.add_const _)).symm
    rw [h2, hk, lintegral_smul_measure, Centered.lintegral_bump, indicator_of_mem
      (show s ∈ (fun s => Lm s + v0) ⁻¹' T from hs), Pi.one_apply, smul_eq_mul, mul_one]
  · have h1 : ∀ u : Fin (dw + 1) → ℝ, (Prod.snd ⁻¹' T).indicator
        (fun z : Ew dw × Tq dq => Centered.bump volume z.1) (Bm u + (Rm s + w0), Lm s + v0) =
        0 := fun u =>
      indicator_of_notMem (show (Bm u + (Rm s + w0), Lm s + v0) ∉ Prod.snd ⁻¹' T from hs) _
    simp_rw [h1, lintegral_zero]
    rw [indicator_of_notMem (show s ∉ (fun s => Lm s + v0) ⁻¹' T from hs), mul_zero]

end QuotMeas

section FiberImage

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- **(7.10), first formula, assembled from the fibers** ("Indeed, `g_L` fixes the fiber data and
preserves the ray, so integrate (7.7)", tex 2772–2773).  `(β, κ)` disintegrates `m` over the
enlarged coset index `π`; the lift `P` preserves every fiber (`π ∘ P = π`: "`g_L` fixes the fiber
data"); the multiplier `χ` is constant on fibers ("`χ` is the logarithmic image multiplier at
parameter one on each fiber", tex 2771); on almost every fiber `P` multiplies the leaf by
`e^{χ L}` (the fiber identity, `PLm_fiber_PsiN` from (7.7)).  Then
`m (P E) = ∫_E e^{χ L} dm` for every measurable `E` whose image is measurable. -/
theorem measure_image_of_fiberwise {m : Measure X} {π : X → B} {β : Measure B}
    {κ : B → Measure X} (hdis : IsFiberDisintegration m π β κ) {P : X → X}
    (hfib : ∀ x, π (P x) = π x) {χ : X → ℝ} (hχm : Measurable χ) (L : ℝ)
    (hloc : ∀ᵐ b ∂β, ∀ S, MeasurableSet S → S ⊆ π ⁻¹' {b} → ∀ x ∈ S,
      κ b (P '' S) = ENNReal.ofReal (Real.exp (χ x * L)) * κ b S)
    (hχ : ∀ x y, π x = π y → χ x = χ y) {E : Set X} (hE : MeasurableSet E)
    (hPE : MeasurableSet (P '' E)) :
    m (P '' E) = ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂m := by
  have hf : Measurable fun x => ENNReal.ofReal (Real.exp (χ x * L)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hχm.mul_const L))
  refine Sheets717D.measure_image_of_fibers hdis hE hPE hf (hloc.mono fun b hb => ?_)
  have hFb : MeasurableSet (π ⁻¹' {b}) := hdis.measurable_proj (measurableSet_singleton b)
  have hcar : ∀ T, κ b T = κ b (T ∩ π ⁻¹' {b}) := fun T => by
    rw [hdis.leaf_inter_preimage T (measurableSet_singleton b), indicator_of_mem rfl]
  have himg : P '' E ∩ π ⁻¹' {b} = P '' (E ∩ π ⁻¹' {b}) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, by simpa [hfib] using hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by simpa [hfib] using hxb⟩
  rw [hcar, himg]
  have h0 : κ b (π ⁻¹' {b})ᶜ = 0 := by
    rw [← preimage_compl]; exact hdis.fiber b _ (measurableSet_singleton b).compl (by simp)
  have hset : (E : Set X) =ᵐ[κ b] (E ∩ π ⁻¹' {b} : Set X) := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · exact measure_mono_null (fun x hx => show x ∈ (π ⁻¹' {b})ᶜ from fun hF => hx.2 ⟨hx.1, hF⟩)
        h0
    · rw [sdiff_eq_empty.2 inter_subset_left, measure_empty]
  rw [setLIntegral_congr hset]
  rcases (E ∩ π ⁻¹' {b}).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · rw [he]; simp
  · rw [hb _ (hE.inter hFb) inter_subset_right x0 hx0,
      Sheets717D.setLIntegral_exp_const _ (hE.inter hFb) χ
      (χ x0) L (fun x hx => hχ x x0 (hx.2.trans hx0.2.symm))]

/-- a property of the label of almost every point holds at almost every label, or the leaf
vanishes there -/
lemma ae_base_or_zero {m : Measure X} {π : X → B} {β : Measure B} {κ : B → Measure X}
    (hdis : IsFiberDisintegration m π β κ) {Q : B → Prop} (h : ∀ᵐ x ∂m, Q (π x)) :
    ∀ᵐ b ∂β, Q b ∨ κ b = 0 := by
  obtain ⟨T, hTsub, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hint : ∫⁻ b, κ b T ∂β = 0 := by rw [← hdis.measure_eq T hTm]; exact hT0
  have hae : ∀ᵐ b ∂β, κ b T = 0 := (lintegral_eq_zero_iff (hdis.measurable_leaf T hTm)).1 hint
  filter_upwards [hae] with b hb
  by_cases hQ : Q b
  · exact Or.inl hQ
  · right
    have hsub : π ⁻¹' {b} ⊆ T := fun x hx => hTsub (by
      simp only [mem_preimage, mem_singleton_iff] at hx
      simpa [hx] using hQ)
    have h1 : κ b (π ⁻¹' {b}) = 0 := measure_mono_null hsub hb
    have h2 : κ b (π ⁻¹' {b})ᶜ = 0 := by
      rw [← preimage_compl]; exact hdis.fiber b _ (measurableSet_singleton b).compl (by simp)
    have h3 : κ b (π ⁻¹' {b} ∪ (π ⁻¹' {b})ᶜ) = 0 := measure_union_null h1 h2
    rw [union_compl_self] at h3
    exact Measure.measure_univ_eq_zero.1 h3

/-- `measure_image_of_fiberwise` with the fiber identity at the label of almost every point -/
theorem measure_image_of_fiberwise' {m : Measure X} {π : X → B} {β : Measure B}
    {κ : B → Measure X} (hdis : IsFiberDisintegration m π β κ) {P : X → X}
    (hfib : ∀ x, π (P x) = π x) {χ : X → ℝ} (hχm : Measurable χ) (L : ℝ)
    (hloc : ∀ᵐ y ∂m, ∀ S, MeasurableSet S → S ⊆ π ⁻¹' {π y} → ∀ x ∈ S,
      κ (π y) (P '' S) = ENNReal.ofReal (Real.exp (χ x * L)) * κ (π y) S)
    (hχ : ∀ x y, π x = π y → χ x = χ y) {E : Set X} (hE : MeasurableSet E)
    (hPE : MeasurableSet (P '' E)) :
    m (P '' E) = ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂m := by
  refine measure_image_of_fiberwise hdis hfib hχm L ?_ hχ hE hPE
  filter_upwards [ae_base_or_zero (Q := fun b => ∀ S, MeasurableSet S → S ⊆ π ⁻¹' {b} →
    ∀ x ∈ S, κ b (P '' S) = ENNReal.ofReal (Real.exp (χ x * L)) * κ b S) hdis hloc] with b hb
  rcases hb with hb | hb
  · exact hb
  · intro S _ _ x _; rw [hb]; simp

end FiberImage

section StratumPart

open Thm18 Thm18.StratumInputs Thm18.GeomCoords Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

section Frames

/-- **The frame spaces along the time orbit of the origin** (D): at every time `t`, the frame
read at `a_t Z₀` is direct, spans the same `W⁺` as at `Z₀` and its `(y, A)` part spans the same
`W`.  Paper: "By Lemma [secondrow] the spaces `W`, `W⁺` and the splitting of `W⁺/W` are common to
the regular centers over the normalized component" (tex 2675–2677); the coordinates
`a_h H_{tv+z+Mu} Z₀` (tex 2681–2683) use these spaces at every time `h` (the second row `y` is
only rescaled by `a_t`).  The directness at `a_t Z₀` follows from that at `Z₀` and the equality
of the spans; it is listed for convenience. -/
def FrameConst (D : I.CoordData dw dq) (p : I.G.Mt) : Prop :=
  ∀ t : ℝ, D.Full (SL2.aSL t • Zs D p) ∧
    (∀ c, ∃ c', D.Z (Zs D p) *ᵥ c = D.Z (SL2.aSL t • Zs D p) *ᵥ c') ∧
    (∀ c', ∃ c, D.Z (SL2.aSL t • Zs D p) *ᵥ c' = D.Z (Zs D p) *ᵥ c) ∧
    (∀ u, ∃ u', Mw D (Zs D p) *ᵥ u = Mw D (SL2.aSL t • Zs D p) *ᵥ u') ∧
    (∀ u', ∃ u, Mw D (SL2.aSL t • Zs D p) *ᵥ u' = Mw D (Zs D p) *ᵥ u)

variable {D : I.CoordData dw dq} {p : I.G.Mt}

lemma dev_PsiN_fst (hp : NFrame D p) (h t : ℝ) (z : Fin dq → ℝ) (u : Fin (dw + 1) → ℝ) :
    (I.G.dev (PsiN D p ((h, t, z), u))).1 =
      Real.exp h • ((I.G.dev (Zs D p)).1 + D.Z (Zs D p) *ᵥ cz t z u) := by
  rw [(hp.psiN_apply h t z u).2, Z_cz]
  simp only [add_assoc]

lemma comp_PsiN (hp : NFrame D p) (h t : ℝ) (z : Fin dq → ℝ) (u : Fin (dw + 1) → ℝ) :
    I.G.comp (PsiN D p ((h, t, z), u)) = I.G.comp (SL2.aSL h • Zs D p) :=
  (hp.psiN_apply h t z u).1

lemma Lm_eq_of_comp' {q q' : I.G.Mt} (hc : I.G.comp q = I.G.comp q') : D.Lm q = D.Lm q' := by
  simp only [StratumInputs.CoordData.Lm, D.Z_eq_of_comp hc]

/-- the change of frame from `Z₀` to `a_t Z₀` maps a vector of `W⁺(Z₀)` to its coordinates -/
lemma Lm_Z_of_eq {q q' : I.G.Mt} (hq' : D.Full q') {c c' : IZ dw dq → ℝ}
    (h : D.Z q *ᵥ c = D.Z q' *ᵥ c') : D.Lm q' *ᵥ (D.Z q *ᵥ c) = c' := by
  rw [h, D.Lm_Z_mulVec hq']

/-- **(the slices of the coordinates lie in single larger cosets)**: `D.qc ∘ Ψ` at time `h`
depends only on `h`. -/
lemma qc_PsiN (hp : NFrame D p) (hfc : FrameConst D p) (h t : ℝ) (z : Fin dq → ℝ)
    (u : Fin (dw + 1) → ℝ) :
    D.qc (PsiN D p ((h, t, z), u)) = D.qc (PsiN D p ((h, 0, 0), 0)) := by
  obtain ⟨hF, hWp, -, -, -⟩ := hfc h
  simp only [StratumInputs.CoordData.qc]
  refine Prod.ext (by rw [comp_PsiN hp, comp_PsiN hp]) ?_
  simp only
  rw [Mm_eq_of_comp D (comp_PsiN hp h t z u), Mm_eq_of_comp D (comp_PsiN hp h 0 0 0),
    dev_PsiN_fst hp, dev_PsiN_fst hp]
  obtain ⟨c', hc'⟩ := hWp (cz t z u)
  have h0 : (cz 0 0 0 : IZ dw dq → ℝ) = 0 := by
    funext i; rcases i with (u | k) | (u | k) <;> rfl
  rw [h0, Matrix.mulVec_zero, add_zero, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add,
    hc', D.Mm_Z_mulVec hF, add_zero]

/-- **every point of the larger coset of a slice is in the range of the coordinates** -/
lemma mem_range_PsiN_of_qc (hp : NFrame D p) (hfc : FrameConst D p) (h : ℝ) {x : I.G.Mt}
    (hx : D.qc x = D.qc (PsiN D p ((h, 0, 0), 0))) : x ∈ range (PsiN D p) := by
  obtain ⟨hF, -, hWp', -, -⟩ := hfc h
  simp only [StratumInputs.CoordData.qc, Prod.mk.injEq] at hx
  obtain ⟨hc, hm⟩ := hx
  rw [comp_PsiN hp] at hc
  rw [Mm_eq_of_comp D hc, Mm_eq_of_comp D (comp_PsiN hp h 0 0 0), dev_PsiN_fst hp] at hm
  set q := SL2.aSL h • Zs D p
  set v := (I.G.dev x).1 - Real.exp h • ((I.G.dev (Zs D p)).1 + D.Z (Zs D p) *ᵥ cz 0 0 0)
  have hmv : D.Mm q *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hm, sub_self]
  have hv := D.eq_Z_of_Mm hmv
  obtain ⟨c, hc'⟩ := hWp' (D.Lm q *ᵥ v)
  obtain ⟨t, z, u, hcz⟩ := exists_cz ((Real.exp h)⁻¹ • c)
  have h0 : (cz 0 0 0 : IZ dw dq → ℝ) = 0 := by
    funext i; rcases i with (u | k) | (u | k) <;> rfl
  refine ⟨((h, t, z), u), ?_⟩
  have hcomp : I.G.comp (SL2.aSL h • Zs D p) ∈ I.G.completeC :=
    comp_aSL_complete hp.complete_Zs h
  refine I.G.eq_of_dev_fst_eq (p := x) (by rw [hc]; exact hcomp)
    (by rw [comp_PsiN hp, hc]) ?_
  rw [dev_PsiN_fst hp, hcz, Matrix.mulVec_smul, smul_add, smul_smul,
    mul_inv_cancel₀ (Real.exp_pos h).ne', one_smul, ← hc', ← hv]
  simp only [v, h0, Matrix.mulVec_zero, add_zero]
  abel

/-- the coordinate vector `cz t z u` as a linear map of `((t, z), u)` -/
noncomputable def czL (dw dq : ℕ) : (Tq dq × (Fin (dw + 1) → ℝ)) →ₗ[ℝ] (IZ dw dq → ℝ) where
  toFun x := cz x.1.1 x.1.2 x.2
  map_add' x y := by
    funext i; rcases i with (u | k) | (u | k) <;> simp [cz]
  map_smul' a x := by
    funext i; rcases i with (u | k) | (u | k) <;> simp [cz]

/-- **The linear part of the recentering (7.8) within one time slice**: the coordinates (7.3) at
a point of the slice `h` of a point of the same slice, as a linear map of the coordinates
`((t, z), u)` of (7.7): `convL (e^h (Lm_{a_h Z₀} Z_{Z₀}) cz)`. -/
noncomputable def recL (D : I.CoordData dw dq) (p : I.G.Mt) (h : ℝ) :
    (Tq dq × (Fin (dw + 1) → ℝ)) →ₗ[ℝ] Ew dw × Tq dq :=
  (convL dw dq) ∘ₗ (Real.exp h • (D.Lm (SL2.aSL h • Zs D p) * D.Z (Zs D p)).mulVecLin) ∘ₗ
    czL dw dq

lemma recL_apply (h : ℝ) (x : Tq dq × (Fin (dw + 1) → ℝ)) :
    recL D p h x = convL dw dq (Real.exp h • ((D.Lm (SL2.aSL h • Zs D p) * D.Z (Zs D p)) *ᵥ
      cz x.1.1 x.1.2 x.2)) := rfl

lemma recL_zero_apply (h : ℝ) (u : Fin (dw + 1) → ℝ) :
    recL D p h (0, u) = convL dw dq (Real.exp h • (D.Lm (SL2.aSL h • Zs D p) *ᵥ
      (D.Z (Zs D p) *ᵥ cz 0 0 u))) := by
  rw [recL_apply, Matrix.mulVec_mulVec]; rfl

/-- **(7.8) within a time slice** (tex 2697–2703, "Substitution gives the change of
coordinates"): the coordinates (7.3) of the displacement between two points of the slice `h`
are the difference of the values of the linear map `recL`. -/
lemma F_PsiN (hp : NFrame D p) (h : ℝ) (s0 s : Tq dq) (u0 u : Fin (dw + 1) → ℝ) :
    D.F (PsiN D p ((h, s0), u0), PsiN D p ((h, s), u)) =
      recL D p h (s, u) - recL D p h (s0, u0) := by
  obtain ⟨t0, z0⟩ := s0
  obtain ⟨t, z⟩ := s
  simp only [StratumInputs.CoordData.F]
  rw [Lm_eq_of_comp' (comp_PsiN hp h t0 z0 u0), dev_PsiN_fst hp, dev_PsiN_fst hp, recL_apply,
    recL_apply, ← map_sub]
  congr 1
  simp only [smul_add, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec]
  abel

/-- the `Tq` part of `convL (cz 0 0 u)` vanishes -/
lemma convL_cz_zero_snd (u : Fin (dw + 1) → ℝ) :
    (convL dw dq (cz 0 0 u)).2 = 0 := by
  rw [convL_apply]; rfl

/-- **the free coordinate stays in `W`** -/
lemma recL_inr_snd (hfc : FrameConst D p) (h : ℝ) (u : Fin (dw + 1) → ℝ) :
    (recL D p h (0, u)).2 = 0 := by
  obtain ⟨hF, -, -, hW, -⟩ := hfc h
  obtain ⟨u', hu'⟩ := hW u
  have h1 : D.Z (Zs D p) *ᵥ cz 0 0 u = D.Z (SL2.aSL h • Zs D p) *ᵥ cz 0 0 u' := by
    rw [← Mw_mulVec_eq_Z, ← Mw_mulVec_eq_Z]; exact hu'
  rw [recL_zero_apply, Lm_Z_of_eq hF h1, map_smul, Prod.smul_snd, convL_cz_zero_snd, smul_zero]

/-- the `W` block of `recL` (the free coordinate) -/
noncomputable def recB (D : I.CoordData dw dq) (p : I.G.Mt) (h : ℝ) :
    (Fin (dw + 1) → ℝ) →ₗ[ℝ] Ew dw :=
  LinearMap.fst ℝ _ _ ∘ₗ recL D p h ∘ₗ LinearMap.inr ℝ _ _

/-- the `W` part of `recL` on `W⁺/W` coordinates -/
noncomputable def recR (D : I.CoordData dw dq) (p : I.G.Mt) (h : ℝ) : Tq dq →ₗ[ℝ] Ew dw :=
  LinearMap.fst ℝ _ _ ∘ₗ recL D p h ∘ₗ LinearMap.inl ℝ _ _

/-- the `W⁺/W` block of `recL` -/
noncomputable def recQ (D : I.CoordData dw dq) (p : I.G.Mt) (h : ℝ) : Tq dq →ₗ[ℝ] Tq dq :=
  LinearMap.snd ℝ _ _ ∘ₗ recL D p h ∘ₗ LinearMap.inl ℝ _ _

lemma recL_eq (hfc : FrameConst D p) (h : ℝ) (s : Tq dq)
    (u : Fin (dw + 1) → ℝ) :
    recL D p h (s, u) = (recB D p h u + recR D p h s, recQ D p h s) := by
  have : (s, u) = ((s, 0) : Tq dq × (Fin (dw + 1) → ℝ)) + (0, u) := by simp
  rw [this, map_add]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, recB, recR, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.inr_apply, LinearMap.inl_apply, LinearMap.fst_apply]
    abel
  · simp only [Prod.snd_add, recQ, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.snd_apply, recL_inr_snd hfc h u, add_zero]

/-- **(7.8) within a time slice, affine form** -/
lemma F_PsiN_affine (hp : NFrame D p) (hfc : FrameConst D p) (h : ℝ) (s0 s : Tq dq)
    (u0 u : Fin (dw + 1) → ℝ) :
    D.F (PsiN D p ((h, s0), u0), PsiN D p ((h, s), u)) =
      (recB D p h u + (recR D p h s + -(recB D p h u0 + recR D p h s0)),
        recQ D p h s + -recQ D p h s0) := by
  rw [F_PsiN hp, recL_eq hfc, recL_eq hfc]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> abel

lemma recB_injective (hp : NFrame D p) (hfc : FrameConst D p) (h : ℝ) :
    Function.Injective (recB D p h) := by
  obtain ⟨hF, -, -, hW, -⟩ := hfc h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  obtain ⟨u', hu'⟩ := hW u
  have h1 : D.Z (Zs D p) *ᵥ cz 0 0 u = D.Z (SL2.aSL h • Zs D p) *ᵥ cz 0 0 u' := by
    rw [← Mw_mulVec_eq_Z, ← Mw_mulVec_eq_Z]; exact hu'
  have hfull : recL D p h (0, u) = 0 := by
    refine Prod.ext ?_ ?_
    · exact hu
    · exact recL_inr_snd hfc h u
  rw [recL_zero_apply, Lm_Z_of_eq hF h1] at hfull
  have h2 : (cz 0 0 u' : IZ dw dq → ℝ) = 0 := by
    have := convL_injective dw dq (hfull.trans (map_zero _).symm)
    exact (smul_eq_zero.1 this).resolve_left (Real.exp_pos h).ne'
  have h3 : D.Z (Zs D p) *ᵥ cz 0 0 u = 0 := by rw [h1, h2, Matrix.mulVec_zero]
  have h4 := D.Lm_Z_mulVec hp.full_Zs (cz 0 0 u)
  rw [h3, Matrix.mulVec_zero] at h4
  have h0 : (cz 0 0 0 : IZ dw dq → ℝ) = 0 := by
    funext i; rcases i with (u | k) | (u | k) <;> rfl
  exact (cz_injective (h4.symm.trans h0.symm)).2.2

lemma recQ_injective (hp : NFrame D p) (hfc : FrameConst D p) (h : ℝ) :
    Function.Injective (recQ D p h) := by
  obtain ⟨hF, hWp, -, -, hW'⟩ := hfc h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨t, z⟩ hs
  obtain ⟨c', hc'⟩ := hWp (cz t z 0)
  have hq : (convL dw dq (Real.exp h • c')).2 = 0 := by
    have : recQ D p h (t, z) = (convL dw dq (Real.exp h •
        ((D.Lm (SL2.aSL h • Zs D p) * D.Z (Zs D p)) *ᵥ cz t z 0))).2 := rfl
    rw [← Matrix.mulVec_mulVec, Lm_Z_of_eq hF hc'] at this
    rw [← this]; exact hs
  obtain ⟨t1, z1, u1, h1⟩ := exists_cz c'
  rw [← h1, map_smul, Prod.smul_snd, convL_apply] at hq
  have ht1 : t1 = 0 := by
    have := congrArg Prod.fst hq
    simpa [cz, (Real.exp_pos h).ne'] using this
  have hz1 : z1 = 0 := by
    have := congrArg Prod.snd hq
    funext k
    have hk := congrFun this k
    simpa [cz, (Real.exp_pos h).ne'] using hk
  subst ht1; subst hz1
  obtain ⟨u2, hu2⟩ := hW' u1
  have h2 : D.Z (Zs D p) *ᵥ cz t z 0 = D.Z (Zs D p) *ᵥ cz 0 0 u2 := by
    rw [hc', ← h1, ← Mw_mulVec_eq_Z, ← Mw_mulVec_eq_Z]; exact hu2
  have h3 := congrArg (fun v => D.Lm (Zs D p) *ᵥ v) h2
  simp only [D.Lm_Z_mulVec hp.full_Zs] at h3
  obtain ⟨ht, hz, -⟩ := cz_injective h3
  rw [ht, hz]; rfl

end Frames

section Assembly

variable {D : I.CoordData dw dq} {p : I.G.Mt}

lemma finrank_Ew (dw : ℕ) : Module.finrank ℝ (Fin (dw + 1) → ℝ) = Module.finrank ℝ (Ew dw) := by
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_unit]
  ring

/-- the `W` block of the recentering as a linear isomorphism -/
noncomputable def recBe (hp : NFrame D p) (hfc : FrameConst D p) (h : ℝ) :
    (Fin (dw + 1) → ℝ) ≃ₗ[ℝ] Ew dw :=
  LinearMap.linearEquivOfInjective (recB D p h) (recB_injective hp hfc h) (finrank_Ew dw)

/-- the `W⁺/W` block of the recentering as a linear isomorphism -/
noncomputable def recQe (hp : NFrame D p) (hfc : FrameConst D p) (h : ℝ) :
    Tq dq ≃ₗ[ℝ] Tq dq :=
  LinearMap.linearEquivOfInjective (recQ D p h) (recQ_injective hp hfc h) rfl

end Assembly

section Scalars

variable {G T : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T]

omit [BorelSpace G] [NormedAddCommGroup T] [BorelSpace T] in
lemma quotMeas_smul (μG : Measure G) (a : ℝ≥0∞) (θ : Measure (G × T)) :
    Centered.quotMeas μG (a • θ) = a • Centered.quotMeas μG θ := by
  rw [Centered.quotMeas, Centered.quotMeas, withDensity_smul_measure,
    Measure.map_smul _ measurable_snd.aemeasurable]

omit [BorelSpace T] in
lemma normalize_eq_smul (ν : Measure T) :
    ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ∞ ∧ Centered.normalize ν = a • ν := by
  classical
  unfold Centered.normalize
  split_ifs with h
  · exact ⟨_, ENNReal.inv_ne_zero.2 h.2, ENNReal.inv_ne_top.2 h.1, rfl⟩
  · exact ⟨1, one_ne_zero, ENNReal.one_ne_top, (one_smul _ _).symm⟩

end Scalars

lemma theta77_zero {E M : Type*} [TopologicalSpace E] [MeasurableSpace E] {w : ℕ}
    [MeasurableSpace M] (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : E × (Fin w → ℝ) → M) :
    Meas77.theta77 φ Ψ (0 : Measure M) = 0 := by
  classical
  unfold Meas77.theta77
  split_ifs
  · simp [Meas77.extract]
  · rfl

section Main

open Meas77 RaysV3

/-- the factorization of the enlarged coset index through the larger-coset index -/
noncomputable def fqc (I : StratumInputs 𝔐 μ)
    (b : I.G.Cmp × (Fin I.G.V.dV → ℝ)) : I.G.Cmp × (Fin I.G.V.dV → ℝ) :=
  (I.G.comp (Z0 I (I.G.Φ b.1 0)), Real.exp (nrm I (I.G.Φ b.1 0)) • b.2)

lemma measurable_fqc (GD : GeomData I) : Measurable (fqc I) := by
  have h0 : Measurable fun b : I.G.Cmp × (Fin I.G.V.dV → ℝ) => I.G.Φ b.1 0 :=
    GD.jointΦ.comp (measurable_fst.prodMk measurable_const)
  exact (I.G.measurable_comp.comp (measurable_Z0.comp h0)).prodMk
    ((Real.measurable_exp.comp (measurable_nrm.comp h0)).smul measurable_snd)

/-- **the enlarged coset index is a function of the larger-coset index** ("Slicing first at `h`
… gives precisely the previous cosets", tex 2686), at every center with a complete component
where the projection of the normalized component kills `W⁺` (`hP`). -/
lemma qcP_eq_fqc (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) {D : I.CoordData dw dq}
    {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) (hP : Pf (Z0 I q) = D.Mm q) :
    qcP Pf q = fqc I (D.qc q) := by
  set r := I.G.Φ (I.G.comp q) 0
  have hr : I.G.comp r = I.G.comp q := I.G.comp_Φ _ hq 0
  have hn : nrm I r = nrm I q := by simp only [nrm, I.G.comp_fiber _ _ hr]
  simp only [qcP, fqc, StratumInputs.CoordData.qc]
  refine Prod.ext ?_ ?_
  · simp only [Z0, I.G.comp_a]
    rw [show I.G.Φ (I.G.comp q) 0 = r from rfl, hr, hn]
  · simp only
    rw [hP, dev_Z0, Matrix.mulVec_smul, hn]

/-- **The slicing identity at one center**: the per-center content of `sliceLink0_of_frames`.
`ℓ` is the enlarged leaf through the center, disintegrated over the larger cosets by the leaves
`κ'` of `D.dis` (`hν`); `ℓ = c (Θ ⊗ du) ∘ Ψ⁻¹` is (7.7); `w` is a positive weight integrable
for `ℓ`. -/
theorem sliceLink_at_center (I7 : Sec7Inputs I.G) (GD : GeomData I) {D : I.CoordData dw dq}
    {p : I.G.Mt} (hp : NFrame D p) (hfc : FrameConst D p) (η : Measure (unitAreaLocus A))
    {ℓ : Measure I.G.Mt} {ν : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    (hν : IsFiberDisintegration ℓ D.qc ν (D.dis η).2)
    (Ψp : (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt) (hΨp : Ψp = PsiN D p)
    (Θ : Measure (ℝ × ℝ × (Fin dq → ℝ))) [IsFiniteMeasureOnCompacts Θ] (hΘ0 : ℓ = 0 → Θ = 0)
    {c : ℝ≥0∞} (hc : ℓ = c • (Θ.prod (volume : Measure (Fin (dw + 1) → ℝ))).map Ψp)
    {w : I.G.Mt → ℝ≥0∞} (hwm : Measurable w) (hw0 : ∀ x, w x ≠ 0) (hwp : ∫⁻ x, w x ∂ℓ ≠ ∞) :
    ∀ᵐ x ∂Θ, ∀ᵐ u ∂(volume : Measure (Fin (dw + 1) → ℝ)),
      ∃ (L : (ℝ × (Fin dq → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin dq → ℝ))) (v : ℝ × (Fin dq → ℝ)) (a : ℝ≥0∞),
        a ≠ 0 ∧ a ≠ ∞ ∧ sliceK Θ x.1 = a • ((D.ζ₀ η (Ψp (x, u))).map fun z => L z + v) := by
  subst hΨp
  have := GD.stdCmp
  by_cases hℓ0 : ℓ = 0
  · have h0 := hΘ0 hℓ0
    have hF : ∀ᵐ x ∂Θ, False := by rw [ae_iff]; simp [h0]
    filter_upwards [hF] with x hx
    exact hx.elim
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [zero_smul] at hc; exact hℓ0 hc
  have hΨe := hp.measurableEmbedding_PsiN I7
  have hct : c ≠ ∞ := by
    rintro rfl
    have hμ0 : (Θ.prod (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiN D p) ≠ 0 := by
      intro h0; rw [h0, smul_zero] at hc; exact hℓ0 hc
    have hpos : ∫⁻ x, w x ∂((Θ.prod (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiN D p)) ≠ 0 := by
      intro h0
      rw [lintegral_eq_zero_iff hwm] at h0
      apply hμ0
      have : ∀ᵐ x ∂((Θ.prod (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiN D p)), False :=
        h0.mono fun x hx => hw0 x hx
      rw [ae_iff] at this
      simpa using this
    apply hwp
    rw [hc, lintegral_smul_measure, smul_eq_mul, ENNReal.top_mul hpos]
  -- the larger coset of a time slice
  set gq : ℝ → I.G.Cmp × (Fin I.G.V.dV → ℝ) := fun h => D.qc (PsiN D p ((h, 0, 0), 0)) with hgq
  have hgm : Measurable gq := D.measurable_qc.comp ((measurable_PsiN GD D p).comp
    ((measurable_id.prodMk measurable_const).prodMk measurable_const))
  have hginj : Function.Injective gq := by
    intro h h' he
    have h1 := congrArg Prod.fst he
    simp only [hgq, StratumInputs.CoordData.qc, comp_PsiN hp] at h1
    have h2 := I.G.comp_fiber _ _ h1
    rw [I.G.dev_aSL, I.G.dev_aSL] at h2
    have hy : (I.G.dev (Zs D p)).2 ≠ 0 := norm_pos_iff.1 (norm_dev_snd_pos _)
    have h3 := smul_left_injective ℝ hy h2
    simpa using Real.exp_injective h3
  have hg : MeasurableEmbedding gq := hgm.measurableEmbedding hginj
  have hσm : ∀ B, MeasurableSet B → Measurable fun h => (c • sliceK Θ h) B := fun B hB => by
    simp only [smul_apply, smul_eq_mul]
    exact (measurable_sliceK Θ B hB).const_mul c
  have hlt : ℓ = (c • Θ.prod (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiN D p) := by
    rw [hc, Measure.map_smul _ hΨe.measurable.aemeasurable]
  have hrect : ∀ (A' : Set ℝ) (B : Set (ℝ × (Fin dq → ℝ))) (C : Set (Fin (dw + 1) → ℝ)),
      MeasurableSet A' → MeasurableSet B → MeasurableSet C →
      (c • Θ.prod (volume : Measure (Fin (dw + 1) → ℝ))) ((A' ×ˢ B) ×ˢ C) =
        (∫⁻ h in A', (c • sliceK Θ h) B ∂(sliceM Θ)) * volume C := by
    intro A' B C hA hB hC
    simp only [smul_apply, smul_eq_mul]
    rw [Measure.prod_prod, slice_apply Θ hA hB, lintegral_const_mul _ (measurable_sliceK Θ B hB),
      mul_assoc]
  have hfin : ∀ n : ℕ, (c • Θ.prod (volume : Measure (Fin (dw + 1) → ℝ)))
      ((Icc (-(n : ℝ)) n ×ˢ Metric.closedBall (0 : ℝ × (Fin dq → ℝ)) n) ×ˢ
        Metric.closedBall (0 : Fin (dw + 1) → ℝ) n) ≠ ∞ := fun n => by
    simp only [smul_apply, smul_eq_mul]
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hct (ENNReal.mul_ne_top
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top).ne
      (isCompact_closedBall _ _).measure_lt_top.ne)
  have hres := ae_leaf_eq_map_fibMeas ℓ hν hΨe _ hlt hg
    (fun y => qc_PsiN hp hfc y.1.1 y.1.2.1 y.1.2.2 y.2)
    (fun h x hx => mem_range_PsiN_of_qc hp hfc h hx) (sliceM Θ) (fun h => c • sliceK Θ h) hσm
    volume (NeZero.ne _) hrect (fun n => Icc (-(n : ℝ)) n)
    (fun n => Metric.closedBall (0 : ℝ × (Fin dq → ℝ)) n)
    (fun n => Metric.closedBall (0 : Fin (dw + 1) → ℝ) n)
    (fun n => measurableSet_Icc) (fun n => Metric.isClosed_closedBall.measurableSet)
    (fun n => Metric.isClosed_closedBall.measurableSet)
    (fun a b hab => Icc_subset_Icc (by simpa using hab) (by simpa using hab))
    (fun a b hab => Metric.closedBall_subset_closedBall (by simpa using hab))
    (fun a b hab => Metric.closedBall_subset_closedBall (by simpa using hab))
    (eq_univ_of_forall fun x => by
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact mem_iUnion.2 ⟨n, (abs_le.1 hn).1, (abs_le.1 hn).2⟩)
    (Metric.iUnion_closedBall_nat _) (Metric.iUnion_closedBall_nat _) hfin
  have hΘc : ∀ A' B, MeasurableSet A' → MeasurableSet B →
      (c • Θ) (A' ×ˢ B) = ∫⁻ h in A', (c • sliceK Θ h) B ∂(sliceM Θ) := fun A' B hA hB => by
    simp only [smul_apply, smul_eq_mul]
    rw [slice_apply Θ hA hB, lintegral_const_mul _ (measurable_sliceK Θ B hB)]
  have hx := (Measure.ae_ennreal_smul_measure_iff hc0).1 (ae_of_ae_slice hσm hΘc hres)
  filter_upwards [hx] with x hxx
  obtain ⟨-, r, hr0, hrt, hκ⟩ := hxx
  refine ae_of_all _ fun u => ?_
  obtain ⟨h, s0⟩ := x
  show ∃ (L : (ℝ × (Fin dq → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin dq → ℝ))) (v : ℝ × (Fin dq → ℝ)) (a : ℝ≥0∞),
    a ≠ 0 ∧ a ≠ ∞ ∧ sliceK Θ h = a • ((D.ζ₀ η (PsiN D p ((h, s0), u))).map fun z => L z + v)
  have hqc : D.qc (PsiN D p ((h, s0), u)) = gq h := qc_PsiN hp hfc h s0.1 s0.2 u
  have hFq : Measurable fun p' => D.F (PsiN D p ((h, s0), u), p') :=
    D.measurable_F.comp (measurable_const.prodMk measurable_id)
  obtain ⟨w0, hw0d⟩ : ∃ w0, w0 = -(recB D p h u + recR D p h s0) := ⟨_, rfl⟩
  obtain ⟨v0, hv0d⟩ : ∃ v0, v0 = -recQ D p h s0 := ⟨_, rfl⟩
  have hθ : D.θc η (PsiN D p ((h, s0), u)) = (r * c) • ((sliceK Θ h).prod volume).map
      (fun z => (recBe hp hfc h z.2 + (recR D p h z.1 + w0), recQe hp hfc h z.1 + v0)) := by
    rw [StratumInputs.CoordData.θc, hqc, hκ, Measure.map_smul _ hFq.aemeasurable, fibMeas,
      Measure.map_map hFq hΨe.measurable,
      Measure.map_map (hFq.comp hΨe.measurable) (measurable_fibMk h), Measure.prod_smul_left,
      Measure.map_smul _ ((hFq.comp hΨe.measurable).comp (measurable_fibMk h)).aemeasurable,
      smul_smul]
    congr 2
    funext z
    simp only [Function.comp_apply, F_PsiN_affine hp hfc, recBe, recQe,
      LinearMap.linearEquivOfInjective_apply, hw0d, hv0d]
  obtain ⟨k, hk0, hkt, hk⟩ := quotMeas_affine (sliceK Θ h) (recBe hp hfc h) (recR D p h) w0
    (recQe hp hfc h) v0
  obtain ⟨a', ha0, hat, ha⟩ := normalize_eq_smul
    (Centered.quotMeas (volume : Measure (Ew dw)) (D.θc η (PsiN D p ((h, s0), u))))
  have hζ : D.ζ₀ η (PsiN D p ((h, s0), u)) =
      (a' * ((r * c) * k)) • (sliceK Θ h).map (fun s => recQe hp hfc h s + v0) := by
    rw [StratumInputs.CoordData.ζ₀, ha, hθ, quotMeas_smul, hk, smul_smul, smul_smul, mul_assoc]
  have hK0 : a' * ((r * c) * k) ≠ 0 := mul_ne_zero ha0 (mul_ne_zero (mul_ne_zero hr0 hc0) hk0)
  have hKt : a' * ((r * c) * k) ≠ ∞ :=
    ENNReal.mul_ne_top hat (ENNReal.mul_ne_top (ENNReal.mul_ne_top hrt hct) hkt)
  have hLm : Measurable fun z : Tq dq => (recQe hp hfc h).symm z + -((recQe hp hfc h).symm v0) :=
    ((recQe hp hfc h).symm.toContinuousLinearEquiv.continuous.measurable).add_const _
  have hLv : Measurable fun s : Tq dq => recQe hp hfc h s + v0 :=
    ((recQe hp hfc h).toContinuousLinearEquiv.continuous.measurable).add_const _
  refine ⟨(recQe hp hfc h).symm, -((recQe hp hfc h).symm v0), (a' * ((r * c) * k))⁻¹,
    ENNReal.inv_ne_zero.2 hKt, ENNReal.inv_ne_top.2 hK0, ?_⟩
  rw [hζ, Measure.map_smul _ hLm.aemeasurable, Measure.map_map hLm hLv, smul_smul,
    ENNReal.inv_mul_cancel hK0 hKt, one_smul]
  have hid : ((fun z : Tq dq => (recQe hp hfc h).symm z + -((recQe hp hfc h).symm v0)) ∘
      fun s => recQe hp hfc h s + v0) = id := by
    funext s
    simp only [Function.comp_apply, map_add, LinearEquiv.symm_apply_apply, id]
    abel
  rw [hid, Measure.map_id]

/-- **The slicing identity (7.8), `SliceLink0`, derived** (tex 2685–2703).  At almost every
center, for almost every point `x = (h, t, z)` of the enlarged centered measure `Θ` of (7.7) and
every free coordinate `u`, the slice of `Θ` at time `h` is, up to an invertible affine change of
`W⁺/W` and a positive finite scalar, the quotient measure `ζ₀` of the larger-coset leaf at the
point `Ψ (x, u)`.  The measure theory is proved: the enlarged leaves are disintegrated by the
larger-coset leaves (`nested_disint`), the time slices of the product structure (7.7) are the
larger-coset leaves (`ae_leaf_eq_map_fibMeas`, uniqueness of disintegration tested on
rectangles) and the quotient measure of an affine image is computed (`quotMeas_affine`).
Hypotheses:
* `I7`, `GD` (G): the inputs of Section 7 and the flat charts (joint measurability, standard
  Borel component space);
* `hPm`, `hPc`, `hP` (D, as in `GeomCoords.StageFrames`): the projection family of the enlarged
  index, measurable, constant on components, and at almost every center the projection killing
  `W⁺` ("the spaces `W`, `W⁺` and the splitting of `W⁺/W` are common to the regular centers over
  the normalized component", tex 2675–2677);
* `hF` (as in `StageFrames`): frame conditions, including a complete component (Lemma 7.2);
* `hFC` (D, `FrameConst`): the same spaces along the time orbit of the origin (tex 2675–2683);
* `hdis` (D): a disintegration of the counting lift over the enlarged index (tex 2685);
* `hΨ` (D): the coordinates are `a_h H_{tv+z+Mu} Z₀` (tex 2681–2683, `PsiN`);
* `h77`: formula (7.7), proved in `Formula77` (`h77_of_secAt`). -/
theorem sliceLink0_of_frames (I7 : Sec7Inputs I.G) (GD : GeomData I) (D : I.CoordData dw dq)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hP : ∀ᵐ q ∂(I.G.lift η), Pf (Z0 I q) = D.Mm q)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame D p) (hFC : ∀ᵐ p ∂(I.G.lift η), FrameConst D p)
    {β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {lc : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) (qcP Pf) β lc)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt)
    (hΨ : ∀ᵐ p ∂(I.G.lift η), Ψ p = PsiN D p)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qcP Pf p) = c • ((theta77 φ (Ψ p) (lc (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (Ψ p)) :
    MixedLine714.SliceLink0 D η (qcP Pf) lc φ Ψ := by
  have := GD.stdCmp
  have := I7.standardBorel
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨g0, g0pos, g0m, g0int⟩ := exists_pos_lintegral_lt_of_sigmaFinite (I.G.lift η)
    one_ne_zero
  set w : I.G.Mt → ℝ≥0∞ := fun x => (g0 x : ℝ≥0∞) with hw
  have hwm : Measurable w := measurable_coe_nnreal_ennreal.comp g0m
  have hw0 : ∀ x, w x ≠ 0 := fun x => by simp [hw, (g0pos x).ne']
  have hwt : ∀ x, w x ≠ ∞ := fun x => ENNReal.coe_ne_top
  have hwi : ∫⁻ x, w x ∂(I.G.lift η) ≠ ∞ := (g0int.trans ENNReal.one_lt_top).ne
  have hdisD := D.dis_spec η I7
  have hfac : ∀ᵐ q ∂(I.G.lift η), qcP Pf q = fqc I (D.qc q) := by
    filter_upwards [hP, hF] with q hq hqF
    exact qcP_eq_fqc Pf hqF.1 hq
  have hnest := nested_disint hdis hdisD (measurable_fqc GD) hfac hwm hw0 hwt hwi
  have hnest' := F77.ae_comp_of_ae_base hdis hnest
  have hwl : ∀ᵐ b ∂β, ∫⁻ x, w x ∂(lc b) ≠ ∞ := by
    have hm : Measurable fun b => ∫⁻ x, w x ∂(lc b) :=
      (Measure.measurable_lintegral hwm).comp hdis.measurable_kappa
    have : ∫⁻ b, ∫⁻ x, w x ∂(lc b) ∂β ≠ ∞ := by rw [← hdis.lintegral_eq hwm]; exact hwi
    exact (ae_lt_top hm this).mono fun b hb => hb.ne
  have hwl' := F77.ae_comp_of_ae_base hdis hwl
  unfold MixedLine714.SliceLink0
  filter_upwards [hnest', hF, hFC, hΨ, h77, hwl'] with p ⟨ν, hν⟩ hp hfc hΨp ⟨c, hc⟩ hwp
  refine sliceLink_at_center I7 GD hp hfc η hν (Ψ p) hΨp _ (fun h0 => ?_) hc hwm hw0 hwp
  rw [h0, theta77_zero]

/-- **`SliceLink0` for the pinned leaves `lcOf`** (the enlarged disintegration chosen by
`StratumInputs.lcOf`, as in the builders), from the same inputs as `sliceLink0_of_frames` and the
measurability of the projection family (`hPm`, D). -/
theorem sliceLink0_lcOf (I7 : Sec7Inputs I.G) (GD : GeomData I) (D : I.CoordData dw dq)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPm : Measurable Pf)
    (hP : ∀ᵐ q ∂(I.G.lift η), Pf (Z0 I q) = D.Mm q)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame D p) (hFC : ∀ᵐ p ∂(I.G.lift η), FrameConst D p)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt)
    (hΨ : ∀ᵐ p ∂(I.G.lift η), Ψ p = PsiN D p)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lcOf I (qcP Pf) η (qcP Pf p) = c • ((theta77 φ (Ψ p) (lcOf I (qcP Pf) η (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (Ψ p)) :
    MixedLine714.SliceLink0 D η (qcP Pf) (lcOf I (qcP Pf) η) φ Ψ := by
  have := I7.standardBorel
  have := StratumInputs.CoordData.measurableEq_index I7 (I := I)
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, κ', -, -, hd⟩ := Centered.exists_kernel_disintegration (I.G.lift η)
    (measurable_qcP hPm)
  obtain ⟨β', hβ'⟩ := lcOf_spec ⟨β, κ', hd⟩
  exact sliceLink0_of_frames I7 GD D η hP hF hFC hβ' φ Ψ hΨ h77

end Main

section GlobalLift

open Meas77 RaysV3 Sheets717D

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

/-- **the good points of the enlarged cosets** (D): the frame conditions at the normalized
component and the projection killing `W⁺` there.  Both depend only on the normalized component,
hence only on the enlarged coset. -/
def GoodF (D : I.CoordData dw dq) (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (x : I.G.Mt) : Prop :=
  NFrame D x ∧ Pf (Z0 I x) = D.Mm (Z0 I x)

lemma complete_of_Z0 {q : I.G.Mt} (h : I.G.comp (Z0 I q) ∈ I.G.completeC) :
    I.G.comp q ∈ I.G.completeC := by
  have : q = SL2.aSL (-nrm I q) • Z0 I q := by
    rw [Z0, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  rw [this]; exact comp_aSL_complete h _

lemma goodF_of_comp_Z0 {D : I.CoordData dw dq}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p') {q q' : I.G.Mt}
    (hc : I.G.comp (Z0 I q') = I.G.comp (Z0 I q)) (hq : GoodF D Pf q) : GoodF D Pf q' := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hq
  have hZ := D.Z_eq_of_comp hc
  have h0 : I.G.comp (Z0 I q) ∈ I.G.completeC := comp_aSL_complete h1 _
  refine ⟨⟨complete_of_Z0 (hc ▸ h0), ?_, fun c => ?_⟩, ?_⟩
  · unfold StratumInputs.CoordData.Full; rw [hZ]; exact h2
  · rw [hZ, I.G.comp_fiber _ _ hc]; exact h3 c
  · rw [hPc _ _ hc, h4, Mm_eq_of_comp D hc.symm]

/-- **independence of the centre of the coordinates (7.7)** (the role of (7.8), tex 2694–2703):
with the canonical origin `Z₀` (least first-row norm in the normalized coset, tex 2679–2680),
two points of the same enlarged coset have the same origin, hence literally the same
coordinates. -/
lemma Zs_eq_of_qcP {D : I.CoordData dw dq}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p') {p q : I.G.Mt}
    (hp : GoodF D Pf p) (hq : qcP Pf q = qcP Pf p) : Zs D q = Zs D p := by
  obtain ⟨hc, hx⟩ := Prod.ext_iff.1 hq
  simp only [qcP] at hc hx
  have hq' := goodF_of_comp_Z0 hPc hc hp
  refine I.G.eq_of_dev_fst_eq (by rw [hp.1.comp_Zs]; exact hp.1.complete0)
    (by rw [hq'.1.comp_Zs, hp.1.comp_Zs, hc]) ?_
  rw [hq'.1.dev_Zs, hp.1.dev_Zs, ← hq'.2, ← hp.2, hx]

lemma PsiN_eq_of_qcP {D : I.CoordData dw dq}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p') {p q : I.G.Mt}
    (hp : GoodF D Pf p) (hq : qcP Pf q = qcP Pf p) : PsiN D q = PsiN D p := by
  funext y; simp only [PsiN, Zs_eq_of_qcP hPc hp hq]

/-- **the coordinates of a good point stay in its enlarged coset** -/
lemma qcP_PsiN {D : I.CoordData dw dq}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p') {p : I.G.Mt}
    (hp : GoodF D Pf p) (y : (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) :
    qcP Pf (PsiN D p y) = qcP Pf p := by
  set H := shift I (Zs D p) (D.Z (Zs D p) *ᵥ cz y.1.2.1 y.1.2.2 y.2) with hH
  have hcH : I.G.comp H = I.G.comp (Z0 I p) := by
    rw [hH, comp_shift hp.1.complete_Zs, hp.1.comp_Zs]
  have hdH : I.G.dev H = ((I.G.dev (Zs D p)).1 + D.Z (Zs D p) *ᵥ cz y.1.2.1 y.1.2.2 y.2,
      (I.G.dev (Zs D p)).2) := dev_shift hp.1.complete_Zs (hp.1.perp_Zs _)
  have hn : nrm I H = 0 := by
    rw [nrm, hdH, hp.1.dev_Zs, norm_dev_Z0, Real.log_one]
  have hZ0 : Z0 I (PsiN D p y) = H := by
    simp only [PsiN]
    rw [Z0_aSL, Z0, hn, SL2.aSL_zero, one_smul]
  simp only [qcP]
  rw [hZ0, hcH]
  refine Prod.ext rfl ?_
  simp only
  rw [hPc _ _ hcH, hp.2, hdH, Matrix.mulVec_add, hp.1.Z_Zs, D.Mm_Z_mulVec hp.1.2.1, add_zero,
    hp.1.dev_Zs, Mm_Mm D hp.1.2.1]

open Classical in
/-- **The global lift `P_L`** ("Lift `g_L` fixing `u` in one frame chosen for the entire
enlarged fiber", tex 2765): at a good point `x`, the lift through the canonical coordinates of
its enlarged coset of the map `G x` of the coordinates `(h, t, z)`; the identity elsewhere. -/
noncomputable def PLglob (D : I.CoordData dw dq)
    (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (Gf : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) → (ℝ × ℝ × (Fin dq → ℝ))) (x : I.G.Mt) : I.G.Mt :=
  if GoodF D Pf x then chartConj (PsiN D x) (Gf x) x else x

/-- **`P_L` preserves every enlarged coset** ("`g_L` fixes the fiber data", tex 2772) -/
lemma qcP_PLglob {D : I.CoordData dw dq}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (Gf : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) → (ℝ × ℝ × (Fin dq → ℝ))) (x : I.G.Mt) :
    qcP Pf (PLglob D Pf Gf x) = qcP Pf x := by
  classical
  unfold PLglob
  split_ifs with hx
  · unfold chartConj
    split_ifs
    · exact qcP_PsiN hPc hx _
    · rfl
  · rfl

/-- **on the enlarged coset of a good point, `P_L` is the chart lift at that point** (independent
of the centre) -/
lemma PLglob_eq_chartConj {D : I.CoordData dw dq}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {Gf : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) → (ℝ × ℝ × (Fin dq → ℝ))}
    (hGf : ∀ x y, qcP Pf x = qcP Pf y → Gf x = Gf y) {p x : I.G.Mt} (hp : GoodF D Pf p)
    (hx : qcP Pf x = qcP Pf p) : PLglob D Pf Gf x = chartConj (PsiN D p) (Gf p) x := by
  classical
  have hgx : GoodF D Pf x := by
    obtain ⟨hc, -⟩ := Prod.ext_iff.1 hx
    exact goodF_of_comp_Z0 hPc hc hp
  unfold PLglob
  simp only [hgx, ↓reduceIte]
  rw [PsiN_eq_of_qcP hPc hp hx, hGf x p hx]

/-- the enlarged coset index is invariant under the diagonal flow -/
lemma qcP_aSL (t : ℝ) (q : I.G.Mt) : qcP Pf (SL2.aSL t • q) = qcP Pf q := by
  simp only [qcP, Z0_aSL]

/-- **(7.10), first formula, at index zero, derived** ("Indeed, `g_L` fixes the fiber data and
preserves the ray, so integrate (7.7)", tex 2772–2773).  `P_L = PLglob` (the lift through the
canonical coordinates of each enlarged coset); `(β, lc)` disintegrates the counting lift over the
enlarged cosets; (7.7) holds at almost every centre (`h77`, E); the maps `G_L` of the coordinates
are constant on enlarged cosets (`hGf`, D: the field is read in the coordinates of the coset) and
preserve the ray `Θ` with multiplier `e^{χ L}` (`hmult`, E: "`g_L` … preserves the ray"; D:
"`χ` is the logarithmic image multiplier at parameter one on each fiber"); `χ` is constant on
enlarged cosets (`hχ`, D); images of measurable sets are measurable (`hPE`, G: the lift is a
Borel injection, "This lift is injective", tex 2775). -/
theorem PLm0_of_fibers (I7 : Sec7Inputs I.G) {D : I.CoordData dw dq}
    (η : Measure (unitAreaLocus A))
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hgood : ∀ᵐ p ∂(I.G.lift η), GoodF D Pf p)
    {β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {lc : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) (qcP Pf) β lc)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt)
    (hΨ : ∀ᵐ p ∂(I.G.lift η), Ψ p = PsiN D p)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qcP Pf p) = c • ((theta77 φ (Ψ p) (lc (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (Ψ p))
    (Gf : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) ≃ᵐ (ℝ × ℝ × (Fin dq → ℝ)))
    (hGf : ∀ x y, qcP Pf x = qcP Pf y → Gf x = Gf y) {χ : I.G.Mt → ℝ} (hχm : Measurable χ)
    (hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y) (L : ℝ)
    (hmult : ∀ᵐ p ∂(I.G.lift η), ∀ S, MeasurableSet S →
      theta77 φ (Ψ p) (lc (qcP Pf p)) (Gf p '' S) =
        ENNReal.ofReal (Real.exp (χ p * L)) * theta77 φ (Ψ p) (lc (qcP Pf p)) S)
    {E : Set I.G.Mt} (hE : MeasurableSet E)
    (hPE : MeasurableSet (PLglob D Pf (fun x => Gf x) '' E)) :
    I.G.lift η (PLglob D Pf (fun x => Gf x) '' E) =
      ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂(I.G.lift η) := by
  have := StratumInputs.CoordData.measurableEq_index I7 (I := I)
  have hGf' : ∀ x y, qcP Pf x = qcP Pf y → (fun z => ⇑(Gf z)) x = (fun z => ⇑(Gf z)) y :=
    fun x y h => by simp only [hGf x y h]
  refine measure_image_of_fiberwise' hdis (qcP_PLglob hPc _) hχm L ?_ hχ hE hPE
  filter_upwards [hgood, hΨ, h77, hmult] with p hp hΨp hc hm
  obtain ⟨c, hc⟩ := hc
  intro S hS hSsub x hx
  have himg : PLglob D Pf (fun x => Gf x) '' S = chartConj (PsiN D p) (Gf p) '' S :=
    image_congr fun y hy => PLglob_eq_chartConj hPc hGf' hp (hSsub hy)
  have hSr : S ⊆ range (PsiN D p) := fun y hy => fiber_subset_range hp.1 hPc hp.2 (hSsub hy)
  rw [hΨp] at hc hm
  have key := PLm_fiber_PsiN I7 hp.1 (theta77 φ (PsiN D p) (lc (qcP Pf p))) c (Gf p) _ hm hSr
  rw [← hc] at key
  rw [himg, key, hχ x p (hSsub hx)]

lemma chartConj_aSL {D : I.CoordData dw dq} {q : I.G.Mt} (hq : NFrame D q)
    {G : (ℝ × ℝ × (Fin dq → ℝ)) → (ℝ × ℝ × (Fin dq → ℝ))}
    (hGs : ∀ (s : ℝ) (b : ℝ × ℝ × (Fin dq → ℝ)), G (b.1 + s, b.2) = ((G b).1 + s, (G b).2))
    (s : ℝ) {y : I.G.Mt} (hy : y ∈ range (PsiN D q)) :
    chartConj (PsiN D q) G (SL2.aSL s • y) = SL2.aSL s • chartConj (PsiN D q) G y := by
  obtain ⟨⟨⟨h, t, z⟩, u⟩, rfl⟩ := hy
  have hinj := hq.injective_PsiN
  rw [aSL_smul_PsiN, chartConj_apply hinj, chartConj_apply hinj]
  have := hGs s (h, t, z)
  simp only at this
  rw [this]
  obtain ⟨h', t', z'⟩ := G (h, t, z)
  rw [aSL_smul_PsiN]

/-- **`P_L` commutes with the diagonal flow** ("In the original marked frame the measure at index
`j` just shifts `h` by `-j`", tex 2700–2701), when the maps `G_L` commute with time shifts (D: for
`r = 0` the flow `g_L` fixes `h`). -/
lemma PLglob_aSL {D : I.CoordData dw dq}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {Gf : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) → (ℝ × ℝ × (Fin dq → ℝ))}
    (hGf : ∀ x y, qcP Pf x = qcP Pf y → Gf x = Gf y)
    (hGs : ∀ x (s : ℝ) (b : ℝ × ℝ × (Fin dq → ℝ)),
      Gf x (b.1 + s, b.2) = ((Gf x b).1 + s, (Gf x b).2)) (s : ℝ) (x : I.G.Mt) :
    PLglob D Pf Gf (SL2.aSL s • x) = SL2.aSL s • PLglob D Pf Gf x := by
  classical
  have hc : I.G.comp (Z0 I (SL2.aSL s • x)) = I.G.comp (Z0 I x) := by rw [Z0_aSL]
  have hZs : Zs D (SL2.aSL s • x) = Zs D x := by simp only [Zs, Z0_aSL]
  have hΨs : PsiN D (SL2.aSL s • x) = PsiN D x := by funext y; simp only [PsiN, hZs]
  by_cases hx : GoodF D Pf x
  · have hx' : GoodF D Pf (SL2.aSL s • x) := goodF_of_comp_Z0 hPc hc hx
    unfold PLglob
    simp only [hx, hx', ↓reduceIte]
    rw [hΨs, hGf _ x (qcP_aSL s x)]
    exact chartConj_aSL hx.1 (hGs x) s (fiber_subset_range hx.1 hPc hx.2 (q' := x) rfl)
  · have hx' : ¬GoodF D Pf (SL2.aSL s • x) := fun h' => hx (goodF_of_comp_Z0 hPc hc.symm h')
    unfold PLglob
    simp only [hx, hx', ↓reduceIte]

/-- **(7.10), first formula, at every index `j`, derived** (transport of `PLm0_of_fibers` by the
diagonal flow, `PLm_rhoLift`). -/
theorem PLm_of_fibers (I7 : Sec7Inputs I.G) {D : I.CoordData dw dq}
    (η : Measure (unitAreaLocus A))
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hgood : ∀ᵐ p ∂(I.G.lift η), GoodF D Pf p)
    {β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {lc : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) (qcP Pf) β lc)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt)
    (hΨ : ∀ᵐ p ∂(I.G.lift η), Ψ p = PsiN D p)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qcP Pf p) = c • ((theta77 φ (Ψ p) (lc (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (Ψ p))
    (Gf : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) ≃ᵐ (ℝ × ℝ × (Fin dq → ℝ)))
    (hGf : ∀ x y, qcP Pf x = qcP Pf y → Gf x = Gf y)
    (hGs : ∀ x (s : ℝ) (b : ℝ × ℝ × (Fin dq → ℝ)),
      Gf x (b.1 + s, b.2) = ((Gf x b).1 + s, (Gf x b).2))
    {χ : I.G.Mt → ℝ} (hχm : Measurable χ)
    (hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y) (L : ℝ)
    (hmult : ∀ᵐ p ∂(I.G.lift η), ∀ S, MeasurableSet S →
      theta77 φ (Ψ p) (lc (qcP Pf p)) (Gf p '' S) =
        ENNReal.ofReal (Real.exp (χ p * L)) * theta77 φ (Ψ p) (lc (qcP Pf p)) S)
    (hPE : ∀ E, MeasurableSet E → MeasurableSet (PLglob D Pf (fun x => Gf x) '' E))
    (j : ℕ) {E : Set I.G.Mt} (hE : MeasurableSet E) :
    Sheets717.rhoLift I.G η j (PLglob D Pf (fun x => Gf x) '' E) =
      ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂(Sheets717.rhoLift I.G η j) := by
  have hGf' : ∀ x y, qcP Pf x = qcP Pf y → (fun z => ⇑(Gf z)) x = (fun z => ⇑(Gf z)) y :=
    fun x y h => by simp only [hGf x y h]
  have hEj : MeasurableSet ((fun x => SL2.aSL (-(j : ℝ)) • x) ⁻¹' E) :=
    (I.G.continuous_smul_const _).measurable hE
  have h0 := PLm0_of_fibers I7 η hPc hgood hdis φ Ψ hΨ h77 Gf hGf hχm hχ L hmult hEj
    (hPE _ hEj)
  have h1 := PLm_rhoLift η j (PLglob D Pf (fun x => Gf x)) χ L E h0
  have hP : (fun x => SL2.aSL (-(j : ℝ)) • PLglob D Pf (fun x => Gf x) (SL2.aSL (j : ℝ) • x)) =
      PLglob D Pf (fun x => Gf x) := by
    funext x
    rw [PLglob_aSL hPc hGf' hGs, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  have hχa : ∀ x : I.G.Mt, χ (SL2.aSL (j : ℝ) • x) = χ x := fun x => hχ _ _ (qcP_aSL _ x)
  rw [hP] at h1
  simp only [hχa] at h1
  exact h1

end GlobalLift

end StratumPart

end SlicePL
end RationalBilliards
