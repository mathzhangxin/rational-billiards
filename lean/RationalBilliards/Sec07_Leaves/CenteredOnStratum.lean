/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.SeveralBranches
import Mathlib.Probability.Kernel.WithDensity

/-!
# Centered measures and larger-coset data on the stratum (Sections 7.3–7.5)

The centred measures of Section 7.3 on the marked cover: `CoordData`, a measurable frame of `W`,
the scalar direction `e` and a frame of `Q`, constant on the components (tex 2457–2499); the good
centres, where the sum (7.3) is direct (`CoordData.Good`); a frame of `Q = K ⊖ S(η)` (`exists_ιQ`,
Definition 7.4).
-/

open MeasureTheory Measure Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Centered

section FinInter

variable {X : Type*}

/-- The finite intersections of members of a family of sets. -/
def finInter (𝒞 : Set (Set X)) : Set (Set X) :=
  range fun s : Finset 𝒞 => ⋂ i ∈ s, (i : Set X)

lemma countable_finInter {𝒞 : Set (Set X)} (h : 𝒞.Countable) : (finInter 𝒞).Countable := by
  have : Countable 𝒞 := h.to_subtype
  exact countable_range _

lemma subset_finInter (𝒞 : Set (Set X)) : 𝒞 ⊆ finInter 𝒞 := fun E hE =>
  ⟨{⟨E, hE⟩}, by simp⟩

lemma isPiSystem_finInter (𝒞 : Set (Set X)) : IsPiSystem (finInter 𝒞) := by
  classical
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
  exact ⟨s ∪ t, Finset.set_biInter_inter s t _⟩

lemma measurableSet_of_mem_finInter [MeasurableSpace X] {𝒞 : Set (Set X)}
    (h : ∀ E ∈ 𝒞, MeasurableSet E) {E : Set X} (hE : E ∈ finInter 𝒞) : MeasurableSet E := by
  obtain ⟨s, rfl⟩ := hE
  exact Finset.measurableSet_biInter s fun i _ => h i i.2

end FinInter

section Eq

variable {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E]

/-- **Equality of two measurable families of measures is a measurable condition**, among the
measures finite on the members of a countable measurable cover `B` (here: closed balls).  The
countable test family is the finite intersections of a countable generating family, cut by the
cover. -/
theorem measurableSet_setOf_eq {f g : Y → Measure E} (hf : Measurable f) (hg : Measurable g)
    (B : ℕ → Set E) (hB : ∀ n, MeasurableSet (B n)) (hBu : ⋃ n, B n = univ) :
    MeasurableSet {p | (∀ n, f p (B n) < ∞) ∧ (∀ n, g p (B n) < ∞) ∧ f p = g p} := by
  set C := finInter (MeasurableSpace.countableGeneratingSet E) with hC
  have hCm : ∀ S ∈ C, MeasurableSet S := fun S hS => measurableSet_of_mem_finInter
    (fun F hF => MeasurableSpace.measurableSet_countableGeneratingSet hF) hS
  have hCc : C.Countable := countable_finInter MeasurableSpace.countable_countableGeneratingSet
  have hgen : ‹MeasurableSpace E› = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := E)]
      exact MeasurableSpace.generateFrom_mono (subset_finInter _)
    · exact MeasurableSpace.generateFrom_le hCm
  have key : {p | (∀ n, f p (B n) < ∞) ∧ (∀ n, g p (B n) < ∞) ∧ f p = g p} =
      {p | (∀ n, f p (B n) < ∞) ∧ (∀ n, g p (B n) < ∞) ∧
        ∀ n, f p (B n) = g p (B n) ∧ ∀ S ∈ C, f p (S ∩ B n) = g p (S ∩ B n)} := by
    ext p
    simp only [mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun n => ⟨by rw [h3], fun S _ => by rw [h3]⟩⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩⟩
    refine (Measure.ext_iff_of_iUnion_eq_univ hBu).2 fun n => ?_
    have : IsFiniteMeasure ((f p).restrict (B n)) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact h1 n⟩
    refine ext_of_generate_finite C hgen (isPiSystem_finInter _) (fun S hS => ?_) ?_
    · rw [Measure.restrict_apply (hCm S hS), Measure.restrict_apply (hCm S hS)]
      exact (h3 n).2 S hS
    · simp only [Measure.restrict_apply_univ]
      exact (h3 n).1
  rw [key]
  have hfB : ∀ S, MeasurableSet S → Measurable fun p => f p S := fun S hS =>
    (Measure.measurable_coe hS).comp hf
  have hgB : ∀ S, MeasurableSet S → Measurable fun p => g p S := fun S hS =>
    (Measure.measurable_coe hS).comp hg
  have key2 : {p | (∀ n, f p (B n) < ∞) ∧ (∀ n, g p (B n) < ∞) ∧
        ∀ n, f p (B n) = g p (B n) ∧ ∀ S ∈ C, f p (S ∩ B n) = g p (S ∩ B n)} =
      (⋂ n, {p | f p (B n) < ∞}) ∩ ((⋂ n, {p | g p (B n) < ∞}) ∩
        ⋂ n, ({p | f p (B n) = g p (B n)} ∩ ⋂ S ∈ C, {p | f p (S ∩ B n) = g p (S ∩ B n)})) := by
    ext p
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [key2]
  refine (MeasurableSet.iInter fun n => measurableSet_lt (hfB _ (hB n)) measurable_const).inter
    ((MeasurableSet.iInter fun n => measurableSet_lt (hgB _ (hB n)) measurable_const).inter
      (MeasurableSet.iInter fun n => (measurableSet_eq_fun (hfB _ (hB n)) (hgB _ (hB n))).inter
        (MeasurableSet.biInter hCc fun S hS => ?_)))
  exact measurableSet_eq_fun (hfB _ ((hCm S hS).inter (hB n)))
    (hgB _ ((hCm S hS).inter (hB n)))

end Eq

section Kernel

variable {Y X Z : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]

/-- Images of an s-finite kernel under a jointly measurable map depend measurably on the
parameter. -/
theorem measurable_map_kernel (κ : Kernel Y X) [IsSFiniteKernel κ] {F : Y × X → Z}
    (hF : Measurable F) : Measurable fun p => (κ p).map (fun x => F (p, x)) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have h : ∀ p, (κ p).map (fun x => F (p, x)) E = κ p (Prod.mk p ⁻¹' (F ⁻¹' E)) := fun p => by
    rw [Measure.map_apply (show Measurable fun x => F (p, x) from
      hF.comp measurable_prodMk_left) hE]; rfl
  simp_rw [h]
  exact Kernel.measurable_kernel_prodMk_left (hF hE)

/-- A measurable scalar multiple of a measurable family of measures is measurable. -/
theorem measurable_smul_family {c : Y → ℝ≥0∞} (hc : Measurable c) {f : Y → Measure X}
    (hf : Measurable f) : Measurable fun p => c p • f p := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp only [smul_apply, smul_eq_mul]
  exact hc.mul ((Measure.measurable_coe hE).comp hf)

end Kernel

section Disint

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]

/-- Changing the leaves of a fiber disintegration on a measurable null set of labels (to `0`)
gives a fiber disintegration. -/
theorem _root_.RationalBilliards.IsFiberDisintegration.zero_on {m : Measure X} {π : X → B}
    {β : Measure B}
    {κ : B → Measure X} (h : IsFiberDisintegration m π β κ) {N : Set B} (hN : MeasurableSet N)
    (hN0 : β N = 0) :
    IsFiberDisintegration m π β (fun b => N.indicator (fun _ => (0 : Measure X)) b +
      Nᶜ.indicator κ b) := by
  classical
  have e : ∀ b, N.indicator (fun _ => (0 : Measure X)) b + Nᶜ.indicator κ b =
      if b ∈ N then 0 else κ b := fun b => by
    by_cases hb : b ∈ N <;> simp [hb]
  simp_rw [e]
  refine ⟨h.measurable_proj, fun E hE => ?_, fun E hE => ?_, fun b A hA hb => ?_⟩
  · have : (fun b => (if b ∈ N then (0 : Measure X) else κ b) E) =
        N.piecewise (fun _ => 0) (fun b => κ b E) := by
      funext b; by_cases hb : b ∈ N <;> simp [hb, Set.piecewise]
    rw [this]
    exact Measurable.piecewise hN measurable_const (h.measurable_leaf E hE)
  · rw [h.measure_eq E hE]
    refine lintegral_congr_ae ?_
    have : ∀ᵐ b ∂β, b ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [this] with b hb
    simp [hb]
  · by_cases hbN : b ∈ N
    · simp [hbN]
    · simp only [hbN, ↓reduceIte]
      exact h.fiber b A hA hb

/-- **A disintegration by an s-finite kernel** (Section 7.3, (7.1), tex 2369–2378): for a
σ-finite measure on a standard Borel space and a measurable label map into a space with measurable
diagonal, the leaves of `exists_isFiberDisintegration` (`m_b = w⁻¹ p_b`) can be taken to form an
s-finite kernel (the weighted leaves `p_b` are a finite kernel after discarding a null set of
labels; then divide by the weight). -/
theorem exists_kernel_disintegration [StandardBorelSpace X] [MeasurableEq B] (m : Measure X)
    [SigmaFinite m] {π : X → B} (hπ : Measurable π) :
    ∃ (β : Measure B) (κ : Kernel B X), IsFiniteMeasure β ∧ IsSFiniteKernel κ ∧
      IsFiberDisintegration m π β κ := by
  classical
  obtain ⟨β, κ, hβfin, -, hdis, -, w, hwm, hw0, hwtop, hprob⟩ := exists_isFiberDisintegration m hπ
  set c : B → ℝ≥0∞ := fun b => ∫⁻ x, w x ∂(κ b) with hc
  have hcm : Measurable c := (Measure.measurable_lintegral hwm).comp hdis.measurable_kappa
  set N : Set B := {b | 1 < c b} with hN
  have hNm : MeasurableSet N := measurableSet_lt measurable_const hcm
  have hN0 : β N = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hprob] with b hb
    have h1 := hb.measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    simp only [hN, mem_ofPred_eq, not_lt]
    exact h1.le
  have hdis1 := hdis.zero_on hNm hN0
  set κ1 : B → Measure X := fun b => N.indicator (fun _ => (0 : Measure X)) b +
    Nᶜ.indicator κ b with hκ1
  have e1 : ∀ b, κ1 b = if b ∈ N then 0 else κ b := fun b => by
    by_cases hb : b ∈ N <;> simp [hκ1, hb]
  have hK1m : Measurable fun b => (κ1 b).withDensity w := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    simp_rw [withDensity_apply _ hE, ← lintegral_indicator hE]
    exact (Measure.measurable_lintegral (hwm.indicator hE)).comp hdis1.measurable_kappa
  set K1 : Kernel B X := ⟨fun b => (κ1 b).withDensity w, hK1m⟩ with hK1
  have hK1app : ∀ b, K1 b = (κ1 b).withDensity w := fun b => rfl
  have hK1fin : IsFiniteKernel K1 := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun b => ?_⟩⟩
    rw [hK1app, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, e1]
    by_cases hb : b ∈ N
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      simpa [hN, hc] using hb
  set K2 : Kernel B X := Kernel.withDensity K1 fun _ x => (w x)⁻¹ with hK2
  have hK2s : IsSFiniteKernel K2 :=
    Kernel.IsSFiniteKernel.withDensity K1 fun _ x => ENNReal.inv_ne_top.2 (hw0 x)
  have hwm'' : Measurable (Function.uncurry fun (_ : B) (x : X) => (w x)⁻¹) :=
    hwm.inv.comp measurable_snd
  have hK2app : ∀ b, K2 b = κ1 b := fun b => by
    rw [hK2, Kernel.withDensity_apply _ hwm'', hK1app]
    have hinv : (fun x => (w x)⁻¹) = w⁻¹ := rfl
    rw [hinv, ← withDensity_mul _ hwm hwm.inv]
    have : (w * w⁻¹) = 1 := funext fun x => by
      simp [ENNReal.mul_inv_cancel (hw0 x) (hwtop x)]
    rw [this, withDensity_one]
  refine ⟨β, K2, hβfin, hK2s, ?_⟩
  have : (⇑K2) = κ1 := funext hK2app
  rw [this]
  exact hdis1

end Disint

section Transfer

variable {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E]

/-- **Transfer of a ray invariance through injective coordinates.**  Let `θ` be carried by a
measurable set `S` on which the coordinate map `F` is injective with a measurable left inverse
`g`, and let `R` map `S` into itself and act there as the translation by `v` in the coordinates.
If the image `F_* θ` is moved by the translation to `c` times itself, then `R_* θ = c θ`. -/
theorem map_eq_smul_of_coords [Add E] [MeasurableAdd E] {θ : Measure Y} {S : Set Y}
    (hθS : θ Sᶜ = 0) {F : Y → E} (hF : Measurable F) {g : E → Y}
    (hg : Measurable g) (hgF : ∀ y ∈ S, g (F y) = y) {R : Y → Y}
    (hRS : ∀ y ∈ S, R y ∈ S) {v : E} (hRF : ∀ y ∈ S, F (R y) = F y + v) {c : ℝ≥0∞}
    (h : (θ.map F).map (· + v) = c • θ.map F) : θ.map R = c • θ := by
  have hae : ∀ᵐ y ∂θ, y ∈ S := measure_eq_zero_iff_ae_notMem.1 hθS |>.mono fun y hy => by
    simpa using hy
  have h1 : θ.map (g ∘ F) = θ := by
    have e : θ.map (g ∘ F) = θ.map id :=
      Measure.map_congr (hae.mono fun y hy => by simp [hgF y hy])
    rw [e, Measure.map_id]
  have h2 : θ.map R = θ.map (g ∘ (· + v) ∘ F) := by
    refine Measure.map_congr (hae.mono fun y hy => ?_)
    simp only [Function.comp_apply]
    rw [← hRF y hy, hgF _ (hRS y hy)]
  rw [h2, ← Measure.map_map hg ((measurable_add_const v).comp hF),
    ← Measure.map_map (measurable_add_const v) hF, h, Measure.map_smul, Measure.map_map hg hF, h1]
  exact hg.aemeasurable

/-- A measurable left inverse of a measurable map injective on a measurable subset of a standard
Borel space. -/
theorem exists_leftInverse_on [StandardBorelSpace Y]
    [MeasurableSpace.CountablySeparated E] [Nonempty Y] {S : Set Y} (hS : MeasurableSet S)
    {F : Y → E} (hF : Measurable F) (hinj : InjOn F S) :
    ∃ g : E → Y, Measurable g ∧ ∀ y ∈ S, g (F y) = y := by
  have : StandardBorelSpace S := hS.standardBorel
  have hemb : MeasurableEmbedding (S.domRestrict F) :=
    (hF.comp measurable_subtypeVal).measurableEmbedding
      (fun a b hab => Subtype.ext (hinj a.2 b.2 hab))
  obtain ⟨g, hg, hgF⟩ := hemb.exists_measurable_extend measurable_subtypeVal
    (fun _ => inferInstance)
  exact ⟨g, hg, fun y hy => congrFun hgF ⟨y, hy⟩⟩

end Transfer

section Product

variable {G T : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T]

/-- The normalized bump in the `W` coordinate ("a compact bump function of integral one in the
`W` coordinate", tex 2473–2474): the indicator of the closed unit ball divided by its volume. -/
noncomputable def bump (μG : Measure G) : G → ℝ≥0∞ :=
  (Metric.closedBall (0 : G) 1).indicator fun _ => (μG (Metric.closedBall (0 : G) 1))⁻¹

omit [NormedSpace ℝ G] [FiniteDimensional ℝ G] in
lemma measurable_bump (μG : Measure G) : Measurable (bump μG) :=
  measurable_const.indicator Metric.isClosed_closedBall.measurableSet

lemma lintegral_bump (μG : Measure G) [μG.IsAddHaarMeasure] : ∫⁻ u, bump μG u ∂μG = 1 := by
  have h0 : μG (Metric.closedBall (0 : G) 1) ≠ 0 :=
    (Metric.measure_closedBall_pos μG 0 one_pos).ne'
  have htop : μG (Metric.closedBall (0 : G) 1) ≠ ∞ :=
    (isCompact_closedBall (0 : G) 1).measure_lt_top.ne
  rw [bump, lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
    ENNReal.inv_mul_cancel h0 htop]

/-- **The measure on `W⁺/W` of a larger-coset leaf** (tex 2473–2474: "On the larger coset we
have the product of volume in `W` and a Radon measure on `W⁺/W`.  Recover the latter measure
using a compact bump function of integral one in the `W` coordinate"). -/
noncomputable def quotMeas (μG : Measure G) (θ : Measure (G × T)) : Measure T :=
  (θ.withDensity fun z => bump μG z.1).map Prod.snd

/-- **Ray invariance passes from the quotient measure to the product** (the reading of `J_x` on
the larger coset, Definition 7.12 with (7.3)): if `θ` on `G × T` is invariant under all
translations of the first coordinate and finite on the sets `closedBall 0 n ×ˢ closedBall 0 n`,
then a translation of the second coordinate moving the quotient measure to `c` times itself moves
`θ` to `c θ`.  Proof: `θ = μG ⊗ quotMeas θ` (`eq_haar_prod_of_translation_invariant`). -/
theorem map_snd_add_eq_smul (μG : Measure G) [μG.IsAddHaarMeasure] (θ : Measure (G × T))
    (hinv : ∀ a : G, θ.map (fun p : G × T => (p.1 + a, p.2)) = θ)
    (hfin : ∀ n : ℕ, θ (Metric.closedBall (0 : G) n ×ˢ Metric.closedBall (0 : T) n) ≠ ∞)
    {u : T} {c : ℝ≥0∞} (h : (quotMeas μG θ).map (· + u) = c • quotMeas μG θ) :
    θ.map (fun p : G × T => (p.1, p.2 + u)) = c • θ := by
  obtain ⟨hσ, hθ⟩ := eq_haar_prod_of_translation_invariant μG θ hinv
    (fun n => Metric.closedBall (0 : T) n) (fun n => Metric.isClosed_closedBall.measurableSet)
    (fun i j hij => Metric.closedBall_subset_closedBall (by exact_mod_cast hij))
    (by
      refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨n, by simpa using hn⟩)
    hfin (bump μG) (measurable_bump μG) (lintegral_bump μG)
  change SigmaFinite (quotMeas μG θ) at hσ
  change θ = μG.prod (quotMeas μG θ) at hθ
  have hf : (fun p : G × T => (p.1, p.2 + u)) = Prod.map id (· + u) := rfl
  rw [hf, hθ, ← Measure.map_prod_map _ _ measurable_id (measurable_add_const u), Measure.map_id,
    h, Measure.prod_smul_right]

/-- Normalization of a measure on `T` by its mass of the closed unit ball, when this mass is
positive and finite ("normalize by a nonnegative continuous compactly supported test function
strictly positive near zero", tex 2534–2536; the indicator of the unit ball is used). -/
noncomputable def normalize (ν : Measure T) : Measure T :=
  if ν (Metric.closedBall (0 : T) 1) ≠ 0 ∧ ν (Metric.closedBall (0 : T) 1) ≠ ∞ then
    (ν (Metric.closedBall (0 : T) 1))⁻¹ • ν else ν

lemma measurable_normalize : Measurable (normalize (T := T)) := by
  classical
  have hB : MeasurableSet (Metric.closedBall (0 : T) 1) :=
    Metric.isClosed_closedBall.measurableSet
  have hc : Measurable fun ν : Measure T => ν (Metric.closedBall (0 : T) 1) :=
    Measure.measurable_coe hB
  have hS : MeasurableSet {ν : Measure T | ν (Metric.closedBall (0 : T) 1) ≠ 0 ∧
      ν (Metric.closedBall (0 : T) 1) ≠ ∞} :=
    ((measurableSet_singleton 0).preimage hc).compl.inter
      ((measurableSet_singleton ∞).preimage hc).compl
  have : normalize (T := T) = Set.piecewise {ν : Measure T |
      ν (Metric.closedBall (0 : T) 1) ≠ 0 ∧ ν (Metric.closedBall (0 : T) 1) ≠ ∞}
      (fun ν => (ν (Metric.closedBall (0 : T) 1))⁻¹ • ν) id := by
    funext ν
    simp only [normalize, Set.piecewise, mem_ofPred_eq, id]
  rw [this]
  exact Measurable.piecewise hS (measurable_smul_family hc.inv measurable_id) measurable_id

omit [BorelSpace T] in
/-- The normalized measure is a positive finite multiple of the measure. -/
lemma normalize_eq (ν : Measure T) : ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ∞ ∧ normalize ν = a • ν := by
  unfold normalize
  split_ifs with h
  · exact ⟨_, ENNReal.inv_ne_zero.2 h.2, ENNReal.inv_ne_top.2 h.1, rfl⟩
  · exact ⟨1, one_ne_zero, ENNReal.one_ne_top, (one_smul _ _).symm⟩

/-- A ray is preserved by a map iff it is preserved after a positive finite rescaling. -/
lemma preservesRay_smul_iff {X : Type*} [MeasurableSpace X] {ν : Measure X} {a : ℝ≥0∞}
    (ha : a ≠ 0) (ha' : a ≠ ∞) {f : X → X} (hf : Measurable f) :
    PreservesRay (a • ν) f ↔ PreservesRay ν f := by
  constructor
  · rintro ⟨c, hc, hc', h⟩
    refine ⟨c, hc, hc', ?_⟩
    rw [Measure.map_smul a hf.aemeasurable] at h
    have := congrArg (fun μ => a⁻¹ • μ) h
    simp only [smul_smul] at this
    rwa [ENNReal.inv_mul_cancel ha ha', one_smul, mul_comm c a, ← mul_assoc,
      ENNReal.inv_mul_cancel ha ha', one_mul] at this
  · rintro ⟨c, hc, hc', h⟩
    refine ⟨c, hc, hc', ?_⟩
    rw [Measure.map_smul a hf.aemeasurable, h, smul_smul, smul_smul, mul_comm]

/-- The point mass at the origin has trivial ray stabilizer under translations. -/
lemma eq_zero_of_preservesRay_dirac {v : T} (h : PreservesRay (Measure.dirac (0 : T))
    (fun x => v + x)) : v = 0 := by
  obtain ⟨c, hc, -, h⟩ := h
  by_contra hv
  have h1 := congrArg (fun μ : Measure T => μ {0}) h
  rw [Measure.map_dirac' (measurable_const_add v), add_zero, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)] at h1
  simp [Set.indicator, hv] at h1
  exact hc h1.symm

/-- A measure finite on the closed balls about `0` is locally finite. -/
theorem isLocallyFiniteMeasure_of_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] (θ : Measure E) (h : ∀ n : ℕ, θ (Metric.closedBall 0 n) < ∞) :
    IsLocallyFiniteMeasure θ := by
  refine ⟨fun z => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (‖z‖ + 1)
  refine ⟨Metric.closedBall z 1, Metric.closedBall_mem_nhds z one_pos,
    (measure_mono (Metric.closedBall_subset_closedBall' ?_)).trans_lt (h n)⟩
  rw [dist_zero_right]
  linarith

end Product

section Unique

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]

/-- The integral form of (7.1): `∫ f dm = ∫∫ f dm_b dβ(b)`. -/
theorem _root_.RationalBilliards.IsFiberDisintegration.lintegral_eq {m : Measure X} {π : X → B}
    {β : Measure B} {κ : B → Measure X} (h : IsFiberDisintegration m π β κ) {f : X → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f x ∂m = ∫⁻ b, ∫⁻ x, f x ∂(κ b) ∂β := by
  have hm : m = β.bind κ := Measure.ext fun E hE => by
    rw [h.measure_eq E hE, Measure.bind_apply hE h.measurable_kappa.aemeasurable]
  rw [hm, Measure.lintegral_bind h.measurable_kappa.aemeasurable hf.aemeasurable]

/-- Integrals over a set cut by a union of fibers. -/
theorem _root_.RationalBilliards.IsFiberDisintegration.setLIntegral_inter_preimage
    {m : Measure X} {π : X → B} {β : Measure B} {κ : B → Measure X}
    (h : IsFiberDisintegration m π β κ) {w : X → ℝ≥0∞} {E : Set X} {A : Set B}
    (hA : MeasurableSet A) (b : B) :
    ∫⁻ x in E ∩ π ⁻¹' A, w x ∂(κ b) = A.indicator (fun b => ∫⁻ x in E, w x ∂(κ b)) b := by
  by_cases hb : b ∈ A
  · rw [indicator_of_mem hb]
    refine setLIntegral_congr (ae_eq_set.2 ⟨?_, ?_⟩)
    · rw [sdiff_eq_empty.2 inter_subset_left, measure_empty]
    · have h0 : κ b (π ⁻¹' A)ᶜ = 0 := by
        rw [← preimage_compl]
        exact h.fiber b Aᶜ hA.compl (by simpa using hb)
      refine measure_mono_null (fun x hx => ?_) h0
      exact fun hxA => hx.2 ⟨hx.1, hxA⟩
  · rw [indicator_of_notMem hb]
    exact setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_right
      (h.fiber b A hA hb))

/-- `∫_{E ∩ π⁻¹A} w dm = ∫_A ∫_E w dm_b dβ`. -/
theorem _root_.RationalBilliards.IsFiberDisintegration.setLIntegral_eq {m : Measure X}
    {π : X → B} {β : Measure B} {κ : B → Measure X} (h : IsFiberDisintegration m π β κ)
    {w : X → ℝ≥0∞} (hw : Measurable w) {E : Set X} (hE : MeasurableSet E) {A : Set B}
    (hA : MeasurableSet A) :
    ∫⁻ x in E ∩ π ⁻¹' A, w x ∂m = ∫⁻ b in A, ∫⁻ x in E, w x ∂(κ b) ∂β := by
  have hEA : MeasurableSet (E ∩ π ⁻¹' A) := hE.inter (h.measurable_proj hA)
  rw [← lintegral_indicator hEA, h.lintegral_eq (hw.indicator hEA), ← lintegral_indicator hA]
  refine lintegral_congr fun b => ?_
  rw [lintegral_indicator hEA, h.setLIntegral_inter_preimage hA b]

/-- **Uniqueness of the leaves up to a scalar** (the leaves of (7.1) are determined up to
positive factors: "Independence of the weight", Lemma 7.7): two fiber disintegrations of the
same measure over the same map have proportional leaves almost everywhere.  `w` is a weight with
`∫ w dm < ∞` (it exists for σ-finite `m`). -/
theorem ae_eq_smul_of_disint [MeasurableSpace.CountablyGenerated X] {m : Measure X} {π : X → B}
    {β β₀ : Measure B} {κ κ₀ : B → Measure X} (h : IsFiberDisintegration m π β κ)
    (h₀ : IsFiberDisintegration m π β₀ κ₀) {w : X → ℝ≥0∞} (hw : Measurable w)
    (hw0 : ∀ x, w x ≠ 0) (hwtop : ∀ x, w x ≠ ∞) (hwm : ∫⁻ x, w x ∂m ≠ ∞) :
    ∀ᵐ b ∂β, ∃ r : ℝ≥0∞, κ b = r • κ₀ b := by
  set g : Set X → B → ℝ≥0∞ := fun E b => ∫⁻ x in E, w x ∂(κ b) with hg
  set g₀ : Set X → B → ℝ≥0∞ := fun E b => ∫⁻ x in E, w x ∂(κ₀ b) with hg₀
  have hgm : ∀ E, MeasurableSet E → Measurable (g E) := fun E hE => by
    simp_rw [hg, ← lintegral_indicator hE]
    exact (Measure.measurable_lintegral (hw.indicator hE)).comp h.measurable_kappa
  have hg₀m : ∀ E, MeasurableSet E → Measurable (g₀ E) := fun E hE => by
    simp_rw [hg₀, ← lintegral_indicator hE]
    exact (Measure.measurable_lintegral (hw.indicator hE)).comp h₀.measurable_kappa
  have key : ∀ E, MeasurableSet E → ∀ A, MeasurableSet A →
      ∫⁻ b in A, g E b ∂β = ∫⁻ b in A, g₀ E b ∂β₀ := fun E hE A hA => by
    rw [← h.setLIntegral_eq hw hE hA, h₀.setLIntegral_eq hw hE hA]
  set c : B → ℝ≥0∞ := fun b => ∫⁻ x, w x ∂(κ b) with hc
  set c₀ : B → ℝ≥0∞ := fun b => ∫⁻ x, w x ∂(κ₀ b) with hc₀
  have hgu : ∀ b, g univ b = c b := fun b => setLIntegral_univ _
  have hg₀u : ∀ b, g₀ univ b = c₀ b := fun b => setLIntegral_univ _
  have hcm : Measurable c := by
    have := hgm univ MeasurableSet.univ
    rwa [funext hgu] at this
  have hc₀m : Measurable c₀ := by
    have := hg₀m univ MeasurableSet.univ
    rwa [funext hg₀u] at this
  set ν := β.withDensity c with hνdef
  have hν : ν = β₀.withDensity c₀ := Measure.ext fun A hA => by
    rw [withDensity_apply _ hA, withDensity_apply _ hA]
    have := key univ MeasurableSet.univ A hA
    simp only [g, g₀, setLIntegral_univ] at this
    exact this
  have hint : ∫⁻ b, c b ∂β = ∫⁻ x, w x ∂m := by
    have := h.setLIntegral_eq hw MeasurableSet.univ MeasurableSet.univ
    simp only [preimage_univ, inter_univ, Measure.restrict_univ] at this
    exact this.symm
  have hint₀ : ∫⁻ b, c₀ b ∂β₀ = ∫⁻ x, w x ∂m := by
    have := h₀.setLIntegral_eq hw MeasurableSet.univ MeasurableSet.univ
    simp only [preimage_univ, inter_univ, Measure.restrict_univ] at this
    exact this.symm
  have hνfin : IsFiniteMeasure ν := ⟨by
    rw [hνdef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hint]
    exact hwm.lt_top⟩
  have hctop : ∀ᵐ b ∂β, c b ≠ ∞ := ae_lt_top hcm (hint ▸ hwm) |>.mono fun b hb => hb.ne
  have hc₀top : ∀ᵐ b ∂β₀, c₀ b ≠ ∞ := ae_lt_top hc₀m (hint₀ ▸ hwm) |>.mono fun b hb => hb.ne
  have hgle : ∀ E b, g E b ≤ c b := fun E b => setLIntegral_le_lintegral E (fun x => w x)
  have hg₀le : ∀ E b, g₀ E b ≤ c₀ b := fun E b => setLIntegral_le_lintegral E (fun x => w x)
  -- the normalized masses agree `ν`-almost everywhere
  have hu : ∀ E, MeasurableSet E → (fun b => g E b / c b) =ᵐ[ν] fun b => g₀ E b / c₀ b := by
    intro E hE
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((hgm E hE).div hcm)
      ((hg₀m E hE).div hc₀m) fun A hA _ => ?_
    have e1 : ∫⁻ b in A, g E b / c b ∂ν = ∫⁻ b in A, g E b ∂β := by
      rw [hνdef]
      change ∫⁻ b in A, (g E / c) b ∂(β.withDensity c) = _
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hcm ((hgm E hE).div hcm) hA]
      refine setLIntegral_congr_fun_ae hA (hctop.mono fun b hb _ => ?_)
      simp only [Pi.mul_apply, Pi.div_apply]
      by_cases h0 : c b = 0
      · have : g E b = 0 := le_antisymm (h0 ▸ hgle E b) zero_le
        simp [h0, this]
      · rw [mul_comm, ENNReal.div_mul_cancel h0 hb]
    have e2 : ∫⁻ b in A, g₀ E b / c₀ b ∂ν = ∫⁻ b in A, g₀ E b ∂β₀ := by
      rw [hν]
      change ∫⁻ b in A, (g₀ E / c₀) b ∂(β₀.withDensity c₀) = _
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hc₀m ((hg₀m E hE).div hc₀m) hA]
      refine setLIntegral_congr_fun_ae hA (hc₀top.mono fun b hb _ => ?_)
      simp only [Pi.mul_apply, Pi.div_apply]
      by_cases h0 : c₀ b = 0
      · have : g₀ E b = 0 := le_antisymm (h0 ▸ hg₀le E b) zero_le
        simp [h0, this]
      · rw [mul_comm, ENNReal.div_mul_cancel h0 hb]
    rw [e1, e2, key E hE A hA]
  set C := finInter (MeasurableSpace.countableGeneratingSet X)
  have hCm : ∀ S ∈ C, MeasurableSet S := fun S hS => measurableSet_of_mem_finInter
    (fun F hF => MeasurableSpace.measurableSet_countableGeneratingSet hF) hS
  have hCc : C.Countable := countable_finInter MeasurableSpace.countable_countableGeneratingSet
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := X)]
      exact MeasurableSpace.generateFrom_mono (subset_finInter _)
    · exact MeasurableSpace.generateFrom_le hCm
  have hall : ∀ᵐ b ∂ν, ∀ E ∈ C, g E b / c b = g₀ E b / c₀ b :=
    (ae_ball_iff hCc).2 fun E hE => hu E (hCm E hE)
  have hpos : ∀ᵐ b ∂ν, c b ≠ 0 ∧ c b ≠ ∞ := by
    have h1 : ν (c ⁻¹' {0}) = 0 := by
      rw [hνdef, withDensity_apply _ (measurableSet_singleton 0 |>.preimage hcm)]
      exact setLIntegral_eq_zero_iff (measurableSet_singleton 0 |>.preimage hcm) hcm |>.2
        (ae_of_all _ fun b hb => hb)
    have h2 : ∀ᵐ b ∂ν, c b ≠ ∞ := (withDensity_absolutelyContinuous _ _).ae_le hctop
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, h2] with b hb1 hb2
    exact ⟨by simpa using hb1, hb2⟩
  have hpos₀ : ∀ᵐ b ∂ν, c₀ b ≠ 0 ∧ c₀ b ≠ ∞ := by
    rw [hν]
    have h1 : β₀.withDensity c₀ (c₀ ⁻¹' {0}) = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton 0 |>.preimage hc₀m)]
      exact setLIntegral_eq_zero_iff (measurableSet_singleton 0 |>.preimage hc₀m) hc₀m |>.2
        (ae_of_all _ fun b hb => hb)
    have h2 : ∀ᵐ b ∂(β₀.withDensity c₀), c₀ b ≠ ∞ :=
      (withDensity_absolutelyContinuous _ _).ae_le hc₀top
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, h2] with b hb1 hb2
    exact ⟨by simpa using hb1, hb2⟩
  -- at such `b` the weighted leaves are proportional
  have hwinv : ∀ μ' : Measure X, (μ'.withDensity w).withDensity (fun x => (w x)⁻¹) = μ' := by
    intro μ'
    have hinv : (fun x => (w x)⁻¹) = w⁻¹ := rfl
    rw [hinv, ← withDensity_mul _ hw hw.inv]
    have : (w * w⁻¹) = 1 := funext fun x => by
      simp [ENNReal.mul_inv_cancel (hw0 x) (hwtop x)]
    rw [this, withDensity_one]
  have hgood : ∀ᵐ b ∂ν, ∃ r : ℝ≥0∞, κ b = r • κ₀ b := by
    filter_upwards [hall, hpos, hpos₀] with b hb ⟨hc0, hct⟩ ⟨hc₀0, hc₀t⟩
    set P := (c b)⁻¹ • (κ b).withDensity w
    set P₀ := (c₀ b)⁻¹ • (κ₀ b).withDensity w
    have hPE : ∀ E, MeasurableSet E → P E = g E b / c b := fun E hE => by
      simp only [P, smul_apply, smul_eq_mul, withDensity_apply _ hE]
      rw [div_eq_mul_inv, mul_comm]
    have hP₀E : ∀ E, MeasurableSet E → P₀ E = g₀ E b / c₀ b := fun E hE => by
      simp only [P₀, smul_apply, smul_eq_mul, withDensity_apply _ hE]
      rw [div_eq_mul_inv, mul_comm]
    have hPu : P univ = 1 := by rw [hPE _ MeasurableSet.univ, hgu, ENNReal.div_self hc0 hct]
    have hP₀u : P₀ univ = 1 := by
      rw [hP₀E _ MeasurableSet.univ, hg₀u, ENNReal.div_self hc₀0 hc₀t]
    have : IsFiniteMeasure P := ⟨by rw [hPu]; exact ENNReal.one_lt_top⟩
    have hPP : P = P₀ := ext_of_generate_finite C hgen (isPiSystem_finInter _)
      (fun E hE => by rw [hPE E (hCm E hE), hP₀E E (hCm E hE)]; exact hb E hE)
      (by rw [hPu, hP₀u])
    refine ⟨c b * (c₀ b)⁻¹, ?_⟩
    have e1 : (κ b).withDensity w = c b • P := by
      simp only [P, smul_smul, ENNReal.mul_inv_cancel hc0 hct, one_smul]
    have e2 : (κ b).withDensity w = (c b * (c₀ b)⁻¹) • (κ₀ b).withDensity w := by
      rw [e1, hPP]
      simp only [P₀, smul_smul]
    have e3 := congrArg (fun μ' : Measure X => μ'.withDensity fun x => (w x)⁻¹) e2
    simp only [withDensity_smul_measure, hwinv] at e3
    exact e3
  -- from `ν`-almost every `b` to `β`-almost every `b`
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hN : ∀ᵐ b ∂β, b ∈ N → c b = 0 := by
    rw [hνdef, withDensity_apply _ hNm] at hN0
    exact (setLIntegral_eq_zero_iff hNm hcm).1 hN0
  filter_upwards [hN] with b hb
  by_cases hbN : b ∈ N
  · have h0 : c b = 0 := hb hbN
    refine ⟨0, ?_⟩
    rw [zero_smul]
    have h1 : ∀ᵐ x ∂(κ b), w x = 0 := by
      have : ∫⁻ x, w x ∂(κ b) = 0 := h0
      exact (lintegral_eq_zero_iff hw).1 this
    have h2 : κ b univ = 0 := by
      have : ∀ᵐ x ∂(κ b), False := h1.mono fun x hx => hw0 x hx
      simpa using ae_iff.1 this
    exact Measure.measure_univ_eq_zero.1 h2
  · by_contra hcon
    exact hbN (hNsub hcon)

/-- **Coarsening a disintegration over a product index to the first factor** (nested partitions,
tex 2407–2413): if `(νc, lc)` disintegrates `m` over `q = (q₁, q₂) : X → B × V` with `νc` finite
and `V` standard Borel, then the leaves `∫ lc(b, a) dνc(a | b)` (conditional measures of `νc`
given the first coordinate) disintegrate `m` over `q₁`. -/
theorem _root_.RationalBilliards.IsFiberDisintegration.fst_condKernel {V : Type*}
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V] {m : Measure X} {q : X → B × V}
    {νc : Measure (B × V)} [IsFiniteMeasure νc] {lc : B × V → Measure X}
    (h : IsFiberDisintegration m q νc lc) :
    IsFiberDisintegration m (fun x => (q x).1) νc.fst
      (fun b => (νc.condKernel b).bind fun a => lc (b, a)) := by
  have hlc := h.measurable_kappa
  have hlcb : ∀ b, Measurable fun a : V => lc (b, a) := fun b => hlc.comp measurable_prodMk_left
  have happ : ∀ b E, MeasurableSet E →
      ((νc.condKernel b).bind fun a => lc (b, a)) E = ∫⁻ a, lc (b, a) E ∂(νc.condKernel b) :=
    fun b E hE => Measure.bind_apply hE (hlcb b).aemeasurable
  refine ⟨measurable_fst.comp h.measurable_proj, fun E hE => ?_, fun E hE => ?_,
    fun b A hA hb => ?_⟩
  · simp_rw [happ _ E hE]
    exact (h.measurable_leaf E hE).lintegral_kernel_prod_right'
  · have hd : ∫⁻ ba, lc ba E ∂νc = ∫⁻ ba, lc ba E ∂(νc.fst ⊗ₘ νc.condKernel) := by
      rw [νc.disintegrate νc.condKernel]
    rw [h.measure_eq E hE, hd, Measure.lintegral_compProd (h.measurable_leaf E hE)]
    refine lintegral_congr fun b => ?_
    rw [happ _ E hE]
  · have hpre : (fun x => (q x).1) ⁻¹' A = q ⁻¹' (A ×ˢ univ) := by ext; simp
    rw [hpre, happ _ _ (h.measurable_proj (hA.prod MeasurableSet.univ))]
    have : ∀ a, lc (b, a) (q ⁻¹' (A ×ˢ univ)) = 0 := fun a =>
      h.fiber (b, a) _ (hA.prod MeasurableSet.univ) (by simpa using hb)
    simp [this]

end Unique

end Centered

/-! ## The centered measures on the stratum -/

namespace Thm18

open Dynamics Moduli Centered LabelMeas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace StratumInputs

/-- index of the `W`-coordinates (`y` first) -/
abbrev IW (dw : ℕ) := Unit ⊕ Fin dw
/-- index of the quotient coordinates (scalar first, then `Q`) -/
abbrev IT (dq : ℕ) := Unit ⊕ Fin dq
/-- index of all coordinates of `W⁺` -/
abbrev IZ (dw dq : ℕ) := IW dw ⊕ IT dq
/-- the `W` coordinates -/
abbrev Ew (dw : ℕ) := IW dw → ℝ
/-- `W⁺/W ≅ ℝ ⊕ Q` (7.3) -/
abbrev Tq (dq : ℕ) := ℝ × (Fin dq → ℝ)

/-- splitting the coordinates of `W⁺` into `W` coordinates and quotient coordinates (7.3) -/
noncomputable def convL (dw dq : ℕ) : (IZ dw dq → ℝ) →ₗ[ℝ] Ew dw × Tq dq :=
  LinearMap.prod (LinearMap.funLeft ℝ ℝ Sum.inl)
    (LinearMap.prod (LinearMap.proj (Sum.inr (Sum.inl ())))
      (LinearMap.funLeft ℝ ℝ (Sum.inr ∘ Sum.inr)))

lemma convL_apply {dw dq : ℕ} (v : IZ dw dq → ℝ) :
    convL dw dq v = (fun i => v (Sum.inl i), (v (Sum.inr (Sum.inl ())),
      fun j => v (Sum.inr (Sum.inr j)))) := rfl

lemma convL_injective (dw dq : ℕ) : Function.Injective (convL dw dq) := by
  intro a b h
  rw [convL_apply, convL_apply, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  funext j
  rcases j with i | (u | k)
  · exact congrFun h1 i
  · exact h2
  · exact congrFun h3 k

lemma continuous_convL (dw dq : ℕ) : Continuous (convL dw dq) :=
  LinearMap.continuous_of_finiteDimensional _

end StratumInputs

section CenteredStratum

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

namespace StratumInputs

/-- **Coordinate data of a stage** (D).  `A p` is a frame of the directions of `W` other than
the second row `y` (at a positive stage: `S(η)` and `Ê_ℓ`; at a negative stage: the rest of
`π⁻¹F_k^⊥ ∩ y^⊥`), `e p` the new scalar direction (`W_{ℓ+1} = W_ℓ + ℝe`), and `ιQ` a frame of
`Q = K ⊖ S` (empty at negative stages), all in the coordinates `V` of the developed rows.
"All these parallel spaces are fixed on the component, since we include `y`" (tex 2471–2472);
"Data constant on components … can be included in `b` without changing the conditional
measures" (tex 2401–2405): the data are measurable and constant on the components. -/
structure CoordData (dw dq : ℕ) where
  /-- (D) frame of `W` beyond `y` -/
  A : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin dw) ℝ
  /-- (D) the new scalar direction -/
  e : I.G.Mt → Fin I.G.V.dV → ℝ
  /-- (D) the frame of `Q` -/
  ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ
  /-- (D) measurable choice -/
  measurable_A : Measurable A
  /-- (D) measurable choice -/
  measurable_e : Measurable e
  /-- (D) "fixed on the component" (tex 2471–2472) -/
  const_A : ∀ p p', I.G.comp p = I.G.comp p' → A p = A p'
  /-- (D) "fixed on the component" (tex 2471–2472) -/
  const_e : ∀ p p', I.G.comp p = I.G.comp p' → e p = e p'

namespace CoordData

variable {I} {dw dq : ℕ} (D : CoordData I dw dq)

/-- **The frame `(y, A, e, ι_Q)` of `W⁺`** at the center `p` (tex 2470–2476). -/
noncomputable def Z (p : I.G.Mt) : Matrix (Fin I.G.V.dV) (IZ dw dq) ℝ :=
  Matrix.of fun i => Sum.elim (Sum.elim (fun _ => (I.G.dev p).2 i) (fun k => D.A p i k))
    (Sum.elim (fun _ => D.e p i) (fun k => D.ιQ i k))

/-- the left inverse `(ZᵀZ)⁻¹Zᵀ` of the frame: the coordinates of a vector of `W⁺` -/
noncomputable def Lm (p : I.G.Mt) : Matrix (IZ dw dq) (Fin I.G.V.dV) ℝ :=
  ((D.Z p).transpose * D.Z p)⁻¹ * (D.Z p).transpose

/-- the frame has full rank (the sum (7.3) is direct) -/
def Full (p : I.G.Mt) : Prop := ((D.Z p).transpose * D.Z p).det ≠ 0

/-- the projection killing `W⁺` -/
noncomputable def Mm (p : I.G.Mt) : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  1 - D.Z p * D.Lm p

/-- **The larger-coset index** (tex 2470: "Disintegrate over the larger cosets parallel to
`W⁺`"; tex 2407–2409: cosets labelled "using orthogonal projection onto the complement of the
appropriate direction space"): the component and the projection of the first row killing
`W⁺`. -/
noncomputable def qc (p : I.G.Mt) : I.G.Cmp × (Fin I.G.V.dV → ℝ) :=
  (I.G.comp p, D.Mm p *ᵥ (I.G.dev p).1)

/-- **The coordinates (7.3) of the displacement from the center** `q.1` to `q.2`:
`W` coordinates, the scalar, and the `Q` coordinate. -/
noncomputable def F (q : I.G.Mt × I.G.Mt) : Ew dw × Tq dq :=
  convL dw dq (D.Lm q.1 *ᵥ ((I.G.dev q.2).1 - (I.G.dev q.1).1))

lemma Z_mulVec (p : I.G.Mt) (c : IZ dw dq → ℝ) :
    D.Z p *ᵥ c = c (Sum.inl (Sum.inl ())) • (I.G.dev p).2 + D.A p *ᵥ (fun k => c (Sum.inl
      (Sum.inr k))) + c (Sum.inr (Sum.inl ())) • D.e p + D.ιQ *ᵥ (fun k => c (Sum.inr
      (Sum.inr k))) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Z, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.univ_unique,
    Finset.sum_singleton]
  ring

lemma Z_eq_of_comp {p p' : I.G.Mt} (h : I.G.comp p = I.G.comp p') : D.Z p = D.Z p' := by
  have hy := I.G.comp_fiber p p' h
  simp only [Z, hy, D.const_A p p' h, D.const_e p p' h]

lemma Lm_mul_Z {p : I.G.Mt} (hp : D.Full p) : D.Lm p * D.Z p = 1 := by
  rw [Lm, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hp)

lemma Lm_Z_mulVec {p : I.G.Mt} (hp : D.Full p) (c : IZ dw dq → ℝ) :
    D.Lm p *ᵥ (D.Z p *ᵥ c) = c := by
  rw [Matrix.mulVec_mulVec, D.Lm_mul_Z hp, Matrix.one_mulVec]

lemma Mm_Z_mulVec {p : I.G.Mt} (hp : D.Full p) (c : IZ dw dq → ℝ) :
    D.Mm p *ᵥ (D.Z p *ᵥ c) = 0 := by
  rw [Mm, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, D.Lm_Z_mulVec hp,
    sub_self]

lemma eq_Z_of_Mm {p : I.G.Mt} {v : Fin I.G.V.dV → ℝ} (h : D.Mm p *ᵥ v = 0) :
    v = D.Z p *ᵥ (D.Lm p *ᵥ v) := by
  rw [Mm, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec] at h
  exact h

/-- the coordinate vector of the second row -/
def cy : IZ dw dq → ℝ := Sum.elim (Sum.elim (fun _ => 1) 0) 0

/-- the coordinate vector of `ι_Q q` -/
def cq (q : Fin dq → ℝ) : IZ dw dq → ℝ := Sum.elim 0 (Sum.elim 0 q)

lemma Z_cy (p : I.G.Mt) : D.Z p *ᵥ cy = (I.G.dev p).2 := by
  have h1 : (fun k => (cy : IZ dw dq → ℝ) (Sum.inl (Sum.inr k))) = 0 := funext fun _ => rfl
  have h2 : (fun k => (cy : IZ dw dq → ℝ) (Sum.inr (Sum.inr k))) = 0 := funext fun _ => rfl
  rw [Z_mulVec, h1, h2]
  simp [cy]

lemma Z_cq (p : I.G.Mt) (q : Fin dq → ℝ) : D.Z p *ᵥ cq q = D.ιQ *ᵥ q := by
  have h1 : (fun k => (cq q : IZ dw dq → ℝ) (Sum.inl (Sum.inr k))) = 0 := funext fun _ => rfl
  have h2 : (fun k => (cq q : IZ dw dq → ℝ) (Sum.inr (Sum.inr k))) = q := funext fun _ => rfl
  rw [Z_mulVec, h1, h2]
  simp [cq]

lemma convL_cy_snd : (convL dw dq (cy (dw := dw) (dq := dq))).2 = 0 := by
  rw [convL_apply]
  ext j
  · rfl
  · rfl

lemma convL_cq (q : Fin dq → ℝ) : convL dw dq (cq q) = (0, ((0 : ℝ), q)) := by
  rw [convL_apply]
  rfl

/-! ### Measurability -/

lemma measurable_Z : Measurable D.Z := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have hy : Measurable fun p : I.G.Mt => (I.G.dev p).2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp I.G.dev_cont.measurable)
  rcases j with (u | k) | (u | k)
  · exact hy
  · exact D.measurable_A.eval_matrix
  · exact (measurable_pi_apply i).comp D.measurable_e
  · exact measurable_const

lemma measurable_Lm : Measurable D.Lm :=
  measurable_matrix_mul (measurable_matrix_inv (measurable_matrix_mul
    (measurable_matrix_transpose D.measurable_Z) D.measurable_Z))
    (measurable_matrix_transpose D.measurable_Z)

lemma measurableSet_Full : MeasurableSet {p | D.Full p} :=
  (measurableSet_singleton (0 : ℝ)).compl.preimage (measurable_matrix_det
    (measurable_matrix_mul (measurable_matrix_transpose D.measurable_Z) D.measurable_Z))

lemma measurable_mulVec_gen {α ι κ' : Type*} [MeasurableSpace α] [Fintype κ']
    {M : α → Matrix ι κ' ℝ} {u : α → κ' → ℝ} (hM : Measurable M) (hu : Measurable u) :
    Measurable fun x => M x *ᵥ u x := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun l _ => hM.eval_matrix.mul ((measurable_pi_apply l).comp hu)

lemma measurable_Mm : Measurable D.Mm :=
  measurable_const.sub (measurable_matrix_mul D.measurable_Z D.measurable_Lm)

lemma measurable_qc : Measurable D.qc :=
  I.G.measurable_comp.prodMk (measurable_mulVec_gen D.measurable_Mm
    (measurable_fst.comp I.G.dev_cont.measurable))

lemma measurable_F : Measurable D.F := by
  have h1 : Measurable fun q : I.G.Mt × I.G.Mt => (I.G.dev q.2).1 - (I.G.dev q.1).1 :=
    (measurable_fst.comp (I.G.dev_cont.measurable.comp measurable_snd)).sub
      (measurable_fst.comp (I.G.dev_cont.measurable.comp measurable_fst))
  exact (continuous_convL dw dq).measurable.comp
    (measurable_mulVec_gen (D.measurable_Lm.comp measurable_fst) h1)

/-! ### The chosen disintegration over the larger cosets and the centered measures -/

variable (η : Measure (unitAreaLocus A))

open Classical in
/-- **The disintegration over the larger cosets** (tex 2470, (7.1) for the larger-coset
partition; "Choose one Borel version at each conditioning value", tex 2415): a chosen
disintegration of the counting lift of `η` over `qc` by an s-finite kernel (`0` if there is
none; there is one for finite `η`, `dis_spec`). -/
noncomputable def dis : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ)) ×
    Kernel (I.G.Cmp × (Fin I.G.V.dV → ℝ)) I.G.Mt :=
  if h : ∃ (β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ)))
      (κ' : Kernel (I.G.Cmp × (Fin I.G.V.dV → ℝ)) I.G.Mt), IsFiniteMeasure β ∧
      IsSFiniteKernel κ' ∧ IsFiberDisintegration (I.G.lift η) D.qc β κ' then
    (h.choose, h.choose_spec.choose) else (0, 0)

lemma isSFiniteKernel_dis : IsSFiniteKernel (D.dis η).2 := by
  unfold dis
  split_ifs with h
  · exact h.choose_spec.choose_spec.2.1
  · infer_instance

instance isFiniteMeasure_dis : IsFiniteMeasure (D.dis η).1 := by
  unfold dis
  split_ifs with h
  · exact h.choose_spec.choose_spec.1
  · infer_instance

/-- The chosen kernel disintegrates the counting lift of a finite measure over the larger
cosets. -/
lemma measurableEq_index (I7 : Sec7Inputs I.G) :
    MeasurableEq (I.G.Cmp × (Fin I.G.V.dV → ℝ)) := by
  have := I7.measurableEq
  refine ⟨?_⟩
  set P := (I.G.Cmp × (Fin I.G.V.dV → ℝ)) × (I.G.Cmp × (Fin I.G.V.dV → ℝ))
  have h1 : MeasurableSet {q : P | q.1.1 = q.2.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have h2 : MeasurableSet {q : P | q.1.2 = q.2.2} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  convert h1.inter h2 using 1
  ext q
  simp only [Set.mem_diagonal_iff, mem_inter_iff, Prod.ext_iff]
  exact Iff.rfl

lemma dis_spec (I7 : Sec7Inputs I.G) [IsFiniteMeasure η] :
    IsFiberDisintegration (I.G.lift η) D.qc (D.dis η).1 (D.dis η).2 := by
  have := I7.standardBorel
  have := measurableEq_index I7
  have := I.isLocallyFiniteMeasure_lift I7 η
  have h : ∃ (β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ)))
      (κ' : Kernel (I.G.Cmp × (Fin I.G.V.dV → ℝ)) I.G.Mt), IsFiniteMeasure β ∧
      IsSFiniteKernel κ' ∧ IsFiberDisintegration (I.G.lift η) D.qc β κ' :=
    exists_kernel_disintegration (I.G.lift η) D.measurable_qc
  unfold dis
  simp only [h, ↓reduceDIte]
  exact h.choose_spec.choose_spec.2.2

/-- **The larger-coset leaf in the coordinates (7.3) centered at `p`**: the leaf through `p`
pushed by `p' ↦` (coordinates of the displacement from `p` to `p'`). -/
noncomputable def θc (p : I.G.Mt) : Measure (Ew dw × Tq dq) :=
  ((D.dis η).2 (D.qc p)).map fun p' => D.F (p, p')

/-- **The centered measure before the choice of versions** (tex 2530–2541): the measure on
`W⁺/W ≅ ℝ ⊕ Q` of the larger-coset leaf ("recover the latter measure using a compact bump
function of integral one in the `W` coordinate", tex 2473–2474), centered at the coset of `W`
through `p`, normalized on the unit ball. -/
noncomputable def ζ₀ (p : I.G.Mt) : Measure (Tq dq) :=
  normalize (quotMeas (volume : Measure (Ew dw)) (D.θc η p))

/-- a countable dense set of `W` coordinates -/
noncomputable def Dw (dw : ℕ) : Set (Ew dw) :=
  (TopologicalSpace.exists_countable_dense (Ew dw)).choose

lemma countable_Dw : (Dw dw).Countable :=
  (TopologicalSpace.exists_countable_dense (Ew dw)).choose_spec.1

lemma dense_Dw : Dense (Dw dw) :=
  (TopologicalSpace.exists_countable_dense (Ew dw)).choose_spec.2

/-- **The good centers**: the sum (7.3) is direct at `p`, and the larger-coset leaf through `p`
is Radon and has flat volume along `W` (tested on a countable dense set of translations).  Under
the section hypothesis of the stage this holds at almost every center; the centered measure is
defined at the good centers only. -/
def Good (p : I.G.Mt) : Prop :=
  D.Full p ∧ (∀ n : ℕ, D.θc η p (Metric.closedBall 0 n) < ∞) ∧
    ∀ w ∈ Dw dw, (∀ n : ℕ, (D.θc η p).map (· + (w, 0)) (Metric.closedBall 0 n) < ∞) ∧
      (∀ n : ℕ, D.θc η p (Metric.closedBall 0 n) < ∞) ∧ (D.θc η p).map (· + (w, 0)) = D.θc η p

/-! ### Measurability -/

lemma measurable_θc : Measurable (D.θc η) := by
  have := D.isSFiniteKernel_dis η
  exact measurable_map_kernel (Kernel.comap (D.dis η).2 D.qc D.measurable_qc) D.measurable_F

lemma measurable_withDensity_family {Y X' : Type*} [MeasurableSpace Y] [MeasurableSpace X']
    {f : Y → Measure X'} (hf : Measurable f) {h : X' → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun p => (f p).withDensity h := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp_rw [withDensity_apply _ hE, ← lintegral_indicator hE]
  exact (Measure.measurable_lintegral (hh.indicator hE)).comp hf

lemma measurable_ζ₀ : Measurable (D.ζ₀ η) :=
  measurable_normalize.comp ((Measure.measurable_map _ measurable_snd).comp
    (measurable_withDensity_family (D.measurable_θc η)
      ((measurable_bump _).comp measurable_fst)))

lemma measurableSet_Good : MeasurableSet {p | D.Good η p} := by
  have hB : ∀ n : ℕ, MeasurableSet (Metric.closedBall (0 : Ew dw × Tq dq) n) := fun n =>
    Metric.isClosed_closedBall.measurableSet
  have hBu : ⋃ n : ℕ, Metric.closedBall (0 : Ew dw × Tq dq) n = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    exact ⟨n, by simpa using hn⟩
  have e : {p | D.Good η p} = {p | D.Full p} ∩
      ((⋂ n : ℕ, {p | D.θc η p (Metric.closedBall 0 n) < ∞}) ∩
        ⋂ w ∈ Dw dw, {p | (∀ n : ℕ, (D.θc η p).map (· + (w, 0)) (Metric.closedBall 0 n) < ∞) ∧
          (∀ n : ℕ, D.θc η p (Metric.closedBall 0 n) < ∞) ∧
            (D.θc η p).map (· + (w, 0)) = D.θc η p}) := by
    ext p
    simp only [Good, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [e]
  refine D.measurableSet_Full.inter ((MeasurableSet.iInter fun n => measurableSet_lt
    ((Measure.measurable_coe (hB n)).comp (D.measurable_θc η)) measurable_const).inter
    (MeasurableSet.biInter countable_Dw fun w _ => ?_))
  exact measurableSet_setOf_eq ((Measure.measurable_map _ (measurable_add_const _)).comp
    (D.measurable_θc η)) (D.measurable_θc η) _ hB hBu

/-! ### Invariance under the horocycle flow and the deck group -/

lemma Mm_eq_of_comp {p p' : I.G.Mt} (h : I.G.comp p = I.G.comp p') : D.Mm p = D.Mm p' := by
  rw [Mm, Mm, Lm, Lm, D.Z_eq_of_comp h]

lemma Lm_eq_of_comp {p p' : I.G.Mt} (h : I.G.comp p = I.G.comp p') : D.Lm p = D.Lm p' := by
  rw [Lm, Lm, D.Z_eq_of_comp h]

lemma Full_iff_of_comp {p p' : I.G.Mt} (h : I.G.comp p = I.G.comp p') :
    D.Full p ↔ D.Full p' := by
  rw [Full, Full, D.Z_eq_of_comp h]

omit [IsAbelianStratum g κ A] in
lemma uSL_neg_smul_uSL {Y : Type*} [MulAction SL(2, ℝ) Y] (s : ℝ) (p : Y) :
    SL2.uSL (-s) • SL2.uSL s • p = p := by
  rw [← mul_smul, SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, one_smul]

lemma dev_fst_uSL (s : ℝ) (p : I.G.Mt) :
    (I.G.dev (SL2.uSL s • p)).1 = (I.G.dev p).1 + s • (I.G.dev p).2 := by
  rw [I.G.dev_uSL]

/-- `u_s` keeps the larger coset (`y ∈ W ⊂ W⁺`). -/
lemma qc_uSL {p : I.G.Mt} (hp : D.Full p) (s : ℝ) : D.qc (SL2.uSL s • p) = D.qc p := by
  have hc := I.G.comp_u s p
  unfold qc
  rw [hc, D.Mm_eq_of_comp hc, dev_fst_uSL, Matrix.mulVec_add, Matrix.mulVec_smul,
    ← D.Z_cy p, D.Mm_Z_mulVec hp, smul_zero, add_zero]

/-- `u_s` moves the coordinates (7.3) by a translation in the `W` coordinates. -/
lemma F_uSL {p : I.G.Mt} (hp : D.Full p) (s : ℝ) (p' : I.G.Mt) :
    D.F (SL2.uSL s • p, p') = D.F (p, p') + (-s • (convL dw dq cy).1, 0) := by
  have hc := I.G.comp_u s p
  unfold F
  simp only
  rw [D.Lm_eq_of_comp hc, dev_fst_uSL]
  have e : (I.G.dev p').1 - ((I.G.dev p).1 + s • (I.G.dev p).2) =
      ((I.G.dev p').1 - (I.G.dev p).1) - s • (I.G.dev p).2 := by abel
  rw [e, Matrix.mulVec_sub, Matrix.mulVec_smul, ← D.Z_cy p, D.Lm_Z_mulVec hp, map_sub, map_smul]
  refine Prod.ext ?_ ?_
  · simp [sub_eq_add_neg]
  · simp [convL_cy_snd]

/-- At a good center the larger-coset leaf in the coordinates (7.3) is invariant under all
translations of the `W` coordinates (flat volume along `W`). -/
lemma flat_all {p : I.G.Mt} (hp : D.Good η p) (w : Ew dw) :
    (D.θc η p).map (· + (w, 0)) = D.θc η p := by
  obtain ⟨-, hfin, hD⟩ := hp
  have := isLocallyFiniteMeasure_of_closedBall (D.θc η p) hfin
  set f : Ew dw → Ew dw × Tq dq := fun w => (w, 0) with hf
  have hfc : Continuous f := continuous_id.prodMk continuous_const
  have hsub : range f ⊆ closure (f '' Dw dw) := by
    rintro _ ⟨w, rfl⟩
    refine image_closure_subset_closure_image hfc ⟨w, ?_, rfl⟩
    rw [dense_Dw.closure_eq]
    exact mem_univ _
  exact map_add_eq_of_subset_closure (D.θc η p) hsub
    (fun v hv => by obtain ⟨w', hw', rfl⟩ := hv; exact (hD w' hw').2.2) (w, 0) ⟨w, rfl⟩

lemma θc_uSL {p : I.G.Mt} (hp : D.Good η p) (s : ℝ) : D.θc η (SL2.uSL s • p) = D.θc η p := by
  unfold θc
  rw [D.qc_uSL hp.1 s]
  have e : (fun p' => D.F (SL2.uSL s • p, p')) =
      (· + (-s • (convL dw dq cy).1, (0 : Tq dq))) ∘ fun p' => D.F (p, p') :=
    funext fun p' => D.F_uSL hp.1 s p'
  rw [e, ← Measure.map_map (measurable_add_const _)
    (show Measurable fun p' => D.F (p, p') from D.measurable_F.comp measurable_prodMk_left)]
  exact D.flat_all η hp _

lemma Good_uSL {p : I.G.Mt} (hp : D.Good η p) (s : ℝ) : D.Good η (SL2.uSL s • p) := by
  have hF := (D.Full_iff_of_comp (I.G.comp_u s p)).2 hp.1
  unfold Good
  rw [D.θc_uSL η hp s]
  exact ⟨hF, hp.2⟩

lemma ζ₀_uSL {p : I.G.Mt} (hp : D.Good η p) (s : ℝ) : D.ζ₀ η (SL2.uSL s • p) = D.ζ₀ η p := by
  unfold ζ₀
  rw [D.θc_uSL η hp s]

end CoordData

/-! ### The frame of `Q = K ⊖ S(η)` and the stage families -/

/-- **A frame of `Q = K ⊖ S(η)`** (Definition 7.4: "`Q = K ⊖ S`, the orthogonal complement in
fixed Euclidean coordinates"; any complement of `S` in `K` gives the same quotient `W⁺/W`, since
`S ⊂ W`): for a label with `dim S(η) = s`, an injective linear map `ℝ^{r-s} → K`, `r = dim K`,
whose range meets `S(η)` only in `0`.  Labels are split by `s` (tex 2302–2303: "We may always
restrict to one positive set of labels of fixed `s`"). -/
theorem exists_ιQ (η : Measure (unitAreaLocus A)) {s : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) :
    ∃ M : Matrix (Fin I.G.V.dV) (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ,
      Function.Injective (Matrix.mulVecLin M) ∧ (∀ q, M *ᵥ q ∈ I.G.V.K) ∧
        LinearMap.range (Matrix.mulVecLin M) ⊓ I.relStab η = ⊥ := by
  set K := I.G.V.K
  set S' : Submodule ℝ K := (I.relStab η).comap K.subtype with hS'
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S'
  have hS'r : Module.finrank ℝ S' = s := by
    rw [← hs]
    exact (Submodule.comapSubtypeEquivOfLe (I.relStab_le_K η)).finrank_eq
  have hCr : Module.finrank ℝ C = Module.finrank ℝ K - s := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    omega
  have : Module.Free ℝ C := Module.Free.of_divisionRing ℝ C
  let e : (Fin (Module.finrank ℝ K - s) → ℝ) ≃ₗ[ℝ] C :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hCr])
  let f : (Fin (Module.finrank ℝ K - s) → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ) :=
    K.subtype ∘ₗ C.subtype ∘ₗ e.toLinearMap
  have hf : Matrix.mulVecLin (LinearMap.toMatrix' f) = f := f.mulVecLin_toMatrix'
  refine ⟨LinearMap.toMatrix' f, ?_, fun q => ?_, ?_⟩
  · rw [hf]
    exact Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)
  · have : LinearMap.toMatrix' f *ᵥ q = f q := by rw [← Matrix.mulVecLin_apply, hf]
    rw [this]
    exact (C.subtype (e q)).2
  · rw [hf, eq_bot_iff]
    rintro v ⟨⟨q, rfl⟩, hvS⟩
    have h1 : (C.subtype (e q) : K) ∈ S' := hvS
    have h2 : (C.subtype (e q) : K) ∈ C := (e q).2
    have h3 : (C.subtype (e q) : K) = 0 := by
      have := hC.disjoint.le_bot ⟨h1, h2⟩
      simpa using this
    change ((C.subtype (e q) : K) : Fin I.G.V.dV → ℝ) ∈ (⊥ : Submodule ℝ _)
    rw [h3]
    exact Submodule.zero_mem _

open Classical in
/-- The frame of `Q = K ⊖ S(η)` chosen for the labels with `dim S(η) = s` (`exists_ιQ`); `0`
for the other labels (which are treated with another `s`). -/
noncomputable def ιQmat (η : Measure (unitAreaLocus A)) (s : ℕ) :
    Matrix (Fin I.G.V.dV) (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ :=
  if h : Module.finrank ℝ (I.relStab η) = s then (I.exists_ιQ η h).choose else 0

theorem ιQmat_spec (η : Measure (unitAreaLocus A)) {s : ℕ}
    (h : Module.finrank ℝ (I.relStab η) = s) :
    Function.Injective (Matrix.mulVecLin (I.ιQmat η s)) ∧ (∀ q, I.ιQmat η s *ᵥ q ∈ I.G.V.K) ∧
      LinearMap.range (Matrix.mulVecLin (I.ιQmat η s)) ⊓ I.relStab η = ⊥ := by
  unfold ιQmat
  simp only [h, ↓reduceDIte]
  exact (I.exists_ιQ η h).choose_spec

end StratumInputs

end CenteredStratum

end Thm18

end RationalBilliards
