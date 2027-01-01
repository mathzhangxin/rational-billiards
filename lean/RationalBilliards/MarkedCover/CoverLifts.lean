/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.ErgodicDecomposition
import RationalBilliards.Sec02_Criterion.AffineMeasuresEquivalent
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Lifting measures and orbit closures to the level cover; regular sets of the growth flags

"Local computations are carried out on a finite manifold cover of `M` given by a normal
torsion-free level structure with labelled zeros; measures on `M` are lifted to it by counting
sheets with orbifold multiplicity" (tex 752–756, 985–990). For a finite deck group
(`SurfaceModel.CoverGeom`): deck invariant measures are determined by their images, ergodic
invariant measures and orbit closures lift (`CoverLifts.exists_eq_map_deck_of_ergodic`,
`CoverLifts.exists_support_map_deck_eq_orbitClosure`), and affine measures lift to affine measures.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace CoverLifts

section Deck

variable {Z : Type*} [MeasurableSpace Z] (Γ : Type*) [Group Γ] [Fintype Γ] [MulAction Γ Z]

/-- The deck symmetrization `∑_γ γ_* η` of a measure. -/
noncomputable def deckSum (η : Measure Z) : Measure Z := ∑ γ : Γ, η.map fun x => γ • x

variable {Γ}

lemma deckSum_map_deck (hm : ∀ γ : Γ, Measurable fun x : Z => γ • x) (η : Measure Z) (δ : Γ) :
    (deckSum Γ η).map (fun x => δ • x) = deckSum Γ η := by
  rw [deckSum, Measure.map_finset_sum' (hm δ).aemeasurable]
  have e : ∀ γ : Γ, (η.map fun x => γ • x).map (fun x => δ • x) = η.map fun x => (δ * γ) • x := by
    intro γ
    rw [Measure.map_map (hm δ) (hm γ)]
    congr 1
    funext x
    simp [mul_smul]
  simp_rw [e]
  exact Fintype.sum_equiv (Equiv.mulLeft δ) _ _ fun γ => rfl

lemma le_deckSum (η : Measure Z) : η ≤ deckSum Γ η := by
  classical
  have h1 : η = η.map fun x => (1 : Γ) • x := by simp
  rw [deckSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Γ))]
  exact h1.le.trans (Measure.le_add_right le_rfl)

lemma map_deckSum {Q : Type*} [MeasurableSpace Q] (hm : ∀ γ : Γ, Measurable fun x : Z => γ • x)
    {p : Z → Q} (hp : Measurable p) (hpγ : ∀ (γ : Γ) x, p (γ • x) = p x) (η : Measure Z) :
    (deckSum Γ η).map p = (Fintype.card Γ : ℝ≥0∞) • η.map p := by
  rw [deckSum, Measure.map_finset_sum' hp.aemeasurable]
  have e : ∀ γ : Γ, (η.map fun x => γ • x).map p = η.map p := by
    intro γ
    rw [Measure.map_map hp (hm γ)]
    congr 1
    funext x
    exact hpγ γ x
  simp_rw [e]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]

instance isFiniteMeasure_deckSum (η : Measure Z) [IsFiniteMeasure η] :
    IsFiniteMeasure (deckSum Γ η) := by
  unfold deckSum
  infer_instance

end Deck

section Determination

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [HasOuterApproxClosed Z] {Γ : Type*} [Group Γ] [Fintype Γ] [MulAction Γ Z]
  {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]

/-- **Deck-invariant finite measures are determined by their image.**  If the fibres of the
quotient map `p` are the orbits of the finite group `Γ` of homeomorphisms, two finite
`Γ`-invariant measures with the same image under `p` are equal: for a bounded continuous `φ`,
`∑_γ φ ∘ γ` is continuous and constant on fibres, hence descends to the quotient. -/
theorem eq_of_map_eq_of_deckInvariant (hcont : ∀ γ : Γ, Continuous fun x : Z => γ • x)
    {p : Z → Q} (hp : IsQuotientMap p) (hfib : ∀ x y, p x = p y → ∃ γ : Γ, γ • x = y)
    {ρ₁ ρ₂ : Measure Z} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h₁ : ∀ γ : Γ, ρ₁.map (fun x => γ • x) = ρ₁) (h₂ : ∀ γ : Γ, ρ₂.map (fun x => γ • x) = ρ₂)
    (h12 : ρ₁.map p = ρ₂.map p) : ρ₁ = ρ₂ := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  set Φ : Z → ℝ := fun x => ∑ γ : Γ, φ (γ • x) with hΦ
  have hΦc : Continuous Φ := continuous_finsetSum _ fun γ _ => φ.continuous.comp (hcont γ)
  have hfac : Function.FactorsThrough Φ p := by
    intro x y hxy
    obtain ⟨δ, rfl⟩ := hfib x y hxy
    simp only [hΦ]
    refine (Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun γ => ?_).symm
    simp [mul_smul]
  set ψ : Q → ℝ := fun q => Φ (Function.surjInv hp.surjective q) with hψ
  have hψp : ∀ x, ψ (p x) = Φ x := fun x =>
    hfac (Function.surjInv_eq hp.surjective (p x))
  have hψc : Continuous ψ := by
    rw [hp.continuous_iff]
    exact hΦc.congr fun x => (hψp x).symm
  have key : ∀ ρ : Measure Z, IsFiniteMeasure ρ → (∀ γ : Γ, ρ.map (fun x => γ • x) = ρ) →
      (Fintype.card Γ : ℝ) * ∫ x, φ x ∂ρ = ∫ z, ψ z ∂(ρ.map p) := by
    intro ρ _ hρ
    rw [integral_map hp.continuous.measurable.aemeasurable
      hψc.aestronglyMeasurable]
    simp_rw [hψp]
    rw [hΦ, integral_finsetSum]
    · have e : ∀ γ : Γ, ∫ x, φ (γ • x) ∂ρ = ∫ x, φ x ∂ρ := by
        intro γ
        rw [← integral_map (hcont γ).measurable.aemeasurable
          φ.continuous.aestronglyMeasurable, hρ γ]
      simp_rw [e]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro γ _
      exact (φ.compContinuous ⟨fun x => γ • x, hcont γ⟩).integrable ρ
  have k1 := key ρ₁ inferInstance h₁
  have k2 := key ρ₂ inferInstance h₂
  rw [h12, ← k2] at k1
  have hc : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact mul_left_cancel₀ hc k1

end Determination

section Mautner

open Dynamics

variable {Z : Type*} [TopologicalSpace Z] [R1Space Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- **Mautner phenomenon for almost invariant `L²` functions.**  For an `SL(2, ℝ)`-invariant
finite measure `ζ`, a square integrable function that is invariant mod `ζ` under every `u_s` is
invariant mod `ζ` under every `g ∈ SL(2, ℝ)` (PaperLib's
`sl2_apply_eq_self_of_forall_sl2UpperHorocycle_eq` for the Koopman representation). -/
theorem comp_smul_ae_eq_of_horo (ζ : Measure Z) [IsFiniteMeasure ζ] [ζ.InnerRegularCompactLTTop]
    [SMulInvariantMeasure SL(2, ℝ) Z ζ] {F : Z → ℝ} (hF : MemLp F 2 ζ)
    (hinv : ∀ s : ℝ, (fun z => F (SL2.uSL s • z)) =ᵐ[ζ] F) (g : SL(2, ℝ)) :
    (fun z => F (g • z)) =ᵐ[ζ] F := by
  set π := koopmanRep SL(2, ℝ) ζ ℝ ℝ with hπ
  set v : Lp ℝ 2 ζ := hF.toLp F with hv
  have hvae : (v : Z → ℝ) =ᵐ[ζ] F := hF.coeFn_toLp
  have hcomp : ∀ h : SL(2, ℝ), (π h v : Z → ℝ) =ᵐ[ζ] fun x => F (h⁻¹ • x) := fun h => by
    refine (coeFn_koopmanRep ζ h v).trans ?_
    exact (measurePreserving_smul h⁻¹ ζ).quasiMeasurePreserving.ae_eq_comp hvae
  have hfix : ∀ s : ℝ, π (sl2UpperHorocycle s) v = v := by
    intro s
    apply Lp.ext
    have hinv' : (sl2UpperHorocycle s)⁻¹ = SL2.uSL (-s) := by
      rw [← SL2.uSL_eq]
      exact inv_eq_of_mul_eq_one_right (by rw [SL2.uSL_mul, add_neg_cancel, SL2.uSL_zero])
    refine ((hcomp _).trans ?_).trans hvae.symm
    simp only [hinv']
    exact hinv (-s)
  have hall := sl2_apply_eq_self_of_forall_sl2UpperHorocycle_eq
    (isUnitary_koopmanRep SL(2, ℝ) ζ ℝ ℝ) (isJointlyContinuous_koopmanRep SL(2, ℝ) ζ ℝ ℝ)
    hfix g⁻¹
  have h1 := hcomp g⁻¹
  rw [hall] at h1
  filter_upwards [h1.symm.trans hvae] with x hx
  simpa only [inv_inv] using hx

end Mautner

section ErgodicSum

variable {α : Type*} [MeasurableSpace α] {G : Type*} [Group G] [MulAction G α]
  [MeasurableConstSMul G α] {ι : Type*} [Fintype ι]

lemma le_finset_sum_measure (μ : ι → Measure α) (i : ι) : μ i ≤ ∑ j, μ j := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact Measure.le_add_right le_rfl

/-- **An ergodic measure absolutely continuous with respect to a finite sum of ergodic measures
is one of them.**  With `S = ∑ μ_i` and `f_i = dμ_i/dS`, the sets `{f_i > 0}` cover `S`-almost
everything, are invariant mod `S`, hence each is null or conull for `η`; on a conull one,
`η ≪ μ_i`, and an invariant measure absolutely continuous with respect to an ergodic one equals
it. -/
theorem exists_eq_of_ergodic_of_ac_sum {η : Measure α} [IsProbabilityMeasure η]
    [ErgodicSMul G α η] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, ErgodicSMul G α (μ i)] (hac : η ≪ ∑ i, μ i) : ∃ i, η = μ i := by
  classical
  set S := ∑ i, μ i with hS
  have hSfin : IsFiniteMeasure S := by rw [hS]; infer_instance
  have hμS : ∀ i, μ i ≪ S := fun i => Measure.absolutelyContinuous_of_le (le_finset_sum_measure μ i)
  have hSinv : ∀ g : G, MeasurePreserving (fun x : α => g • x) S S := by
    intro g
    refine ⟨measurable_const_smul g, ?_⟩
    rw [hS, Measure.map_finset_sum' (measurable_const_smul g).aemeasurable]
    exact Finset.sum_congr rfl fun i _ => (measurePreserving_smul g (μ i)).map_eq
  set f : ι → α → ℝ≥0∞ := fun i => (μ i).rnDeriv S with hf
  have hfm : ∀ i, Measurable (f i) := fun i => Measure.measurable_rnDeriv _ _
  set E : ι → Set α := fun i => {x | 0 < f i x} with hE
  have hEm : ∀ i, MeasurableSet (E i) := fun i => measurableSet_lt measurable_const (hfm i)
  -- (i) the sets `E i` cover `S`-almost everything
  have hcov : S (⋂ i, (E i)ᶜ) = 0 := by
    have h0 : ∀ i, μ i (E i)ᶜ = 0 := by
      intro i
      rw [← Measure.setLIntegral_rnDeriv (hμS i), setLIntegral_eq_zero_iff (hEm i).compl (hfm i)]
      exact Eventually.of_forall fun x hx => le_antisymm (not_lt.1 hx) zero_le
    rw [hS, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => measure_mono_null (iInter_subset _ i) (h0 i)
  -- (ii) each `E i` is invariant mod `η`, hence null or conull
  have hdich : ∀ i, (∀ᵐ x ∂η, x ∉ E i) ∨ (∀ᵐ x ∂η, x ∈ E i) := by
    intro i
    have hinv : ∀ g : G, (fun x : α => g • x) ⁻¹' E i =ᵐ[η] E i := by
      intro g
      have h := (measurePreserving_smul g (μ i)).rnDeriv_comp_aeEq (hSinv g)
      filter_upwards [hac.ae_le h] with x hx
      have hx' : f i (g • x) = f i x := hx
      change (0 < f i (g • x)) ↔ (0 < f i x)
      rw [hx']
    have hconst := aeconst_of_forall_preimage_smul_ae_eq G (hEm i).nullMeasurableSet hinv
    rcases eventuallyEmptyOrUniv_iff'.1 hconst with h0 | h1
    · left
      filter_upwards [h0] with x hx
      exact fun hxE => hx.1 hxE
    · right
      filter_upwards [h1] with x hx
      exact hx.2 trivial
  -- (iii) one of them is conull
  obtain ⟨i, hi⟩ : ∃ i, ∀ᵐ x ∂η, x ∈ E i := by
    by_contra hne
    have hall : ∀ i, ∀ᵐ x ∂η, x ∉ E i := fun i =>
      (hdich i).resolve_right fun h => hne ⟨i, h⟩
    have h1 : ∀ᵐ x ∂η, x ∈ ⋂ i, (E i)ᶜ := by
      filter_upwards [ae_all_iff.2 hall] with x hx
      exact mem_iInter.2 hx
    have h2 : ∀ᵐ x ∂η, x ∉ ⋂ i, (E i)ᶜ := measure_eq_zero_iff_ae_notMem.1 (hac hcov)
    have h3 : ∀ᵐ x ∂η, False := by
      filter_upwards [h1, h2] with x hx1 hx2 using hx2 hx1
    rw [ae_iff] at h3
    simp at h3
  -- (iv) `η ≪ μ i`
  have hac' : η ≪ μ i := by
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [← Measure.setLIntegral_rnDeriv (hμS i), setLIntegral_eq_zero_iff hN (hfm i)] at h0
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hac.ae_le h0, hi] with x hx1 hx2 hxN
    exact (ne_of_gt hx2) (hx1 hxN)
  exact ⟨i, eq_of_absolutelyContinuous_of_ergodicSMul (G := G) (μ := μ i)
    (fun g : G => (measurePreserving_smul g η).map_eq) hac'⟩

end ErgodicSum

section Support

variable {Z W : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]

/-- The support of the image of a measure under a homeomorphism. -/
lemma mem_support_map_homeomorph (e : Z ≃ₜ W) (μ : Measure Z) (y : W) :
    y ∈ (μ.map e).support ↔ e.symm y ∈ μ.support := by
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
  have hmap : ∀ U, (μ.map e) U = μ (e ⁻¹' U) := fun U => by
    change (μ.map e.toMeasurableEquiv) U = _
    exact MeasurableEquiv.map_apply _ _
  constructor
  · intro H V hV
    have h1 : e.symm ⁻¹' V ∈ 𝓝 y := e.symm.continuous.continuousAt.preimage_mem_nhds hV
    have h2 := H _ h1
    rwa [hmap, ← Set.preimage_comp, e.symm_comp_self, preimage_id] at h2
  · intro H U hU
    rw [hmap]
    apply H
    exact e.continuous.continuousAt.preimage_mem_nhds (by rwa [e.apply_symm_apply])

end Support

section Abstract

/-! ### Lifting along a finite deck quotient (abstract form) -/

variable {Z : Type*} [TopologicalSpace Z] [MulAction SL(2, ℝ) Z] {Q : Type*} [TopologicalSpace Q]
  {Γ : Type*} [Group Γ] [MulAction Γ Z]

/-- A quotient map `p : Z → Q` whose fibres are the orbits of a finite group `Γ` of
homeomorphisms commuting with `SL(2, ℝ)`. -/
structure DeckQuotient (p : Z → Q) (Γ : Type*) [Group Γ] [MulAction Γ Z] : Prop where
  isQuotientMap : IsQuotientMap p
  continuous_smul : ∀ γ : Γ, Continuous fun x : Z => γ • x
  smul_comm : ∀ (γ : Γ) (h : SL(2, ℝ)) (x : Z), γ • h • x = h • γ • x
  fib : ∀ x y, p x = p y ↔ ∃ γ : Γ, γ • x = y

variable {p : Z → Q} (D : DeckQuotient p Γ)
include D

lemma DeckQuotient.measurable_smul [MeasurableSpace Z] [BorelSpace Z] (γ : Γ) :
    Measurable fun x : Z => γ • x :=
  (D.continuous_smul γ).measurable

lemma DeckQuotient.p_smul (γ : Γ) (x : Z) : p (γ • x) = p x :=
  ((D.fib x (γ • x)).2 ⟨γ, rfl⟩).symm

/-- `γ` as a homeomorphism. -/
def DeckQuotient.homeo (γ : Γ) : Z ≃ₜ Z where
  toFun x := γ • x
  invFun x := γ⁻¹ • x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  continuous_toFun := D.continuous_smul γ
  continuous_invFun := D.continuous_smul γ⁻¹

lemma DeckQuotient.preimage_image (s : Set Z) :
    p ⁻¹' (p '' s) = ⋃ γ : Γ, (fun x : Z => γ • x) ⁻¹' s := by
  ext y
  simp only [mem_preimage, mem_image, mem_iUnion]
  constructor
  · rintro ⟨c, hc, hcy⟩
    obtain ⟨γ, rfl⟩ := (D.fib c y).1 hcy
    exact ⟨γ⁻¹, by simpa [smul_smul] using hc⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨γ • y, hγ, D.p_smul γ y⟩

lemma DeckQuotient.isClosedMap [Finite Γ] : IsClosedMap p := by
  intro s hs
  rw [← D.isQuotientMap.isClosed_preimage, D.preimage_image]
  exact isClosed_iUnion_of_finite fun γ => hs.preimage (D.continuous_smul γ)

lemma DeckQuotient.isOpen_image [Finite Γ] {s : Set Z} (hs : IsOpen s) : IsOpen (p '' s) := by
  rw [← D.isQuotientMap.isOpen_preimage, D.preimage_image]
  exact isOpen_iUnion fun γ => hs.preimage (D.continuous_smul γ)

/-- The projection of a finite deck quotient is proper. -/
lemma DeckQuotient.isProperMap [Finite Γ] : IsProperMap p := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨D.isQuotientMap.continuous, D.isClosedMap, fun z => ?_⟩
  obtain ⟨x₀, rfl⟩ := D.isQuotientMap.surjective z
  have : p ⁻¹' {p x₀} = range fun γ : Γ => γ • x₀ := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_range]
    exact ⟨fun h => (D.fib x₀ y).1 h.symm, fun h => ((D.fib x₀ y).2 h).symm⟩
  rw [this]
  exact (finite_range _).isCompact

end Abstract

section AbstractLifts

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]
  {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [MulAction SL(2, ℝ) Q]
  {Γ : Type*} [Group Γ] [Fintype Γ] [MulAction Γ Z]
  {p : Z → Q} (D : DeckQuotient p Γ)
  (hpe : ∀ (h : SL(2, ℝ)) (x : Z), p (h • x) = h • p x)
  (hQm : ∀ h : SL(2, ℝ), Measurable fun z : Q => h • z)
include D hpe hQm

/-- The deck symmetrization of a finite measure whose image is `SL(2, ℝ)`-invariant is
`SL(2, ℝ)`-invariant: its translates are deck invariant with the same image. -/
theorem map_smul_deckSum {η : Measure Z} [IsFiniteMeasure η]
    (hη : ∀ h : SL(2, ℝ), (η.map p).map (fun z => h • z) = η.map p) (h : SL(2, ℝ)) :
    (deckSum Γ η).map (fun x => h • x) = deckSum Γ η := by
  have hp : Measurable p := D.isQuotientMap.continuous.measurable
  have hh : Measurable fun x : Z => h • x := measurable_const_smul h
  refine eq_of_map_eq_of_deckInvariant D.continuous_smul D.isQuotientMap
    (fun x y hxy => (D.fib x y).1 hxy) (fun γ => ?_) (deckSum_map_deck D.measurable_smul η) ?_
  · rw [Measure.map_map (D.measurable_smul γ) hh]
    have e : (fun x : Z => γ • x) ∘ (fun x => h • x) = (fun x => h • x) ∘ (fun x => γ • x) := by
      funext x; exact D.smul_comm γ h x
    rw [e, ← Measure.map_map hh (D.measurable_smul γ), deckSum_map_deck D.measurable_smul η γ]
  · rw [Measure.map_map hp hh]
    have e : p ∘ (fun x : Z => h • x) = (fun z => h • z) ∘ p := by funext x; exact hpe h x
    rw [e, ← Measure.map_map (hQm h) hp, map_deckSum D.measurable_smul hp D.p_smul,
      Measure.map_smul, hη h]
    exact (hQm h).aemeasurable

/-- **Lifting `SL(2, ℝ)`-invariance** (abstract form of `CoverFacts.lift_SL2_invariant`).  A
probability measure `η` on `Z` invariant under every `u_s` whose image is `SL(2, ℝ)`-invariant is
`SL(2, ℝ)`-invariant.  Proof: `ν = ∑_γ γ_* η` is `SL(2, ℝ)`-invariant (`map_smul_deckSum`),
`η ≤ ν`, the density `dη/dν ≤ 1` is invariant mod `ν` under every `u_s`, hence under all of
`SL(2, ℝ)` by the Mautner phenomenon (`comp_smul_ae_eq_of_horo`). -/
theorem smulInvariant_of_horo {η : Measure Z} [IsProbabilityMeasure η]
    (hU : ∀ s : ℝ, η.map (fun x => SL2.uSL s • x) = η)
    (hη : ∀ h : SL(2, ℝ), (η.map p).map (fun z => h • z) = η.map p) :
    SMulInvariantMeasure SL(2, ℝ) Z η := by
  set ν := deckSum Γ η with hν
  have hνinv : ∀ h : SL(2, ℝ), ν.map (fun x => h • x) = ν := map_smul_deckSum D hpe hQm hη
  have hνI : SMulInvariantMeasure SL(2, ℝ) Z ν := ⟨fun c s hs => by
    rw [← Measure.map_apply (measurable_const_smul c) hs, hνinv c]⟩
  have hle : η ≤ ν := le_deckSum η
  have hac : η ≪ ν := Measure.absolutelyContinuous_of_le hle
  set f := η.rnDeriv ν with hf
  have hfm : Measurable f := Measure.measurable_rnDeriv _ _
  have hf1 : ∀ᵐ x ∂ν, f x ≤ 1 := Measure.rnDeriv_le_one_of_le hle
  set F : Z → ℝ := fun x => (f x).toReal with hF
  have hFm : MemLp F 2 ν := by
    refine MemLp.of_bound hfm.ennreal_toReal.aestronglyMeasurable 1 ?_
    filter_upwards [hf1] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
  have hFU : ∀ s : ℝ, (fun x => F (SL2.uSL s • x)) =ᵐ[ν] F := by
    intro s
    have h := MeasurePreserving.rnDeriv_comp_aeEq
      (⟨measurable_const_smul _, hU s⟩ : MeasurePreserving (fun x : Z => SL2.uSL s • x) η η)
      (measurePreserving_smul (SL2.uSL s) ν)
    filter_upwards [h] with x hx
    simp only [hF]
    rw [show f (SL2.uSL s • x) = f x from hx]
  have hfg : ∀ g : SL(2, ℝ), (fun x => f (g • x)) =ᵐ[ν] f := by
    intro g
    have h1 := comp_smul_ae_eq_of_horo ν hFm hFU g
    have h2 : ∀ᵐ x ∂ν, f (g • x) ≤ 1 :=
      (measurePreserving_smul g ν).quasiMeasurePreserving.ae hf1
    filter_upwards [h1, h2, hf1] with x hx1 hx2 hx3
    exact (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top ENNReal.one_ne_top hx2)
      (ne_top_of_le_ne_top ENNReal.one_ne_top hx3)).1 hx1
  refine ⟨fun g s hs => ?_⟩
  have hg := measurePreserving_smul g ν
  rw [← Measure.setLIntegral_rnDeriv hac, ← Measure.setLIntegral_rnDeriv hac,
    ← hg.setLIntegral_comp_preimage hs hfm]
  exact setLIntegral_congr_fun_ae (measurable_const_smul g hs)
    (by filter_upwards [hfg g] with x hx _ using hx.symm)

end AbstractLifts

section AbstractErgodic

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]
  {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  {Γ : Type*} [Group Γ] [Fintype Γ] [MulAction Γ Z]
  {p : Z → Q} (D : DeckQuotient p Γ)
include D

/-- **Lifting ergodic measures** (abstract form of `CoverFacts.lift_affine`).  An ergodic
probability measure with the same image as an ergodic probability measure `μ₀` is a deck
translate of `μ₀`: the deck symmetrizations of the two agree (`eq_of_map_eq_of_deckInvariant`),
so `η ≪ ∑_γ γ_* μ₀`, and `exists_eq_of_ergodic_of_ac_sum` applies. -/
theorem exists_eq_map_deck_of_ergodic {η μ₀ : Measure Z} [IsProbabilityMeasure η]
    [ErgodicSMul SL(2, ℝ) Z η] [IsProbabilityMeasure μ₀] [ErgodicSMul SL(2, ℝ) Z μ₀]
    (hmap : η.map p = μ₀.map p) : ∃ γ : Γ, η = μ₀.map fun x => γ • x := by
  have hp : Measurable p := D.isQuotientMap.continuous.measurable
  have hsum : deckSum Γ η = deckSum Γ μ₀ :=
    eq_of_map_eq_of_deckInvariant D.continuous_smul D.isQuotientMap
      (fun x y hxy => (D.fib x y).1 hxy) (deckSum_map_deck D.measurable_smul η)
      (deckSum_map_deck D.measurable_smul μ₀)
      (by rw [map_deckSum D.measurable_smul hp D.p_smul, map_deckSum D.measurable_smul hp
        D.p_smul, hmap])
  have hac : η ≪ ∑ γ : Γ, μ₀.map fun x => γ • x := by
    refine Measure.absolutelyContinuous_of_le ?_
    have := le_deckSum (Γ := Γ) η
    rwa [hsum] at this
  have herg : ∀ γ : Γ, ErgodicSMul SL(2, ℝ) Z (μ₀.map fun x => γ • x) := fun γ =>
    ergodicSMul_map (D.measurable_smul γ) (fun c x => (D.smul_comm γ c x))
      (fun c => measurable_const_smul c)
  exact exists_eq_of_ergodic_of_ac_sum (G := SL(2, ℝ)) (fun γ : Γ => μ₀.map fun x => γ • x) hac

end AbstractErgodic

section Orbits

variable {Z : Type*} [MulAction SL(2, ℝ) Z] {Q : Type*} [MulAction SL(2, ℝ) Q] {p : Z → Q}

lemma image_orbit_of_equivariant (hpe : ∀ (h : SL(2, ℝ)) (x : Z), p (h • x) = h • p x) (x : Z) :
    p '' MulAction.orbit SL(2, ℝ) x = MulAction.orbit SL(2, ℝ) (p x) := by
  ext z
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, (hpe h x).symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h • x, ⟨h, rfl⟩, hpe h x⟩

end Orbits

section SupportInvariant

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- The support of an `SL(2, ℝ)`-invariant measure is `SL(2, ℝ)`-invariant. -/
lemma smul_mem_support {μ : Measure Z} [SMulInvariantMeasure SL(2, ℝ) Z μ] (h : SL(2, ℝ))
    {y : Z} (hy : y ∈ μ.support) : h • y ∈ μ.support := by
  have hmap : μ.map (Homeomorph.smul h) = μ := (measurePreserving_smul h μ).map_eq
  have := (mem_support_map_homeomorph (Homeomorph.smul h) μ (h • y)).2
  rw [hmap] at this
  apply this
  simpa using hy

end SupportInvariant

section AbstractOrbit

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]
  {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [MulAction SL(2, ℝ) Q]
  {Γ : Type*} [Group Γ] [Fintype Γ] [MulAction Γ Z]
  {p : Z → Q} (D : DeckQuotient p Γ)
  (hpe : ∀ (h : SL(2, ℝ)) (x : Z), p (h • x) = h • p x)
include D hpe

/-- **Lifting orbit closures** (abstract form of `CoverFacts.lift_orbit_closure`).  If the orbit of
`p x` is dense in the support of the image of an ergodic probability measure `μ₀`, then the orbit
closure of `x` is the support of a deck translate of `μ₀`.  Proof: with `C = closure (SL(2, ℝ) x)`
and `M₀ = supp μ₀`, some deck translate of `x` lies in `M₀`, so `γ₁ C ⊆ M₀`; the deck translates of
`C` cover `M₀`, so by ergodicity `γ₂ M₀ ⊆ C` for some `γ₂`; the deck map `γ₁ γ₂` maps `M₀` into
itself and has finite order, hence maps it onto itself. -/
theorem exists_support_map_deck_eq_orbitClosure {μ₀ : Measure Z} [IsProbabilityMeasure μ₀]
    [ErgodicSMul SL(2, ℝ) Z μ₀] (x : Z)
    (hx : (μ₀.map p).support = closure (MulAction.orbit SL(2, ℝ) (p x))) :
    ∃ γ : Γ, (μ₀.map fun y => γ • y).support = closure (MulAction.orbit SL(2, ℝ) x) := by
  have hpc : Continuous p := D.isQuotientMap.continuous
  have hp : Measurable p := hpc.measurable
  set C := closure (MulAction.orbit SL(2, ℝ) x) with hC
  set M₀ := μ₀.support with hM₀
  have hCc : IsClosed C := isClosed_closure
  have hM₀c : IsClosed M₀ := Measure.isClosed_support
  -- invariance of `C` and of `M₀` under `SL(2, ℝ)`
  have hCinv : ∀ (h : SL(2, ℝ)) {y : Z}, y ∈ C → h • y ∈ C := by
    intro h y hy
    have hmaps : MapsTo (fun w : Z => h • w) (MulAction.orbit SL(2, ℝ) x)
        (MulAction.orbit SL(2, ℝ) x) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨h * k, by simp [mul_smul]⟩
    exact hmaps.closure (continuous_const_smul h) hy
  -- (a) a deck translate of `x` lies in `M₀`
  have hpx : p x ∈ (μ₀.map p).support := by
    rw [hx]; exact subset_closure ⟨1, by simp⟩
  obtain ⟨γ₁, hγ₁⟩ : ∃ γ₁ : Γ, γ₁ • x ∈ M₀ := by
    by_contra hne
    push Not at hne
    set W := ⋂ γ : Γ, (fun y : Z => γ • y) ⁻¹' M₀ᶜ with hW
    have hWo : IsOpen W :=
      isOpen_iInter_of_finite fun γ => hM₀c.isOpen_compl.preimage (D.continuous_smul γ)
    have hxW : x ∈ W := mem_iInter.2 fun γ => hne γ
    have hW0 : μ₀ W = 0 := by
      refine measure_mono_null (fun y hy => ?_) Measure.measure_compl_support
      have := mem_iInter.1 hy 1
      simpa using this
    have hsat : p ⁻¹' (p '' W) = W := by
      rw [D.preimage_image]
      apply subset_antisymm
      · intro y hy
        obtain ⟨γ, hγ⟩ := mem_iUnion.1 hy
        refine mem_iInter.2 fun δ => ?_
        have := mem_iInter.1 hγ (δ * γ⁻¹)
        simpa [smul_smul] using this
      · intro y hy
        exact mem_iUnion.2 ⟨1, by simpa using hy⟩
    have hpW : (μ₀.map p) (p '' W) = 0 := by
      rw [Measure.map_apply hp (D.isOpen_image hWo).measurableSet, hsat, hW0]
    have := (Measure.mem_support_iff_forall _).1 hpx _
      ((D.isOpen_image hWo).mem_nhds ⟨x, hxW, rfl⟩)
    rw [hpW] at this
    exact lt_irrefl _ this
  -- (b) `γ₁ C ⊆ M₀`
  have hb : ∀ c ∈ C, γ₁ • c ∈ M₀ := by
    have hcl : IsClosed ((fun y : Z => γ₁ • y) ⁻¹' M₀) := hM₀c.preimage (D.continuous_smul γ₁)
    have : C ⊆ (fun y : Z => γ₁ • y) ⁻¹' M₀ := by
      refine closure_minimal ?_ hcl
      rintro _ ⟨h, rfl⟩
      change γ₁ • h • x ∈ M₀
      rw [D.smul_comm]
      exact smul_mem_support h hγ₁
    exact fun c hc => this hc
  -- (c) the image of `C` contains the support of the image
  have hc : (μ₀.map p).support ⊆ p '' C := by
    rw [hx]
    refine closure_minimal ?_ (D.isClosedMap C hCc)
    rw [← image_orbit_of_equivariant hpe]
    exact image_mono subset_closure
  -- (d) the deck translates of `C` cover `M₀`
  have hd : M₀ ⊆ ⋃ γ : Γ, (fun y : Z => γ • y) ⁻¹' C := by
    intro y hy
    have hpy : p y ∈ (μ₀.map p).support := by
      rw [Measure.mem_support_iff_forall]
      intro U hU
      have h1 : p ⁻¹' U ∈ 𝓝 y := hpc.continuousAt.preimage_mem_nhds hU
      exact lt_of_lt_of_le ((Measure.mem_support_iff_forall _).1 hy _ h1)
        (Measure.le_map_apply hp.aemeasurable U)
    obtain ⟨c, hcC, hcy⟩ := hc hpy
    rw [← D.preimage_image]
    exact ⟨c, hcC, hcy⟩
  -- (e) by ergodicity, `γ₂ M₀ ⊆ C` for some `γ₂`
  obtain ⟨γ₂, hγ₂⟩ : ∃ γ₂ : Γ, ∀ y ∈ M₀, γ₂ • y ∈ C := by
    have hsupp : μ₀ M₀ᶜ = 0 := Measure.measure_compl_support
    obtain ⟨γ₂, hpos⟩ : ∃ γ₂ : Γ, μ₀ ((fun y : Z => γ₂ • y) ⁻¹' C) ≠ 0 := by
      by_contra hne
      push Not at hne
      have h0 : μ₀ (⋃ γ : Γ, (fun y : Z => γ • y) ⁻¹' C) = 0 := measure_iUnion_null hne
      have h1 : μ₀ univ ≤ μ₀ M₀ᶜ + μ₀ (⋃ γ : Γ, (fun y : Z => γ • y) ⁻¹' C) := by
        refine (measure_mono fun y _ => ?_).trans (measure_union_le _ _)
        by_cases hy : y ∈ M₀
        · exact Or.inr (hd hy)
        · exact Or.inl hy
      rw [hsupp, h0, add_zero, measure_univ] at h1
      exact absurd h1 (by simp)
    set T := (fun y : Z => γ₂ • y) ⁻¹' C with hT
    have hTc : IsClosed T := hCc.preimage (D.continuous_smul γ₂)
    have hTinv : ∀ h : SL(2, ℝ), (fun y : Z => h • y) ⁻¹' T = T := by
      intro h
      ext y
      simp only [hT, mem_preimage]
      constructor
      · intro hy
        have := hCinv h⁻¹ hy
        rwa [D.smul_comm, inv_smul_smul] at this
      · intro hy
        rw [D.smul_comm]
        exact hCinv h hy
    have hTae : ∀ h : SL(2, ℝ), (fun y : Z => h • y) ⁻¹' T =ᵐ[μ₀] T := fun h => by
      rw [hTinv h]
    have hconst := aeconst_of_forall_preimage_smul_ae_eq (μ := μ₀) SL(2, ℝ)
      hTc.measurableSet.nullMeasurableSet hTae
    rcases eventuallyEmptyOrUniv_iff'.1 hconst with h0 | h1
    · exact absurd (measure_eq_zero_iff_ae_notMem.2 (by
        filter_upwards [h0] with y hy using fun hyT => hy.1 hyT)) hpos
    · refine ⟨γ₂, fun y hy => ?_⟩
      have hT1 : T ∈ ae μ₀ := by filter_upwards [h1] with y hy using hy.2 trivial
      exact Measure.support_subset_of_isClosed hTc hT1 hy
  -- (f) `δ = γ₁ γ₂` maps `M₀` onto itself
  set δ := γ₁ * γ₂ with hδ
  have hδM : ∀ y ∈ M₀, δ • y ∈ M₀ := fun y hy => by
    rw [hδ, mul_smul]; exact hb _ (hγ₂ y hy)
  have hδpow : ∀ n : ℕ, ∀ y ∈ M₀, δ ^ n • y ∈ M₀ := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [pow_succ', mul_smul]; exact hδM _ (ih y hy)
  have hδinv : ∀ y ∈ M₀, δ⁻¹ • y ∈ M₀ := by
    intro y hy
    have hn : δ⁻¹ = δ ^ (Fintype.card Γ - 1) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ,
        Nat.sub_add_cancel Fintype.card_pos, pow_card_eq_one]
    rw [hn]; exact hδpow _ y hy
  -- (g) conclusion: `C = γ₁⁻¹ M₀` is the support of `(γ₁⁻¹)_* μ₀`
  refine ⟨γ₁⁻¹, ?_⟩
  ext y
  have hsm := mem_support_map_homeomorph (D.homeo γ₁⁻¹) μ₀ y
  change y ∈ (μ₀.map (D.homeo γ₁⁻¹)).support ↔ y ∈ C
  rw [hsm]
  change γ₁⁻¹⁻¹ • y ∈ M₀ ↔ y ∈ C
  rw [inv_inv]
  constructor
  · intro hy
    have h1 := hδinv _ hy
    rw [hδ, mul_inv_rev, mul_smul, inv_smul_smul] at h1
    have h2 := hγ₂ _ h1
    rwa [smul_inv_smul] at h2
  · exact hb y

end AbstractOrbit

end CoverLifts

/-! ### The geometric structure of the level cover -/

namespace SurfaceModel

open Dynamics Moduli CoverLifts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- **(G) The level cover is a finite normal cover with labelled zeros** ("Local computations
are carried out on a finite manifold cover of `M` given by a normal torsion-free level structure
with labelled zeros; measures on `M` are lifted to it by counting sheets with orbifold
multiplicity", tex 752–755, 985–990).  Fields:

* `Γ`, `continuous_deck`: the deck group of the cover, a finite group of homeomorphisms of the
  unit-area locus (deck transformations change the marking only; they preserve the area);
* `smul_comm`: deck transformations commute with `SL(2, ℝ)` (both are read in period charts, the
  first by integer matrices on the left, the second by `SL(2, ℝ)` on the coefficients);
* `equiv_iff`: the cover is normal: two points of the cover represent the same point of the
  stratum iff they differ by a deck transformation;
* `deck_affine`: a deck transformation maps affine measures (PaperLib's
  `IsAffineInvariantMeasure`: locally Lebesgue on linear subspaces in period charts) to affine
  measures (it acts linearly in period coordinates);
* `affine_ac`: two ergodic affine measures on the cover with the same support are absolutely
  continuous (both are locally positive combinations of Lebesgue measures on the same linear
  subspaces in period charts).  This is the geometric half of [EMM15, p. 2] ("the affine
  probability measure supported on `N` … is unique since it is ergodic for the `SL(2, R)`
  action on `N`"); the dynamical half ("since it is ergodic") is proved
  (`eq_of_absolutelyContinuous_of_ergodicSMul`).

Caveat: the class `IsAbelianStratum` only requires finite fibres and path lifting, not
normality; `CoverGeom` holds for the normal level cover of the paper.

Degeneracy test: a one-sheeted model satisfies `CoverGeom` with the trivial deck group, and none of
the fields mentions invariant or ergodic measures except `affine_ac`, which concludes only absolute
continuity; the lifting statements of `CoverFacts` are proved from it in `CoverFacts.ofGeom`. -/
structure CoverGeom where
  /-- the deck group -/
  Γ : Type
  [instGroup : Group Γ]
  [instFintype : Fintype Γ]
  [instAction : MulAction Γ (unitAreaLocus A)]
  continuous_deck : ∀ γ : Γ, Continuous fun x : unitAreaLocus A => γ • x
  smul_comm : ∀ (γ : Γ) (h : SL(2, ℝ)) (x : unitAreaLocus A), γ • h • x = h • γ • x
  equiv_iff : ∀ x y : unitAreaLocus A, 𝔐.Equiv (x : X) (y : X) ↔ ∃ γ : Γ, γ • x = y
  deck_affine : ∀ (γ : Γ) (μ : Measure (unitAreaLocus A)),
    IsAffineInvariantMeasure (abelianPeriodDim g m) A μ →
    IsAffineInvariantMeasure (abelianPeriodDim g m) A (μ.map fun x => γ • x)
  affine_ac : ∀ μ₁ μ₂ : Measure (unitAreaLocus A),
    IsAffineInvariantMeasure (abelianPeriodDim g m) A μ₁ →
    IsAffineInvariantMeasure (abelianPeriodDim g m) A μ₂ →
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ₁ → ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ₂ →
    μ₁.support = μ₂.support → μ₁ ≪ μ₂

attribute [instance] CoverGeom.instGroup CoverGeom.instFintype CoverGeom.instAction

variable {𝔐}

/-- The level cover as an abstract finite deck quotient. -/
lemma CoverGeom.deckQuotient (G : 𝔐.CoverGeom) : DeckQuotient 𝔐.proj G.Γ where
  isQuotientMap := 𝔐.isQuotientMap_proj
  continuous_smul := G.continuous_deck
  smul_comm := G.smul_comm
  fib x y := (𝔐.proj_eq_proj_iff).trans (G.equiv_iff x y)

end SurfaceModel

end RationalBilliards
