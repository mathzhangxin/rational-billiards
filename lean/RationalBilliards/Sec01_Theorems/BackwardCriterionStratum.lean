/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.CirclesAndSimplicity
import RationalBilliards.Sec14_Billiards.RegularMarkedPoints

/-!
# Theorem 1.10 on the stratum

Paper v14, Theorem 1.10 (tex 470–480) and its first step (tex 752–756, 983–990): "We use the uniform
lift of `ν` to the corresponding finite cover, which counts the sheets with orbifold multiplicity,
and invariant restrictions of that lift".  Theorem 1.10 of the project is about measures on the
level cover, carried by the closure of one orbit there.  Here the measure `ν` lives on the stratum:

* `restrict_ext`: a measure invariant under the finite deck group `Γ` and carried by `Γ K` is
  determined by its restriction to `K`;
* `exists_section`: a Borel section over `p(K)` with values in `K`, so that a probability measure on
  `p(K)` lifts to one on `K` (finite quotient);
* **`descend`**: a criterion for measures on `K` gives the same criterion for measures on `p(K)`:
  the uniform lift `ν̂ = ∑_γ γ_* η`, restricted to `K` and normalized, is `μ` by the criterion; so
  `ν̂` is `SL(2, ℝ)`-invariant, `ν` is, and `ν ≪ p_* μ`; ergodicity gives `ν = p_* μ`;
* **`theorem_1_10_stratum`**: Theorem 1.10 for measures on the stratum.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat20

open CoverLifts

section Abstract

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  {Γ : Type*} [Group Γ] [Fintype Γ] [MulAction Γ Z]

omit [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] in
/-- **a deck invariant measure is determined by its restriction to one sheet** -/
theorem restrict_ext (hm : ∀ γ : Γ, Measurable fun x : Z => γ • x) {K : Set Z}
    (hK : MeasurableSet K) {ρ₁ ρ₂ : Measure Z}
    (h₁ : ∀ γ : Γ, ρ₁.map (fun x => γ • x) = ρ₁) (h₂ : ∀ γ : Γ, ρ₂.map (fun x => γ • x) = ρ₂)
    (n₁ : ρ₁ (⋃ γ : Γ, (fun x => γ • x) ⁻¹' K)ᶜ = 0)
    (n₂ : ρ₂ (⋃ γ : Γ, (fun x => γ • x) ⁻¹' K)ᶜ = 0)
    (h : ρ₁.restrict K = ρ₂.restrict K) : ρ₁ = ρ₂ := by
  have key : ∀ {ρ : Measure Z}, (∀ γ : Γ, ρ.map (fun x => γ • x) = ρ) → ∀ γ : Γ,
      ρ.restrict ((fun x => γ • x) ⁻¹' K) = (ρ.restrict K).map fun x => γ⁻¹ • x := by
    intro ρ hρ γ
    have h1 : (ρ.restrict ((fun x => γ • x) ⁻¹' K)).map (fun x => γ • x) = ρ.restrict K := by
      rw [← Measure.restrict_map (hm γ) hK, hρ γ]
    rw [← h1, Measure.map_map (hm γ⁻¹) (hm γ)]
    have h2 : (fun x : Z => γ⁻¹ • x) ∘ (fun x => γ • x) = id := by
      funext x; exact inv_smul_smul γ x
    rw [h2, Measure.map_id]
  have h3 : ρ₁.restrict (⋃ γ : Γ, (fun x => γ • x) ⁻¹' K) =
      ρ₂.restrict (⋃ γ : Γ, (fun x => γ • x) ⁻¹' K) :=
    Measure.restrict_iUnion_congr.2 fun γ => by rw [key h₁, key h₂, h]
  rwa [Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 n₁ |>.mono
      fun x hx => notMem_compl_iff.1 hx),
    Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 n₂ |>.mono
      fun x hx => notMem_compl_iff.1 hx)] at h3

variable [MulAction SL(2, ℝ) Z] {p : Z → Q} (D : DeckQuotient p Γ)
include D

omit [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Q] [BorelSpace Q] in
lemma isOpenQuotientMap : IsOpenQuotientMap p :=
  ⟨D.isQuotientMap.surjective, D.isQuotientMap.continuous, fun _ hs => D.isOpen_image hs⟩

omit [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Q] [BorelSpace Q] in
/-- the quotient by a finite group is separated -/
lemma t2Space_quot : T2Space Q := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap D)]
  have h1 : {q : Z × Z | p q.1 = p q.2} = ⋃ γ : Γ, {q : Z × Z | γ • q.1 = q.2} := by
    ext q; simp only [mem_ofPred_eq, mem_iUnion]; exact D.fib _ _
  rw [h1]
  exact isClosed_iUnion_of_finite fun γ =>
    isClosed_eq ((D.continuous_smul γ).comp continuous_fst) continuous_snd

/-- **a Borel section over the image of a closed set**, with values in the set -/
theorem exists_section {K : Set Z} (hK : IsClosed K) (hne : Nonempty Z) :
    ∃ s : Q → Z, Measurable s ∧ ∀ q ∈ p '' K, s q ∈ K ∧ p (s q) = q := by
  have := t2Space_quot D
  have : SecondCountableTopology Q :=
    (isOpenQuotientMap D).secondCountableTopology
  obtain ⟨ι, hι⟩ := exists_measurableEmbedding_real Z
  let W : Set Z := K ∩ ⋂ γ : Γ, ((fun x : Z => γ • x) ⁻¹' K)ᶜ ∪ {z | ι z ≤ ι (γ • z)}
  have hW : MeasurableSet W := hK.measurableSet.inter (MeasurableSet.iInter fun γ =>
    (hK.measurableSet.preimage (D.measurable_smul γ)).compl.union
      (measurableSet_le hι.measurable (hι.measurable.comp (D.measurable_smul γ))))
  have hWs : ∀ z ∈ W, ∀ γ : Γ, γ • z ∈ K → ι z ≤ ι (γ • z) := fun z hz γ h =>
    (mem_iInter.1 hz.2 γ).resolve_left fun h1 => h1 h
  have hinj : InjOn p W := fun x hx y hy hxy => by
    obtain ⟨γ, rfl⟩ := (D.fib x y).1 hxy
    refine hι.injective (le_antisymm (hWs x hx γ hy.1) ?_)
    have h1 := hWs _ hy γ⁻¹ (by rw [inv_smul_smul]; exact hx.1)
    rwa [inv_smul_smul] at h1
  have hemb := (D.isQuotientMap.continuous.continuousOn (s := W)).measurableEmbedding hW hinj
  obtain ⟨s, hs, hsp⟩ := hemb.exists_measurable_extend measurable_subtypeVal fun _ => hne
  have hsW : ∀ z ∈ W, s (p z) = z := fun z hz => congrFun hsp ⟨z, hz⟩
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hfin : ({γ : Γ | γ • z ∈ K} : Set Γ).Finite := toFinite _
  obtain ⟨γ₀, h0, h1⟩ := hfin.exists_minimalFor (fun γ => ι (γ • z)) _
    ⟨1, by rw [mem_ofPred_eq, one_smul]; exact hz⟩
  have h2 : γ₀ • z ∈ W := by
    refine ⟨h0, mem_iInter.2 fun γ => ?_⟩
    by_cases h3 : γ • γ₀ • z ∈ K
    · refine Or.inr ?_
      rcases le_total (ι (γ₀ • z)) (ι (γ • γ₀ • z)) with h4 | h4
      · exact h4
      · have h5 := h1 (j := γ * γ₀) (by change (γ * γ₀) • z ∈ K; rw [mul_smul]; exact h3)
          (by dsimp only; rw [mul_smul]; exact h4)
        dsimp only at h5
        rwa [mul_smul] at h5
    · exact Or.inl h3
  have h3 : p z = p (γ₀ • z) := (D.p_smul γ₀ z).symm
  rw [h3, hsW _ h2]
  exact ⟨h0, rfl⟩

variable [ContinuousSMul SL(2, ℝ) Z] [MulAction SL(2, ℝ) Q]
  (hpe : ∀ (h : SL(2, ℝ)) (x : Z), p (h • x) = h • p x)
  (hQm : ∀ h : SL(2, ℝ), Measurable fun z : Q => h • z)
include hpe hQm

/-- the uniform lift of a measure invariant under `h` is invariant under `h` -/
theorem map_deckSum_of {η : Measure Z} [IsFiniteMeasure η] {h : SL(2, ℝ)}
    (hη : (η.map p).map (fun z => h • z) = η.map p) :
    (deckSum Γ η).map (fun x => h • x) = deckSum Γ η := by
  have hp : Measurable p := D.isQuotientMap.continuous.measurable
  have hh : Measurable fun x : Z => h • x := measurable_const_smul h
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable Z
  refine eq_of_map_eq_of_deckInvariant D.continuous_smul D.isQuotientMap
    (fun x y hxy => (D.fib x y).1 hxy) (fun γ => ?_) (deckSum_map_deck D.measurable_smul η) ?_
  · rw [Measure.map_map (D.measurable_smul γ) hh]
    have e : (fun x : Z => γ • x) ∘ (fun x => h • x) = (fun x => h • x) ∘ (fun x => γ • x) := by
      funext x; exact D.smul_comm γ h x
    rw [e, ← Measure.map_map hh (D.measurable_smul γ), deckSum_map_deck D.measurable_smul η γ]
  · rw [Measure.map_map hp hh]
    have e : p ∘ (fun x : Z => h • x) = (fun z => h • z) ∘ p := by funext x; exact hpe h x
    rw [e, ← Measure.map_map (hQm h) hp, map_deckSum D.measurable_smul hp D.p_smul,
      Measure.map_smul, hη]
    exact (hQm h).aemeasurable

/-- **A criterion for measures upstairs gives it downstairs.**  `K` is closed and `SL(2, ℝ)`
invariant, `μ` an ergodic probability measure; a probability measure `ρ` on `K` that is
`U`-invariant and whose image is at most a multiple of `ν` is `μ` (`H`).  Then a `U`-invariant
probability measure `ν` on `p(K)` is `p_* μ`. -/
theorem descend {K : Set Z} (hK : IsClosed K) (hKi : ∀ (h : SL(2, ℝ)) (z : Z), z ∈ K → h • z ∈ K)
    {μ : Measure Z} [IsProbabilityMeasure μ] [ErgodicSMul SL(2, ℝ) Z μ] {ν : Measure Q}
    [IsProbabilityMeasure ν] (hνK : ν (p '' K)ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun z => SL2.uSL s • z) = ν)
    (H : ∀ ρ : Measure Z, IsProbabilityMeasure ρ → ρ Kᶜ = 0 →
      (∀ s : ℝ, ρ.map (fun z => SL2.uSL s • z) = ρ) →
      (∃ c : ℝ≥0∞, c ≠ ∞ ∧ ρ.map p ≤ c • ν) → ρ = μ) : ν = μ.map p := by
  have hp : Measurable p := D.isQuotientMap.continuous.measurable
  have hpre : ∀ h : SL(2, ℝ), (fun x : Z => h • x) ⁻¹' K = K := fun h => by
    ext x
    refine ⟨fun hx => ?_, fun hx => hKi h x hx⟩
    have := hKi h⁻¹ _ hx
    rwa [inv_smul_smul] at this
  have hsm : ∀ h : SL(2, ℝ), Measurable fun x : Z => h • x := fun h => measurable_const_smul h
  have hne : Nonempty Z := by
    have : (ae μ).NeBot := inferInstance
    exact this.nonempty
  -- a lift of `ν` to `K`
  obtain ⟨s, hs, hsK⟩ := exists_section D hK hne
  have hpK : MeasurableSet (p '' K) := (D.isClosedMap K hK).measurableSet
  have hae : ∀ᵐ q ∂ν, q ∈ p '' K :=
    (measure_eq_zero_iff_ae_notMem.1 hνK).mono fun x hx => notMem_compl_iff.1 hx
  set η : Measure Z := ν.map s with hη
  have hη1 : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 ‹_›
  have hηp : η.map p = ν := by
    rw [hη, Measure.map_map hp hs]
    conv_rhs => rw [← Measure.map_id (μ := ν)]
    exact Measure.map_congr (hae.mono fun q hq => (hsK q hq).2)
  have hηK : η Kᶜ = 0 := by
    rw [hη, Measure.map_apply hs hK.measurableSet.compl]
    refine measure_mono_null ?_ hνK
    exact fun q hq hq' => hq (hsK q hq').1
  -- the uniform lift
  set L : Measure Z := deckSum Γ η with hL
  have hLΓ : ∀ γ : Γ, L.map (fun x => γ • x) = L := deckSum_map_deck D.measurable_smul η
  have hLp : L.map p = (Fintype.card Γ : ℝ≥0∞) • ν := by
    rw [hL, map_deckSum D.measurable_smul hp D.p_smul, hηp]
  have hLU : ∀ s : ℝ, L.map (fun x => SL2.uSL s • x) = L := fun s =>
    map_deckSum_of D hpe hQm (by rw [hηp]; exact hU s)
  have hle : η ≤ L := le_deckSum η
  set c : ℝ≥0∞ := L K with hc
  have hc1 : 1 ≤ c := by
    have h1 : η K = 1 := by
      have := prob_compl_eq_zero_iff (μ := η) hK.measurableSet
      exact this.1 hηK
    rw [← h1]; exact hle K
  have hc0 : c ≠ 0 := (one_pos.trans_le hc1).ne'
  have hcT : c ≠ ∞ := measure_ne_top L K
  have hrest : ∀ h : SL(2, ℝ), (L.restrict K).map (fun x => h • x) =
      (L.map fun x => h • x).restrict K := fun h => by
    rw [Measure.restrict_map (hsm h) hK.measurableSet, hpre h]
  -- its restriction to `K` is a multiple of `μ`
  have hρ : c⁻¹ • L.restrict K = μ := by
    refine H _ ⟨?_⟩ ?_ (fun s => ?_) ⟨(Fintype.card Γ : ℝ≥0∞), ENNReal.natCast_ne_top _, ?_⟩
    · rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hc0 hcT]
    · rw [smul_apply, Measure.restrict_apply hK.measurableSet.compl, compl_inter_self,
        measure_empty, smul_zero]
    · rw [Measure.map_smul, hrest, hLU]
      exact (hsm _).aemeasurable
    · rw [← hLp]
      refine Measure.map_mono ?_ hp
      refine Measure.le_iff.2 fun E hE => ?_
      rw [smul_apply, smul_eq_mul]
      calc c⁻¹ * L.restrict K E ≤ 1 * L E :=
            mul_le_mul' (ENNReal.inv_le_one.2 hc1) (Measure.restrict_apply_le _ _)
        _ = L E := one_mul _
  have hρ' : L.restrict K = c • μ := by
    rw [← hρ, smul_smul, ENNReal.mul_inv_cancel hc0 hcT, one_smul]
  -- the uniform lift is `SL(2, ℝ)`-invariant
  have hLn : L (⋃ γ : Γ, (fun x => γ • x) ⁻¹' K)ᶜ = 0 := by
    have hS : MeasurableSet (⋃ γ : Γ, (fun x : Z => γ • x) ⁻¹' K) :=
      MeasurableSet.iUnion fun γ => hK.measurableSet.preimage (D.measurable_smul γ)
    rw [hL, deckSum, sum_apply]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [Measure.map_apply (D.measurable_smul γ) hS.compl]
    refine measure_mono_null ?_ hηK
    intro x hx hxK
    refine hx (mem_iUnion.2 ⟨γ⁻¹, ?_⟩)
    change γ⁻¹ • γ • x ∈ K
    rw [inv_smul_smul]; exact hxK
  have hLinv : ∀ h : SL(2, ℝ), L.map (fun x => h • x) = L := fun h => by
    refine restrict_ext D.measurable_smul hK.measurableSet (fun γ => ?_) hLΓ ?_ hLn ?_
    · rw [Measure.map_map (D.measurable_smul γ) (hsm h)]
      have e : (fun x : Z => γ • x) ∘ (fun x => h • x) = (fun x => h • x) ∘ (fun x => γ • x) := by
        funext x; exact D.smul_comm γ h x
      rw [e, ← Measure.map_map (hsm h) (D.measurable_smul γ), hLΓ]
    · have hS : MeasurableSet (⋃ γ : Γ, (fun x : Z => γ • x) ⁻¹' K) :=
        MeasurableSet.iUnion fun γ => hK.measurableSet.preimage (D.measurable_smul γ)
      rw [Measure.map_apply (hsm h) hS.compl]
      refine measure_mono_null ?_ hLn
      intro x hx hxS
      refine hx ?_
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 hxS
      refine mem_iUnion.2 ⟨γ, ?_⟩
      change γ • h • x ∈ K
      rw [D.smul_comm]; exact hKi h _ hγ
    · rw [← hrest, hρ', Measure.map_smul, (measurePreserving_smul h μ).map_eq]
      exact (hsm h).aemeasurable
  -- so is `ν`
  have hcard : (Fintype.card Γ : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hνinv : ∀ h : SL(2, ℝ), ν.map (fun z => h • z) = ν := fun h => by
    have h1 : ((Fintype.card Γ : ℝ≥0∞) • ν).map (fun z => h • z) = (Fintype.card Γ : ℝ≥0∞) • ν := by
      rw [← hLp, Measure.map_map (hQm h) hp]
      have e : (fun z : Q => h • z) ∘ p = p ∘ fun x : Z => h • x := by
        funext x; exact (hpe h x).symm
      rw [e, ← Measure.map_map hp (hsm h), hLinv]
    rw [Measure.map_smul _ (hQm h).aemeasurable] at h1
    ext E hE
    have h2 := congrArg (fun m : Measure Q => m E) h1
    simp only [smul_apply, smul_eq_mul] at h2
    exact (ENNReal.mul_right_inj hcard (ENNReal.natCast_ne_top _)).1 h2
  have hac : ν ≪ μ.map p := by
    refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
    rw [Measure.map_apply hp hE] at h0
    rw [← hηp, Measure.map_apply hp hE]
    have h1 : η (p ⁻¹' E ∩ K) = 0 := by
      refine le_antisymm ((hle _).trans ?_) zero_le
      rw [← Measure.restrict_apply (hp hE), hρ', smul_apply, h0, smul_zero]
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h1 hηK)
    by_cases hxK : x ∈ K
    · exact Or.inl ⟨hx, hxK⟩
    · exact Or.inr hxK
  have : MeasurableConstSMul SL(2, ℝ) Q := ⟨hQm⟩
  have := ergodicSMul_map (μ := μ) hp hpe hQm
  exact eq_of_absolutelyContinuous_of_ergodicSMul (G := SL(2, ℝ)) hνinv hac

end Abstract

/-! ### The stratum -/

open Dynamics Moduli Sat18Cnt

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  (𝔐 : SurfaceModel g κ A)

/-- isomorphic surfaces have the same saddle connection lengths -/
lemma saddleLengths_subset {x y : X} (h : 𝔐.Equiv x y) :
    saddleLengths (𝔐.α x) ⊆ saddleLengths (𝔐.α y) := by
  rintro _ ⟨γ, c, hγ, rfl⟩
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h
  refine ⟨_, _, hγ.affine hf (by rw [Matrix.det_one]; exact isUnit_one), ?_⟩
  congr 1
  apply Complex.ext <;> simp

/-- the systole is a function on the stratum -/
lemma sys_equiv {x y : X} (h : 𝔐.Equiv x y) : 𝔐.sys x = 𝔐.sys y :=
  congrArg sInf (subset_antisymm (saddleLengths_subset 𝔐 h) (saddleLengths_subset 𝔐 h.symm))

/-- the heights of [EMM15] are functions on the stratum -/
lemma heightEMM_equiv (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : 𝔐.CoverGeom) (N : Set (unitAreaLocus A))
    {x y : unitAreaLocus A} (h : 𝔐.Equiv (x : X) (y : X)) :
    𝔐.heightEMM hg hκ N x = 𝔐.heightEMM hg hκ N y := by
  unfold SurfaceModel.heightEMM
  split_ifs with hN
  · have := hN.2
    have hf := Classical.choose_spec (EMM15.exists_height hg hκ 𝔐 N hN.1)
    set f := Classical.choose (EMM15.exists_height hg hκ 𝔐 N hN.1)
    obtain ⟨γ, rfl⟩ := (G.equiv_iff x y).1 h
    have h1 := lscReg_comp_homeomorph f (G.deckQuotient.homeo γ) x
    have h2 : f ∘ G.deckQuotient.homeo γ = f := funext fun z =>
      (hf.equiv _ _ ((G.equiv_iff z _).2 ⟨γ, rfl⟩)).symm
    rw [h2] at h1
    exact h1
  · rfl

/-- the heights are functions on the stratum -/
lemma height_equiv (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : 𝔐.CoverGeom) (N : Set (unitAreaLocus A))
    {x y : unitAreaLocus A} (h : 𝔐.Equiv (x : X) (y : X)) :
    𝔐.height hg hκ N x = 𝔐.height hg hκ N y := by
  unfold SurfaceModel.height
  rcases ho : 𝔐.goodOwn with _ | o
  · exact heightEMM_equiv 𝔐 hg hκ G N h
  · simp only
    split_ifs with hN
    · exact (SurfaceModel.ownOK_of_goodOwn ho).equiv N hN.1 x y h
    · rfl

variable {𝔐}

/-- a lower semicontinuous function of the surfaces is Borel on the stratum -/
lemma measurable_rep {F : unitAreaLocus A → ℝ≥0∞} (hF : LowerSemicontinuous F)
    (he : ∀ x y : unitAreaLocus A, 𝔐.Equiv (x : X) (y : X) → F x = F y) :
    Measurable fun z : 𝔐.Stratum => F (rep 𝔐 z) := by
  refine LowerSemicontinuous.measurable fun z c hc => ?_
  refine IsOpen.mem_nhds (s := {w | c < F (rep 𝔐 w)}) ?_ hc
  rw [← 𝔐.isQuotientMap_proj.isOpen_preimage]
  have h1 : 𝔐.proj ⁻¹' {w | c < F (rep 𝔐 w)} = F ⁻¹' Ioi c := by
    ext x
    rw [mem_preimage, mem_ofPred_eq, mem_preimage, mem_Ioi,
      he _ x (𝔐.proj_eq_proj_iff.1 (proj_rep 𝔐 (𝔐.proj x)))]
  rw [h1]
  exact hF.isOpen_preimage c

/-- moments upstairs and downstairs -/
lemma moment_le {F : unitAreaLocus A → ℝ≥0∞} (hF : LowerSemicontinuous F)
    (he : ∀ x y : unitAreaLocus A, 𝔐.Equiv (x : X) (y : X) → F x = F y)
    {ρ : Measure (unitAreaLocus A)} {ν : Measure 𝔐.Stratum} {c : ℝ≥0∞} (hc : ρ.map 𝔐.proj ≤ c • ν)
    (h : SL(2, ℝ)) : ∫⁻ y, F y ∂(ρ.map fun y => h • y) ≤
      c * ∫⁻ z, F (rep 𝔐 z) ∂(ν.map fun z => h • z) := by
  have hm := measurable_rep hF he
  have hh : Measurable fun y : unitAreaLocus A => h • y := measurable_const_smul h
  have hq := 𝔐.measurable_const_smul_stratum h
  have h1 : ∫⁻ y, F y ∂(ρ.map fun y => h • y) =
      ∫⁻ z, F (rep 𝔐 z) ∂((ρ.map 𝔐.proj).map fun z => h • z) := by
    rw [Measure.map_map hq 𝔐.measurable_proj]
    have e : (fun z : 𝔐.Stratum => h • z) ∘ 𝔐.proj = 𝔐.proj ∘ fun y => h • y := rfl
    rw [e, ← Measure.map_map 𝔐.measurable_proj hh, lintegral_map hm 𝔐.measurable_proj]
    refine lintegral_congr fun y => ?_
    exact (he _ _ (𝔐.proj_eq_proj_iff.1 (proj_rep 𝔐 (𝔐.proj y)))).symm
  rw [h1, ← smul_eq_mul, ← lintegral_smul_measure, ← Measure.map_smul _ hq.aemeasurable]
  exact lintegral_mono' (Measure.map_mono hc hq) le_rfl

/-- **Theorem 1.10 (Backward moment criterion) on the stratum with labelled zeros** (tex 471–480),
for the loci and heights of the model `𝔐` (`excludedLoci`, `height`: those of [EMM15] in the stratum
of the paper, or the family `𝔐.own` if the model has one).  The form for the stratum of the paper,
without labels and for all heights, is `Main.theorem_1_10`.  `M` is read as the closure of the orbit
of the surface `[x₀]` in the stratum `H₁(κ)` with labelled zeros, `μ` as the image of the affine
measure of the orbit closure on the level cover.  A `U`-invariant probability measure `ν` on `M`
with bounded backward moments of `sys^{-3/2}` and of the heights `f_N`, for the loci `N` of the
stratum that do not contain `M`, is `μ`.  `rep 𝔐 z` is a point of the cover over `z`; `sys` and
`f_N` do not depend on it (`sys_equiv`, `height_equiv`). -/
theorem theorem_1_10_stratum (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : Sat19Com.CoverGeom₁ 𝔐)
    (x₀ : unitAreaLocus A) {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) (ν : Measure 𝔐.Stratum)
    [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) (𝔐.proj x₀)))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun z => SL2.uSL s • z) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ z, 𝔐.sysInv (3 / 2) (rep 𝔐 z) ∂(ν.map fun z => SL2.aSL (-(j : ℝ)) • z) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ z, 𝔐.height hg hκ N (rep 𝔐 z) ∂(ν.map fun z => SL2.aSL (-(j : ℝ)) • z) ≤ C) :
    ν = μ.map 𝔐.proj := by
  have hG := G.toCoverGeom₀.toCoverGeom
  have : 𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom hG
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have := hμ.isProbabilityMeasure
  have D := hG.deckQuotient
  have hK : IsClosed (closure (MulAction.orbit SL(2, ℝ) x₀)) := isClosed_closure
  have himg : closure (MulAction.orbit SL(2, ℝ) (𝔐.proj x₀)) ⊆
      𝔐.proj '' closure (MulAction.orbit SL(2, ℝ) x₀) := by
    refine closure_minimal ?_ (D.isClosedMap _ hK)
    rintro _ ⟨h, rfl⟩
    exact ⟨h • x₀, subset_closure ⟨h, rfl⟩, rfl⟩
  refine descend D 𝔐.proj_smul 𝔐.measurable_const_smul_stratum hK (fun h z hz => ?_)
    (measure_mono_null (compl_subset_compl.2 himg) hνM) hU ?_
  · refine map_mem_closure (continuous_const_smul h) hz ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨h * k, mul_smul _ _ _⟩
  rintro ρ hρ h1 h2 ⟨c, hc, h3⟩
  have hthm := Sat19Com.theorem_1_10_of_class hg hκ 𝔐 x₀ μ ⟨G⟩ hμ herg hsupp ρ h1 h2
  refine hthm ?_ fun N hN => ?_
  · obtain ⟨C, hC, h4⟩ := hsys
    refine ⟨c * C, ENNReal.mul_ne_top hc hC, fun j => ?_⟩
    exact (moment_le (𝔐.lowerSemicontinuous_sysInv hg hκ (by norm_num)) (fun x y h => by
      unfold SurfaceModel.sysInv; rw [sys_equiv 𝔐 h]) h3 _).trans (mul_le_mul_right (h4 j) c)
  · obtain ⟨C, hC, h4⟩ := hheight N hN
    refine ⟨c * C, ENNReal.mul_ne_top hc hC, fun j => ?_⟩
    exact (moment_le (𝔐.isRegularHeight_height hg hκ (hN.imp id And.left)).lsc
      (fun x y h => height_equiv 𝔐 hg hκ hG N h) h3 _).trans (mul_le_mul_right (h4 j) c)

end Sat20
end RationalBilliards
