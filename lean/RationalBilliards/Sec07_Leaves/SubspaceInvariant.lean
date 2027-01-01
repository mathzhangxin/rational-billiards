/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.SectionToBox

/-!
# Subspace-invariant Radon measures and flat volume along a subspace

Section 7.4 of the paper (tex 2462–2464): "*Flat volume* along a subspace means that, given the
coset in the complete component, the restriction of the leaf measure is proportional to Lebesgue
measure on that whole coset."  This file formalizes that notion for a leaf measure read in linear
coordinates of a finite-dimensional real vector space `E` (in the paper: the section `y^⊥` of a
complete component, parametrized by Lemma 7.2), and proves the three measure-theoretic steps of
the induction of Sections 7 and 12 that involve it.

* `eq_haar_prod_of_translation_invariant`: a measure on `G × X`, `G` a finite-dimensional real
  vector space, invariant under all translations of `G` and finite on an exhaustion by boxes, is
  `μ_G ⊗ ζ'` with `ζ' B = ∫ 1_B(v) φ(u) dζ(u, v)` (`∫ φ dμ_G = 1`).  This generalizes
  `eq_volume_prod_of_translation_invariant` (`Sec07_Leaves/TranslationInvariant.lean`, the line
  `ℝ`), with the
  same proof (uniqueness of Haar measure on `G`).
* `exists_eq_map_prod_of_map_add_eq`: a Radon measure on `E` invariant under all translations by
  a subspace `W` is, in the splitting `W × U ≅ E` along any complement `U`, the product of Haar
  measure on `W` and a σ-finite measure on `U`.  `map_add_eq_of_subset_closure`: invariance
  under a set `D` of translations gives invariance under its closure (so a countable dense subset
  of `W` suffices).
* `cosetVol W x`: Haar (Lebesgue) measure on the coset `x + W`; `IsCosetIndex`, `IsFlatAlong`,
  `FlatAlong W θ`: a fiber disintegration (`IsFiberDisintegration`, formula (7.1)) of `θ` over a
  measurable coset index whose leaves are constant multiples of `cosetVol W`.
* `flatAlong_of_map_add_eq` (the main theorem): `W`-invariance of a Radon measure gives
  `FlatAlong W`.
* (b) `IsFlatAlong.flatAlong_sup_span`: Lemma 7.14 (passing to a new family of sections): flat
  volume along `W` and genuine invariance of the uncentered quotient measure along a line give flat
  volume along `W + ℝℓ`.
* (c) `leafSectionConclusion_of_flatAlong_top`: at the final stage the subspace is all of the
  section, the coset is the whole component, and flat volume along it is the leafwise section
  conclusion `LeafSectionConclusion` of `Sec12_Closing/SectionToBox.lean`.

## Idea

For `W`-invariant `θ`, pull back to `W × U` and apply the product theorem; the coset index is the
`U`-coordinate, the transverse measure is `ζ'` and the leaves are the cosets' Haar measures.  For
(b), `FlatAlong W` makes `θ` invariant under `W` (each leaf is), and invariance of the quotient
measure along `ℓ` makes it invariant under `ℓ`; then the main theorem applies to `W + ℝℓ`.
-/

open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal Pointwise MatrixGroups

namespace RationalBilliards

section Product

variable {G X : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [BorelSpace G] in
/-- The measure `I ↦ ζ (I ×ˢ B)` on `G`. -/
private noncomputable def gslice (ζ : Measure (G × X)) (B : Set X) : Measure G :=
  (ζ.restrict (univ ×ˢ B)).map Prod.fst

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [BorelSpace G] in
private lemma gslice_apply (ζ : Measure (G × X)) (B : Set X) {I : Set G}
    (hI : MeasurableSet I) : gslice ζ B I = ζ (I ×ˢ B) := by
  rw [gslice, Measure.map_apply measurable_fst hI,
    Measure.restrict_apply (measurable_fst hI)]
  congr 1
  ext ⟨u, v⟩
  simp

omit [NormedSpace ℝ G] [FiniteDimensional ℝ G] in
private lemma gslice_map_add (ζ : Measure (G × X))
    (hinv : ∀ a : G, ζ.map (fun p : G × X => (p.1 + a, p.2)) = ζ) {B : Set X}
    (hB : MeasurableSet B) (a : G) :
    (gslice ζ B).map (fun u => a + u) = gslice ζ B := by
  ext I hI
  have hm : Measurable (fun u : G => a + u) := measurable_const_add a
  rw [Measure.map_apply hm hI, gslice_apply ζ B (hm hI), gslice_apply ζ B hI]
  conv_rhs => rw [← hinv a]
  rw [Measure.map_apply (by fun_prop) (hI.prod hB)]
  congr 1
  ext ⟨u, v⟩
  simp [add_comm]

omit [NormedSpace ℝ G] [FiniteDimensional ℝ G] in
private lemma gslice_lt_top (ζ : Measure (G × X)) (A : ℕ → Set X) (hAmono : Monotone A)
    (hfin : ∀ n : ℕ, ζ (Metric.closedBall (0 : G) n ×ˢ A n) ≠ ∞) {B : Set X} {n : ℕ}
    (hBA : B ⊆ A n) {K : Set G} (hK : IsCompact K) : gslice ζ B K < ∞ := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  set m : ℕ := max n ⌈r⌉₊ with hm
  have hKm : K ⊆ Metric.closedBall (0 : G) m :=
    hr.trans (Metric.closedBall_subset_closedBall
      ((Nat.le_ceil r).trans (by exact_mod_cast le_max_right n ⌈r⌉₊)))
  calc gslice ζ B K ≤ gslice ζ B (Metric.closedBall (0 : G) m) := measure_mono hKm
    _ = ζ (Metric.closedBall (0 : G) m ×ˢ B) :=
        gslice_apply ζ B Metric.isClosed_closedBall.measurableSet
    _ ≤ ζ (Metric.closedBall (0 : G) m ×ˢ A m) :=
        measure_mono (prod_mono_right (hBA.trans (hAmono (le_max_left n ⌈r⌉₊))))
    _ < ∞ := (hfin m).lt_top

private lemma gapply_prod_of_subset (μG : Measure G) [μG.IsAddHaarMeasure] (ζ : Measure (G × X))
    (hinv : ∀ a : G, ζ.map (fun p : G × X => (p.1 + a, p.2)) = ζ)
    (A : ℕ → Set X) (hAmono : Monotone A)
    (hfin : ∀ n : ℕ, ζ (Metric.closedBall (0 : G) n ×ˢ A n) ≠ ∞)
    (φ : G → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u ∂μG = 1)
    {B : Set X} (hB : MeasurableSet B) {n : ℕ} (hBA : B ⊆ A n) {I : Set G}
    (hI : MeasurableSet I) :
    ζ (I ×ˢ B) = μG I * ((ζ.withDensity fun p => φ p.1).map Prod.snd) B := by
  have : IsFiniteMeasureOnCompacts (gslice ζ B) :=
    ⟨fun K hK => gslice_lt_top ζ A hAmono hfin hBA hK⟩
  have : IsAddLeftInvariant (gslice ζ B) := ⟨fun a => gslice_map_add ζ hinv hB a⟩
  obtain ⟨c, h⟩ : ∃ c : ℝ≥0, gslice ζ B = c • μG :=
    ⟨_, isAddLeftInvariant_eq_smul _ _⟩
  have hc : ((ζ.withDensity fun p => φ p.1).map Prod.snd) B = c := by
    rw [Measure.map_apply measurable_snd hB, withDensity_apply _ (measurable_snd hB)]
    have h1 : (Prod.snd ⁻¹' B : Set (G × X)) = univ ×ˢ B := by ext; simp
    rw [h1, ← lintegral_map hφ measurable_fst]
    change ∫⁻ u, φ u ∂(gslice ζ B) = c
    rw [h, lintegral_smul_measure, hφ1]
    simp
  rw [← gslice_apply ζ B hI, h, hc]
  simp [mul_comm]

/-- **Flat volume along an invariant finite-dimensional group of translations**: a measure on
`G × X` invariant under all translations of the first coordinate, finite on the sets
`closedBall 0 n ×ˢ A n` for an exhausting sequence `A n`, is the product of a Haar measure `μG`
and the σ-finite measure `ζ' B = ∫ 1_B(v) φ(u) dζ(u, v)`, for any `φ ≥ 0` with `∫ φ dμG = 1`. -/
theorem eq_haar_prod_of_translation_invariant (μG : Measure G) [μG.IsAddHaarMeasure]
    (ζ : Measure (G × X)) (hinv : ∀ a : G, ζ.map (fun p : G × X => (p.1 + a, p.2)) = ζ)
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n)) (hAmono : Monotone A)
    (hAcover : ⋃ n, A n = Set.univ)
    (hfin : ∀ n : ℕ, ζ (Metric.closedBall (0 : G) n ×ˢ A n) ≠ ∞)
    (φ : G → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u ∂μG = 1) :
    SigmaFinite ((ζ.withDensity fun p => φ p.1).map Prod.snd) ∧
      ζ = μG.prod ((ζ.withDensity fun p => φ p.1).map Prod.snd) := by
  set ζ' : Measure X := (ζ.withDensity fun p => φ p.1).map Prod.snd with hζ'
  have key : ∀ {B : Set X}, MeasurableSet B → ∀ {n : ℕ}, B ⊆ A n → ∀ {I : Set G},
      MeasurableSet I → ζ (I ×ˢ B) = μG I * ζ' B := fun hB _ hBA _ hI =>
    gapply_prod_of_subset μG ζ hinv A hAmono hfin φ hφ hφ1 hB hBA hI
  have hfin' : ∀ n, ζ' (A n) < ∞ := by
    intro n
    have h1 : ζ' (A (n + 1)) ≠ ∞ := by
      intro htop
      have h2 := key (hA (n + 1)) subset_rfl
        (I := Metric.closedBall (0 : G) ((n + 1 : ℕ) : ℝ)) Metric.isClosed_closedBall.measurableSet
      rw [htop, ENNReal.mul_top] at h2
      · exact hfin (n + 1) h2
      · exact (Metric.measure_closedBall_pos μG 0 (by positivity)).ne'
    exact (measure_mono (hAmono n.le_succ)).trans_lt h1.lt_top
  have : SigmaFinite ζ' := ⟨⟨⟨A, fun _ => trivial, hfin', hAcover⟩⟩⟩
  refine ⟨this, (Measure.prod_eq fun I B hI hB => ?_).symm⟩
  have hmono : Monotone fun n => B ∩ A n := fun i j hij => inter_subset_inter_right B (hAmono hij)
  have hB' : B = ⋃ n, B ∩ A n := by rw [← inter_iUnion, hAcover, inter_univ]
  have hIB : I ×ˢ B = ⋃ n, I ×ˢ (B ∩ A n) := by rw [← prod_iUnion, ← hB']
  have hmono' : Monotone fun n => I ×ˢ (B ∩ A n) := fun i j hij => prod_mono_right (hmono hij)
  have e1 : ζ (I ×ˢ B) = ⨆ n, ζ (I ×ˢ (B ∩ A n)) := by
    conv_lhs => rw [hIB]
    exact hmono'.measure_iUnion
  have e2 : ζ' B = ⨆ n, ζ' (B ∩ A n) := by
    conv_lhs => rw [hB']
    exact hmono.measure_iUnion
  rw [e1, e2, ENNReal.mul_iSup]
  exact iSup_congr fun n => key (hB.inter (hA n)) inter_subset_right hI

end Product

section Coset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lebesgue measure on the coset `x + W`**: the image of a Haar measure of `W` under
`w ↦ x + w`.  (Lebesgue measure on a subspace is defined up to a constant factor; flatness is a
statement up to constants, so the choice `addHaar` is immaterial.) -/
noncomputable def cosetVol (W : Submodule ℝ E) (x : E) : Measure E :=
  (addHaar : Measure W).map (fun w : W => x + (w : E))

omit [FiniteDimensional ℝ E] in
private lemma measurable_coset_add (W : Submodule ℝ E) (x : E) :
    Measurable (fun w : W => x + (w : E)) := by fun_prop

/-- The coset volume of a measurable set. -/
theorem cosetVol_apply (W : Submodule ℝ E) (x : E) {S : Set E} (hS : MeasurableSet S) :
    cosetVol W x S = addHaar {w : W | x + (w : E) ∈ S} := by
  rw [cosetVol, Measure.map_apply (measurable_coset_add W x) hS]
  rfl

/-- The coset volume of a fixed measurable set depends measurably on the base point. -/
theorem measurable_cosetVol_apply (W : Submodule ℝ E) {S : Set E} (hS : MeasurableSet S) :
    Measurable fun x => cosetVol W x S := by
  have hT : MeasurableSet {p : E × W | p.1 + (p.2 : E) ∈ S} :=
    hS.preimage (by fun_prop)
  have := measurable_measure_prodMk_left (ν := (addHaar : Measure W)) hT
  convert this using 1
  funext x
  rw [cosetVol_apply W x hS]
  rfl

/-- Translating the coset volume of `x + W` by `v` gives that of `x + v + W`. -/
theorem cosetVol_map_add (W : Submodule ℝ E) (x v : E) :
    (cosetVol W x).map (· + v) = cosetVol W (x + v) := by
  rw [cosetVol, Measure.map_map (measurable_add_const v) (measurable_coset_add W x), cosetVol]
  congr 1
  funext w
  simp only [Function.comp_apply]
  abel

/-- The coset volume depends only on the coset (invariance of Haar measure). -/
theorem cosetVol_add_of_mem (W : Submodule ℝ E) (x : E) {v : E} (hv : v ∈ W) :
    cosetVol W (x + v) = cosetVol W x := by
  have h1 : (addHaar : Measure W).map (fun w : W => (⟨v, hv⟩ : W) + w) = addHaar :=
    map_add_left_eq_self _ _
  conv_rhs => rw [cosetVol, ← h1, Measure.map_map (measurable_coset_add W x)
    (measurable_const_add _)]
  rw [cosetVol]
  congr 1
  funext w
  simp only [Function.comp_apply, Submodule.coe_add]
  abel

/-- The coset volume depends only on the coset. -/
theorem cosetVol_eq_of_sub_mem (W : Submodule ℝ E) {x x' : E} (h : x' - x ∈ W) :
    cosetVol W x' = cosetVol W x := by
  have := cosetVol_add_of_mem W x h
  rwa [add_sub_cancel] at this

/-- Coset volumes are finite on compact sets. -/
theorem cosetVol_lt_top (W : Submodule ℝ E) (x : E) {K : Set E} (hK : IsCompact K) :
    cosetVol W x K < ∞ := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hsub : (fun w : W => x + (w : E)) ⁻¹' K ⊆
      (fun w : W => x + (w : E)) ⁻¹' Metric.closedBall 0 r := preimage_mono hr
  have hcpt : IsCompact ((fun w : W => x + (w : E)) ⁻¹' Metric.closedBall 0 r) := by
    refine Metric.isCompact_of_isClosed_isBounded
      (Metric.isClosed_closedBall.preimage (by fun_prop)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : W)) (r := r + ‖x‖)).subset fun w hw => ?_
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right] at hw ⊢
    have : ‖(w : E)‖ ≤ ‖x + (w : E)‖ + ‖x‖ := by
      calc ‖(w : E)‖ = ‖(x + (w : E)) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + (w : E)‖ + ‖x‖ := norm_sub_le _ _
    change ‖(w : E)‖ ≤ r + ‖x‖
    linarith
  calc cosetVol W x K ≤ cosetVol W x (Metric.closedBall 0 r) := measure_mono hr
    _ = addHaar ((fun w : W => x + (w : E)) ⁻¹' Metric.closedBall 0 r) := by
        rw [cosetVol_apply W x Metric.isClosed_closedBall.measurableSet]; rfl
    _ < ∞ := hcpt.measure_lt_top

/-- **A coset index** for `W`: a measurable map `q` with `q z ∈ z + W` which is constant on the
cosets of `W`; its fibers are exactly the cosets (`q z = q z'` iff `z - z' ∈ W`).  In the paper
the cosets are labelled through "orthogonal projection onto the complement of the appropriate
direction space" (tex 2407–2409). -/
structure IsCosetIndex (W : Submodule ℝ E) (q : E → E) : Prop where
  measurable : Measurable q
  sub_mem : ∀ z, q z - z ∈ W
  add_eq : ∀ z, ∀ w ∈ W, q (z + w) = q z

/-- **Flat volume along `W`, with explicit data** (Section 7.4, tex 2462–2464: "given the coset
in the complete component, the restriction of the leaf measure is proportional to Lebesgue measure
on that whole coset"): `(β, κ)` is a fiber disintegration of `θ` (formula (7.1)) over the coset
index `q`, and for `β`-almost every index `x` the leaf `κ x` is `c x` times Lebesgue measure on
the coset `x + W`.  The measure `β.withDensity c` is then the "uncentered quotient measure" of
Lemma 7.14. -/
structure IsFlatAlong (W : Submodule ℝ E) (θ : Measure E) (q : E → E) (β : Measure E)
    (κ : E → Measure E) (c : E → ℝ≥0∞) : Prop where
  index : IsCosetIndex W q
  disint : IsFiberDisintegration θ q β κ
  measurable_c : Measurable c
  flat : ∀ᵐ x ∂β, κ x = c x • cosetVol W x

/-- **Flat volume along the subspace `W`** (Section 7.4): some disintegration of `θ` over the
cosets of `W` has leaves proportional to Lebesgue measure on the cosets. -/
def FlatAlong (W : Submodule ℝ E) (θ : Measure E) : Prop :=
  ∃ (q : E → E) (β : Measure E) (κ : E → Measure E) (c : E → ℝ≥0∞), IsFlatAlong W θ q β κ c

/-- A normalized bump on a finite-dimensional space. -/
private lemma exists_bump {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] (μG : Measure G)
    [μG.IsAddHaarMeasure] : ∃ φ : G → ℝ≥0∞, Measurable φ ∧ ∫⁻ u, φ u ∂μG = 1 := by
  set B := Metric.closedBall (0 : G) 1
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have h0 : μG B ≠ 0 := (Metric.measure_closedBall_pos μG 0 one_pos).ne'
  have htop : μG B ≠ ∞ := (isCompact_closedBall (0 : G) 1).measure_lt_top.ne
  refine ⟨B.indicator fun _ => (μG B)⁻¹, measurable_const.indicator hB, ?_⟩
  rw [lintegral_indicator_const hB, ENNReal.inv_mul_cancel h0 htop]

/-- **Subspace-invariant Radon measures are products.**  A locally finite measure on a
finite-dimensional real vector space `E`, invariant under translation by every vector of a
subspace `W`, is, in the linear splitting `W × U ≅ E`, `(w, u) ↦ w + u`, along any complement
`U` of `W`, the product of Haar measure on `W` and a σ-finite measure on `U` (the image of `θ`
weighted by a normalized bump in the `W` coordinate, as in Lemma 7.14: "Recover the latter
measure using a compact bump function of integral one in the `W` coordinate", tex 2473). -/
theorem exists_eq_map_prod_of_map_add_eq (W : Submodule ℝ E) (θ : Measure E)
    [IsLocallyFiniteMeasure θ] (hinv : ∀ v ∈ W, θ.map (· + v) = θ) (U : Submodule ℝ E)
    (hWU : IsCompl W U) :
    ∃ ζ' : Measure U, SigmaFinite ζ' ∧
      θ = ((addHaar : Measure W).prod ζ').map (Submodule.prodEquivOfIsCompl W U hWU) := by
  set L : (W × U) ≃L[ℝ] E :=
    (Submodule.prodEquivOfIsCompl W U hWU).toContinuousLinearEquiv with hL
  have hLapp : ∀ p : W × U, L p = (p.1 : E) + p.2 := fun p => rfl
  have hLm : Measurable L := L.continuous.measurable
  have hLsm : Measurable L.symm := L.symm.continuous.measurable
  have hLsymm_add : ∀ (z : E) (w : W), L.symm (z + w) = ((L.symm z).1 + w, (L.symm z).2) := by
    intro z w
    apply L.injective
    rw [L.apply_symm_apply, hLapp]
    conv_lhs => rw [← L.apply_symm_apply z, hLapp]
    simp only [Submodule.coe_add]
    abel
  have hLsymm_U : ∀ u : U, L.symm u = (0, u) := fun u =>
    Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU u
  -- the measure in the splitting `E ≅ W × U`
  set ζ : Measure (W × U) := θ.map L.symm with hζ
  have hθ : θ = ζ.map L := by
    ext S hS
    rw [hζ, Measure.map_apply hLm hS, Measure.map_apply hLsm (hLm hS)]
    congr 1
    ext z
    simp
  have hinvζ : ∀ a : W, ζ.map (fun p : W × U => (p.1 + a, p.2)) = ζ := by
    intro a
    have hf : Measurable fun p : W × U => (p.1 + a, p.2) := by fun_prop
    rw [hζ, Measure.map_map hf hLsm]
    have h1 : ((fun p : W × U => (p.1 + a, p.2)) ∘ L.symm) = L.symm ∘ (· + (a : E)) := by
      funext z
      simp only [Function.comp_apply]
      rw [hLsymm_add]
    rw [h1, ← Measure.map_map hLsm (measurable_add_const _), hinv _ a.2]
  set A : ℕ → Set U := fun n => Metric.closedBall (0 : U) n with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n => Metric.isClosed_closedBall.measurableSet
  have hAmono : Monotone A := fun i j hij =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast hij)
  have hAcover : ⋃ n, A n = univ := by
    refine eq_univ_of_forall fun u => mem_iUnion.2 ⟨⌈‖u‖⌉₊, ?_⟩
    simp only [hA, Metric.mem_closedBall, dist_zero_right]
    exact Nat.le_ceil _
  have hfin : ∀ n : ℕ, ζ (Metric.closedBall (0 : W) n ×ˢ A n) ≠ ∞ := by
    intro n
    have hK : IsCompact (Metric.closedBall (0 : W) n ×ˢ A n) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    rw [hζ, Measure.map_apply hLsm hK.measurableSet]
    exact ((L.symm.toHomeomorph.isCompact_preimage).2 hK).measure_lt_top.ne
  obtain ⟨φ, hφ, hφ1⟩ := exists_bump (addHaar : Measure W)
  obtain ⟨hσ, hprod⟩ := eq_haar_prod_of_translation_invariant addHaar ζ hinvζ A hAm hAmono
    hAcover hfin φ hφ hφ1
  set ζ' : Measure U := (ζ.withDensity fun p => φ p.1).map Prod.snd with hζ'
  refine ⟨_, hσ, ?_⟩
  rw [hθ, hprod]
  rfl

/-- **Main theorem: a `W`-invariant Radon measure has flat volume along `W`.**  The coset index
is the `U`-coordinate of a complement, the transverse measure the second factor of
`exists_eq_map_prod_of_map_add_eq`, and every leaf is exactly Lebesgue measure on its coset. -/
theorem flatAlong_of_map_add_eq (W : Submodule ℝ E) (θ : Measure E)
    [IsLocallyFiniteMeasure θ] (hinv : ∀ v ∈ W, θ.map (· + v) = θ) : FlatAlong W θ := by
  classical
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  obtain ⟨ζ', hσ, hθ⟩ := exists_eq_map_prod_of_map_add_eq W θ hinv U hWU
  set L : (W × U) ≃L[ℝ] E :=
    (Submodule.prodEquivOfIsCompl W U hWU).toContinuousLinearEquiv with hL
  have hLapp : ∀ p : W × U, L p = (p.1 : E) + p.2 := fun p => rfl
  have hLm : Measurable L := L.continuous.measurable
  have hLsm : Measurable L.symm := L.symm.continuous.measurable
  have hLsymm_add : ∀ (z : E) (w : W), L.symm (z + w) = ((L.symm z).1 + w, (L.symm z).2) := by
    intro z w
    apply L.injective
    rw [L.apply_symm_apply, hLapp]
    conv_lhs => rw [← L.apply_symm_apply z, hLapp]
    simp only [Submodule.coe_add]
    abel
  have hLsymm_U : ∀ u : U, L.symm u = (0, u) := fun u =>
    Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU u
  have hθL : θ = ((addHaar : Measure W).prod ζ').map L := hθ
  -- the disintegration over the cosets
  have hU : MeasurableSet (U : Set E) := (Submodule.isClosed_of_finiteDimensional U).measurableSet
  set q : E → E := fun z => ((L.symm z).2 : E) with hq
  have hqm : Measurable q := (continuous_subtypeVal.comp (continuous_snd.comp
    L.symm.continuous)).measurable
  set κ : E → Measure E := fun x => if x ∈ U then cosetVol W x else 0 with hκ
  have hindex : IsCosetIndex W q := by
    refine ⟨hqm, fun z => ?_, fun z w hw => ?_⟩
    · have h := L.apply_symm_apply z
      rw [hLapp] at h
      have : q z - z = -((L.symm z).1 : E) := by
        simp only [hq]
        nth_rewrite 2 [← h]
        abel
      rw [this]
      exact W.neg_mem (L.symm z).1.2
    · simp only [hq]
      rw [show z + w = z + ((⟨w, hw⟩ : W) : E) from rfl, hLsymm_add]
  have hleaf : ∀ S, MeasurableSet S → Measurable fun x => κ x S := by
    intro S hS
    have : (fun x => κ x S) = fun x => if x ∈ U then cosetVol W x S else 0 :=
      funext fun x => by by_cases hx : x ∈ U <;> simp [hκ, hx]
    rw [this]
    exact Measurable.ite hU (measurable_cosetVol_apply W hS) measurable_const
  have hqU : ∀ x ∈ U, q x = x := fun x hx => by
    simp only [hq]
    rw [show x = ((⟨x, hx⟩ : U) : E) from rfl, hLsymm_U]
  refine ⟨q, ζ'.map (Subtype.val : U → E), κ, 1, hindex, ⟨hqm, hleaf, fun S hS => ?_,
    fun x A hA hx => ?_⟩, measurable_const, ?_⟩
  · calc θ S = ((addHaar : Measure W).prod ζ').map L S := by rw [← hθL]
      _ = ∫⁻ u, (addHaar : Measure W) ((fun w => (w, u)) ⁻¹' (L ⁻¹' S)) ∂ζ' := by
        rw [Measure.map_apply hLm hS]
        exact Measure.prod_apply_symm (hLm hS)
      _ = ∫⁻ x, κ x S ∂(ζ'.map (Subtype.val : U → E)) := by
        rw [lintegral_map (hleaf S hS) measurable_subtypeVal]
        refine lintegral_congr fun u => ?_
        have hu : (u : E) ∈ U := u.2
        simp only [hκ, hu, ite_true]
        rw [cosetVol_apply W _ hS]
        congr 1
        ext w
        simp [hLapp, add_comm]
  · by_cases hxU : x ∈ U
    · simp only [hκ, hxU, ite_true]
      rw [cosetVol_apply W _ (hqm hA)]
      have : {w : W | x + (w : E) ∈ q ⁻¹' A} = ∅ := by
        ext w
        simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rw [hindex.add_eq x w w.2, hqU x hxU]
        exact hx
      rw [this, measure_empty]
    · simp [hκ, hxU]
  · rw [ae_iff]
    refine measure_mono_null (t := (U : Set E)ᶜ) (fun x hx hxU => hx ?_) ?_
    · have hxU' : x ∈ U := hxU
      simp [hκ, hxU']
    · rw [Measure.map_apply measurable_subtypeVal hU.compl]
      have : (Subtype.val : U → E) ⁻¹' (U : Set E)ᶜ = ∅ := by
        ext u
        simp
      rw [this, measure_empty]

/-- **Invariance passes to the closure** (proof of Lemma 7.8: "Continuity on compact test
functions there gives invariance under the full group"): if a Radon measure on `E` is invariant
under the translations by the vectors of `D`, it is invariant under those of any `T ⊆ closure D`;
in particular a countable dense subset of a subspace `W` suffices for `W`. -/
theorem map_add_eq_of_subset_closure (θ : Measure E) [IsLocallyFiniteMeasure θ] {D T : Set E}
    (hT : T ⊆ closure D) (hinv : ∀ v ∈ D, θ.map (· + v) = θ) : ∀ v ∈ T, θ.map (· + v) = θ :=
  fun _ hv => (isClosed_setOf_map_add_right_eq θ).closure_subset_iff.2 hinv (hT hv)

namespace IsFlatAlong

variable {W : Submodule ℝ E} {θ : Measure E} {q : E → E} {β : Measure E} {κ : E → Measure E}
  {c : E → ℝ≥0∞}

/-- With flat leaves, `θ` is the integral of the coset volumes against the uncentered quotient
measure `β.withDensity c`. -/
theorem measure_eq_withDensity (h : IsFlatAlong W θ q β κ c) {S : Set E} (hS : MeasurableSet S) :
    θ S = ∫⁻ x, cosetVol W x S ∂(β.withDensity c) := by
  rw [h.disint.measure_eq S hS, lintegral_withDensity_eq_lintegral_mul β h.measurable_c
    (measurable_cosetVol_apply W hS)]
  refine lintegral_congr_ae (h.flat.mono fun x hx => ?_)
  change κ x S = c x * cosetVol W x S
  rw [hx, smul_apply, smul_eq_mul]

/-- **Flat volume along `W` implies `W`-invariance**: every coset volume is invariant under
translations by `W`, and the coset index does not change. -/
theorem map_add_eq (h : IsFlatAlong W θ q β κ c) {v : E} (hv : v ∈ W) :
    θ.map (· + v) = θ := by
  ext S hS
  rw [Measure.map_apply (measurable_add_const v) hS, h.measure_eq_withDensity hS,
    h.measure_eq_withDensity (measurable_add_const v hS)]
  refine lintegral_congr fun x => ?_
  rw [← Measure.map_apply (measurable_add_const v) hS, cosetVol_map_add,
    cosetVol_add_of_mem W x hv]

/-- Flat volume along `W` and invariance of `θ` itself along a line `ℓ` give flat volume along
`W + ℝℓ`. -/
theorem flatAlong_sup_span_of_map_add (h : IsFlatAlong W θ q β κ c) [IsLocallyFiniteMeasure θ]
    (ℓ : E) (hℓ : ∀ t : ℝ, θ.map (· + t • ℓ) = θ) : FlatAlong (W ⊔ Submodule.span ℝ {ℓ}) θ := by
  refine flatAlong_of_map_add_eq _ θ fun v hv => ?_
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
  have h1 : (fun x => x + (w + t • ℓ)) = (fun x => x + t • ℓ) ∘ (fun x => x + w) := by
    funext x
    simp [add_assoc]
  rw [h1, ← Measure.map_map (measurable_add_const _) (measurable_add_const _), h.map_add_eq hw,
    hℓ t]

/-- **(b) Lemma 7.14 (passing to a new family of sections), abstract form** (tex 2585–2612).
Hypotheses:
* `h` — the induction hypothesis at the current stage: flat volume along `W` (tex 2466: "The
  hypothesis at this step is flat volume along `W`"), with transverse data `(q, β, κ, c)`;
* `IsLocallyFiniteMeasure θ` — "Thus `m_b` is Radon" (tex 2380, Lemma 7.2);
* `hinv` — the hypothesis of Lemma 7.14: "the uncentered quotient measure on `W^+/W` is genuinely
  invariant under translations along a line"; here the quotient measure is `β.withDensity c` on
  the coset representatives, and translation by `t ℓ` acts on representatives by
  `x ↦ q (x + t ℓ)`.  The line may be mixed ("The proof applies to a mixed line as well").
Conclusion: "the leaf measures have flat volume along the sections enlarged by that line".
The proof replaces the paper's rectangle argument on `ℝ × Q` by the subspace theorem
`flatAlong_of_map_add_eq` applied to `W + ℝℓ` ("Combined with the old free volume this gives
volume on the enlarged sections"). -/
theorem flatAlong_sup_span (h : IsFlatAlong W θ q β κ c) [IsLocallyFiniteMeasure θ] (ℓ : E)
    (hinv : ∀ t : ℝ, (β.withDensity c).map (fun x => q (x + t • ℓ)) = β.withDensity c) :
    FlatAlong (W ⊔ Submodule.span ℝ {ℓ}) θ := by
  refine h.flatAlong_sup_span_of_map_add ℓ fun t => ?_
  have hqt : Measurable fun x => q (x + t • ℓ) := h.index.measurable.comp (measurable_add_const _)
  ext S hS
  rw [Measure.map_apply (measurable_add_const _) hS, h.measure_eq_withDensity hS,
    h.measure_eq_withDensity (measurable_add_const _ hS)]
  have h1 : ∀ x, cosetVol W x ((· + t • ℓ) ⁻¹' S) = cosetVol W (q (x + t • ℓ)) S := by
    intro x
    rw [← Measure.map_apply (measurable_add_const _) hS, cosetVol_map_add,
      cosetVol_eq_of_sub_mem W (h.index.sub_mem _)]
  simp_rw [h1]
  rw [← lintegral_map (measurable_cosetVol_apply W hS) hqt, hinv t]

end IsFlatAlong

/-- Flat volume along `W` implies `W`-invariance. -/
theorem FlatAlong.map_add_eq {W : Submodule ℝ E} {θ : Measure E} (h : FlatAlong W θ) {v : E}
    (hv : v ∈ W) : θ.map (· + v) = θ := by
  obtain ⟨q, β, κ, c, h⟩ := h
  exact h.map_add_eq hv

/-- **Flat volume along the whole space is a multiple of Lebesgue measure**: the coset index of
`⊤` is constant, so the disintegration has a single relevant leaf. -/
theorem eq_smul_of_flatAlong_top (μE : Measure E) [μE.IsAddHaarMeasure] {θ : Measure E}
    (h : FlatAlong ⊤ θ) : ∃ r : ℝ≥0∞, θ = r • μE := by
  obtain ⟨q, β, κ, c, h⟩ := h
  have hq : ∀ z, q z = q 0 := fun z => by
    simpa using h.index.add_eq 0 z Submodule.mem_top
  set x0 := q 0 with hx0
  have hκ0 : ∀ x, x ≠ x0 → κ x = 0 := by
    intro x hx
    have h1 := h.disint.fiber x {x}ᶜ (measurableSet_singleton x).compl (by simp)
    have h2 : q ⁻¹' {x}ᶜ = univ := by
      ext z
      simp [hq z, Ne.symm hx]
    rw [h2] at h1
    exact Measure.measure_univ_eq_zero.1 h1
  have hθ : ∀ S, MeasurableSet S → θ S = κ x0 S * β {x0} := by
    intro S hS
    rw [h.disint.measure_eq S hS, ← lintegral_indicator_const (measurableSet_singleton x0)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x = x0
    · subst hx
      simp
    · simp [hκ0 x hx, hx]
  by_cases hβ0 : β {x0} = 0
  · exact ⟨0, Measure.ext fun S hS => by simp [hθ S hS, hβ0]⟩
  have hκx0 : κ x0 = c x0 • cosetVol ⊤ x0 := by
    by_contra hcon
    refine hβ0 (measure_mono_null ?_ (ae_iff.1 h.flat))
    simpa using hcon
  have : IsAddLeftInvariant (cosetVol (⊤ : Submodule ℝ E) x0) := ⟨fun a => by
    have h1 : (fun x => a + x) = (· + a) := funext fun x => add_comm a x
    rw [h1, cosetVol_map_add, cosetVol_add_of_mem _ _ Submodule.mem_top]⟩
  have : IsFiniteMeasureOnCompacts (cosetVol (⊤ : Submodule ℝ E) x0) :=
    ⟨fun K hK => cosetVol_lt_top _ x0 hK⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, cosetVol (⊤ : Submodule ℝ E) x0 = r • μE :=
    ⟨_, isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨β {x0} * c x0 * r, Measure.ext fun S hS => ?_⟩
  rw [hθ S hS, hκx0, smul_apply, hr]
  simp [mul_comm, mul_left_comm]

end Coset

section Final

open SectionToBox

/-- **(c) The final stage gives the leafwise section conclusion.**  At the last negative stage
the subspace is the whole section `y^⊥` (tex 2497: `W = D ∩ y^⊥` with `D = V` once the final
plane of first rows is all of `V`), so its coset in the complete component is the whole
component; flat volume along it, read in the section coordinates `Φ_b` of Lemma 7.2, is the
leafwise section conclusion of `Sec12_Closing/SectionToBox.lean`.  Hypotheses:
* `hS` — (D)/(G) the objects of Section 7 (`SectionData.IsRegular`); only `measurable_Φ` and
  `injective_Φ` are used;
* `MeasurableSingletonClass S.C`, `CountablySeparated S.M` — (D) component labels and the marked
  cover are Borel subsets of Polish spaces (Section 7.3, "the component index is Borel");
* `hcm` — (D) "The set of points with this property is a Borel union of entire components"
  (Lemma 7.2);
* `hrange` — (G) Lemma 7.2: `Φ_b` has image the component ("whose image is the component of
  `p`"; `comp_Φ` of `IsRegular` is the other inclusion);
* `hdis` — (D) formula (7.1): the disintegration of the counting lift over the components;
* `hae` — Lemma 7.2: almost every point of the lift is complete;
* `hflat` — the output of the induction at the final stage: for almost every complete `b`, the leaf
  `m_b` read in the coordinates `Φ_b` has flat volume along the whole section. The coset index of
  the final stage equals the component index because the subspace is all of `y^⊥ ≅ ℝ^{d-1}`
  (`eq_smul_of_flatAlong_top`). -/
theorem leafSectionConclusion_of_flatAlong_top {X : Type*} [MeasurableSpace X]
    [MulAction SL(2, ℝ) X] {d : ℕ} (S : SectionData X d)
    (hS : S.IsRegular) [MeasurableSingletonClass S.C] [MeasurableSpace.CountablySeparated S.M]
    (hcm : MeasurableSet S.complete)
    (hrange : ∀ b ∈ S.complete, S.comp ⁻¹' {b} ⊆ range (S.Φ b))
    {η : Measure X} {β : Measure S.C} {κ : S.C → Measure S.M}
    (hdis : IsFiberDisintegration (S.lift η) S.comp β κ)
    (hae : S.lift η (S.comp ⁻¹' S.completeᶜ) = 0)
    (hflat : ∀ᵐ b ∂β, b ∈ S.complete → FlatAlong ⊤ ((κ b).comap (S.Φ b))) :
    LeafSectionConclusion S η := by
  have hex : ∀ b, ∃ r : ℝ≥0∞, b ∈ S.complete → FlatAlong ⊤ ((κ b).comap (S.Φ b)) →
      κ b = r • S.flatVol b := by
    intro b
    by_cases hb : b ∈ S.complete ∧ FlatAlong ⊤ ((κ b).comap (S.Φ b))
    · obtain ⟨hbc, hbf⟩ := hb
      obtain ⟨r, hr⟩ := eq_smul_of_flatAlong_top volume hbf
      refine ⟨r, fun _ _ => ?_⟩
      have hemb : MeasurableEmbedding (S.Φ b) :=
        (hS.measurable_Φ b).measurableEmbedding (hS.injective_Φ b hbc)
      have hnull : κ b (range (S.Φ b))ᶜ = 0 := by
        refine measure_mono_null (fun z hz => ?_)
          (hdis.fiber b {b}ᶜ (measurableSet_singleton b).compl (by simp))
        simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
        intro hzb
        exact hz (hrange b hbc hzb)
      have hres : (κ b).restrict (range (S.Φ b)) = κ b :=
        Measure.restrict_eq_self_of_ae_mem (measure_mono_null (fun z hz => hz) hnull)
      rw [← hres, ← hemb.map_comap, hr, Measure.map_smul _ hemb.measurable.aemeasurable,
        SectionData.flatVol]
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose c hc using hex
  refine ⟨β.restrict S.complete, κ, c, ⟨hdis.measurable_proj, hdis.measurable_leaf,
    fun E hE => ?_, hdis.fiber⟩, ?_⟩
  · rw [hdis.measure_eq E hE, ← lintegral_add_compl _ hcm]
    have h0 : ∫⁻ b in S.completeᶜ, κ b E ∂β = 0 := by
      refine le_antisymm ?_ zero_le
      calc ∫⁻ b in S.completeᶜ, κ b E ∂β ≤ ∫⁻ b in S.completeᶜ, κ b univ ∂β :=
            lintegral_mono fun b => measure_mono (subset_univ E)
        _ = S.lift η (univ ∩ S.comp ⁻¹' S.completeᶜ) :=
            hdis.setLIntegral_leaf MeasurableSet.univ hcm.compl
        _ = 0 := by rw [univ_inter, hae]
    rw [h0, add_zero]
  · rw [ae_restrict_iff' hcm]
    filter_upwards [hflat] with b hb hbc
    exact ⟨hbc, hc b hbc (hb hbc)⟩

end Final

end RationalBilliards
