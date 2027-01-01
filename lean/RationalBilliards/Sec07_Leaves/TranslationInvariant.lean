/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Translation-invariant measures

Three general facts about translation-invariant measures used in Section 7 of the paper.

* `eq_volume_prod_of_translation_invariant` ("flat volume along an invariant line", proof of
  Lemma 7.14): a measure on `ℝ × X` invariant under all translations of the first coordinate and
  finite on an exhausting sequence of boxes is the product of Lebesgue measure and a measure on
  `X`.

## Idea

For the first two: for `h` continuous with compact support, `a ↦ ∫ h (x + a) ∂μ` is continuous
(`continuous_integral_comp_add_right`), so identities between such integrals pass from a set of
translations to its closure; and a measure finite on compact sets is determined by the integrals
of compactly supported continuous functions (`Measure.ext_of_integral_eq_on_compactlySupported`).

For the third: for measurable `B` inside a set of the exhaustion, `I ↦ ζ (I ×ˢ B)` is a
translation-invariant measure on `ℝ`, finite on compact sets, hence a multiple `c • volume` of
Lebesgue measure by uniqueness of Haar measure; integrating `φ` identifies `c` with
`ζ' B = ∫ 1_B(v) φ(u) ∂ζ`.  So `ζ` and `volume.prod ζ'` agree on measurable rectangles, first
for such `B` and then, by monotone limits, for all measurable `B`.
-/

open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal Pointwise CompactlySupported

namespace RationalBilliards

section Dense

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a continuous compactly supported `h` and a measure `μ` finite on compact sets, the
function `a ↦ ∫ h (x + a) ∂μ` is continuous. -/
theorem continuous_integral_comp_add_right (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {h : E → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) :
    Continuous fun a => ∫ x, h (x + a) ∂μ := by
  refine continuous_iff_continuousAt.2 fun a₀ => ?_
  obtain ⟨t, t_comp, ht⟩ : ∃ t, IsCompact t ∧ t ∈ 𝓝 a₀ := exists_compact_mem_nhds a₀
  have k'_comp : IsCompact (tsupport h + -t) := hs.isCompact.add t_comp.neg
  have A : ContinuousOn (fun a => ∫ x, h (x + a) ∂μ) t := by
    apply continuousOn_integral_of_compact_support k'_comp
    · exact (hc.comp (continuous_snd.add continuous_fst)).continuousOn
    · intro p x hp hx
      contrapose! hx
      exact ⟨x + p, subset_tsupport _ hx, -p, neg_mem_neg.2 hp, by simp⟩
  exact A.continuousAt ht

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Integral of a continuous function against a translated measure. -/
theorem integral_map_add_right (μ : Measure E) (a : E) {h : E → ℝ} (hc : Continuous h) :
    ∫ x, h x ∂(μ.map fun x => x + a) = ∫ x, h (x + a) ∂μ :=
  integral_map (measurable_add_const a).aemeasurable hc.aestronglyMeasurable

end Dense

section Line

variable {X : Type*} [MeasurableSpace X]

/-- The measure `I ↦ ζ (I ×ˢ B)` on `ℝ`. -/
private noncomputable def sliceMeasure (ζ : Measure (ℝ × X)) (B : Set X) : Measure ℝ :=
  (ζ.restrict (univ ×ˢ B)).map Prod.fst

private lemma sliceMeasure_apply (ζ : Measure (ℝ × X)) (B : Set X) {I : Set ℝ}
    (hI : MeasurableSet I) : sliceMeasure ζ B I = ζ (I ×ˢ B) := by
  rw [sliceMeasure, Measure.map_apply measurable_fst hI,
    Measure.restrict_apply (measurable_fst hI)]
  congr 1
  ext ⟨u, v⟩
  simp

private lemma sliceMeasure_map_add (ζ : Measure (ℝ × X))
    (hinv : ∀ a : ℝ, ζ.map (fun p : ℝ × X => (p.1 + a, p.2)) = ζ) {B : Set X}
    (hB : MeasurableSet B) (a : ℝ) :
    (sliceMeasure ζ B).map (fun u => a + u) = sliceMeasure ζ B := by
  ext I hI
  have hm : Measurable (fun u : ℝ => a + u) := measurable_const_add a
  rw [Measure.map_apply hm hI, sliceMeasure_apply ζ B (hm hI), sliceMeasure_apply ζ B hI]
  conv_rhs => rw [← hinv a]
  rw [Measure.map_apply (by fun_prop) (hI.prod hB)]
  congr 1
  ext ⟨u, v⟩
  simp [add_comm]

private lemma sliceMeasure_lt_top (ζ : Measure (ℝ × X)) (A : ℕ → Set X) (hAmono : Monotone A)
    (hfin : ∀ n : ℕ, ζ (Icc (-(n : ℝ)) n ×ˢ A n) ≠ ∞) {B : Set X} {n : ℕ} (hBA : B ⊆ A n)
    {K : Set ℝ} (hK : IsCompact K) : sliceMeasure ζ B K < ∞ := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  set m : ℕ := max n ⌈r⌉₊ with hm
  have hKm : K ⊆ Icc (-(m : ℝ)) m := by
    intro x hx
    have hx' := hr hx
    rw [Real.closedBall_eq_Icc] at hx'
    have h1 : r ≤ (m : ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast le_max_right n ⌈r⌉₊)
    constructor <;> linarith [hx'.1, hx'.2]
  calc sliceMeasure ζ B K ≤ sliceMeasure ζ B (Icc (-(m : ℝ)) m) := measure_mono hKm
    _ = ζ (Icc (-(m : ℝ)) m ×ˢ B) := sliceMeasure_apply ζ B measurableSet_Icc
    _ ≤ ζ (Icc (-(m : ℝ)) m ×ˢ A m) :=
        measure_mono (prod_mono_right (hBA.trans (hAmono (le_max_left n ⌈r⌉₊))))
    _ < ∞ := (hfin m).lt_top

private lemma apply_prod_of_subset (ζ : Measure (ℝ × X))
    (hinv : ∀ a : ℝ, ζ.map (fun p : ℝ × X => (p.1 + a, p.2)) = ζ)
    (A : ℕ → Set X) (hAmono : Monotone A)
    (hfin : ∀ n : ℕ, ζ (Icc (-(n : ℝ)) n ×ˢ A n) ≠ ∞)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {B : Set X} (hB : MeasurableSet B) {n : ℕ} (hBA : B ⊆ A n) {I : Set ℝ}
    (hI : MeasurableSet I) :
    ζ (I ×ˢ B) = volume I * ((ζ.withDensity fun p => φ p.1).map Prod.snd) B := by
  have : IsFiniteMeasureOnCompacts (sliceMeasure ζ B) :=
    ⟨fun K hK => sliceMeasure_lt_top ζ A hAmono hfin hBA hK⟩
  have : IsAddLeftInvariant (sliceMeasure ζ B) := ⟨fun a => sliceMeasure_map_add ζ hinv hB a⟩
  obtain ⟨c, h⟩ : ∃ c : ℝ≥0, sliceMeasure ζ B = c • (volume : Measure ℝ) :=
    ⟨_, isAddLeftInvariant_eq_smul _ _⟩
  have hc : ((ζ.withDensity fun p => φ p.1).map Prod.snd) B = c := by
    rw [Measure.map_apply measurable_snd hB, withDensity_apply _ (measurable_snd hB)]
    have h1 : (Prod.snd ⁻¹' B : Set (ℝ × X)) = univ ×ˢ B := by ext; simp
    rw [h1, ← lintegral_map hφ measurable_fst]
    change ∫⁻ u, φ u ∂(sliceMeasure ζ B) = c
    rw [h, lintegral_smul_measure, hφ1]
    simp
  rw [← sliceMeasure_apply ζ B hI, h, hc]
  simp [mul_comm]

/-- **(b) Flat volume along an invariant line** (proof of Lemma 7.14 of the paper, "Passing to a new
family of sections"): a measure on `ℝ × X` which is invariant under all translations of the first
coordinate, and finite on the sets `[-n, n] × A n` for an exhausting sequence `A n`, is the
product of Lebesgue measure and the measure `ζ' B = ∫ 1_B(v) φ(u) dζ(u, v)`, for any `φ ≥ 0` with
`∫ φ = 1`. -/
theorem eq_volume_prod_of_translation_invariant
    (ζ : Measure (ℝ × X)) (hinv : ∀ a : ℝ, ζ.map (fun p : ℝ × X => (p.1 + a, p.2)) = ζ)
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n)) (hAmono : Monotone A)
    (hAcover : ⋃ n, A n = Set.univ)
    (hfin : ∀ n : ℕ, ζ (Set.Icc (-(n : ℝ)) n ×ˢ A n) ≠ ∞)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1) :
    ζ = (volume : Measure ℝ).prod ((ζ.withDensity fun p => φ p.1).map Prod.snd) := by
  set ζ' : Measure X := (ζ.withDensity fun p => φ p.1).map Prod.snd with hζ'
  have key : ∀ {B : Set X}, MeasurableSet B → ∀ {n : ℕ}, B ⊆ A n → ∀ {I : Set ℝ},
      MeasurableSet I → ζ (I ×ˢ B) = volume I * ζ' B := fun hB _ hBA _ hI =>
    apply_prod_of_subset ζ hinv A hAmono hfin φ hφ hφ1 hB hBA hI
  have hfin' : ∀ n, ζ' (A n) < ∞ := by
    intro n
    have h1 : ζ' (A (n + 1)) ≠ ∞ := by
      intro htop
      have h2 := key (hA (n + 1)) subset_rfl (I := Icc (-((n + 1 : ℕ) : ℝ)) (n + 1 : ℕ))
        measurableSet_Icc
      rw [htop, ENNReal.mul_top] at h2
      · exact hfin (n + 1) h2
      · rw [Real.volume_Icc]
        simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        push_cast
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
    exact (measure_mono (hAmono n.le_succ)).trans_lt h1.lt_top
  have : SigmaFinite ζ' := ⟨⟨⟨A, fun _ => trivial, hfin', hAcover⟩⟩⟩
  refine (Measure.prod_eq fun I B hI hB => ?_).symm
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

end Line

end RationalBilliards
