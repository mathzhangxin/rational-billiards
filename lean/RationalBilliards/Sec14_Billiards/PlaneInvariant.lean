/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.TranslationInvariant
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Uniqueness of the invariant measure on the punctured plane

In the proof of Proposition 14.1 (the Siegel–Veech formula) the paper uses: "Equivariance and
invariance make that measure invariant under `SL(2, ℝ)`.  It has no atom at zero, so uniqueness
of the invariant measure on the punctured plane shows that it is a multiple `c · dv` of plane
area."  This file proves that uniqueness statement, using only the two shear subgroups.

* `eq_smul_volume_of_shear_invariant`: a measure on `ℝ × ℝ`, finite on compact sets, invariant
  under the shears `(x, y) ↦ (x + s y, y)` and `(x, y) ↦ (x, y + s x)` and with no atom at the
  origin, is `c • volume` with `c < ∞`.

## Idea

Off the axis `y = 0` the map `(x, y) ↦ (x / y, y)` conjugates the shear `(x, y) ↦ (x + s y, y)`
to the translation `(x', y) ↦ (x' + s, y)`.  So the image of `m` restricted to `y ≠ 0` is
`volume ⊗ ν₀` (`eq_volume_prod_of_translation_invariant`), and undoing the change of variables
gives `m (A ×ˢ (B \ {0})) = volume A * ν₁ B` with `ν₁ = |y|⁻¹ ν₀` (`exists_fiber_measure`).
Exchanging the coordinates, `m ((A \ {0}) ×ˢ B) = ν₂ A * volume B`.  Comparing the two formulas
on `[1, 2] ×ˢ B` gives `ν₁ = c • volume` with `c = ν₂ [1, 2] < ∞`.  The axis `y = 0` is `m`-null:
the origin by assumption and the rest by the second formula.  Hence `m` and `c • volume` agree
on measurable rectangles.
-/

open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal

namespace RationalBilliards

/-- the density `|y|⁻¹` -/
private noncomputable def invAbs (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal |y⁻¹|

private lemma measurable_invAbs : Measurable invAbs :=
  ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_inv)

private lemma measurableSet_snd_ne : MeasurableSet {p : ℝ × ℝ | p.2 ≠ 0} :=
  (isOpen_ne_fun continuous_snd continuous_const).measurableSet

private lemma shear_restrict (m : Measure (ℝ × ℝ))
    (hu : ∀ s : ℝ, m.map (fun p : ℝ × ℝ => (p.1 + s * p.2, p.2)) = m) (s : ℝ) :
    (m.restrict {p : ℝ × ℝ | p.2 ≠ 0}).map (fun p : ℝ × ℝ => (p.1 + s * p.2, p.2))
      = m.restrict {p : ℝ × ℝ | p.2 ≠ 0} := by
  have hY := measurableSet_snd_ne
  have hm : Measurable (fun p : ℝ × ℝ => (p.1 + s * p.2, p.2)) := by fun_prop
  have h := Measure.restrict_map (μ := m) hm hY
  rw [hu s] at h
  exact h.symm

/-- the measure `(x, y) ↦ (x / y, y)` of `m` restricted to `y ≠ 0` -/
private noncomputable def straighten (m : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (m.restrict {p : ℝ × ℝ | p.2 ≠ 0}).map (fun p : ℝ × ℝ => (p.1 / p.2, p.2))

private lemma straighten_map_add (m : Measure (ℝ × ℝ))
    (hu : ∀ s : ℝ, m.map (fun p : ℝ × ℝ => (p.1 + s * p.2, p.2)) = m) (a : ℝ) :
    (straighten m).map (fun p : ℝ × ℝ => (p.1 + a, p.2)) = straighten m := by
  have hY := measurableSet_snd_ne
  have hφ : Measurable (fun p : ℝ × ℝ => (p.1 / p.2, p.2)) := by fun_prop
  have hT : Measurable (fun p : ℝ × ℝ => (p.1 + a, p.2)) := by fun_prop
  have hm : Measurable (fun p : ℝ × ℝ => (p.1 + a * p.2, p.2)) := by fun_prop
  rw [straighten, Measure.map_map hT hφ]
  conv_rhs => rw [← shear_restrict m hu a, Measure.map_map hφ hm]
  refine Measure.map_congr ?_
  refine ae_restrict_of_forall_mem hY fun p hp => ?_
  have hp' : p.2 ≠ 0 := hp
  simp only [Function.comp_apply, Prod.mk.injEq, and_true]
  field_simp

private lemma straighten_box_lt_top (m : Measure (ℝ × ℝ)) [IsFiniteMeasureOnCompacts m] (R : ℝ) :
    straighten m (Icc (-R) R ×ˢ Icc (-R) R) < ∞ := by
  have hφ : Measurable (fun p : ℝ × ℝ => (p.1 / p.2, p.2)) := by fun_prop
  have hS : MeasurableSet (Icc (-R) R ×ˢ Icc (-R) R) := measurableSet_Icc.prod measurableSet_Icc
  rw [straighten, Measure.map_apply hφ hS, Measure.restrict_apply (hφ hS)]
  have hK : IsCompact (Icc (-(R * R)) (R * R) ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  refine (measure_mono ?_).trans_lt hK.measure_lt_top
  rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3⟩
  have hy : y ≠ 0 := h3
  simp only [mem_Icc] at h1 h2
  refine ⟨?_, h2⟩
  have e : x = x / y * y := by field_simp
  have a1 : |x / y| ≤ R := abs_le.2 h1
  have a2 : |y| ≤ R := abs_le.2 h2
  have a3 : |x| ≤ R * R := by
    rw [e, abs_mul]
    exact mul_le_mul a1 a2 (abs_nonneg _) ((abs_nonneg _).trans a1)
  exact abs_le.1 a3

private lemma iUnion_Icc_nat : ⋃ n : ℕ, Icc (-(n : ℝ)) n = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  exact ⟨n, abs_le.1 hn⟩

private lemma monotone_Icc_nat : Monotone fun n : ℕ => Icc (-(n : ℝ)) n := fun i j hij =>
  Icc_subset_Icc (neg_le_neg (by exact_mod_cast hij)) (by exact_mod_cast hij)

/-- **Step 1**: a measure invariant under the shears `(x, y) ↦ (x + s y, y)` is, off the axis
`y = 0`, a product of Lebesgue measure in `x` and a measure in `y`. -/
private lemma exists_fiber_measure (m : Measure (ℝ × ℝ)) [IsFiniteMeasureOnCompacts m]
    (hu : ∀ s : ℝ, m.map (fun p : ℝ × ℝ => (p.1 + s * p.2, p.2)) = m) :
    ∃ ν : Measure ℝ, ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      m (A ×ˢ (B \ {0})) = volume A * ν B := by
  have hY := measurableSet_snd_ne
  have hφ : Measurable (fun p : ℝ × ℝ => (p.1 / p.2, p.2)) := by fun_prop
  have hψ : Measurable (fun p : ℝ × ℝ => (p.1 * p.2, p.2)) := by fun_prop
  set ζ := straighten m with hζdef
  set φ0 : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) 1).indicator 1 with hφ0def
  have hφ0 : Measurable φ0 := measurable_one.indicator measurableSet_Icc
  have hφ1 : ∫⁻ u, φ0 u = 1 := by
    rw [hφ0def, lintegral_indicator_one measurableSet_Icc]
    simp
  set ν₀ : Measure ℝ := (ζ.withDensity fun p => φ0 p.1).map Prod.snd with hν₀def
  have hζ : ζ = (volume : Measure ℝ).prod ν₀ :=
    eq_volume_prod_of_translation_invariant ζ (straighten_map_add m hu)
      (fun n : ℕ => Icc (-(n : ℝ)) n) (fun n => measurableSet_Icc) monotone_Icc_nat
      iUnion_Icc_nat (fun n => (straighten_box_lt_top m n).ne) φ0 hφ0 hφ1
  have hν₀ : ∀ n : ℕ, ν₀ (Icc (-(n : ℝ)) n) < ∞ := by
    intro n
    rw [hν₀def, Measure.map_apply measurable_snd measurableSet_Icc,
      withDensity_apply _ (measurable_snd measurableSet_Icc)]
    calc ∫⁻ p in Prod.snd ⁻¹' Icc (-(n : ℝ)) n, φ0 p.1 ∂ζ
        = ∫⁻ p in Prod.snd ⁻¹' Icc (-(n : ℝ)) n,
            (Prod.fst ⁻¹' Icc (0 : ℝ) 1).indicator 1 p ∂ζ := rfl
      _ = ζ.restrict (Prod.snd ⁻¹' Icc (-(n : ℝ)) n) (Prod.fst ⁻¹' Icc (0 : ℝ) 1) :=
          lintegral_indicator_one (measurable_fst measurableSet_Icc)
      _ ≤ ζ (Icc (-((n : ℝ) + 1)) (n + 1) ×ˢ Icc (-((n : ℝ) + 1)) (n + 1)) := by
          rw [Measure.restrict_apply (measurable_fst measurableSet_Icc)]
          refine measure_mono ?_
          rintro ⟨x, y⟩ ⟨h1, h2⟩
          have h1' : x ∈ Icc (0 : ℝ) 1 := h1
          have h2' : y ∈ Icc (-(n : ℝ)) n := h2
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          exact ⟨⟨by linarith [h1'.1], by linarith [h1'.2]⟩,
            ⟨by linarith [h2'.1], by linarith [h2'.2]⟩⟩
      _ < ∞ := straighten_box_lt_top m _
  have : SigmaFinite ν₀ := ⟨⟨⟨fun n : ℕ => Icc (-(n : ℝ)) n, fun _ => trivial, hν₀,
    iUnion_Icc_nat⟩⟩⟩
  refine ⟨ν₀.withDensity invAbs, fun A B hA hB => ?_⟩
  have hAB : MeasurableSet (A ×ˢ (B \ {0})) := hA.prod (hB.diff (measurableSet_singleton 0))
  have h1 : m.restrict {p : ℝ × ℝ | p.2 ≠ 0}
      = ζ.map (fun p : ℝ × ℝ => (p.1 * p.2, p.2)) := by
    rw [hζdef, straighten, Measure.map_map hψ hφ]
    conv_lhs => rw [← Measure.map_id (μ := m.restrict {p : ℝ × ℝ | p.2 ≠ 0})]
    refine Measure.map_congr (ae_restrict_of_forall_mem hY fun p hp => ?_)
    have hp' : p.2 ≠ 0 := hp
    simp only [id, Function.comp_apply]
    ext
    · simp only
      field_simp
    · rfl
  have h2 : m (A ×ˢ (B \ {0})) = m.restrict {p : ℝ × ℝ | p.2 ≠ 0} (A ×ˢ (B \ {0})) := by
    rw [Measure.restrict_apply hAB]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_prod, Set.mem_sdiff, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [h2, h1, Measure.map_apply hψ hAB, hζ, Measure.prod_apply_symm (hψ hAB),
    withDensity_apply _ hB, ← lintegral_indicator hB,
    ← lintegral_const_mul _ (measurable_invAbs.indicator hB)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ B \ {0}
  · have hy0 : y ≠ 0 := hy.2
    have e : (fun x : ℝ => (x, y)) ⁻¹' ((fun p : ℝ × ℝ => (p.1 * p.2, p.2)) ⁻¹' A ×ˢ (B \ {0}))
        = (· * y) ⁻¹' A := by
      ext x
      simp only [mem_preimage, mem_prod]
      exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
    rw [e, Real.volume_preimage_mul_right hy0, indicator_of_mem hy.1, invAbs, mul_comm]
  · have e : (fun x : ℝ => (x, y)) ⁻¹' ((fun p : ℝ × ℝ => (p.1 * p.2, p.2)) ⁻¹' A ×ˢ (B \ {0}))
        = ∅ := by
      ext x
      simp only [mem_preimage, mem_prod, mem_empty_iff_false, iff_false]
      exact fun h => hy h.2
    rw [e, measure_empty]
    by_cases hyB : y ∈ B
    · have hy0 : y = 0 := by
        by_contra h0
        exact hy ⟨hyB, h0⟩
      rw [indicator_of_mem hyB, hy0, invAbs]
      simp
    · rw [indicator_of_notMem hyB, mul_zero]

/-- **Step 2**: the same with the two coordinates exchanged. -/
private lemma exists_fiber_measure' (m : Measure (ℝ × ℝ)) [IsFiniteMeasureOnCompacts m]
    (hubar : ∀ s : ℝ, m.map (fun p : ℝ × ℝ => (p.1, p.2 + s * p.1)) = m) :
    ∃ ν : Measure ℝ, ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      m ((A \ {0}) ×ˢ B) = ν A * volume B := by
  have : IsFiniteMeasureOnCompacts (m.map Prod.swap) :=
    IsFiniteMeasureOnCompacts.map m (Homeomorph.prodComm ℝ ℝ)
  have hu' : ∀ s : ℝ, (m.map Prod.swap).map (fun p : ℝ × ℝ => (p.1 + s * p.2, p.2))
      = m.map Prod.swap := by
    intro s
    rw [Measure.map_map (by fun_prop) measurable_swap]
    conv_rhs => rw [← hubar s, Measure.map_map measurable_swap (by fun_prop)]
    rfl
  obtain ⟨ν, hν⟩ := exists_fiber_measure (m.map Prod.swap) hu'
  refine ⟨ν, fun A B hA hB => ?_⟩
  have h := hν B A hB hA
  rw [Measure.map_apply measurable_swap (hB.prod (hA.diff (measurableSet_singleton 0))),
    preimage_swap_prod] at h
  rw [h, mul_comm]

/-- **uniqueness of the invariant measure on the punctured plane**: a measure on `ℝ × ℝ`, finite
on compact sets, invariant under both shears `(x, y) ↦ (x + s y, y)` and `(x, y) ↦ (x, y + s x)`
for all real `s`, and with no atom at the origin, is a constant multiple of Lebesgue measure -/
theorem eq_smul_volume_of_shear_invariant (m : Measure (ℝ × ℝ)) [IsFiniteMeasureOnCompacts m]
    (hu : ∀ s : ℝ, m.map (fun p : ℝ × ℝ => (p.1 + s * p.2, p.2)) = m)
    (hubar : ∀ s : ℝ, m.map (fun p : ℝ × ℝ => (p.1, p.2 + s * p.1)) = m)
    (h0 : m {(0, 0)} = 0) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ m = c • (volume : Measure (ℝ × ℝ)) := by
  obtain ⟨ν₁, h₁⟩ := exists_fiber_measure m hu
  obtain ⟨ν₂, h₂⟩ := exists_fiber_measure' m hubar
  have hI : Icc (1 : ℝ) 2 \ {0} = Icc 1 2 := by
    ext x
    simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, and_iff_left_iff_imp]
    intro h hx
    linarith [h.1]
  have hvI : volume (Icc (1 : ℝ) 2) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  -- the `y`-marginal is `c` times Lebesgue measure
  have hν₁ : ∀ B : Set ℝ, MeasurableSet B → ν₁ B = ν₂ (Icc 1 2) * volume B := by
    intro B hB
    have a := h₁ (Icc 1 2) B measurableSet_Icc hB
    have b := h₂ (Icc 1 2) (B \ {0}) measurableSet_Icc (hB.diff (measurableSet_singleton 0))
    rw [hI] at b
    rw [hvI, one_mul] at a
    rw [← a, b, measure_sdiff_null (measure_singleton 0)]
  have hc : ν₂ (Icc 1 2) ≠ ∞ := by
    have a := h₁ (Icc 1 2) (Icc 1 2) measurableSet_Icc measurableSet_Icc
    rw [hI, hvI, one_mul, hν₁ _ measurableSet_Icc, hvI, mul_one] at a
    rw [← a]
    exact ((isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  -- the axis `y = 0` is null
  have haxis : m (univ ×ˢ {0}) = 0 := by
    have a := h₂ univ {0} MeasurableSet.univ (measurableSet_singleton 0)
    rw [Real.volume_singleton, mul_zero] at a
    refine measure_mono_null ?_ (measure_union_null a h0)
    rintro ⟨x, y⟩ ⟨-, hy⟩
    have hy' : y = 0 := hy
    by_cases hx : x = 0
    · exact Or.inr (by simp [hx, hy'])
    · exact Or.inl ⟨⟨trivial, hx⟩, hy⟩
  obtain ⟨c, hcc⟩ : ∃ c : ℝ≥0, ν₂ (Icc 1 2) = c := ⟨_, (ENNReal.coe_toNNReal hc).symm⟩
  refine ⟨c, ENNReal.coe_ne_top, ?_⟩
  have key : (c • (volume : Measure ℝ)).prod (volume : Measure ℝ) = m := by
    refine Measure.prod_eq fun A B hA hB => ?_
    have e : m (A ×ˢ B) = m (A ×ˢ (B \ {0})) := by
      refine le_antisymm ?_ (measure_mono (prod_mono_right sdiff_subset))
      calc m (A ×ˢ B) ≤ m (A ×ˢ (B \ {0}) ∪ univ ×ˢ {0}) := by
            refine measure_mono ?_
            rintro ⟨x, y⟩ ⟨hx, hy⟩
            by_cases hy0 : y = 0
            · exact Or.inr ⟨trivial, hy0⟩
            · exact Or.inl ⟨hx, hy, hy0⟩
        _ ≤ m (A ×ˢ (B \ {0})) + m (univ ×ˢ {0}) := measure_union_le _ _
        _ = m (A ×ˢ (B \ {0})) := by rw [haxis, add_zero]
    rw [e, h₁ A B hA hB, hν₁ B hB, hcc, smul_apply, ENNReal.smul_def, smul_eq_mul]
    ring
  rw [← key, Measure.volume_eq_prod, Measure.prod_smul_left]
  rfl

end RationalBilliards
