/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec02_Lemma23

/-!
# The affine measure satisfies the hypotheses of Theorem 1.10

`Setting.initial_μ`: the statements of Sections 4 to 12 for a measure `ν` with the hypotheses of
Theorem 1.10 (`Setting.Initial`) apply to `ν = μ`.  This is used for the assertions of the paper
"under the affine measure".

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- **the affine measure `μ` satisfies the hypotheses of Theorem 1.10**: it is invariant, so the
moments (1.4), (1.5) of `(a_{-j})_* μ = μ` are those of `μ`.  Their finiteness is derived from the
bounds on circle averages used in the proof of Theorem 1.3 and Theorem 1.10 itself: if `μ` did not
satisfy the hypotheses, no measure would, and then every probability measure would be a limit of the
circle measures. -/
theorem initial_μ : S.Initial S.μ := by
  have hcov := S.coverFacts
  have hpr := S.isProb
  have hinv : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus S.P.A) S.μ :=
    S.hμ.affine.smulInvariantMeasure_sl2
  have hmap : ∀ h : SL(2, ℝ), S.μ.map (fun y => h • y) = S.μ := fun h =>
    (measurePreserving_smul h S.μ).map_eq
  by_contra hno
  -- then every probability measure is a circle limit
  have key : ∀ η : ProbabilityMeasure (unitAreaLocus S.P.A),
      Tendsto (fun t : ℝ => circleProb t S.x₀) atTop (𝓝 η) := by
    intro η
    let Φ : Option (S.P.𝔐.excludedLoci S.x₀) → unitAreaLocus S.P.A → ℝ≥0∞ := fun i =>
      match i with
      | none => S.P.𝔐.sysInv (3 / 2)
      | some N => S.P.𝔐.height S.hg S.hκ N.1
    have hloc : ∀ N : S.P.𝔐.excludedLoci S.x₀,
        (N : Set (unitAreaLocus S.P.A)) = ∅ ∨ S.P.𝔐.IsLocus N.1 := fun N => N.2.imp id And.left
    have hΦ : ∀ i, LowerSemicontinuous (Φ i) := by
      rintro (_ | N)
      · exact S.P.𝔐.lowerSemicontinuous_sysInv S.hg S.hκ (by norm_num)
      · exact (S.P.𝔐.isRegularHeight_height S.hg S.hκ (hloc N)).lsc
    have hbound : ∀ i, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ T : ℝ, ∀ t : ℝ, T < t →
        circleAvg t (Φ i) S.x₀ ≤ C := by
      rintro (_ | N)
      · obtain ⟨C, hC, h⟩ := NRW20.systole_circle_moment S.hg S.hκ S.P.𝔐 {S.x₀}
          isCompact_singleton (3 / 2) (by norm_num) (by norm_num)
        exact ⟨C, hC, 0, fun t ht => h S.x₀ rfl t ht⟩
      · have hreg := S.P.𝔐.isRegularHeight_height S.hg S.hκ (hloc N)
        obtain ⟨b, hb, hcontr⟩ := hreg.contraction
        obtain ⟨t₀, -, hc⟩ := hcontr (1 / 2) (by norm_num) (by norm_num)
        have hx₀ : S.x₀ ∉ N.1 := SurfaceModel.not_mem_of_mem_excludedLoci N.2
        have hfin : S.P.𝔐.height S.hg S.hκ N.1 S.x₀ ≠ ∞ := fun h =>
          hx₀ ((hreg.eq_top_iff S.x₀).1 h)
        exact ⟨ENNReal.ofReal (1 / 2) * S.P.𝔐.height S.hg S.hκ N.1 S.x₀ + b,
          ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin, hb⟩, t₀,
          fun t ht => hc S.x₀ hx₀ t ht⟩
    refine tendsto_circleMeasure_of_criterion S.x₀ η
      (M := closure (MulAction.orbit SL(2, ℝ) S.x₀)) isClosed_closure
      (fun h => subset_closure ⟨h, rfl⟩)
      (S.P.𝔐.isRegularHeight_height S.hg S.hκ (Or.inl rfl)) Φ hΦ hbound ?_
    intro ν hν hνM hU hmom
    have hI : S.Initial ν := ⟨hν, hνM, hU, hmom none, fun N hN => hmom (some ⟨N, hN⟩)⟩
    exact absurd (S.theorem_1_10 hI ▸ hI) hno
  -- two different points
  have h1 := key ⟨Measure.dirac S.x₀, inferInstance⟩
  have h2 := key ⟨S.μ, hpr⟩
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : S.μ = Measure.dirac S.x₀ := (congrArg Subtype.val h3).symm
  apply hno
  have hx : S.x₀ ∈ S.μ.support := by
    rw [S.hμ.support]; exact subset_closure (MulAction.mem_orbit_self S.x₀)
  have hsys := Sat10Top.sys_pos_of_mem_support S.hg S.hκ S.P.𝔐 S.hμ.affine S.hμ.ergodic hx
  refine ⟨hpr, ?_, fun s => hmap _, ⟨S.P.𝔐.sysInv (3 / 2) S.x₀, ?_, fun j => ?_⟩, fun N hN =>
    ⟨S.P.𝔐.height S.hg S.hκ N S.x₀, ?_, fun j => ?_⟩⟩
  · rw [← S.hμ.support]; exact Measure.measure_compl_support
  · refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.inv_ne_top.2 ?_)
    exact (ENNReal.ofReal_pos.2 hsys).ne'
  · rw [hmap, h4, lintegral_dirac]
  · have hreg := S.P.𝔐.isRegularHeight_height S.hg S.hκ (hN.imp id And.left)
    exact fun h => SurfaceModel.not_mem_of_mem_excludedLoci hN ((hreg.eq_top_iff S.x₀).1 h)
  · rw [hmap, h4, lintegral_dirac]

end Setting

end Sat21
end RationalBilliards
