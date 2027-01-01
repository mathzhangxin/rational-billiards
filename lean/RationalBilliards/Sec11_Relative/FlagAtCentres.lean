/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.RelativeProjection
import RationalBilliards.Sec05_Flags.FlagFlow

/-!
# The flag at the centers of the relative stage

Paper, Proposition 5.3 (i) ("The flags at negative times are the flat transports of these
flags", tex 1730–1731), used in Section 11 as "`(πD)^⊥ = E_n(Z)` and `T̄ E_n(Z) = E_n(Y)`" (tex
4533).  `ae_flagAt`: for a flag that is canonical for `ν` and for the earlier law `(a_{-J})_* ν`,
the canonical frames have the property `Sat9Rel.FlagAt` at almost every earlier point.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat9Rel

open Dynamics Moduli Thm18 MixedCase StageRelV7 RelPrefix58 Pencils115
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

lemma colSpan_mul_unit {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℝ) {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : IsUnit c.det) : colSpan (F * c) = colSpan F := by
  rw [colSpan_eq_range, colSpan_eq_range]
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨c *ᵥ u, by simp [Matrix.mulVec_mulVec]⟩
  · rintro ⟨u, rfl⟩
    refine ⟨c⁻¹ *ᵥ u, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hc, Matrix.mul_one]

/-- **Almost every earlier point carries the flag** -/
theorem ae_flagAt {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl0 : I.IsCanonFlag FI ν Fl) (J : ℕ)
    (hFl : I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(J : ℝ)) • y) Fl) :
    ∀ᵐ Y ∂ν, FlagAt I.G (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) J
      (SL2.aSL (-(J : ℝ)) • Y) := by
  have hn : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have h1 := ae_of_ae_map (measurable_τB FI).aemeasurable
    (FlagFlow.canonFlag_map_aSL I FI ν hgood hFl0 (-(J : ℝ)) hFl _ hn)
  filter_upwards [I.ae_baseGood hg hκ x₀ FI ν hgood Fl hFl0, hgood, h1] with Y hb hY hfl
  have hYb : SL2.aSL (J : ℝ) • SL2.aSL (-(J : ℝ)) • Y = Y := by
    rw [smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  obtain ⟨hp, hi, hl⟩ := frame_props I FI Fl hb
  unfold FlagAt
  rw [hYb]
  refine ⟨hp, hi, hl, ?_⟩
  have hc : ∀ x, I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x = relFrame FI _ (Fl _ hn) x := by
    intro x; simp only [StratumInputs.canonFrames, hn, ↓reduceDIte]
  rw [GY_eq', hc, hc, balCocycle_mul_relFrame FI _ _ hY, relFrame, τB_smul FI _ hY, hfl]
  obtain ⟨c, hcu, hfr⟩ := frS_smul_bSub FI (SL2.aSL (-(J : ℝ))) (Fl _ hn (τB FI Y))
  rw [hfr, hFl0.2.1, ← Matrix.mul_assoc, colSpan_mul_unit _ hcu]

end Sat9Rel
end RationalBilliards
