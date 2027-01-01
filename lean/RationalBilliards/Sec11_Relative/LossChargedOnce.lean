/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.DiscreteLoss

/-!
# The sources outside the retained set are charged once

"Choose the compact bounds and coarse patches to meet their share of this budget" (tex 4056–4057).
The partner of a pair carries the mark whether the source is retained, so that a pair with a source
outside the retained set is discarded with the partner; Lemma 8.5 for the marked partner is
`map_PhiR_le`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace RationalBilliards
namespace Rel24

open DiscreteLoss

variable {X Pt Y 𝒱 : Type*} [MeasurableSpace X] [MeasurableSpace Pt] [MeasurableSpace Y]
  [MeasurableSpace 𝒱]

/-- the partner with the mark whether the source is retained -/
def PhiR (G : ℕ → Set X) (Φ : ℕ → ℕ → X × Pt → Y) (N j : ℕ) (q : X × Pt) : Y × Prop :=
  (Φ N j q, q.1 ∈ G j)

/-- the discarded marked partners -/
def BadR (Bad : Set Y) : Set (Y × Prop) := {y | y.1 ∈ Bad ∨ ¬ y.2}

omit [MeasurableSpace X] [MeasurableSpace Pt] [MeasurableSpace Y] in
lemma notMem_BadR {G : ℕ → Set X} {Φ : ℕ → ℕ → X × Pt → Y} {Bad : Set Y} {N j : ℕ} {q : X × Pt} :
    PhiR G Φ N j q ∉ BadR Bad ↔ Φ N j q ∉ Bad ∧ q.1 ∈ G j := by
  simp [PhiR, BadR]

lemma measurable_PhiR {G : ℕ → Set X} (hG : ∀ j, MeasurableSet (G j)) {Φ : ℕ → ℕ → X × Pt → Y}
    (hΦ : ∀ N j, Measurable (Φ N j)) (N j : ℕ) : Measurable (PhiR G Φ N j) :=
  (hΦ N j).prodMk ((measurable_mem.2 (hG j)).comp measurable_fst)

lemma measurableSet_BadR {Bad : Set Y} (hB : MeasurableSet Bad) : MeasurableSet (BadR Bad) :=
  (measurable_fst hB).union (measurable_snd (MeasurableSet.of_discrete (s := {b : Prop | ¬ b})))

/-- the discarded mass at the retained sources is that of `Bad` -/
lemma map_BadR (ρ : Measure X) {τ : X → Y} (hτ : Measurable τ) {Bad : Set Y}
    (hB : MeasurableSet Bad) :
    ρ.map (fun ω => (τ ω, True)) (BadR Bad) = ρ.map τ Bad := by
  rw [Measure.map_apply (hτ.prodMk measurable_const) (measurableSet_BadR hB),
    Measure.map_apply hτ hB]
  congr 1
  ext ω
  simp [BadR]

/-- **Lemma 8.5 for the marked partner**: the law of the marked partner is dominated as that of the
partner, when the density is supported in the retained set -/
theorem map_PhiR_le (ρ : Measure X) [SFinite ρ] {u : X → ℝ} (hu : Measurable u) (v : X → 𝒱)
    (hv : Measurable v) (κ : Kernel 𝒱 Pt) [IsSFiniteKernel κ] {G : ℕ → Set X}
    (hG : ∀ j, MeasurableSet (G j)) {Φ : ℕ → ℕ → X × Pt → Y} (hΦ : ∀ N j, Measurable (Φ N j))
    {N j : ℕ} (huG : ∀ ω, ω ∉ G j → u ω ≤ 0) {τ : X → Y} (hτ : Measurable τ) {C : ℝ≥0∞}
    (h : (experiment ρ u v hv κ).map (Φ N j) ≤ C • ρ.map τ) :
    (experiment ρ u v hv κ).map (PhiR G Φ N j) ≤ C • ρ.map (fun ω => (τ ω, True)) := by
  refine Measure.le_iff.2 fun s hs => ?_
  have hs' : MeasurableSet {y : Y | (y, True) ∈ s} := (measurable_id.prodMk measurable_const) hs
  have h1 := h {y : Y | (y, True) ∈ s}
  rw [Measure.map_apply (hΦ N j) hs', smul_apply, Measure.map_apply hτ hs',
    experiment_apply ρ hu v hv κ ((hΦ N j) hs')] at h1
  rw [Measure.map_apply (measurable_PhiR hG hΦ N j) hs, smul_apply,
    Measure.map_apply (hτ.prodMk measurable_const) hs,
    experiment_apply ρ hu v hv κ ((measurable_PhiR hG hΦ N j) hs)]
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h1
  by_cases hω : ω ∈ G j
  · congr 2
    ext a
    simp [PhiR, hω]
  · rw [ENNReal.ofReal_of_nonpos (huG ω hω), zero_mul, zero_mul]

end Rel24
end RationalBilliards
