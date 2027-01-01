/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.SaddlesAndCovers
import RationalBilliards.Strata.SystoleCompactBound

/-!
# "Is a triple cover of" is a closed relation between the strata

A convergent sequence of a stratum has representatives on one fixed surface that converge
(`exists_conv`). **`covers_of_tendsto`**: limits of cyclic triple covers are cyclic triple covers
(tex 5138–5146), so "is a triple cover of" is a closed relation.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Moduli

section Surface

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {α' β' : TranslationStructure T₀ q₀ (upOrder κ)} {α β : TranslationStructure S₀ p₀ κ}

/-- triple covers of equivalent structures -/
theorem IsTripleCover.congr {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀} (h : IsTripleCover α' α π τ)
    (h1 : α'.IsMarkedDiffeoEquiv β') (h2 : α.IsMarkedDiffeoEquiv β) :
    ∃ π τ, IsTripleCover β' β π τ := by
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h1
  obtain ⟨k, hk⟩ := IsAffineHomeo.of_markedDiffeo h2
  exact ⟨_, _, h.map (by simp) hf hk⟩

/-- thickness of equivalent structures -/
theorem Thick.congr {ε : ℝ} (h : Thick α ε) (h1 : α.IsMarkedDiffeoEquiv β) : Thick β ε := by
  rintro _ ⟨γ, c, hγ, rfl⟩
  obtain ⟨γ', hγ'⟩ := hγ.map (TranslationStructure.IsMarkedDiffeoEquiv.symm h1)
  exact h _ ⟨γ', c, hγ', rfl⟩

/-- a subsequence of a convergent sequence of structures -/
theorem Conv.subseq {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}
    (h : Conv a a₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Conv (fun n => a (φ n)) a₀ :=
  fun c hc K hK hKc ε hε => hφ.eventually (h c hc K hK hKc ε hε)

end Surface

section Stratum

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- **a convergent sequence of the stratum, on the fixed surface**: representatives of the points
converge as structures -/
theorem exists_conv {y : ℕ → X} {y₀ : X} (h : Tendsto y atTop (𝓝 y₀)) :
    ∃ (b : ℕ → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ) (b₀ : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ),
      Conv b b₀ ∧ (∀ᶠ n in atTop, (b n).IsMarkedDiffeoEquiv (𝔐.α (y n))) ∧
        b₀.IsMarkedDiffeoEquiv (𝔐.α y₀) := by
  classical
  obtain ⟨U, β, γ, P, hUo, hxU, -, hfam, hβ, -⟩ :=
    𝔐.spec.2.2.2.2.1 _ (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) y₀) y₀
      (mem_chart_source (PeriodSpace (abelianPeriodDim g m)) y₀)
  let t : ℕ → U := fun n => if h : y n ∈ U then ⟨y n, h⟩ else ⟨y₀, hxU⟩
  have hU : ∀ᶠ n in atTop, y n ∈ U := h.eventually (hUo.mem_nhds hxU)
  have ht : Tendsto t atTop (𝓝 ⟨y₀, hxU⟩) := by
    refine tendsto_subtype_rng.2 (h.congr' ?_)
    filter_upwards [hU] with n hn
    simp only [t, hn, ↓reduceDIte]
  refine ⟨fun n => β (t n), β ⟨y₀, hxU⟩, Conv.of_family hfam ht, ?_, hβ _⟩
  filter_upwards [hU] with n hn
  have := hβ (t n)
  simp only [t, hn, ↓reduceDIte] at this ⊢
  exact this

end Stratum

section Setting

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  {𝔐 : SurfaceModel g κ A} {𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A'}

/-- **"is a cyclic triple cover of" is a closed relation** between the strata -/
theorem covers_of_tendsto {y' : ℕ → unitAreaLocus A'} {y'₀ : unitAreaLocus A'}
    {y : ℕ → unitAreaLocus A} {y₀ : unitAreaLocus A} (h' : Tendsto y' atTop (𝓝 y'₀))
    (h : Tendsto y atTop (𝓝 y₀)) (hc : ∀ᶠ n in atTop, Covers 𝔐 𝔐' (y' n) (y n)) :
    Covers 𝔐 𝔐' y'₀ y₀ := by
  obtain ⟨a, a₀, ha, hae, ha₀⟩ := exists_conv 𝔐' ((continuous_subtypeVal.tendsto y'₀).comp h')
  obtain ⟨b, b₀, hb, hbe, hb₀⟩ := exists_conv 𝔐 ((continuous_subtypeVal.tendsto y₀).comp h)
  have hev : ∀ᶠ n in atTop, ∃ π τ, IsTripleCover (a n) (b n) π τ := by
    filter_upwards [hc, hae, hbe] with n ⟨π, τ, hn⟩ e1 e2
    exact hn.congr (TranslationStructure.IsMarkedDiffeoEquiv.symm e1)
      (TranslationStructure.IsMarkedDiffeoEquiv.symm e2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  choose π τ hπ using fun n => hN (n + N) (Nat.le_add_left N n)
  obtain ⟨π₀, τ₀, h₀⟩ := (ha.subseq (tendsto_add_atTop_nat N)).triple_limit
    (hb.subseq (tendsto_add_atTop_nat N)) hπ
  exact h₀.congr ha₀ hb₀

end Setting

end Sec13
end RationalBilliards
