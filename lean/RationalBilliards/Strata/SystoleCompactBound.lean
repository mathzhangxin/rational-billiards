/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Axioms.ExternalCited
import RationalBilliards.Strata.SaddleLengthsLocalBound
import RationalBilliards.Strata.SystoleDistortion

/-!
# The systole is bounded below on compact subsets of `supp μ` (Section 2.3)

* `exists_nhds_saddle_lb`: near every point of the stratum all saddle connections are longer than
  a positive constant (`local_saddle_lb` for the continuous local families of the surface model);
* `sys_pos_of_mem_support`: `sys > 0` on `supp μ`.  In this development `sys = 0` means that there
  is no saddle connection.  This is an open condition (`Background.upperSemicontinuous_sys`), and
  `sys⁻¹` is integrable (`NRW20.systole_integrable`), so it does not occur on `supp μ`;
* `rsys_lb`: `r_Z = min(1, sys Z)/100` is bounded below on compact subsets of `supp μ`.

The uniform circle averages of [NRW20, Theorem 2.3] (`NRW20.systole_circle_moment`) are not used.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat10Top

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- a marked diffeomorphism maps saddle connections to saddle connections with the same holonomy -/
theorem _root_.RationalBilliards.IsSaddleConnection.map {S₀ : Type} [TopologicalSpace S₀]
    [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {p₀ : Fin m → S₀}
    {α₁ α₂ : TranslationStructure S₀ p₀ κ} (h : α₁.IsMarkedDiffeoEquiv α₂) {γ : ℝ → S₀} {c : ℂ}
    (hγ : IsSaddleConnection α₁ γ c) : ∃ γ' : ℝ → S₀, IsSaddleConnection α₂ γ' c := by
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h
  have h1 := hγ.affine hf (by simp)
  have e : (⟨(1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * c.re + (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * c.im,
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * c.re + (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * c.im⟩ : ℂ) =
        c := by
    apply Complex.ext <;> simp
  rw [e] at h1
  exact ⟨_, h1⟩

/-- **near every point all saddle connections are longer than a positive constant** -/
theorem exists_nhds_saddle_lb (𝔐 : SurfaceModel g κ A) (x₀ : X) :
    ∃ ε > 0, ∀ᶠ x in 𝓝 x₀, ∀ ℓ ∈ saddleLengths (𝔐.α x), ε ≤ ℓ := by
  obtain ⟨U, β, γ, P, hU, hx, -, hβ, hβα, -⟩ := 𝔐.spec.2.2.2.2.1
    (chartAt (PeriodSpace (abelianPeriodDim g m)) x₀) (chart_mem_atlas _ _) x₀
    (mem_chart_source _ _)
  obtain ⟨ε, hε, hev⟩ := local_saddle_lb hβ 𝔐.spec.1 ⟨x₀, hx⟩
  refine ⟨ε, hε, ?_⟩
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ h : x ∈ U, ∀ (γ : ℝ → 𝔐.S₀) (h' : ℂ),
      IsSaddleConnection (β ⟨x, h⟩) γ h' → ε ≤ ‖h'‖ := by
    rw [nhds_subtype_eq_comap, eventually_comap] at hev
    filter_upwards [hev] with x hx' h
    exact hx' ⟨x, h⟩ rfl
  filter_upwards [h1, hU.mem_nhds hx] with x h2 hxU
  rintro ℓ ⟨γ', c, hc, rfl⟩
  obtain ⟨γ'', hγ''⟩ := hc.map (TranslationStructure.IsMarkedDiffeoEquiv.symm (hβα ⟨x, hxU⟩))
  exact h2 hxU _ _ hγ''

/-- **the systole is positive on `supp μ`** -/
theorem sys_pos_of_mem_support (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) {x₀ : unitAreaLocus A}
    (hx₀ : x₀ ∈ μ.support) : 0 < 𝔐.sys (x₀ : X) := by
  refine (𝔐.sys_nonneg _).lt_of_ne fun h0 => ?_
  obtain ⟨ε, hε, hev⟩ := exists_nhds_saddle_lb 𝔐 (x₀ : X)
  have h1 : ∀ᶠ x : unitAreaLocus A in 𝓝 x₀, ∀ ℓ ∈ saddleLengths (𝔐.α (x : X)), ε ≤ ℓ :=
    continuous_subtypeVal.continuousAt.eventually hev
  have h2 : ∀ᶠ x : unitAreaLocus A in 𝓝 x₀, 𝔐.sys (x : X) < ε :=
    Background.upperSemicontinuous_sys hg hκ 𝔐 x₀ ε (h0.symm.trans_lt hε)
  have h3 : ∀ᶠ x : unitAreaLocus A in 𝓝 x₀, 𝔐.sys (x : X) = 0 := by
    filter_upwards [h1, h2] with x h4 h5
    rcases (saddleLengths (𝔐.α (x : X))).eq_empty_or_nonempty with he | hne
    · simp [SurfaceModel.sys, systole, he]
    · exact absurd (le_csInf hne h4) (not_le.2 h5)
  have h4 : 0 < μ {x : unitAreaLocus A | 𝔐.sys (x : X) = 0} :=
    (Measure.mem_support_iff_forall _).1 hx₀ _ h3
  refine NRW20.systole_integrable hg hκ 𝔐 μ hμ herg 1 le_rfl one_lt_two (top_le_iff.1 ?_)
  calc (⊤ : ℝ≥0∞) = ∫⁻ x in {x : unitAreaLocus A | 𝔐.sys (x : X) = 0}, ⊤ ∂μ := by
        rw [setLIntegral_const, ENNReal.top_mul h4.ne']
    _ ≤ ∫⁻ x in {x : unitAreaLocus A | 𝔐.sys (x : X) = 0}, 𝔐.sysInv 1 x ∂μ := by
        refine setLIntegral_mono' ((Background.upperSemicontinuous_sys hg hκ 𝔐).measurable
          (measurableSet_singleton 0)) fun x hx => ?_
        have hx' : 𝔐.sys (x : X) = 0 := hx
        simp [SurfaceModel.sysInv, hx']
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **`r_Z` is bounded below on compact subsets of `supp μ`** -/
theorem rsys_lb (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (K : Set (unitAreaLocus A))
    (hK : IsCompact K) (hKs : K ⊆ μ.support) : ∃ c > 0, ∀ x ∈ K, c ≤ rsys 𝔐 x := by
  have hloc : ∀ x₀ ∈ K, ∃ c > 0, ∀ᶠ x : unitAreaLocus A in 𝓝 x₀, 𝔐.sys (x : X) ≠ 0 →
      c ≤ 𝔐.sys (x : X) := fun x₀ _ => by
    obtain ⟨ε, hε, hev⟩ := exists_nhds_saddle_lb 𝔐 (x₀ : X)
    refine ⟨ε, hε, ?_⟩
    filter_upwards [continuous_subtypeVal.continuousAt.eventually hev] with x h1 h2
    rcases (saddleLengths (𝔐.α (x : X))).eq_empty_or_nonempty with he | hne
    · exact absurd (by simp [SurfaceModel.sys, systole, he]) h2
    · exact le_csInf hne h1
  choose! c hc hev using hloc
  obtain ⟨T, hTK⟩ := hK.elim_nhds_subcover' (fun x _ => {y | 𝔐.sys (y : X) ≠ 0 →
    c x ≤ 𝔐.sys (y : X)}) fun x hx => hev x hx
  obtain ⟨e, he, hle⟩ : ∃ e > 0, ∀ x ∈ T, e ≤ c x := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by simp [h] at hx⟩
    · obtain ⟨x, hx, hmin⟩ := T.exists_min_image (fun x => c x) h
      exact ⟨c x, hc x x.2, hmin⟩
  refine ⟨min 1 e / 100, by positivity, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hTK hx)
  have h1 := hxy (sys_pos_of_mem_support hg hκ 𝔐 hμ herg (hKs hx)).ne'
  have h2 := (hle y hy).trans h1
  unfold rsys
  gcongr

end Sat10Top
end RationalBilliards
