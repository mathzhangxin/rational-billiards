/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec01_Theorems.CircleLimit

/-!
# Theorem 1.11 (statement): simplicity of the Kontsevich–Zorich spectrum on `𝒱_a`

`(X, A)` is a stratum, `μ` an ergodic affine invariant probability measure, `M = supp μ`.
`KZ.IsCocycleMatrix e e' h x M`: in period charts `e` at `x` and `e'` at `h • x` the map
`y ↦ h • y` is `M ⊗ h` near `x`; the matrix is unique (`IsCocycleMatrix.unique`).
`KZ.SimpleSpectrum`: along returns to a chart the cocycle on the absolute part `𝒱_a` of the tangent
space of `M` has the exponents `λ_1 > ⋯`, each of multiplicity one (tex 488–505). The theorem is
proved in `Sec01_Theorems/CirclesAndSimplicity.lean`.
-/

open MeasureTheory Filter Topology Set Real
open scoped Dynamics ENNReal Manifold MatrixGroups

namespace RationalBilliards

open Dynamics Moduli

namespace KZ

section Defs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X]
  [MulAction SL(2, ℝ) X]

/-- `M` is the matrix of the Kontsevich–Zorich cocycle of `h` at `x`, from the period chart `e`
at `x` to the period chart `e'` at `h • x`: near `x`, the map `y ↦ h • y` reads `M ⊗ h`. -/
def IsCocycleMatrix (e e' : OpenPartialHomeomorph X (PeriodSpace d)) (h : SL(2, ℝ)) (x : X)
    (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  x ∈ e.source ∧ h • x ∈ e'.source ∧
    ∀ᶠ y in 𝓝 x, e' (h • y) =
      prodMatTwoRealAct (Fin d → ℝ) h.val (M.mulVec (e y).1, M.mulVec (e y).2)

/-- The kernel of `H¹(S, Σ; ℝ) → H¹(S; ℝ)` in the period chart `e` at `x`: the span of the
directions `v` along which the area function is locally invariant, in both the real and the
imaginary coordinate.  (The set spanned is already a subspace.) -/
def relDirections (A : X → ℝ) (e : OpenPartialHomeomorph X (PeriodSpace d)) (x : X) :
    Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ {v | ∀ᶠ p in 𝓝 (e x), ∀ᶠ s : ℝ × ℝ in 𝓝 0,
    A (e.symm (p + (s.1 • v, s.2 • v))) = A (e.symm p)}

/-- Near `x`, the cone over `M` is the single complexified subspace `V × V` in the chart `e`. -/
def IsTangentSpace [MulAction {r : ℝ // 0 < r} X] (A : X → ℝ) (M : Set (unitAreaLocus A))
    (e : OpenPartialHomeomorph X (PeriodSpace d)) (x : X) (V : Submodule ℝ (Fin d → ℝ)) : Prop :=
  x ∈ e.source ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
    e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ M)) =
      e '' U ∩ (complexifiedSubspace V : Set (PeriodSpace d))

omit [MulAction SL(2, ℝ) X] in
lemma prodMatTwoRealAct_injective (h : SL(2, ℝ)) :
    Function.Injective (prodMatTwoRealAct (Fin d → ℝ) h.val) := by
  have key : (prodMatTwoRealAct (Fin d → ℝ) (h⁻¹ : SL(2, ℝ)).val) ∘ₗ
      (prodMatTwoRealAct (Fin d → ℝ) h.val) = LinearMap.id := by
    rw [← prodMatTwoRealAct_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, prodMatTwoRealAct_one]
  intro z w hzw
  have := congrArg (prodMatTwoRealAct (Fin d → ℝ) (h⁻¹ : SL(2, ℝ)).val) hzw
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, key] at this

omit [ChartedSpace (PeriodSpace d) X] in
/-- The matrix of the Kontsevich–Zorich cocycle is unique. -/
theorem IsCocycleMatrix.unique {e e' : OpenPartialHomeomorph X (PeriodSpace d)} {h : SL(2, ℝ)}
    {x : X} {M M' : Matrix (Fin d) (Fin d) ℝ} (hM : IsCocycleMatrix e e' h x M)
    (hM' : IsCocycleMatrix e e' h x M') : M = M' := by
  -- the two matrices agree on the first coordinates of a neighbourhood of `e x`
  have h1 : ∀ᶠ y in 𝓝 x, M.mulVec (e y).1 = M'.mulVec (e y).1 := by
    filter_upwards [hM.2.2, hM'.2.2] with y hy hy'
    have := prodMatTwoRealAct_injective h (hy.symm.trans hy')
    exact congrArg Prod.fst this
  have h2 : ∀ᶠ p in 𝓝 (e x), M.mulVec p.1 = M'.mulVec p.1 := by
    have hmap : map e (𝓝 x) = 𝓝 (e x) := e.map_nhds_eq hM.1
    rw [← hmap]
    exact eventually_map.2 h1
  have h3 : ∀ᶠ u in 𝓝 (e x).1, M.mulVec u = M'.mulVec u := by
    have : Tendsto (fun u : Fin d → ℝ => (u, (e x).2)) (𝓝 (e x).1) (𝓝 (e x)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    exact this.eventually h2
  -- a linear map vanishing on an open set vanishes
  have h0 : M.mulVec (e x).1 = M'.mulVec (e x).1 := h3.self_of_nhds
  have h4 : ∀ u : Fin d → ℝ, (M - M').mulVec u = 0 := by
    intro u
    have hc : Tendsto (fun s : ℝ => (e x).1 + s • u) (𝓝 0) (𝓝 (e x).1) := by
      have : Continuous fun s : ℝ => (e x).1 + s • u := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually h3)
    have hs := hball (y := ε / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
    rw [Matrix.mulVec_add, Matrix.mulVec_add, h0, Matrix.mulVec_smul, Matrix.mulVec_smul] at hs
    have hs' : (ε / 2) • M.mulVec u = (ε / 2) • M'.mulVec u := add_left_cancel hs
    have hu : M.mulVec u = M'.mulVec u := smul_right_injective _ (half_pos hε).ne' hs'
    rw [Matrix.sub_mulVec, hu, sub_self]
  have h5 : Matrix.toLin' (M - M') = 0 := LinearMap.ext fun u => by
    simpa [Matrix.sub_mulVec] using h4 u
  have h6 : M - M' = 0 := Matrix.toLin'.injective (by simpa using h5)
  exact sub_eq_zero.1 h6

/-- The class of `v` modulo `relDirections` has forward Lyapunov exponent `χ` under `a_t` at
`x`: along every sequence of return times of `x` to itself, the transported vectors grow at
exponential rate `χ` modulo `relDirections`.  The transport is computed in the chart `e` at both
ends. -/
def HasForwardExponent (A : X → ℝ) (e : OpenPartialHomeomorph X (PeriodSpace d)) (x : X)
    (v : Fin d → ℝ) (χ : ℝ) : Prop :=
  ∀ (t : ℕ → ℝ) (M : ℕ → Matrix (Fin d) (Fin d) ℝ), Tendsto t atTop atTop →
    Tendsto (fun k => SL2.aSL (t k) • x) atTop (𝓝 x) →
    (∀ᶠ k in atTop, IsCocycleMatrix e e (SL2.aSL (t k)) x (M k)) →
    Tendsto (fun k => Real.log (Metric.infDist ((M k).mulVec v)
      (relDirections A e x : Set (Fin d → ℝ))) / t k) atTop (𝓝 χ)

end Defs

end KZ

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **The statement of Theorem 1.11 (Simplicity).**  The Lyapunov spectrum of the
Kontsevich–Zorich cocycle on `𝒱_a`, with respect to `a_t` and `μ`, is simple:
`1 > λ₁ > ⋯ > λₙ > 0 > -λₙ > ⋯ > -λ₁ > -1`, where `2n + 2` is the rank of `𝒱_a`.

Formally: there are `n` and a strictly decreasing `χ : Fin (2n+2) → ℝ` with `χ 0 = 1` and
`χ (2n+1-i) = -χ i` (so `χ = (1, λ₁, …, λₙ, -λₙ, …, -λ₁, -1)`) such that at `μ`-almost every
`x`, in every period chart `e` at `x`: the affine manifold has a single branch at `x`, with
tangent space `V`; and there is a full flag
`V ∩ W = F₀ ⊂ F₁ ⊂ ⋯ ⊂ F_{2n+2} = V` (`W` the kernel of `H¹(S, Σ; ℝ) → H¹(S; ℝ)`,
`dim F_j = dim F₀ + j`) — the Oseledets filtration — such that every `v ∈ F_{j+1} ∖ F_j` has
forward exponent `χ (2n+1-j)`, the `(j+1)`-st smallest.

Theorem 1.11 itself (`kz_simple`) is proved from its inputs in
`Sec03_Simplicity/SimplicityFromInputs.lean`. -/
def KZ.SimpleSpectrum (A : X → ℝ) [IsAbelianStratum g κ A]
    (μ : Measure (unitAreaLocus A)) : Prop :=
  ∃ (n : ℕ) (χ : Fin (2 * n + 2) → ℝ), StrictAnti χ ∧ χ 0 = 1 ∧ (∀ i, χ (Fin.rev i) = -χ i) ∧
    ∀ᵐ (x : unitAreaLocus A) ∂μ,
      ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, (x : X) ∈ e.source →
        ∃ (V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ))
          (F : Fin (2 * n + 3) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)),
          KZ.IsTangentSpace A μ.support e (x : X) V ∧
          F 0 = V ⊓ KZ.relDirections A e (x : X) ∧ F (Fin.last _) = V ∧ Monotone F ∧
          (∀ j, Module.finrank ℝ (F j) = Module.finrank ℝ (F 0) + (j : ℕ)) ∧
          ∀ (j : Fin (2 * n + 2)) (v : Fin (abelianPeriodDim g m) → ℝ),
            v ∈ F j.succ → v ∉ F j.castSucc →
              KZ.HasForwardExponent A e (x : X) v (χ (Fin.rev j))

end RationalBilliards
