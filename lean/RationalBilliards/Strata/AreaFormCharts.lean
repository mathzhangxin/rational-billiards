/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.SimplicityStatement

/-!
# The area form in a period chart and the relative directions

The area in a period chart is a bilinear form of the two rows; the relative directions lie in its
radical (`relDirections_le`, `rel_le_K`, tex 770–775). A bilinear form that is one on an open part
of the locus of area one is this form (`form_eq_of_dev`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat18Com

open Dynamics Moduli

section Forms

/-- **a bilinear form that is one on the part of the locus `Ω = 1` near a point is `Ω`** -/
theorem form_eq_of_dev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {z : E × E} (hz : Ω z.1 z.2 = 1)
    (h : ∀ᶠ q in 𝓝[{q : E × E | Ω q.1 q.2 = 1}] z, β q.1 q.2 = 1) : β = Ω := by
  obtain ⟨x, y⟩ := z
  have hxy : Ω x y = 1 := hz
  have hΩc : Continuous fun q : E × E => Ω q.1 q.2 := by
    have : Continuous fun q : E × E => (LinearMap.toContinuousLinearMap (Ω q.1)) q.2 := by
      have h2 : Continuous fun x : E => (LinearMap.toContinuousLinearMap (Ω x) : E →L[ℝ] ℝ) :=
        ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap ∘ₗ
          Ω).continuous_of_finiteDimensional
      exact (h2.comp continuous_fst).clm_apply continuous_snd
    exact this
  have hN' : ∀ᶠ q : E × E in 𝓝 (x, y), β q.1 q.2 = Ω q.1 q.2 := by
    have hne : ∀ᶠ q : E × E in 𝓝 (x, y), Ω q.1 q.2 ≠ 0 :=
      hΩc.continuousAt.eventually_ne (by rw [hxy]; exact one_ne_zero)
    have hc : ContinuousAt (fun q : E × E => ((Ω q.1 q.2)⁻¹ • q.1, q.2)) (x, y) :=
      ((hΩc.continuousAt.inv₀ (by simp only [hxy]; exact one_ne_zero)).smul
        continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    have hv : (fun q : E × E => ((Ω q.1 q.2)⁻¹ • q.1, q.2)) (x, y) = (x, y) := by
      change ((Ω x y)⁻¹ • x, y) = (x, y)
      rw [hxy, inv_one, one_smul]
    have hc' : Tendsto (fun q : E × E => ((Ω q.1 q.2)⁻¹ • q.1, q.2)) (𝓝 (x, y)) (𝓝 (x, y)) := by
      have h2 : Tendsto _ _ (𝓝 ((fun q : E × E => ((Ω q.1 q.2)⁻¹ • q.1, q.2)) (x, y))) := hc.tendsto
      rwa [hv] at h2
    filter_upwards [hc'.eventually (eventually_nhdsWithin_iff.1 h), hne] with q hq hq0
    have h3 : Ω ((Ω q.1 q.2)⁻¹ • q.1) q.2 = 1 := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq0]
    have h4 : β ((Ω q.1 q.2)⁻¹ • q.1) q.2 = 1 := hq h3
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_one₀ hq0] at h4
    exact h4.symm
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  have hl : ∀ a b : ℝ, Tendsto (fun t : ℝ => (x + (a * t) • v, y + (b * t) • w)) (𝓝 0)
      (𝓝 (x, y)) := fun a b => by
    have : Continuous fun t : ℝ => (x + (a * t) • v, y + (b * t) • w) := by fun_prop
    simpa using this.tendsto 0
  have h5 := ((hl 1 1).eventually hN').and (((hl 1 0).eventually hN').and
    (((hl 0 1).eventually hN').and ((hl 0 0).eventually hN')))
  obtain ⟨t, ⟨e1, e2, e3, e4⟩, ht⟩ := ((h5.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have ht0 : t ≠ 0 := ht
  simp only [one_mul, zero_mul, zero_smul, add_zero, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul] at e1 e2 e3 e4
  have e5 : t * t * β v w = t * t * Ω v w := by linear_combination e1 - e2 - e3 + e4
  exact mul_left_cancel₀ (mul_ne_zero ht0 ht0) e5

end Forms

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **The area is a bilinear form of the two rows in a period chart** (tex 774–777) -/
theorem exists_area_form (𝔐 : SurfaceModel g κ A)
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) {x₀ : X} (hx : x₀ ∈ e.source) :
    ∃ β : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ,
      ∀ᶠ y in 𝓝 x₀, A y = β (e y).1 (e y).2 := by
  obtain ⟨-, -, -, -, h5, -⟩ := 𝔐.spec
  obtain ⟨U, _, _, P, hU, hxU, -, -, -, -, h⟩ := h5 e he x₀ hx
  set M := (P.map (Int.castRingHom ℝ)).val
  have hd : ∀ k : Fin g, k.val < abelianPeriodDim g m := fun k => by
    have := hS.admissible.2.1; dsimp [abelianPeriodDim]; omega
  have hd' : ∀ k : Fin g, g + k.val < abelianPeriodDim g m := fun k => by
    have := hS.admissible.2.1; dsimp [abelianPeriodDim]; omega
  let β : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y => ∑ k : Fin g, ((M *ᵥ x) ⟨k.val, hd k⟩ * (M *ᵥ y) ⟨g + k.val, hd' k⟩ -
      (M *ᵥ y) ⟨k.val, hd k⟩ * (M *ᵥ x) ⟨g + k.val, hd' k⟩))
      (fun x x' y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp only [mulVec_add, Pi.add_apply]; ring)
      (fun c x y => by
        rw [smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring)
      (fun x y y' => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp only [mulVec_add, Pi.add_apply]; ring)
      (fun c x y => by
        rw [smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring)
  refine ⟨β, ?_⟩
  filter_upwards [hU.mem_nhds hxU] with y hy
  have h1 := (h ⟨y, hy⟩).2
  simp only at h1
  rw [h1, riemannBilinearArea_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [periodSpaceToComplex_apply]
  simp
  ring

/-- **the relative directions lie in the radical of the area form** -/
theorem relDirections_le {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))} {x₀ : X}
    (hx : x₀ ∈ e.source)
    {β : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hβ : ∀ᶠ y in 𝓝 x₀, A y = β (e y).1 (e y).2) :
    KZ.relDirections A e x₀ ≤ LinearMap.ker β := by
  have h1 : ∀ᶠ p in 𝓝 (e x₀), A (e.symm p) = β p.1 p.2 := by
    have h2 : Tendsto e.symm (𝓝 (e x₀)) (𝓝 x₀) := by
      have := e.symm.continuousAt (x := e x₀) (e.map_source hx)
      have h3 := this.tendsto
      rwa [e.left_inv hx] at h3
    filter_upwards [h2.eventually hβ, e.open_target.mem_nhds (e.map_source hx)] with p hp hpt
    rw [hp, e.right_inv hpt]
  refine Submodule.span_le.2 fun v hv => ?_
  -- the functional `β v` vanishes near the second row
  have h2 : ∀ᶠ p in 𝓝 (e x₀), β v p.2 = 0 := by
    filter_upwards [hv, eventually_eventually_nhds.2 h1] with p hp hp1
    have ht : Tendsto (fun s : ℝ => p + (s • v, (0 : ℝ) • v)) (𝓝 0) (𝓝 p) := by
      have : Continuous fun s : ℝ => p + (s • v, (0 : ℝ) • v) := by fun_prop
      have h3 : Tendsto _ _ (𝓝 (p + ((0 : ℝ) • v, (0 : ℝ) • v))) := this.tendsto 0
      have h4 : p + ((0 : ℝ) • v, (0 : ℝ) • v) = p := by rw [zero_smul]; exact add_zero p
      rwa [h4] at h3
    have ht' : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto (0 : ℝ)
    obtain ⟨s, ⟨e1, e2⟩, hs⟩ := (((ht.eventually hp1).and (ht'.eventually hp)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    have hs0 : s ≠ 0 := hs
    simp only at e2
    rw [e1, hp1.self_of_nhds] at e2
    simp only [zero_smul, Prod.fst_add, Prod.snd_add, add_zero, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at e2
    have e3 : s * β v p.2 = 0 := by linarith
    exact (mul_eq_zero.1 e3).resolve_left hs0
  refine LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_)
  have ht : Tendsto (fun s : ℝ => e x₀ + ((0 : Fin (abelianPeriodDim g m) → ℝ), s • w)) (𝓝 0)
      (𝓝 (e x₀)) := by
    have : Continuous fun s : ℝ => e x₀ + ((0 : Fin (abelianPeriodDim g m) → ℝ), s • w) := by
      fun_prop
    have h3 := this.tendsto 0
    simp only [zero_smul] at h3
    rwa [show e x₀ + (0, 0) = e x₀ from add_zero _] at h3
  obtain ⟨s, e1, hs⟩ := (((ht.eventually h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have hs0 : s ≠ 0 := hs
  simp only [Prod.snd_add, map_add, map_smul, smul_eq_mul] at e1
  have e2 := h2.self_of_nhds
  rw [e2, zero_add] at e1
  exact (mul_eq_zero.1 e1).resolve_left hs0

/-- **a relative direction in `V` lies in the radical of `Ω`** (tex 770–775): `dev` reads the rows
of the surfaces of area one near `p`, on the locus `Ω = 1` -/
theorem rel_le_K (𝔐 : SurfaceModel g κ A) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {Mt : Type} [TopologicalSpace Mt]
    {pr : Mt → unitAreaLocus A} (hpr : Continuous pr) {dev : Mt → E × E} {p : Mt}
    (hdev : Filter.map dev (𝓝 p) = 𝓝[{q | Ω q.1 q.2 = 1}] (dev p)) (hp : Ω (dev p).1 (dev p).2 = 1)
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hx : (pr p : X) ∈ e.source)
    {ι : E →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
    (hι : ∀ᶠ q in 𝓝 p, e (pr q : X) = (ι (dev q).1, ι (dev q).2)) {w : E}
    (hw : ι w ∈ KZ.relDirections A e (pr p : X)) (w' : E) : Ω w w' = 0 := by
  obtain ⟨β, hβ⟩ := exists_area_form 𝔐 he hx
  have h1 : β.compl₁₂ ι ι = Ω := by
    refine form_eq_of_dev Ω _ hp ?_
    rw [← hdev, eventually_map]
    filter_upwards [(continuous_subtypeVal.comp hpr).continuousAt.eventually hβ, hι] with q h2 h3
    rw [LinearMap.compl₁₂_apply]
    have h4 : A (pr q : X) = β (e (pr q : X)).1 (e (pr q : X)).2 := h2
    rw [h3] at h4
    exact h4.symm.trans (pr q).2
  have h2 := relDirections_le (g := g) (m := m) hx hβ hw
  rw [← h1, LinearMap.compl₁₂_apply, LinearMap.mem_ker.1 h2, LinearMap.zero_apply]

end Sat18Com
end RationalBilliards
