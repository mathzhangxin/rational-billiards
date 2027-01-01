/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.AtlasOfStage

/-!
# A stage frame that starts with a given direction

Paper, tex 2937–2942 ("All frame choices and `x_*(a)` are functions of the plaque label `a`"),
4865–4871 ("Slice this set by chords parallel to `y`").

The rows of the relative stage are sliced along the second row `y`, so the first direction of the
section cube has to be that of `y`. Here a Borel orthonormal frame of a plane is turned into one
whose first vector is the direction of a given Borel vector of the plane, by the Householder
reflection of its coordinates: `StageFrame.toward`, `toward_first`.
-/

open MeasureTheory Set Matrix
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat14Rel

section Alg

variable {p n : ℕ}

/-- the Householder reflection of `u` (the identity for `u = 0`) -/
noncomputable def hh (u : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 2 / (u ⬝ᵥ u) * (u i * u j)

lemma hh_symm (u : Fin p → ℝ) (i j : Fin p) : hh u i j = hh u j i := by
  simp only [hh, Matrix.of_apply, eq_comm (a := i) (b := j)]
  ring

/-- the reflection is an involution -/
lemma hh_sq (u : Fin p → ℝ) (i j : Fin p) :
    ∑ k, hh u i k * hh u k j = if i = j then 1 else 0 := by
  have h0 : ∑ k, u k * u k = u ⬝ᵥ u := rfl
  have e : ∀ k, hh u i k * hh u k j = (if i = k then (if k = j then 1 else 0) else 0) -
      2 / (u ⬝ᵥ u) * (if i = k then u k * u j else 0) -
      2 / (u ⬝ᵥ u) * (if k = j then u i * u k else 0) +
      (2 / (u ⬝ᵥ u)) ^ 2 * (u i * u j) * (u k * u k) := fun k => by
    simp only [hh, Matrix.of_apply]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h0]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hu : u ⬝ᵥ u = 0
  · rw [hu]; simp
  · field_simp
    ring

/-- the reflection of `ĉ - e₀` carries `e₀` to the unit vector `ĉ` -/
lemma hh_first {c : Fin p → ℝ} (hc : c ⬝ᵥ c = 1) (k₀ l : Fin p) :
    hh (c - Pi.single k₀ 1) l k₀ = c l := by
  set u := c - Pi.single k₀ 1 with hu
  have h1 : u ⬝ᵥ u = 2 - 2 * c k₀ := by
    rw [hu, sub_dotProduct, dotProduct_sub, dotProduct_sub, hc]
    simp; ring
  have h2 : u k₀ = c k₀ - 1 := by simp [hu]
  have h3 : u l = c l - if l = k₀ then 1 else 0 := by simp [hu, Pi.single_apply]
  have h4 : hh u l k₀ = (if l = k₀ then 1 else 0) - 2 / (u ⬝ᵥ u) * (u l * u k₀) := rfl
  by_cases h0 : u ⬝ᵥ u = 0
  · have h5 : u l = 0 := by rw [dotProduct_self_eq_zero.1 h0]; rfl
    rw [h4, h5, zero_mul, mul_zero, sub_zero]
    linarith [h3, h5]
  · have h6 : 2 / (u ⬝ᵥ u) * (u l * u k₀) = - u l := by
      rw [h2]
      have : c k₀ - 1 = -(u ⬝ᵥ u) / 2 := by rw [h1]; ring
      rw [this]; field_simp
    rw [h4, h6, h3]; ring

/-- the coordinates of `v` in the frame, normalized (`0` for `0`) -/
noncomputable def ucoord (f : Fin p → Fin n → ℝ) (v : Fin n → ℝ) : Fin p → ℝ := fun k =>
  (Real.sqrt (v ⬝ᵥ v))⁻¹ * (f k ⬝ᵥ v)

/-- **the frame turned towards `v`** -/
noncomputable def rotFr (k₀ : Fin p) (f : Fin p → Fin n → ℝ) (v : Fin n → ℝ) :
    Fin p → Fin n → ℝ := fun k => ∑ l, hh (ucoord f v - Pi.single k₀ 1) l k • f l

variable {f : Fin p → Fin n → ℝ} (hf : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0)

include hf in
lemma dot_sum (a b : Fin p → ℝ) : (∑ l, a l • f l) ⬝ᵥ (∑ l, b l • f l) = ∑ l, a l * b l := by
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dotProduct_sum]
  simp only [smul_dotProduct, dotProduct_smul, hf, smul_eq_mul]
  simp [mul_comm]

include hf in
lemma rotFr_orth (k₀ : Fin p) (v : Fin n → ℝ) (k l : Fin p) :
    rotFr k₀ f v k ⬝ᵥ rotFr k₀ f v l = if k = l then 1 else 0 := by
  rw [rotFr, rotFr, dot_sum hf, ← hh_sq (ucoord f v - Pi.single k₀ 1) k l]
  exact Finset.sum_congr rfl fun i _ => by rw [hh_symm _ i k]

lemma span_rotFr (k₀ : Fin p) (v : Fin n → ℝ) :
    Submodule.span ℝ (range (rotFr k₀ f v)) = Submodule.span ℝ (range f) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : f i = ∑ k, hh (ucoord f v - Pi.single k₀ 1) i k • rotFr k₀ f v k := by
      simp only [rotFr, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      have h1 : ∀ l, ∑ k, hh (ucoord f v - Pi.single k₀ 1) i k *
          hh (ucoord f v - Pi.single k₀ 1) l k = if i = l then 1 else 0 := fun l => by
        rw [← hh_sq (ucoord f v - Pi.single k₀ 1) i l]
        exact Finset.sum_congr rfl fun k _ => by rw [hh_symm _ l k]
      simp only [h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

include hf in
/-- **the first vector is the direction of `v`**, for `v ≠ 0` in the plane -/
lemma rotFr_first (k₀ : Fin p) {v : Fin n → ℝ} (hv : v ∈ Submodule.span ℝ (range f))
    (hv0 : v ≠ 0) : rotFr k₀ f v k₀ = (Real.sqrt (v ⬝ᵥ v))⁻¹ • v := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  have h1 : ∀ k, f k ⬝ᵥ v = c k := fun k => by
    rw [← hc, dotProduct_sum]
    simp only [dotProduct_smul, hf, smul_eq_mul]
    simp
  have h2 : v ⬝ᵥ v = ∑ l, c l * c l := by
    conv_lhs => rw [← hc]
    exact dot_sum hf c c
  have h3 : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun h => hv0 (dotProduct_self_eq_zero.1 h.symm)
  have h4 : ucoord f v ⬝ᵥ ucoord f v = 1 := by
    have h5 : ucoord f v = fun k => (Real.sqrt (v ⬝ᵥ v))⁻¹ * c k := by
      funext k; rw [ucoord, h1]
    have h6 : (Real.sqrt (v ⬝ᵥ v))⁻¹ * (Real.sqrt (v ⬝ᵥ v))⁻¹ = (v ⬝ᵥ v)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h3.le]
    calc ucoord f v ⬝ᵥ ucoord f v = ∑ l, ((Real.sqrt (v ⬝ᵥ v))⁻¹ * (Real.sqrt (v ⬝ᵥ v))⁻¹) *
          (c l * c l) := by
          rw [h5]; exact Finset.sum_congr rfl fun l _ => by ring
      _ = 1 := by rw [← Finset.mul_sum, ← h2, h6, inv_mul_cancel₀ h3.ne']
  rw [rotFr, ← hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hc, hh_first h4, ucoord, h1, smul_smul]

lemma measurable_rotFr {Ω : Type*} [MeasurableSpace Ω] (k₀ : Fin p) {F : Ω → Fin p → Fin n → ℝ}
    {v : Ω → Fin n → ℝ} (hF : Measurable F) (hv : Measurable v) :
    Measurable fun ω => rotFr k₀ (F ω) (v ω) := by
  have hFk : ∀ k i, Measurable fun ω => F ω k i := fun k i =>
    (measurable_pi_apply i).comp ((measurable_pi_apply k).comp hF)
  have hvi : ∀ i, Measurable fun ω => v ω i := fun i => (measurable_pi_apply i).comp hv
  have h1 : Measurable fun ω => v ω ⬝ᵥ v ω :=
    Finset.measurable_fun_sum _ fun i _ => (hvi i).mul (hvi i)
  have h2 : ∀ k, Measurable fun ω =>
      (ucoord (F ω) (v ω) - (Pi.single k₀ 1 : Fin p → ℝ)) k := fun k => by
    have h5 : Measurable fun ω => F ω k ⬝ᵥ v ω :=
      Finset.measurable_fun_sum _ fun i _ => (hFk k i).mul (hvi i)
    exact ((Real.continuous_sqrt.measurable.comp h1).inv.mul h5).sub measurable_const
  have h3 : Measurable fun ω => (ucoord (F ω) (v ω) - (Pi.single k₀ 1 : Fin p → ℝ)) ⬝ᵥ
      (ucoord (F ω) (v ω) - (Pi.single k₀ 1 : Fin p → ℝ)) :=
    Finset.measurable_fun_sum _ fun i _ => (h2 i).mul (h2 i)
  refine measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun i => ?_
  have e : (fun ω => rotFr k₀ (F ω) (v ω) k i) = fun ω =>
      ∑ l, hh (ucoord (F ω) (v ω) - Pi.single k₀ 1) l k * F ω l i := by
    funext ω; simp [rotFr, Finset.sum_apply]
  rw [e]
  refine Finset.measurable_fun_sum _ fun l _ => Measurable.mul ?_ (hFk l i)
  exact measurable_const.sub ((measurable_const.div h3).mul ((h2 l).mul (h2 k)))

end Alg

section Frame

open Dynamics Moduli Thm18 StratumCharts GeomAtlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {G : Cover (g := g) (κ := κ) μ}
  {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **the stage frame turned towards a Borel field of vectors** (D; tex 2937–2942) -/
noncomputable def _root_.RationalBilliards.GeomAtlas.StageFrame.toward (F : StageFrame G Wst p)
    (k₀ : Fin p) {v : G.Cmp → Fin (G.V.dV - 1) → ℝ} (hv : Measurable v) : StageFrame G Wst p where
  fr η b := rotFr k₀ (F.fr η b) (v b)
  hfr := measurable_rotFr k₀ F.hfr (hv.comp measurable_snd)
  orth η b := rotFr_orth (F.orth η b) k₀ (v b)
  span η b h := (span_rotFr k₀ (v b)).trans (F.span η b h)

/-- its first vector is the direction of the field, where the field lies in the plane -/
theorem toward_first (F : StageFrame G Wst p) (k₀ : Fin p) {v : G.Cmp → Fin (G.V.dV - 1) → ℝ}
    (hv : Measurable v) {η : Measure (unitAreaLocus A)} {b : G.Cmp}
    (hd : Module.finrank ℝ (Wst η b) = p) (h : v b ∈ Wst η b) (h0 : v b ≠ 0) :
    (F.toward k₀ hv).fr η b k₀ = (Real.sqrt (v b ⬝ᵥ v b))⁻¹ • v b :=
  rotFr_first (F.orth η b) k₀ (by rw [F.span η b hd]; exact h) h0

end Frame

end Sat14Rel
end RationalBilliards
