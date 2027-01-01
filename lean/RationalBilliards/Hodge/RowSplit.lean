/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.ShearBound
import RationalBilliards.MarkedCover.HodgeFrames

/-!
# The Hodge row split from the Hodge star of the abelian differential

`Thm18.L57R.RowSplit` (tex 799–807, 1868) has seven fields: the tautological plane is
Hodge-orthonormal in area one, it is Hodge-orthogonal to `B`, and both rows have ambient harmonic
norm one. They follow from one fact about the form `ω = x + i y` of a surface and the definition of
the harmonic splitting.

* `HarmPeriods.lift_x`, `lift_y` (proved): `Re ω` and `Im ω = Re (-iω)` are real parts of
  holomorphic forms, so the rows are their own harmonic lifts (tex 1868: "The actual row `y` has
  harmonic norm one"; "Components along the tautological plane refer to the flat rows, including
  their relative coordinates", tex 1635–1637).

The other ingredient is that the Hodge norm is compatible with `Ω`, which `Cover` has through its
Hodge-orthonormal symplectic frames (`hframe_orth`, `hframe_symp`): `G J G = J` (`hodge_J_hodge`).
-/

open MeasureTheory Set Matrix
open scoped MatrixGroups Manifold

namespace RationalBilliards
namespace Sat11Top

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- a symplectic matrix `M` for a complex structure `J` has a symplectic transpose -/
lemma symp_transpose {n : ℕ} {J M : Matrix (Fin n) (Fin n) ℝ} (hJ : J.transpose = -J)
    (hJ1 : J.transpose * J = 1) (hM : M.transpose * J * M = J) : M * J * M.transpose = J := by
  have h1 : (J.transpose * (M.transpose * J)) * M = 1 := by
    rw [Matrix.mul_assoc, hM, hJ1]
  have h2 : M * (J.transpose * (M.transpose * J)) = 1 := mul_eq_one_comm.1 h1
  have h3 : (M * J.transpose * M.transpose) * J = 1 := by
    rw [← h2]; simp only [Matrix.mul_assoc]
  have h4 : J * J.transpose = 1 := mul_eq_one_comm.1 hJ1
  have h5 : M * J.transpose * M.transpose = J.transpose := by
    calc M * J.transpose * M.transpose
        = (M * J.transpose * M.transpose) * (J * J.transpose) := by rw [h4, Matrix.mul_one]
      _ = J.transpose := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  rw [hJ, Matrix.mul_neg, Matrix.neg_mul] at h5
  exact neg_injective h5

variable (G : Cover (g := g) (κ := κ) μ)

/-- **The Hodge norm is compatible with the intersection form**: `G J G = J` -/
theorem hodge_J_hodge (q : G.Mt) : G.hodgeG q * G.V.J * G.hodgeG q = G.V.J := by
  set M := G.hframe q
  set H := G.hodgeG q
  have h1 : M * (M.transpose * H) = 1 := mul_eq_one_comm.1 (G.hframe_orth q)
  have h2 : (M * M.transpose) * H = 1 := by rw [Matrix.mul_assoc]; exact h1
  have h3 : H * (M * M.transpose) = 1 := mul_eq_one_comm.1 h2
  have h4 := symp_transpose G.V.J_anti G.V.J_orth (G.hframe_symp q)
  have h5 : (M * M.transpose) * G.V.J * (M * M.transpose) = G.V.J := by
    calc (M * M.transpose) * G.V.J * (M * M.transpose)
        = M * (M.transpose * G.V.J * M) * M.transpose := by simp only [Matrix.mul_assoc]
      _ = G.V.J := by rw [G.hframe_symp q]; exact h4
  calc H * G.V.J * H = H * ((M * M.transpose) * G.V.J * (M * M.transpose)) * H := by rw [h5]
    _ = (H * (M * M.transpose)) * G.V.J * ((M * M.transpose) * H) := by
        simp only [Matrix.mul_assoc]
    _ = G.V.J := by rw [h2, h3, Matrix.one_mul, Matrix.mul_one]

/-- **The Hodge star of the abelian differential** (tex 799–807; proved below): `∗ Re ω = Im ω`,
that is `⟨α, πx⟩ = Ω(α, πy)` for the Hodge inner product, on every surface -/
def HodgeStar : Prop :=
  ∀ q : G.Mt, G.hodgeG q *ᵥ G.V.absP (G.dev q).1 = G.V.J *ᵥ G.V.absP (G.dev q).2

/-- `HodgeStar`, and the rows are their own harmonic lifts -/
structure RowStar : Prop where
  star : HodgeStar G
  lift_x : ∀ q : G.Mt, (G.V.adapt (G.dev q).1).2 = G.hs q *ᵥ G.V.absP (G.dev q).1
  lift_y : ∀ q : G.Mt, (G.V.adapt (G.dev q).2).2 = G.hs q *ᵥ G.V.absP (G.dev q).2

variable {G}

lemma dot_J_anti (a b : Fin G.V.N → ℝ) : a ⬝ᵥ (G.V.J *ᵥ b) = -(b ⬝ᵥ (G.V.J *ᵥ a)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.V.J_anti, Matrix.neg_mulVec,
    neg_dotProduct, dotProduct_comm]

lemma hodge_symm (q : G.Mt) (a b : Fin G.V.N → ℝ) :
    a ⬝ᵥ (G.hodgeG q *ᵥ b) = b ⬝ᵥ (G.hodgeG q *ᵥ a) := by
  rw [L57R.dot_hodgeG, L57R.dot_hodgeG, dotProduct_comm]

/-- `∗ Im ω = -Re ω` -/
theorem RowStar.star_y (h : RowStar G) (q : G.Mt) :
    G.hodgeG q *ᵥ G.V.absP (G.dev q).2 = -(G.V.J *ᵥ G.V.absP (G.dev q).1) := by
  have h1 : G.V.J *ᵥ (G.hodgeG q *ᵥ G.V.absP (G.dev q).1) = -G.V.absP (G.dev q).2 := by
    have hJ : G.V.J * G.V.J = -1 := by
      have := G.V.J_orth
      rw [G.V.J_anti, Matrix.neg_mul] at this
      exact neg_eq_iff_eq_neg.1 this
    rw [h.star, Matrix.mulVec_mulVec, hJ, Matrix.neg_mulVec, Matrix.one_mulVec]
  have h2 : G.V.absP (G.dev q).2 = -(G.V.J *ᵥ (G.hodgeG q *ᵥ G.V.absP (G.dev q).1)) := by
    rw [h1, neg_neg]
  rw [h2, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hodge_J_hodge]

/-- **The Hodge row split** (tex 799–807, 1868), from the Hodge star of the differential -/
theorem RowStar.toRowSplit (h : RowStar G) : L57R.RowSplit G := by
  have area : ∀ q : G.Mt, G.V.absP (G.dev q).1 ⬝ᵥ (G.V.J *ᵥ G.V.absP (G.dev q).2) = 1 :=
    fun q => G.dev_area q
  have self0 : ∀ a : Fin G.V.N → ℝ, a ⬝ᵥ (G.V.J *ᵥ a) = 0 := fun a => by
    have := dot_J_anti (G := G) a a
    linarith
  have hx : ∀ q : G.Mt, G.V.quad (G.hodgeG q) (G.dev q).1 = 1 := fun q => by
    rw [VModel.quad, h.star, area]
  have hy : ∀ q : G.Mt, G.V.quad (G.hodgeG q) (G.dev q).2 = 1 := fun q => by
    rw [VModel.quad, h.star_y, dotProduct_neg, ← dot_J_anti, area]
  refine ⟨hx, hy, fun q => ?_, fun q => ?_, fun q => ?_, fun q c => ?_, fun q c => ?_⟩
  · rw [h.star_y, dotProduct_neg, self0, neg_zero]
  · rw [Cover.harmQ, hx, h.lift_x, sub_self, dotProduct_zero, add_zero]
  · rw [Cover.harmQ, hy, h.lift_y, sub_self, dotProduct_zero, add_zero]
  · rw [hodge_symm, h.star, dot_J_anti, (G.bframe_perp q c).2, neg_zero]
  · rw [hodge_symm, h.star_y, dotProduct_neg, dot_J_anti, (G.bframe_perp q c).1, neg_zero, neg_zero]

/-! ### The rows are their own harmonic lifts -/

namespace HarmPeriods

variable {𝔐 : SurfaceModel g κ A} (P : HarmPeriods 𝔐 G)

/-- a vector of `V` whose periods are those of a multiple of `ω` is its own harmonic lift -/
lemma lift_of_period (q : G.Mt) (v : Fin G.V.dV → ℝ) (c : ℂ)
    (hv : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
      P.ev q γ (P.inc v) = (c * (𝔐.α (G.pr q)).pathPeriod γ).re) :
    (G.V.adapt v).2 = G.hs q *ᵥ G.V.absP v := by
  have hvec : ∀ w : Fin G.V.dV → ℝ, G.V.vec (G.V.absP w) (G.V.adapt w).2 = w := fun w => by
    show G.V.adapt.symm ((G.V.adapt w).1, (G.V.adapt w).2) = w
    exact G.V.adapt.symm_apply_apply w
  have h1 : P.inc v = P.harm q (G.V.absP v) := P.harm_of_form q v (c • (𝔐.α (G.pr q)).ω)
    (fun x => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.const_smul 𝔐.S₀ _
      (𝔐.α (G.pr q)).complexCharts _ _ ((𝔐.α (G.pr q)).holomorphic x) c)
    fun i j γ hγ => by rw [HarmData.formPeriod_smul]; exact hv i j γ hγ
  rw [P.hs_eq, ← h1]
  conv_rhs => rw [← hvec v]
  rw [P.prK_inc]

include P in
/-- `Re ω` is harmonic: the row `x` is the harmonic lift of its class (tex 1868) -/
theorem lift_x (q : G.Mt) : (G.V.adapt (G.dev q).1).2 = G.hs q *ᵥ G.V.absP (G.dev q).1 :=
  P.lift_of_period q _ 1 fun i j γ hγ => by
    rw [one_mul, ← P.ev_dev q i j γ hγ]

include P in
/-- `Im ω = Re (-iω)` is harmonic: the row `y` is the harmonic lift of its class (tex 1868) -/
theorem lift_y (q : G.Mt) : (G.V.adapt (G.dev q).2).2 = G.hs q *ᵥ G.V.absP (G.dev q).2 :=
  P.lift_of_period q _ (-Complex.I) fun i j γ hγ => by
    rw [← P.ev_dev q i j γ hγ]
    simp

/-! ### The Hodge star of the differential, from the area -/

/-- **The Hodge star from the norms**: if `x`, `y` have Hodge norm at most one and `Ω(x, y) = 1`,
then `∗ x = y` (equality in the inequality of Cauchy and Schwarz, in a Hodge-orthonormal symplectic
frame) -/
lemma star_of_quad (q : G.Mt) {x y : Fin G.V.N → ℝ} (hx : x ⬝ᵥ (G.hodgeG q *ᵥ x) ≤ 1)
    (hy : y ⬝ᵥ (G.hodgeG q *ᵥ y) ≤ 1) (hxy : x ⬝ᵥ (G.V.J *ᵥ y) = 1) :
    G.hodgeG q *ᵥ x = G.V.J *ᵥ y :=
  Sat13.Frame.star_of_frame G.V.J_orth (G.hframe_orth q) (G.hframe_symp q) hx hy hxy

include P in
/-- **The Hodge star of the abelian differential**, `∗ Re ω = Im ω` (tex 799–807), proved: `Re ω`
and `Im ω = Re (-iω)` have the energy of `ω`, the area, as squared Hodge norm, and `Ω(πx, πy) = 1`.
-/
theorem hodgeStar : HodgeStar G := fun q => by
  refine star_of_quad q ?_ ?_ (G.dev_area q)
  · exact P.quad_le_of_period q _ (c := 1) (by simp) fun i j γ hγ => by
      rw [one_mul, ← P.ev_dev q i j γ hγ]
  · exact P.quad_le_of_period q _ (c := -Complex.I) (by simp) fun i j γ hγ => by
      rw [← P.ev_dev q i j γ hγ]
      simp

include P in
/-- **The Hodge row split** (tex 799–807, 1868) from the definition of the harmonic splitting, of
the Hodge norm and the area -/
theorem rowSplit : L57R.RowSplit G :=
  RowStar.toRowSplit ⟨P.hodgeStar, P.lift_x, P.lift_y⟩

end HarmPeriods

end Sat11Top
end RationalBilliards
