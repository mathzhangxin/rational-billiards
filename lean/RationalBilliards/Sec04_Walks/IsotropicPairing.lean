/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.SymplecticWitt

/-!
# Every small subspace of a symplectic space pairs perfectly with an isotropic subspace

Let `B` be a nondegenerate alternating bilinear form on a finite-dimensional vector space `V`.

* `exists_isotropic_dual`: every subspace `W` with `2 dim W ≤ dim V` pairs perfectly with some
  isotropic subspace `I` of the same dimension: `B` vanishes on `I × I`, and no nonzero vector of
  `W` is orthogonal to `I`.
* `exists_isotropic_pairing` (matrix form): for a nondegenerate antisymmetric real `N × N` matrix
  `J` and an `N × l` matrix `P` with linearly independent columns, `2 l ≤ N`, there is an `N × l`
  matrix `Q` with `Qᵀ J Q = 0` and `det (Pᵀ J Q) ≠ 0`.

This is the linear algebra at the end of the proof of Lemma 4.1 of the paper: every `l`-plane has
nonzero determinant pairing with some isotropic `l`-plane.

## Idea of the proof

This is proved by induction on `d`, for all spaces simultaneously. For `d + 1`, pick `f` outside
the span of `w` with `B (w 0) f = 1` (possible because the span is a proper subspace and `B` is
nondegenerate). The orthogonal complement `V₁` of the hyperbolic plane spanned by `w 0, f` is again
a nondegenerate alternating space, of dimension two less, and the projections of the remaining
`w (i + 1)` to `V₁` along the plane are linearly independent because `f` is not in the span of `w`.
The induction hypothesis gives an isotropic family `y'` in `V₁`; put `y = (f, y')`. The matrix
`B (w i) (y j)` has first row `(1, 0, …, 0)` and its lower right block is the matrix of the
projected family against `y'`, so its determinant is nonzero.
-/

open Module

namespace RationalBilliards

universe u

variable {K : Type*} [Field K]

section HyperbolicPlane

variable {V : Type*} [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (e f : V)

/-- The orthogonal complement of the plane spanned by `e` and `f`. -/
private def planeCompl : Submodule K V := LinearMap.ker ((B.flip e).prod (B.flip f))

variable {B e f} in
private theorem mem_planeCompl {x : V} : x ∈ planeCompl B e f ↔ B x e = 0 ∧ B x f = 0 := by
  simp [planeCompl, LinearMap.mem_ker]

/-- The projection onto `planeCompl B e f` along the plane spanned by `e` and `f`, as a map to
`V`. -/
private def planeProj : V →ₗ[K] V :=
  LinearMap.id - (B.flip f).smulRight e + (B.flip e).smulRight f

private theorem planeProj_apply (x : V) : planeProj B e f x = x - B x f • e + B x e • f := by
  simp [planeProj]

variable {B e f}

private theorem planeProj_mem (hB : B.IsAlt) (hef : B e f = 1) (x : V) :
    planeProj B e f x ∈ planeCompl B e f := by
  have hfe : B f e = -1 := by rw [← hB.neg_eq, hef]
  rw [mem_planeCompl, planeProj_apply]
  simp [hB.self_eq_zero, hef, hfe]

/-- Pairing with a vector of the complement does not see the projection. -/
private theorem apply_planeProj_of_mem (hB : B.IsAlt) (x : V) {y : V}
    (hy : y ∈ planeCompl B e f) : B (planeProj B e f x) y = B x y := by
  rw [mem_planeCompl] at hy
  have h1 : B e y = 0 := by rw [← hB.neg_eq, hy.1, neg_zero]
  have h2 : B f y = 0 := by rw [← hB.neg_eq, hy.2, neg_zero]
  simp [planeProj_apply, h1, h2]

/-- The form restricted to the complement of a hyperbolic plane is nondegenerate. -/
private theorem restrict_planeCompl_nondegenerate (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hef : B e f = 1) :
    (B.restrict (planeCompl B e f)).Nondegenerate := by
  have key : ∀ w ∈ planeCompl B e f, (∀ w' ∈ planeCompl B e f, B w w' = 0) → w = 0 := by
    intro w hw h
    rw [mem_planeCompl] at hw
    refine hnd.1 w fun y => ?_
    have hy : y = planeProj B e f y + B y f • e - B y e • f := by
      rw [planeProj_apply]; abel
    rw [hy]
    simp [h _ (planeProj_mem hB hef y), hw.1, hw.2]
  refine ⟨fun w h => ?_, fun w h => ?_⟩
  · exact Subtype.ext (key w w.2 fun w' hw' => h ⟨w', hw'⟩)
  · refine Subtype.ext (key w w.2 fun w' hw' => ?_)
    have := h ⟨w', hw'⟩
    rw [← hB.neg_eq]
    exact neg_eq_zero.mpr this

/-- The complement of a hyperbolic plane has codimension two. -/
private theorem finrank_planeCompl_add_two [FiniteDimensional K V] (hB : B.IsAlt)
    (hef : B e f = 1) : finrank K (planeCompl B e f) + 2 = finrank K V := by
  have hfe : B f e = -1 := by rw [← hB.neg_eq, hef]
  set T : V →ₗ[K] K × K := (B.flip e).prod (B.flip f) with hT
  have hsurj : LinearMap.range T = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, b⟩
    refine ⟨b • e - a • f, ?_⟩
    simp [hT, hB.self_eq_zero, hef, hfe]
  have h := T.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_self] at h
  change finrank K (LinearMap.ker T) + 2 = finrank K V
  omega

end HyperbolicPlane

section Family

/-- A vector outside a proper subspace `W` which pairs to `1` with a given nonzero vector. -/
private theorem exists_dual_not_mem {V : Type*} [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hnd : B.Nondegenerate) {W : Submodule K V} (hW : W ≠ ⊤)
    {e : V} (he : e ≠ 0) : ∃ f, f ∉ W ∧ B e f = 1 := by
  obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hW)
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, B e q₀ ≠ 0 := by
    by_contra h
    exact he (hnd.1 _ fun y => by_contra fun hy => h ⟨y, hy⟩)
  obtain ⟨q, hqW, hq⟩ : ∃ q, q ∉ W ∧ B e q ≠ 0 := by
    by_cases h2 : B e v = 0
    · by_cases h1 : q₀ ∈ W
      · refine ⟨q₀ + v, fun h => hv ?_, by simpa [h2] using hq₀⟩
        simpa using W.sub_mem h h1
      · exact ⟨q₀, h1, hq₀⟩
    · exact ⟨v, hv, h2⟩
  refine ⟨(B e q)⁻¹ • q, fun h => hqW ?_, by simp [hq]⟩
  have := W.smul_mem (B e q) h
  rwa [smul_smul, mul_inv_cancel₀ hq, one_smul] at this

/-- Family version, by induction on the length `d` of the family, for all spaces at once: a
linearly independent family `w` with `2 d ≤ dim V` has nonsingular pairing matrix with some
isotropic family `y`. -/
private theorem exists_isotropic_family_aux (d : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (B : LinearMap.BilinForm K V), B.IsAlt → B.Nondegenerate →
      ∀ w : Fin d → V, LinearIndependent K w → 2 * d ≤ finrank K V →
      ∃ y : Fin d → V, (∀ i j, B (y i) (y j) = 0) ∧
        (Matrix.of fun i j => B (w i) (y j)).det ≠ 0 := by
  induction d with
  | zero =>
    intro V _ _ _ B _ _ w _ _
    exact ⟨fun i => i.elim0, fun i => i.elim0, by simp⟩
  | succ d ih =>
    intro V _ _ _ B hB hnd w hw hdim
    set W := Submodule.span K (Set.range w) with hWdef
    have hwW : ∀ i, w i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
    have hWtop : W ≠ ⊤ := by
      intro h
      have hWfin : finrank K W = d + 1 := by rw [finrank_span_eq_card hw]; simp
      rw [h, finrank_top] at hWfin
      omega
    obtain ⟨f, hfW, hef⟩ := exists_dual_not_mem hnd hWtop (hw.ne_zero 0)
    have hd₁ := finrank_planeCompl_add_two hB hef
    let π : V →ₗ[K] planeCompl B (w 0) f :=
      (planeProj B (w 0) f).codRestrict _ (planeProj_mem hB hef)
    have hπ : ∀ x, (π x : V) = planeProj B (w 0) f x := fun x => rfl
    -- the projected family is linearly independent
    have hw' : LinearIndependent K (fun i : Fin d => π (w i.succ)) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      set u := ∑ i, a i • w i.succ with hu
      have huW : u ∈ W := W.sum_mem fun i _ => W.smul_mem _ (hwW _)
      have h1 : u - B u f • w 0 + B u (w 0) • f = 0 := by
        rw [← planeProj_apply, ← hπ, hu, map_sum]
        simp only [map_smul]
        rw [ha]
        rfl
      have hβ : B u (w 0) = 0 := by
        by_contra hβ
        apply hfW
        have h2 : B u (w 0) • f = B u f • w 0 - u := by
          rw [← sub_eq_zero, ← h1]; abel
        have h3 : f = (B u (w 0))⁻¹ • (B u f • w 0 - u) := by
          rw [← h2, smul_smul, inv_mul_cancel₀ hβ, one_smul]
        rw [h3]
        exact W.smul_mem _ (W.sub_mem (W.smul_mem _ (hwW 0)) huW)
      rw [hβ, zero_smul, add_zero] at h1
      have h2 : ∑ i, (Fin.cons (-(B u f)) a : Fin (d + 1) → K) i • w i = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← hu, neg_smul, neg_add_eq_sub]
        exact h1
      intro i
      simpa using Fintype.linearIndependent_iff.mp hw _ h2 i.succ
    obtain ⟨y', hy'iso, hy'det⟩ := ih (planeCompl B (w 0) f) (B.restrict _) (fun x => hB x)
      (restrict_planeCompl_nondegenerate hB hnd hef) _ hw' (by omega)
    have hy'mem : ∀ j, B (y' j : V) (w 0) = 0 ∧ B (y' j : V) f = 0 :=
      fun j => mem_planeCompl.mp (y' j).2
    have hy'mem' : ∀ j, B (w 0) (y' j : V) = 0 ∧ B f (y' j : V) = 0 :=
      fun j => ⟨by rw [← hB.neg_eq, (hy'mem j).1, neg_zero],
        by rw [← hB.neg_eq, (hy'mem j).2, neg_zero]⟩
    refine ⟨Fin.cons f (fun j => (y' j : V)), fun i j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [hB.self_eq_zero]
      · simpa using (hy'mem' j).2
      · simpa using (hy'mem i).2
      · simpa using hy'iso i j
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
      · have hsub : (Matrix.of fun i j => B (w i)
            ((Fin.cons f (fun j => (y' j : V)) : Fin (d + 1) → V) j)).submatrix Fin.succ
            (Fin.succAbove 0) = Matrix.of fun i j => B.restrict _ (π (w i.succ)) (y' j) := by
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, Fin.cons_succ,
            LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hπ]
          rw [apply_planeProj_of_mem hB _ (y' j).2]
        rw [hsub]
        simpa [hef] using hy'det
      · intro j _
        simp [(hy'mem' j).1]

end Family

/-- **Isotropic dual subspace.**  In a finite-dimensional space with a nondegenerate alternating
form, every subspace `W` with `2 dim W ≤ dim V` pairs perfectly with some isotropic subspace `I`
of the same dimension: `B` vanishes on `I`, and no nonzero vector of `W` is orthogonal to `I`. -/
theorem exists_isotropic_dual {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (W : Submodule K V) (hW : 2 * Module.finrank K W ≤ Module.finrank K V) :
    ∃ I : Submodule K V, Module.finrank K I = Module.finrank K W ∧
      (∀ x ∈ I, ∀ y ∈ I, B x y = 0) ∧ (∀ w ∈ W, (∀ y ∈ I, B w y = 0) → w = 0) := by
  classical
  let b := Module.finBasis K W
  obtain ⟨y, hyiso, hydet⟩ := exists_isotropic_family_aux (finrank K W) V B hB hnd
    (fun i => (b i : V)) (b.linearIndependent.map' W.subtype (Submodule.ker_subtype _)) hW
  have hy : LinearIndependent K y := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero hydet (funext fun i => ?_))
    have h := congrArg (B (b i)) ha
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  refine ⟨Submodule.span K (Set.range y), ?_, fun x hx z hz => ?_, fun w hw h => ?_⟩
  · rw [finrank_span_eq_card hy, Fintype.card_fin]
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun K |>.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun K |>.mp hz
    simp [map_sum, hyiso]
  · have hrepr := b.sum_repr ⟨w, hw⟩
    have hc : b.repr ⟨w, hw⟩ = 0 := by
      have h0 : (fun i => b.repr ⟨w, hw⟩ i) = 0 := by
        refine Matrix.eq_zero_of_vecMul_eq_zero hydet (funext fun j => ?_)
        have h1 := h (y j) (Submodule.subset_span ⟨j, rfl⟩)
        have h2 := congrArg (fun x : W => B (x : V) (y j)) hrepr
        simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, h1] at h2
        simpa [Matrix.vecMul, dotProduct] using h2
      ext i
      exact congrFun h0 i
    have hw0 : (⟨w, hw⟩ : W) = 0 := by simpa using hc
    exact congrArg Subtype.val hw0

/-- **Isotropic pairing, matrix form.**  Let `J` be a nondegenerate antisymmetric real `N × N`
matrix and `P` an `N × l` matrix with linearly independent columns, `2 l ≤ N`.  Then there is an
isotropic frame `Q` (`Qᵀ J Q = 0`) whose pairing matrix `Pᵀ J Q` with `P` is invertible. -/
theorem exists_isotropic_pairing {N l : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : J.transpose = -J) (hdet : IsUnit J.det) (P : Matrix (Fin N) (Fin l) ℝ)
    (hP : Function.Injective P.mulVec) (hl : 2 * l ≤ N) :
    ∃ Q : Matrix (Fin N) (Fin l) ℝ, Q.transpose * J * Q = 0 ∧
      IsUnit (P.transpose * J * Q).det := by
  have hB : J.toBilin'.IsAlt := isAlt_toBilin'_of_transpose_eq_neg hJ
  have hnd : J.toBilin'.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' J hdet.ne_zero
  obtain ⟨y, hyiso, hydet⟩ := exists_isotropic_family_aux l (Fin N → ℝ) J.toBilin' hB hnd
    P.col (Matrix.mulVec_injective_iff.mp hP) (by simpa using hl)
  have key : ∀ A : Matrix (Fin N) (Fin l) ℝ,
      A.transpose * J * (Matrix.of fun i j => y j i) =
        Matrix.of fun i j => J.toBilin' (A.col i) (y j) := by
    intro A
    ext i j
    rw [Matrix.mul_assoc, Matrix.of_apply, Matrix.toBilin'_apply']
    rfl
  refine ⟨Matrix.of fun i j => y j i, ?_, ?_⟩
  · rw [key]
    ext i j
    exact hyiso i j
  · rw [key, isUnit_iff_ne_zero]
    exact hydet

end RationalBilliards
