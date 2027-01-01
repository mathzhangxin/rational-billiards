/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Witt's theorem for isotropic frames of a symplectic space

Let `B` be a nondegenerate alternating bilinear form on a finite-dimensional vector space.

* `exists_linearEquiv_of_isotropic` (abstract Witt theorem): if `(V₁, B₁)` and `(V₂, B₂)` are two
  such spaces of the same dimension and `v₁ : ι → V₁`, `v₂ : ι → V₂` are linearly independent
  isotropic families, there is a linear isometry `g : V₁ ≃ₗ V₂` with `g (v₁ i) = v₂ i`.
* `exists_symplectic_map_of_isotropic` (matrix form): for a nondegenerate antisymmetric real
  matrix `J`, two isotropic frames `Ψ₁, Ψ₂` with linearly independent columns are related by a
  matrix `g` with `gᵀ J g = J`, `g Ψ₁ = Ψ₂`.

## Idea of the proof

Induction on the common dimension.  If the frames are nonempty, pick an index `i₀` and vectors
`fₖ` with `Bₖ (vₖ i₀) fₖ = 1` and `Bₖ (vₖ j) fₖ = 0` for `j ≠ i₀` (possible because `Bₖ` is
nondegenerate and `vₖ` is linearly independent).  The orthogonal complement `Wₖ` of the hyperbolic
plane spanned by `vₖ i₀, fₖ` is again a nondegenerate alternating space, of dimension two less,
and it contains the remaining frame vectors `vₖ j`, `j ≠ i₀`.  The induction hypothesis gives an
isometry `W₁ → W₂` matching the remaining vectors, which is extended by `v₁ i₀ ↦ v₂ i₀`,
`f₁ ↦ f₂`.  If the frames are empty, start instead from arbitrary nonzero vectors.  A form
preserving map between nondegenerate spaces is injective, hence bijective by dimension count.
-/

open Module

namespace RationalBilliards

universe u w

variable {K : Type*} [Field K]

section HyperbolicPair

variable {V : Type*} [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (e f : V)

/-- The orthogonal complement of the plane spanned by `e` and `f`. -/
private def hypCompl : Submodule K V := LinearMap.ker ((B.flip e).prod (B.flip f))

variable {B e f} in
private theorem mem_hypCompl {x : V} : x ∈ hypCompl B e f ↔ B x e = 0 ∧ B x f = 0 := by
  simp [hypCompl, LinearMap.mem_ker]

/-- The projection onto `hypCompl B e f` along the plane spanned by `e` and `f`, as a map to
`V`. -/
private def hypProj : V →ₗ[K] V := LinearMap.id - (B.flip f).smulRight e + (B.flip e).smulRight f

private theorem hypProj_apply (x : V) : hypProj B e f x = x - B x f • e + B x e • f := by
  simp [hypProj]

variable {B e f}

private theorem hypProj_mem (hB : B.IsAlt) (hef : B e f = 1) (x : V) :
    hypProj B e f x ∈ hypCompl B e f := by
  have hfe : B f e = -1 := by rw [← hB.neg_eq, hef]
  rw [mem_hypCompl, hypProj_apply]
  simp [hB.self_eq_zero, hef, hfe]

private theorem hypProj_of_mem {x : V} (hx : x ∈ hypCompl B e f) : hypProj B e f x = x := by
  rw [mem_hypCompl] at hx
  simp [hypProj_apply, hx.1, hx.2]

private theorem apply_hypProj_hypProj (hB : B.IsAlt) (hef : B e f = 1) (x y : V) :
    B (hypProj B e f x) (hypProj B e f y) = B x y - B x e * B y f + B x f * B y e := by
  have hfe : B f e = -1 := by rw [← hB.neg_eq, hef]
  have h1 : B e y = -B y e := (hB.neg_eq y e).symm
  have h2 : B f y = -B y f := (hB.neg_eq y f).symm
  simp only [hypProj_apply, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hB.self_eq_zero, hef, hfe, h1, h2]
  ring

/-- The form restricted to the complement of a hyperbolic plane is nondegenerate. -/
private theorem restrict_hypCompl_nondegenerate (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hef : B e f = 1) :
    (B.restrict (hypCompl B e f)).Nondegenerate := by
  have key : ∀ w ∈ hypCompl B e f, (∀ w' ∈ hypCompl B e f, B w w' = 0) → w = 0 := by
    intro w hw h
    rw [mem_hypCompl] at hw
    refine hnd.1 w fun y => ?_
    have hy : y = hypProj B e f y + B y f • e - B y e • f := by
      rw [hypProj_apply]; abel
    rw [hy]
    simp [h _ (hypProj_mem hB hef y), hw.1, hw.2]
  refine ⟨fun w h => ?_, fun w h => ?_⟩
  · exact Subtype.ext (key w w.2 fun w' hw' => h ⟨w', hw'⟩)
  · refine Subtype.ext (key w w.2 fun w' hw' => ?_)
    have := h ⟨w', hw'⟩
    rw [← hB.neg_eq]
    exact neg_eq_zero.mpr this

/-- The complement of a hyperbolic plane has codimension two. -/
private theorem finrank_hypCompl_add_two [FiniteDimensional K V] (hB : B.IsAlt) (hef : B e f = 1) :
    finrank K (hypCompl B e f) + 2 = finrank K V := by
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

end HyperbolicPair

section Witt

variable {V : Type*} [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

/-- Given a linearly independent family `v` and a nondegenerate alternating form, there is a
vector `f` pairing to `1` with `v i₀` and to `0` with the other `v j`. -/
private theorem exists_dual_vector [FiniteDimensional K V] (hB : B.IsAlt) (hnd : B.Nondegenerate)
    {ι : Type*} {v : ι → V} (hv : LinearIndependent K v) (i₀ : ι) :
    ∃ f : V, B (v i₀) f = 1 ∧ ∀ j, j ≠ i₀ → B (v j) f = 0 := by
  classical
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hv)
  let φ : Module.Dual K V :=
    { toFun := fun x => g x i₀
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  have hφ : ∀ j, φ (v j) = if j = i₀ then 1 else 0 := by
    intro j
    have h := congrArg (fun h => h (Finsupp.single j 1)) hg
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] at h
    change g (v j) i₀ = _
    rw [h, Finsupp.single_apply]
    simp only [eq_comm]
  refine ⟨-(B.toDual hnd).symm φ, ?_, fun j hj => ?_⟩
  · rw [map_neg, hB.neg_eq, LinearMap.BilinForm.apply_toDual_symm_apply, hφ]
    simp
  · rw [map_neg, hB.neg_eq, LinearMap.BilinForm.apply_toDual_symm_apply, hφ]
    simp [hj]

/-- Witt's theorem for isotropic families, as an induction on the common dimension `n`; the
resulting form-preserving map is only claimed to be linear here. -/
private theorem exists_isometry_aux (n : ℕ) :
    ∀ (V₁ V₂ : Type u) [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
      [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
      (B₁ : LinearMap.BilinForm K V₁) (B₂ : LinearMap.BilinForm K V₂),
      B₁.IsAlt → B₁.Nondegenerate → B₂.IsAlt → B₂.Nondegenerate →
      finrank K V₁ = n → finrank K V₂ = n →
      ∀ (ι : Type w) (v₁ : ι → V₁) (v₂ : ι → V₂),
        LinearIndependent K v₁ → LinearIndependent K v₂ →
        (∀ i j, B₁ (v₁ i) (v₁ j) = 0) → (∀ i j, B₂ (v₂ i) (v₂ j) = 0) →
        ∃ g : V₁ →ₗ[K] V₂, (∀ x y, B₂ (g x) (g y) = B₁ x y) ∧ ∀ i, g (v₁ i) = v₂ i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V₁ V₂ _ _ _ _ _ _ B₁ B₂ hB₁ hnd₁ hB₂ hnd₂ hn₁ hn₂
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · intro ι v₁ v₂ _ _ _ _
    have : Subsingleton V₁ := Module.finrank_zero_iff.mp hn₁
    have : Subsingleton V₂ := Module.finrank_zero_iff.mp hn₂
    exact ⟨0, fun x y => by rw [Subsingleton.elim x 0]; simp, fun i => Subsingleton.elim _ _⟩
  have step : ∀ (ι : Type w) (v₁ : ι → V₁) (v₂ : ι → V₂),
      LinearIndependent K v₁ → LinearIndependent K v₂ →
      (∀ i j, B₁ (v₁ i) (v₁ j) = 0) → (∀ i j, B₂ (v₂ i) (v₂ j) = 0) → ι →
      ∃ g : V₁ →ₗ[K] V₂, (∀ x y, B₂ (g x) (g y) = B₁ x y) ∧ ∀ i, g (v₁ i) = v₂ i := by
    intro ι v₁ v₂ hv₁ hv₂ iso₁ iso₂ i₀
    obtain ⟨f₁, hf₁, hf₁'⟩ := exists_dual_vector hB₁ hnd₁ hv₁ i₀
    obtain ⟨f₂, hf₂, hf₂'⟩ := exists_dual_vector hB₂ hnd₂ hv₂ i₀
    have hfe₂ : B₂ f₂ (v₂ i₀) = -1 := by rw [← hB₂.neg_eq, hf₂]
    have hm₁ : ∀ j : {j // j ≠ i₀}, v₁ j ∈ hypCompl B₁ (v₁ i₀) f₁ :=
      fun j => mem_hypCompl.mpr ⟨iso₁ _ _, hf₁' j j.2⟩
    have hm₂ : ∀ j : {j // j ≠ i₀}, v₂ j ∈ hypCompl B₂ (v₂ i₀) f₂ :=
      fun j => mem_hypCompl.mpr ⟨iso₂ _ _, hf₂' j j.2⟩
    have hd₁ := finrank_hypCompl_add_two hB₁ hf₁
    have hd₂ := finrank_hypCompl_add_two hB₂ hf₂
    obtain ⟨g', hg', hg'v⟩ := ih (n - 2) (by omega) (hypCompl B₁ (v₁ i₀) f₁)
      (hypCompl B₂ (v₂ i₀) f₂) (B₁.restrict _) (B₂.restrict _)
      (fun x => hB₁ x) (restrict_hypCompl_nondegenerate hB₁ hnd₁ hf₁)
      (fun x => hB₂ x) (restrict_hypCompl_nondegenerate hB₂ hnd₂ hf₂)
      (by omega) (by omega) {j // j ≠ i₀} (fun j => ⟨v₁ j, hm₁ j⟩) (fun j => ⟨v₂ j, hm₂ j⟩)
      (LinearIndependent.of_comp (Submodule.subtype _) (hv₁.comp _ Subtype.val_injective))
      (LinearIndependent.of_comp (Submodule.subtype _) (hv₂.comp _ Subtype.val_injective))
      (fun i j => iso₁ _ _) (fun i j => iso₂ _ _)
    have hg'' : ∀ a b, B₂ (g' a : V₂) (g' b : V₂) = B₁ (a : V₁) (b : V₁) := hg'
    have hW₂ : ∀ w : hypCompl B₂ (v₂ i₀) f₂, B₂ (w : V₂) (v₂ i₀) = 0 ∧ B₂ (w : V₂) f₂ = 0 :=
      fun w => mem_hypCompl.mp w.2
    have hW₂' : ∀ w : hypCompl B₂ (v₂ i₀) f₂, B₂ (v₂ i₀) (w : V₂) = 0 ∧ B₂ f₂ (w : V₂) = 0 :=
      fun w => ⟨by rw [← hB₂.neg_eq, (hW₂ w).1, neg_zero],
        by rw [← hB₂.neg_eq, (hW₂ w).2, neg_zero]⟩
    let π₁ : V₁ →ₗ[K] hypCompl B₁ (v₁ i₀) f₁ :=
      (hypProj B₁ (v₁ i₀) f₁).codRestrict _ (hypProj_mem hB₁ hf₁)
    have hπ₁ : ∀ x, (π₁ x : V₁) = hypProj B₁ (v₁ i₀) f₁ x := fun x => rfl
    refine ⟨(B₁.flip f₁).smulRight (v₂ i₀) - (B₁.flip (v₁ i₀)).smulRight f₂ +
      (Submodule.subtype _) ∘ₗ g' ∘ₗ π₁, fun x y => ?_, fun i => ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smulRight_apply,
        LinearMap.BilinForm.flip_apply, LinearMap.comp_apply, Submodule.subtype_apply, map_add,
        map_sub, map_smul, smul_eq_mul, LinearMap.smul_apply, (hW₂ _).1, (hW₂ _).2, (hW₂' _).1,
        (hW₂' _).2, hg'', hπ₁, apply_hypProj_hypProj hB₁ hf₁, hB₂.self_eq_zero, hf₂, hfe₂]
      ring
    · by_cases hi : i = i₀
      · subst hi
        have h0 : π₁ (v₁ i) = 0 := by
          apply Subtype.ext
          rw [hπ₁, hypProj_apply, hf₁, hB₁.self_eq_zero]
          simp
        simp [h0, hf₁, hB₁.self_eq_zero]
      · have h1 : π₁ (v₁ i) = ⟨v₁ i, hm₁ ⟨i, hi⟩⟩ :=
          Subtype.ext (hypProj_of_mem (hm₁ ⟨i, hi⟩))
        have h2 := congrArg Subtype.val (hg'v ⟨i, hi⟩)
        simp only at h2
        simp [h1, h2, hf₁' i hi, iso₁ i i₀]
  intro ι v₁ v₂ hv₁ hv₂ iso₁ iso₂
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : Nontrivial V₁ := Module.finrank_pos_iff.mp (hn₁ ▸ hpos)
    have : Nontrivial V₂ := Module.finrank_pos_iff.mp (hn₂ ▸ hpos)
    obtain ⟨e₁, he₁⟩ := exists_ne (0 : V₁)
    obtain ⟨e₂, he₂⟩ := exists_ne (0 : V₂)
    obtain ⟨g, hg, -⟩ := step PUnit.{w + 1} (fun _ => e₁) (fun _ => e₂)
      (linearIndependent_unique_iff.mpr he₁) (linearIndependent_unique_iff.mpr he₂)
      (fun _ _ => hB₁.self_eq_zero _) (fun _ _ => hB₂.self_eq_zero _) PUnit.unit
    exact ⟨g, hg, fun i => isEmptyElim i⟩
  · exact step ι v₁ v₂ hv₁ hv₂ iso₁ iso₂ i₀

/-- **Witt's theorem for isotropic families** (abstract form).  Let `(V₁, B₁)` and `(V₂, B₂)` be
finite-dimensional vector spaces of the same dimension with nondegenerate alternating bilinear
forms, and let `v₁ : ι → V₁`, `v₂ : ι → V₂` be linearly independent isotropic families.  Then
there is a linear equivalence `g : V₁ ≃ₗ V₂` carrying `B₁` to `B₂` and `v₁` to `v₂`.

With `ι` empty this says that two nondegenerate alternating spaces of the same dimension are
isometric. -/
theorem exists_linearEquiv_of_isotropic {V₁ V₂ : Type u} [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {B₁ : LinearMap.BilinForm K V₁} {B₂ : LinearMap.BilinForm K V₂}
    (hB₁ : B₁.IsAlt) (hnd₁ : B₁.Nondegenerate) (hB₂ : B₂.IsAlt) (hnd₂ : B₂.Nondegenerate)
    (hdim : finrank K V₁ = finrank K V₂) {ι : Type w} {v₁ : ι → V₁} {v₂ : ι → V₂}
    (hv₁ : LinearIndependent K v₁) (hv₂ : LinearIndependent K v₂)
    (iso₁ : ∀ i j, B₁ (v₁ i) (v₁ j) = 0) (iso₂ : ∀ i j, B₂ (v₂ i) (v₂ j) = 0) :
    ∃ g : V₁ ≃ₗ[K] V₂, (∀ x y, B₂ (g x) (g y) = B₁ x y) ∧ ∀ i, g (v₁ i) = v₂ i := by
  obtain ⟨g, hg, hgv⟩ := exists_isometry_aux _ V₁ V₂ B₁ B₂ hB₁ hnd₁ hB₂ hnd₂ rfl hdim.symm ι
    v₁ v₂ hv₁ hv₂ iso₁ iso₂
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hnd₁.1 x fun y => by rw [← hg, hx]; simp
  exact ⟨g.linearEquivOfInjective hinj hdim, hg, hgv⟩

end Witt

/-! ### Matrix form -/

section Matrix

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The bilinear form `(u, v) ↦ u ⬝ᵥ J *ᵥ v` of an antisymmetric real matrix is alternating. -/
theorem isAlt_toBilin'_of_transpose_eq_neg {J : Matrix n n ℝ} (hJ : J.transpose = -J) :
    J.toBilin'.IsAlt := by
  intro x
  have h : x ⬝ᵥ J *ᵥ x = -(x ⬝ᵥ J *ᵥ x) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hJ, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  change J.toBilin' x x = 0
  rw [Matrix.toBilin'_apply']
  linarith

/-- A linear map which carries the bilinear form of `J₀` to that of `J` has a matrix `g` with
`gᵀ J g = J₀`. -/
theorem transpose_toMatrix'_mul_mul_toMatrix' {J : Matrix n n ℝ} {J₀ : Matrix m m ℝ}
    (g : (m → ℝ) →ₗ[ℝ] (n → ℝ)) (hg : ∀ x y, J.toBilin' (g x) (g y) = J₀.toBilin' x y) :
    (LinearMap.toMatrix' g).transpose * J * LinearMap.toMatrix' g = J₀ := by
  have h : J.toBilin'.comp g g = J₀.toBilin' := LinearMap.ext fun x => LinearMap.ext fun y => hg x y
  have h' := congrArg LinearMap.BilinForm.toMatrix' h
  rwa [LinearMap.BilinForm.toMatrix'_comp, LinearMap.BilinForm.toMatrix'_toBilin',
    LinearMap.BilinForm.toMatrix'_toBilin'] at h'

/-- **Witt's theorem for isotropic frames.** Let `J` be a nondegenerate antisymmetric real
`N × N` matrix.  Any two isotropic frames with `r` linearly independent columns are related by a
linear map preserving the form `J`. -/
theorem exists_symplectic_map_of_isotropic {N : ℕ} {ι : Type*} [Fintype ι]
    {J : Matrix (Fin N) (Fin N) ℝ} (hJ : J.transpose = -J) (hdet : IsUnit J.det)
    {Ψ₁ Ψ₂ : Matrix (Fin N) ι ℝ}
    (iso₁ : Ψ₁.transpose * J * Ψ₁ = 0) (iso₂ : Ψ₂.transpose * J * Ψ₂ = 0)
    (inj₁ : Function.Injective Ψ₁.mulVec) (inj₂ : Function.Injective Ψ₂.mulVec) :
    ∃ g : Matrix (Fin N) (Fin N) ℝ, g.transpose * J * g = J ∧ g * Ψ₁ = Ψ₂ := by
  have hB : J.toBilin'.IsAlt := isAlt_toBilin'_of_transpose_eq_neg hJ
  have hnd : J.toBilin'.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' J hdet.ne_zero
  have iso : ∀ Ψ : Matrix (Fin N) ι ℝ, Ψ.transpose * J * Ψ = 0 →
      ∀ i j, J.toBilin' (Ψ.col i) (Ψ.col j) = 0 := by
    intro Ψ h i j
    have h' := congrFun (congrFun h i) j
    rw [Matrix.mul_assoc] at h'
    rw [Matrix.toBilin'_apply']
    exact h'
  obtain ⟨g, hg, hgv⟩ := exists_linearEquiv_of_isotropic hB hnd hB hnd rfl
    (Matrix.mulVec_injective_iff.mp inj₁) (Matrix.mulVec_injective_iff.mp inj₂)
    (iso Ψ₁ iso₁) (iso Ψ₂ iso₂)
  refine ⟨LinearMap.toMatrix' g.toLinearMap,
    transpose_toMatrix'_mul_mul_toMatrix' g.toLinearMap hg, ?_⟩
  ext a i
  have h := congrFun (hgv i) a
  rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.toMatrix'_mulVec] at h
  exact h

end Matrix

end RationalBilliards
