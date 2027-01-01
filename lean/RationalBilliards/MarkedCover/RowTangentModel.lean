/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.CoverStructure
import Mathlib.Analysis.Matrix.Order

/-!
# The linear model of the row tangent space

"`M` is locally the set of" pairs of rows in a plane `V` (tex 768–769): local coordinates onto the
locus `Ω(x, y) = 1` (`isLocalHomeomorph_of_coord`), and symplectic coordinates in which `Ω` is
given by an orthogonal matrix (`exists_nrm`, `VModel₀.nrm`).
-/

open Matrix Set Filter Topology

namespace RationalBilliards
namespace Sat18Com

open Thm18

/-- a map that carries the neighbourhoods of every point onto those of the image in `S` has its
values in `S` -/
theorem mem_of_map_nhds {M E : Type*} [TopologicalSpace M] [TopologicalSpace E] {f : M → E}
    {S : Set E} {p : M} (h : Filter.map f (𝓝 p) = 𝓝[S] (f p)) : f p ∈ S := by
  have h1 : S ∈ Filter.map f (𝓝 p) := h ▸ self_mem_nhdsWithin
  exact mem_of_mem_nhds (s := f ⁻¹' S) h1

/-- **local coordinates onto `S`** (tex 768–769: "`M` is locally the set of pairs of rows in `V`"):
a locally injective map that carries neighbourhoods onto neighbourhoods in `S` is a local
homeomorphism onto `S` -/
theorem isLocalHomeomorph_of_coord {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    {f : M → E} {S : Set E} (hf : ∀ p, (∃ U ∈ 𝓝 p, InjOn f U) ∧ Filter.map f (𝓝 p) = 𝓝[S] (f p))
    (hS : ∀ p, f p ∈ S) : IsLocalHomeomorph fun p : M => (⟨f p, hS p⟩ : S) := by
  let F : M → S := fun p => ⟨f p, hS p⟩
  have hF : ∀ p, Filter.map F (𝓝 p) = 𝓝 (F p) := fun p => by
    refine Filter.map_injective Subtype.val_injective ?_
    rw [Filter.map_map, map_nhds_subtypeVal]
    exact (hf p).2
  have hc : Continuous F := continuous_iff_continuousAt.2 fun p => (hF p).le
  have ho : IsOpenMap F := IsOpenMap.of_nhds_le fun p => (hF p).ge
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun p => ?_
  obtain ⟨U, hU, hinj⟩ := (hf p).1
  obtain ⟨O, hOU, hO, hpO⟩ := mem_nhds_iff.1 hU
  refine ⟨O, hO.mem_nhds hpO, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtypeVal) (fun a b h => ?_) (ho.comp hO.isOpenMap_subtype_val)⟩
  exact Subtype.ext (hinj (hOU a.2) (hOU b.2) (congrArg Subtype.val h))

/-- **"the period rows of nearby points span"** the row tangent space (tex 804–805): a subspace that
contains the first rows of all points near `p` is everything -/
theorem rows_span {E M : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace M] (Ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    {dev : M → E × E} {p : M} (hp : Ω (dev p).1 (dev p).2 = 1)
    (hdev : Filter.map dev (𝓝 p) = 𝓝[{q | Ω q.1 q.2 = 1}] (dev p))
    (W : Submodule ℝ E) (hW : ∀ᶠ q in 𝓝 p, (dev q).1 ∈ W) (v : E) : v ∈ W := by
  set x := (dev p).1 with hx
  set y := (dev p).2 with hy
  let s : ℝ → ℝ := fun t => Ω (x + t • v) y
  have hs : ∀ t, s t = 1 + t * Ω v y := fun t => by
    simp only [s, LinearMap.map_add₂, LinearMap.map_smul₂, smul_eq_mul]
    rw [hp]
  have hsc : Continuous s := by
    rw [show s = fun t => 1 + t * Ω v y from funext hs]; fun_prop
  have hs0 : s 0 = 1 := by rw [hs, zero_mul, add_zero]
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), s t ≠ 0 :=
    hsc.continuousAt.eventually_ne (by rw [hs0]; exact one_ne_zero)
  have hN : ∀ᶠ q in 𝓝[{q | Ω q.1 q.2 = 1}] (dev p), q.1 ∈ W := by
    rw [← hdev, eventually_map]; exact hW
  have hc : ContinuousAt (fun t : ℝ => ((s t)⁻¹ • (x + t • v), y)) 0 :=
    ((hsc.continuousAt.inv₀ (by rw [hs0]; exact one_ne_zero)).smul
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt).prodMk
        continuousAt_const
  have hc' : Tendsto (fun t : ℝ => ((s t)⁻¹ • (x + t • v), y)) (𝓝 0) (𝓝 (dev p)) := by
    have h := hc.tendsto
    simp only [hs0, inv_one, one_smul, zero_smul, add_zero] at h
    exact h
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ W := by
    filter_upwards [hc'.eventually (eventually_nhdsWithin_iff.1 hN), hne] with t ht ht0
    have h1 : Ω ((s t)⁻¹ • (x + t • v)) y = 1 := by
      rw [LinearMap.map_smul₂, smul_eq_mul]; exact inv_mul_cancel₀ ht0
    have h2 : (s t)⁻¹ • (x + t • v) ∈ W := ht h1
    exact (W.smul_mem_iff (inv_ne_zero ht0)).1 h2
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have h2 := W.sub_mem ht hW.self_of_nhds
  rw [← hx, add_sub_cancel_left] at h2
  exact (W.smul_mem_iff ht0).1 h2

/-- an orthogonal antisymmetric matrix exists in every even dimension -/
theorem exists_cx {n : ℕ} (hn : Even n) :
    ∃ J : Matrix (Fin n) (Fin n) ℝ, J.transpose = -J ∧ J.transpose * J = 1 := by
  obtain ⟨k, rfl⟩ := hn
  let S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ := Matrix.fromBlocks 0 (-1) 1 0
  have h1 : S.transpose = -S := by
    simp only [S, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]; simp
  have h2 : S.transpose * S = 1 := by
    simp only [S, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp [← Matrix.fromBlocks_one]
  refine ⟨S.submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_, ?_⟩
  · rw [Matrix.transpose_submatrix, h1]; rfl
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h2,
      Matrix.submatrix_one_equiv]

/-- the dimension of a space with a symplectic form is even -/
theorem even_of_cx {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (h1 : J.transpose = -J)
    (h2 : J.transpose * J = 1) : Even n := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have h3 := congrArg Matrix.det h1
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow] at h3
  have h4 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h4
  have h5 : J.det = 0 := by linarith
  rw [h5] at h4; norm_num at h4

theorem even_sub {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (h1 : J.transpose = -J)
    (h2 : J.transpose * J = 1) : Even (N - 2) := by
  obtain ⟨k, hk⟩ := even_of_cx h1 h2
  exact ⟨k - 1, by omega⟩

/-- **The row tangent space `V` in adapted coordinates** (tex 766–782), as it is asked:
`Thm18.VModel` without the matrix `Jb` of the balanced space, without the normalization `Jᵀ J = 1`
and without `Jᵀ = -J`.  Data only: linear coordinates and a matrix -/
structure VModel₁ where
  /-- (D) `N = dim 𝒱_a = dim V / K` (tex 770–772). -/
  N : ℕ
  /-- (D) `r = dim K` (tex 772). -/
  r : ℕ
  /-- (D) `dV = dim V`, the row tangent space of the marked cover (tex 2202). -/
  dV : ℕ
  /-- (D) Linear coordinates `V ≅ ℝ^N × ℝ^r` with `K` the second factor (tex 770–772, 782). -/
  adapt : (Fin dV → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) × (Fin r → ℝ)
  /-- (D) The matrix of the intersection form `Ω` on `𝒱_a` (tex 774–775).  It is tied to the
  surfaces by `HarmAsk.hodge_inner`.  That `Ω` is alternating and that it is symplectic on `𝒱_a`
  ([AEM17], tex 774–775) are theorems (`HarmAsk.J_anti`, `HarmIn.symplectic`) -/
  J : Matrix (Fin N) (Fin N) ℝ

/-- the model with an alternating `Ω`; not asked -/
structure VModel₀ extends VModel₁ where
  /-- (D) `Ω` is alternating; a theorem for the marked cover (`HarmAsk.J_anti`) -/
  J_anti : J.transpose = -J

namespace VModel₁

/-- The projection `π : V → 𝒱_a` in coordinates. -/
def absP (V : VModel₁) : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin V.N → ℝ) :=
  LinearMap.fst ℝ _ _ ∘ₗ V.adapt.toLinearMap

/-- The vector of `V` with absolute coordinates `a` and kernel coordinates `z`. -/
def vec (V : VModel₁) (a : Fin V.N → ℝ) (z : Fin V.r → ℝ) : Fin V.dV → ℝ := V.adapt.symm (a, z)

/-- The relative kernel `K = ker π`. -/
def K (V : VModel₁) : Submodule ℝ (Fin V.dV → ℝ) := LinearMap.ker V.absP

/-- The intersection form `Ω` pulled back to `V` (tex 774–775). -/
noncomputable def Ωf (V : VModel₁) : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin V.dV → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => V.absP v ⬝ᵥ (V.J *ᵥ V.absP w))
    (fun v v' w => by simp [add_dotProduct])
    (fun c v w => by simp [smul_dotProduct])
    (fun v w w' => by simp [Matrix.mulVec_add, dotProduct_add])
    (fun c v w => by simp [Matrix.mulVec_smul, dotProduct_smul])

lemma Ωf_apply (V : VModel₁) (v w : Fin V.dV → ℝ) :
    V.Ωf v w = V.absP v ⬝ᵥ (V.J *ᵥ V.absP w) := rfl

lemma absP_vec (V : VModel₁) (a : Fin V.N → ℝ) (z : Fin V.r → ℝ) : V.absP (V.vec a z) = a := by
  simp [absP, vec]

end VModel₁

/-- the model without the normalizations -/
def _root_.RationalBilliards.Thm18.VModel.raw (V : VModel) : VModel₀ :=
  { V with }

section Nrm

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- **symplectic coordinates**: a nondegenerate alternating matrix becomes orthogonal after a
change of basis (`S = |J|^{-1/2}`) -/
theorem exists_nrm {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (h1 : Jᵀ = -J)
    (h2 : ∀ b, J *ᵥ b = 0 → b = 0) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, IsUnit S.det ∧ (Sᵀ * J * S)ᵀ * (Sᵀ * J * S) = 1 := by
  set M := Jᵀ * J with hM
  have hMp : M.PosDef := by
    have := Matrix.PosDef.conjTranspose_mul_self J ?_
    · rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    · intro a b hab
      exact sub_eq_zero.1 (h2 _ (by rw [mulVec_sub, sub_eq_zero]; exact hab))
  have hJM : Commute M J := by
    show M * J = J * M
    rw [hM, h1]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  set T := CFC.sqrt M with hT
  have hTT : T * T = M := CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.2 hMp.posSemidef)
  have hT0 : T.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)
  have hTJ : Commute T J := hJM.cfcₙ_nnreal _
  have hTu : IsUnit T.det := by
    have : IsUnit (T * T).det := by rw [hTT]; exact (Matrix.isUnit_iff_isUnit_det _).1 hMp.isUnit
    rw [Matrix.det_mul] at this
    exact isUnit_of_mul_isUnit_left this
  have hTi : T⁻¹.PosSemidef := hT0.inv
  have hTiJ : Commute T⁻¹ J := by
    show T⁻¹ * J = J * T⁻¹
    calc T⁻¹ * J = T⁻¹ * (J * T) * T⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hTu, Matrix.mul_one]
      _ = J * T⁻¹ := by
          rw [← hTJ.eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hTu, Matrix.one_mul]
  set S := CFC.sqrt T⁻¹ with hS
  have hSS : S * S = T⁻¹ := CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hTi)
  have hSJ : Commute S J := hTiJ.cfcₙ_nnreal _
  have hSt : Sᵀ = S := by
    have h0 : S.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg T⁻¹)
    have := h0.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hTit : (T⁻¹)ᵀ = T⁻¹ := by
    have := hTi.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hK : Sᵀ * J * S = J * T⁻¹ := by
    rw [hSt, hSJ.eq, Matrix.mul_assoc, hSS]
  refine ⟨S, ?_, ?_⟩
  · have : IsUnit (S * S).det := by
      rw [hSS]; exact Matrix.isUnit_nonsing_inv_det _ hTu
    rw [Matrix.det_mul] at this
    exact isUnit_of_mul_isUnit_left this
  · rw [hK, Matrix.transpose_mul, hTit]
    calc T⁻¹ * Jᵀ * (J * T⁻¹) = T⁻¹ * M * T⁻¹ := by rw [hM]; simp only [Matrix.mul_assoc]
      _ = (T⁻¹ * T) * (T * T⁻¹) := by rw [← hTT]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hTu, Matrix.mul_nonsing_inv _ hTu, Matrix.one_mul]

end Nrm

/-- `z ↦ R⁻¹ z` as an equivalence -/
noncomputable def matE {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hR : IsUnit R.det) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun z := R⁻¹ *ᵥ z
  map_add' _ _ := mulVec_add _ _ _
  map_smul' _ _ := mulVec_smul _ _ _
  invFun z := R *ᵥ z
  left_inv z := by
    show R *ᵥ (R⁻¹ *ᵥ z) = z
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hR, one_mulVec]
  right_inv z := by
    show R⁻¹ *ᵥ (R *ᵥ z) = z
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hR, one_mulVec]

namespace VModel₀

variable (V : VModel₀) (h : ∀ b, V.J *ᵥ b = 0 → b = 0)

/-- the change of basis to symplectic coordinates -/
noncomputable def S : Matrix (Fin V.N) (Fin V.N) ℝ := (exists_nrm V.J_anti h).choose

lemma isUnit_S : IsUnit (V.S h).det := (exists_nrm V.J_anti h).choose_spec.1

lemma nrmJ_anti : ((V.S h)ᵀ * V.J * V.S h)ᵀ = -((V.S h)ᵀ * V.J * V.S h) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, V.J_anti]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

lemma nrmJ_orth : ((V.S h)ᵀ * V.J * V.S h)ᵀ * ((V.S h)ᵀ * V.J * V.S h) = 1 :=
  (exists_nrm V.J_anti h).choose_spec.2

include h in
lemma exists_Jb : ∃ Jb : Matrix (Fin (V.N - 2)) (Fin (V.N - 2)) ℝ,
    Jb.transpose = -Jb ∧ Jb.transpose * Jb = 1 :=
  exists_cx (even_sub (V.nrmJ_anti h) (V.nrmJ_orth h))

/-- **the model in symplectic coordinates**, with a standard matrix of the balanced space -/
noncomputable def nrm : VModel where
  N := V.N
  r := V.r
  dV := V.dV
  adapt := V.adapt.trans ((matE (V.S h) (V.isUnit_S h)).prodCongr (LinearEquiv.refl ℝ _))
  J := (V.S h)ᵀ * V.J * V.S h
  J_anti := V.nrmJ_anti h
  J_orth := V.nrmJ_orth h
  Jb := (V.exists_Jb h).choose
  Jb_anti := (V.exists_Jb h).choose_spec.1
  Jb_orth := (V.exists_Jb h).choose_spec.2

lemma S_absP (v : Fin V.dV → ℝ) : V.S h *ᵥ ((V.S h)⁻¹ *ᵥ V.absP v) = V.absP v :=
  (matE (V.S h) (V.isUnit_S h)).left_inv _

/-- `Ω` does not change -/
theorem nrm_Ωf (v w : Fin V.dV → ℝ) : (V.nrm h).Ωf v w = V.Ωf v w := by
  rw [VModel₁.Ωf_apply]
  show ((V.S h)⁻¹ *ᵥ V.absP v) ⬝ᵥ (((V.S h)ᵀ * V.J * V.S h) *ᵥ ((V.S h)⁻¹ *ᵥ V.absP w)) = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, S_absP, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    S_absP]

/-- `K` does not change -/
theorem mem_nrm_K (v : Fin V.dV → ℝ) : v ∈ (V.nrm h).K ↔ v ∈ V.K := by
  show (V.S h)⁻¹ *ᵥ V.absP v = 0 ↔ V.absP v = 0
  constructor
  · intro h0
    rw [← V.S_absP h v, h0, mulVec_zero]
  · intro h0
    rw [h0, mulVec_zero]

end VModel₀

end Sat18Com
end RationalBilliards
