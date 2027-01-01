/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.PrefixRelativeRow

/-!
# The graph increment along `𝒩_a ⊕ Q` (discrete case)

Paper, tex 3063–3080, 3318–3322.  The paper writes `P'` as the graph of `H : P → 𝒩_a` for a
fixed smooth **absolute** complement `𝒩_a` of `P` and `D'` as the graph of
`H + Δ : D → 𝒩_a ⊕ Q`, and tests `H mod P`.

* `annL`, `gIncN`: the increment along `𝒩_a ⊕ Q'`, `𝒩_a = {πw ⊥ P, w ∈ absolute part}`,
  `Q' = {w ∈ K, w ⊥ S}`, `S = D ∩ K`; `gIncN_mem`: it takes values there; `gIncN_graph`: the graph
  is the partner plane; `gIncN_eq_of_mem`: it is the only map with these two properties;
  `gIncN_kill`: "both maps kill `S`" (tex 3074) when the partner plane contains `S`;
* `exists_pairing`: for vectors whose absolute part is orthogonal to `P`, the pairing with
  `F = P^⊥` (symplectic complement) is an isometry; `hlow_gIncN`: "the first identification modulo
  `P` with `F^*` is an isomorphism on compact frames" (tex 3514–3515); `pairing_ln`: the vector
  `J l` is an allowed direction (tex 3320–3321).

`Sec07_Leaves/DisplacementCoordinates.lean` contains the refutation and shows that it does not apply
here. The
measurability and the test objects are in `Sec09_Counting/IncrementMeasurable.lean`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat10Len

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageTestsV4 MixedCase

/-! ### The increment along `𝒩_a ⊕ Q'` -/

section New

variable (V : VModel) {q : ℕ}

/-- the kernel coordinates of a vector of `V` -/
def relP : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin V.r → ℝ) := LinearMap.snd ℝ _ _ ∘ₗ V.adapt.toLinearMap

lemma eq_zero_of_parts {w : Fin V.dV → ℝ} (h1 : V.absP w = 0) (h2 : relP V w = 0) : w = 0 :=
  V.adapt.map_eq_zero_iff.1 (Prod.ext h1 h2)

/-- `S = D ∩ K` in the kernel coordinates, for the frame `F` of `D` -/
def kerS (F : Matrix (Fin V.dV) (Fin q) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin V.r)) :=
  ((LinearMap.ker (V.absP ∘ₗ F.mulVecLin)).map (relP V ∘ₗ F.mulVecLin)).map
    (WithLp.linearEquiv 2 ℝ (Fin V.r → ℝ)).symm.toLinearMap

/-- the kernel part of `F c`, projected orthogonally to `S` -/
noncomputable def prS (F : Matrix (Fin V.dV) (Fin q) ℝ) (y : Fin V.r → ℝ) : Fin V.r → ℝ :=
  ((kerS V F).starProjection (WithLp.toLp 2 y)).ofLp

/-- `(Aᵀ F')(c, c') = πFc · πF'c' + pr_S(Fc) · F'c'`: the matrix that replaces `Fᵀ F'` -/
noncomputable def annL (F F' : Matrix (Fin V.dV) (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => V.absP (F *ᵥ Pi.single i 1) ⬝ᵥ V.absP (F' *ᵥ Pi.single j 1) +
    prS V F (relP V (F *ᵥ Pi.single i 1)) ⬝ᵥ relP V (F' *ᵥ Pi.single j 1)

lemma prS_add (F : Matrix (Fin V.dV) (Fin q) ℝ) (y z : Fin V.r → ℝ) :
    prS V F (y + z) = prS V F y + prS V F z := by
  simp [prS, WithLp.toLp_add]

lemma prS_smul (F : Matrix (Fin V.dV) (Fin q) ℝ) (t : ℝ) (y : Fin V.r → ℝ) :
    prS V F (t • y) = t • prS V F y := by
  simp [prS, WithLp.toLp_smul]

/-- the bilinear form of `annL` -/
noncomputable def annB (F : Matrix (Fin V.dV) (Fin q) ℝ) :
    (Fin q → ℝ) →ₗ[ℝ] (Fin V.dV → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun c w => V.absP (F *ᵥ c) ⬝ᵥ V.absP w + prS V F (relP V (F *ᵥ c)) ⬝ᵥ relP V w)
    (fun c c' w => by simp only [mulVec_add, map_add, prS_add, add_dotProduct]; ring)
    (fun t c w => by
      simp only [mulVec_smul, map_smul, prS_smul, smul_dotProduct, smul_eq_mul]; ring)
    (fun c w w' => by simp only [map_add, dotProduct_add]; ring)
    (fun t c w => by simp only [map_smul, dotProduct_smul, smul_eq_mul]; ring)

lemma annL_mulVec (F F' : Matrix (Fin V.dV) (Fin q) ℝ) (c c' : Fin q → ℝ) :
    c ⬝ᵥ (annL V F F' *ᵥ c') = annB V F c (F' *ᵥ c') := by
  have h1 : ∀ c : Fin q → ℝ, c = ∑ i, c i • (Pi.single i 1 : Fin q → ℝ) := fun c => by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h1 c, h1 c', mulVec_sum]
  simp only [map_sum, LinearMap.sum_apply, mulVec_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  show c i * (annL V F F' i j * c' j) = _
  rw [show annL V F F' i j = annB V F (Pi.single i 1) (F' *ᵥ Pi.single j 1) from rfl]
  ring

/-- **a vector killed by `annB` lies in `𝒩_a ⊕ Q'`**: its absolute part is orthogonal to `P = πD`,
its
kernel part to `S` -/
theorem perp_of_annB {F : Matrix (Fin V.dV) (Fin q) ℝ} {w : Fin V.dV → ℝ}
    (h : ∀ c, annB V F c w = 0) :
    (∀ c, V.absP (F *ᵥ c) ⬝ᵥ V.absP w = 0) ∧
      ∀ c, V.absP (F *ᵥ c) = 0 → relP V (F *ᵥ c) ⬝ᵥ relP V w = 0 := by
  have hmem : ∀ c, V.absP (F *ᵥ c) = 0 → (WithLp.toLp 2 (relP V (F *ᵥ c)) :
      EuclideanSpace ℝ (Fin V.r)) ∈ kerS V F := fun c hc => ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  have h2 : ∀ c, V.absP (F *ᵥ c) = 0 → relP V (F *ᵥ c) ⬝ᵥ relP V w = 0 := fun c hc => by
    have h3 := h c
    have h4 : prS V F (relP V (F *ᵥ c)) = relP V (F *ᵥ c) := by
      rw [prS, Submodule.starProjection_eq_self_iff.2 (hmem c hc)]
    change V.absP (F *ᵥ c) ⬝ᵥ V.absP w + prS V F (relP V (F *ᵥ c)) ⬝ᵥ relP V w = 0 at h3
    rwa [hc, zero_dotProduct, zero_add, h4] at h3
  refine ⟨fun c => ?_, h2⟩
  have h3 : V.absP (F *ᵥ c) ⬝ᵥ V.absP w + prS V F (relP V (F *ᵥ c)) ⬝ᵥ relP V w = 0 := h c
  obtain ⟨_, ⟨c₁, hc₁, rfl⟩, he⟩ := (kerS V F).starProjection_apply_mem
    (WithLp.toLp 2 (relP V (F *ᵥ c)) : EuclideanSpace ℝ (Fin V.r))
  have h4 : prS V F (relP V (F *ᵥ c)) = relP V (F *ᵥ c₁) := (congrArg WithLp.ofLp he).symm
  rw [h4, h2 c₁ hc₁, add_zero] at h3
  exact h3

/-- the matrix `annL F F` is invertible for an injective frame -/
theorem isUnit_annL_self {F : Matrix (Fin V.dV) (Fin q) ℝ} (hF : Function.Injective F.mulVec) :
    IsUnit (annL V F F).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (annL V F F))).2 fun c hc => ?_
  have h1 : ∀ c', annB V F c' (F *ᵥ c) = 0 := fun c' => by
    rw [← annL_mulVec]
    have : annL V F F *ᵥ c = 0 := hc
    rw [this, dotProduct_zero]
  obtain ⟨h2, h3⟩ := perp_of_annB V h1
  have h4 := dotProduct_self_eq_zero.1 (h2 c)
  have h5 := dotProduct_self_eq_zero.1 (h3 c h4)
  exact hF (by rw [eq_zero_of_parts V h4 h5, mulVec_zero])

/-- **The graph increment along `𝒩_a ⊕ Q'`** (tex 3065–3071): `F' (AᵀF')⁻¹ (AᵀF) - F` -/
noncomputable def gIncN (F F' : Matrix (Fin V.dV) (Fin q) ℝ) : Matrix (Fin V.dV) (Fin q) ℝ :=
  F' * (annL V F F')⁻¹ * annL V F F - F

/-- the graph is the partner plane -/
theorem gIncN_graph (F F' : Matrix (Fin V.dV) (Fin q) ℝ) (c : Fin q → ℝ) :
    F *ᵥ c + gIncN V F F' *ᵥ c = F' *ᵥ (((annL V F F')⁻¹ * annL V F F) *ᵥ c) := by
  rw [gIncN, Matrix.sub_mulVec, add_sub_cancel, mulVec_mulVec, Matrix.mul_assoc]

/-- **the increment takes values in `𝒩_a ⊕ Q'`** (tex 3065–3068): `H c ⊥ P` in the absolute part,
and
`Δ c ⊥ S` in the kernel -/
theorem gIncN_mem {F F' : Matrix (Fin V.dV) (Fin q) ℝ} (htr : IsUnit (annL V F F').det)
    (c : Fin q → ℝ) :
    (∀ c', V.absP (F *ᵥ c') ⬝ᵥ V.absP (gIncN V F F' *ᵥ c) = 0) ∧
      ∀ c', V.absP (F *ᵥ c') = 0 → relP V (F *ᵥ c') ⬝ᵥ relP V (gIncN V F F' *ᵥ c) = 0 := by
  refine perp_of_annB V fun c' => ?_
  have h1 := gIncN_graph V F F' c
  have h2 : gIncN V F F' *ᵥ c = F' *ᵥ (((annL V F F')⁻¹ * annL V F F) *ᵥ c) - F *ᵥ c := by
    rw [← h1]; abel
  rw [h2, map_sub, ← annL_mulVec, ← annL_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ htr, Matrix.one_mul, sub_self]

/-- the converse of `perp_of_annB`: vectors of `𝒩_a ⊕ Q'` are killed by `annB` -/
theorem annB_eq_zero {F : Matrix (Fin V.dV) (Fin q) ℝ} {w : Fin V.dV → ℝ}
    (h1 : ∀ c, V.absP (F *ᵥ c) ⬝ᵥ V.absP w = 0)
    (h2 : ∀ c, V.absP (F *ᵥ c) = 0 → relP V (F *ᵥ c) ⬝ᵥ relP V w = 0) (c : Fin q → ℝ) :
    annB V F c w = 0 := by
  change V.absP (F *ᵥ c) ⬝ᵥ V.absP w + prS V F (relP V (F *ᵥ c)) ⬝ᵥ relP V w = 0
  obtain ⟨_, ⟨c₁, hc₁, rfl⟩, he⟩ := (kerS V F).starProjection_apply_mem
    (WithLp.toLp 2 (relP V (F *ᵥ c)) : EuclideanSpace ℝ (Fin V.r))
  have h4 : prS V F (relP V (F *ᵥ c)) = relP V (F *ᵥ c₁) := (congrArg WithLp.ofLp he).symm
  rw [h1 c, h4, h2 c₁ hc₁, add_zero]

/-- vectors with the same pairings are equal -/
lemma eq_of_dot {n : ℕ} {u v : Fin n → ℝ} (h : ∀ e, e ⬝ᵥ u = e ⬝ᵥ v) : u = v := by
  funext i
  have := h (Pi.single i 1)
  simpa using this

/-- **The increment is determined by the paper's two properties** (tex 3065–3071): if
`F c + w = F' c'` with `w ∈ 𝒩_a ⊕ Q'`, then `gIncN c = w` -/
theorem gIncN_eq_of_mem {F F' : Matrix (Fin V.dV) (Fin q) ℝ} (htr : IsUnit (annL V F F').det)
    {c c' : Fin q → ℝ} {w : Fin V.dV → ℝ} (hw : F *ᵥ c + w = F' *ᵥ c')
    (h1 : ∀ e, V.absP (F *ᵥ e) ⬝ᵥ V.absP w = 0)
    (h2 : ∀ e, V.absP (F *ᵥ e) = 0 → relP V (F *ᵥ e) ⬝ᵥ relP V w = 0) :
    gIncN V F F' *ᵥ c = w := by
  have h3 : annL V F F' *ᵥ c' = annL V F F *ᵥ c := eq_of_dot fun e => by
    rw [annL_mulVec, annL_mulVec, ← hw, map_add, annB_eq_zero V h1 h2, add_zero]
  have h5 : ((annL V F F')⁻¹ * annL V F F) *ᵥ c = c' := by
    rw [← mulVec_mulVec, ← h3, mulVec_mulVec, Matrix.nonsing_inv_mul _ htr, one_mulVec]
  have h4 := gIncN_graph V F F' c
  rw [h5, ← hw] at h4
  exact add_left_cancel h4

/-- **"both maps kill `S`"** (tex 3074): the increment vanishes on a vector of `D` that lies in the
partner plane; for `S = D ∩ K` this is the case when both labels belong to one ergodic measure -/
theorem gIncN_kill {F F' : Matrix (Fin V.dV) (Fin q) ℝ} (htr : IsUnit (annL V F F').det)
    {c c' : Fin q → ℝ} (h : F *ᵥ c = F' *ᵥ c') : gIncN V F F' *ᵥ c = 0 :=
  gIncN_eq_of_mem V htr (c' := c') (by rw [add_zero, h]) (by simp) (by simp)

/-- **The identification modulo `P` with `F^*`** (tex 3514–3515) for a vector `z` of the absolute
space
orthogonal to `P`: the pairing with `F = P^⊥` is an isometry -/
theorem exists_pairing {U : Submodule ℝ (Fin V.N → ℝ)} {z : Fin V.N → ℝ}
    (hz : ∀ x ∈ U, x ⬝ᵥ z = 0) :
    ∃ v, (∀ x ∈ U, x ⬝ᵥ (V.J *ᵥ v) = 0) ∧ eucl v ≤ 1 ∧ eucl z ≤ z ⬝ᵥ (V.J *ᵥ v) := by
  have hJJ : V.J * V.J.transpose = 1 := mul_eq_one_comm.1 V.J_orth
  by_cases h0 : eucl z = 0
  · exact ⟨0, by simp, by simp [eucl], by simp [h0]⟩
  have hp : 0 < eucl z := lt_of_le_of_ne (eucl_nonneg z) (Ne.symm h0)
  have hJ : V.J *ᵥ ((eucl z)⁻¹ • (V.J.transpose *ᵥ z)) = (eucl z)⁻¹ • z := by
    rw [mulVec_smul, mulVec_mulVec, hJJ, one_mulVec]
  refine ⟨(eucl z)⁻¹ • (V.J.transpose *ᵥ z), fun x hx => ?_, ?_, ?_⟩
  · rw [hJ, dotProduct_smul, hz x hx, smul_zero]
  · have h1 : eucl (V.J.transpose *ᵥ z) = eucl z := by
      unfold eucl
      congr 1
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hJJ,
        one_mulVec]
    rw [MixedCase.eucl_smul, h1, abs_of_pos (inv_pos.2 hp), inv_mul_cancel₀ h0]
  · rw [hJ, dotProduct_smul, ← MixedCase.eucl_sq, smul_eq_mul, sq, ← mul_assoc,
      inv_mul_cancel₀ h0, one_mul]

/-- the absolute vector with given absolute coordinates is bounded by them -/
lemma exists_incl_bound : ∃ c : ℝ, 0 < c ∧ ∀ a : Fin V.N → ℝ, c * eucl (V.incl a) ≤ eucl a := by
  set M := LinearMap.toMatrix' V.incl with hM
  refine ⟨(1 + |entrySum M|)⁻¹, by positivity, fun a => ?_⟩
  have h1 : V.incl a = M *ᵥ a := by rw [hM, LinearMap.toMatrix'_mulVec]
  have h2 := RelPrefix58.eucl_mulVec_le M a
  rw [inv_mul_le_iff₀ (by positivity), h1]
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
  linarith [le_abs_self (entrySum M)]

/-- **The field `PairOK.hlow` for the corrected objects is a theorem**: for the increment `gIncN`
and an
image space `C` of allowed maps in the absolute vectors orthogonal to `P = πD`, with `F` the
symplectic
complement of `P`; the constant depends on the linear model `V` only -/
theorem hlow_gIncN : ∃ cP : ℝ, 0 < cP ∧ ∀ {F F' : Matrix (Fin V.dV) (Fin q) ℝ} {gq : ℕ}
    {C : Matrix (Fin V.dV) (Fin gq) ℝ} {U : Submodule ℝ (Fin V.N → ℝ)},
    IsUnit (annL V F F').det →
    (∀ u, (∀ c, V.absP (F *ᵥ c) ⬝ᵥ (V.J *ᵥ u) = 0) → u ∈ U) →
    (∀ a₁, C *ᵥ a₁ = V.incl (V.absP (C *ᵥ a₁)) ∧
      ∀ c, V.absP (F *ᵥ c) ⬝ᵥ V.absP (C *ᵥ a₁) = 0) →
    ∀ (c : Fin q → ℝ) (a₁ : Fin gq → ℝ), ∃ u ∈ U, eucl u ≤ 1 ∧
      cP * eucl (V.incl (V.absP (gIncN V F F' *ᵥ c)) - C *ᵥ a₁) ≤
        V.absP (V.incl (V.absP (gIncN V F F' *ᵥ c)) - C *ᵥ a₁) ⬝ᵥ (V.J *ᵥ u) := by
  obtain ⟨cP, hcP, hb⟩ := exists_incl_bound V
  refine ⟨cP, hcP, fun {F F' gq C U} htr hU hC c a₁ => ?_⟩
  obtain ⟨h1, h2⟩ := hC a₁
  set z := V.absP (gIncN V F F' *ᵥ c) - V.absP (C *ᵥ a₁) with hz
  have h3 : V.incl (V.absP (gIncN V F F' *ᵥ c)) - C *ᵥ a₁ = V.incl z := by
    rw [hz, map_sub, ← h1]
  obtain ⟨u, hu, hu1, hu2⟩ := exists_pairing V
    (U := LinearMap.range (V.absP ∘ₗ F.mulVecLin)) (z := z) (by
      rintro _ ⟨c', rfl⟩
      change V.absP (F *ᵥ c') ⬝ᵥ z = 0
      rw [hz, dotProduct_sub, (gIncN_mem V htr c).1 c', h2 c', sub_zero])
  refine ⟨u, hU u fun c => hu _ ⟨c, rfl⟩, hu1, ?_⟩
  rw [h3, VModel.absP_incl]
  exact (hb z).trans hu2

/-- **The allowed direction** (tex 3320–3321: "with image in `G^⊥/P`"): `J l` pairs with every `v`
as the
covector `l` does, and is orthogonal to `P` when `P` is the symplectic complement of a plane that
contains `l` -/
theorem pairing_ln (l v : Fin V.N → ℝ) : (V.J *ᵥ l) ⬝ᵥ (V.J *ᵥ v) = l ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, V.J_orth, one_mulVec]

end New

end Sat10Len
end RationalBilliards
