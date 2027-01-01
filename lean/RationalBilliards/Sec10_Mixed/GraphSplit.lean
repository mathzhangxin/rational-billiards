/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.EnlargedFrames

/-!
# The graph `H + Δ` along `𝒩_a ⊕ Q'`

"Then `𝒩_a ⊕ Q'` is complementary to `D̃` … Two labels in the same cells give a graph from the
first enlarged plane to the second of the form `h₀ = H + Δ : D̃ → 𝒩_a ⊕ Q'`" (tex 4164–4185).
`gInc` is the increment of one frame over another along a complement; its part `gH` takes values in
`𝒩_a` and `gD` in `Q'` (`gH_mem`, `gD_mem`).
-/

open Matrix Set
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat9Mix

open StageMixedV7 StageMixedV6 LabelMeas

section Split

variable {d : ℕ} {ι ν ζ k : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  [Fintype ζ] [DecidableEq ζ] [Fintype k] [DecidableEq k]

omit [DecidableEq ι] in
/-- the span of the columns, in the Euclidean model -/
def colS (M : Matrix (Fin d) ι ℝ) : Submodule ℝ (En d) :=
  Submodule.span ℝ (Set.range fun k => (WithLp.toLp 2 (fun i => M i k) : En d))

omit [DecidableEq ι] in
lemma mem_colS {M : Matrix (Fin d) ι ℝ} {v : En d} :
    v ∈ colS M ↔ ∃ c, v = WithLp.toLp 2 (M *ᵥ c) := by
  rw [colS, Submodule.mem_span_range_iff_exists_fun]
  have h : ∀ c : ι → ℝ, ∑ i, c i • (WithLp.toLp 2 (fun r => M r i) : En d) =
      WithLp.toLp 2 (M *ᵥ c) := fun c => by
    ext r
    simp [Finset.sum_apply, mulVec, dotProduct, mul_comm]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, by rw [← hc, h]⟩
  · rintro ⟨c, hc⟩; exact ⟨c, by rw [hc, h]⟩

omit [DecidableEq ι] in
lemma toLp_mem_colS (M : Matrix (Fin d) ι ℝ) (c : ι → ℝ) :
    (WithLp.toLp 2 (M *ᵥ c) : En d) ∈ colS M := mem_colS.2 ⟨c, rfl⟩

/-- the Gram matrix of independent columns is invertible -/
lemma gram_unit {M : Matrix (Fin d) ι ℝ} (h : Function.Injective M.mulVec) :
    IsUnit (M.transpose * M).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (M.transpose * M))).2 fun c hc => ?_
  have h1 : (M.transpose * M) *ᵥ c = 0 := hc
  have h2 : (M *ᵥ c) ⬝ᵥ (M *ᵥ c) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h1,
      zero_dotProduct]
  have h3 := dotProduct_self_eq_zero.1 h2
  exact h (by rw [h3, Matrix.mulVec_zero])

lemma projM_frame {M : Matrix (Fin d) ι ℝ} (h : IsUnit (M.transpose * M).det) (c : ι → ℝ) :
    projM M *ᵥ (M *ᵥ c) = M *ᵥ c := by
  rw [projM, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ h, Matrix.mul_one]

lemma transpose_sub_projM {M : Matrix (Fin d) ι ℝ} (h : IsUnit (M.transpose * M).det)
    (v : Fin d → ℝ) : M.transpose *ᵥ ((1 - projM M) *ᵥ v) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, projM, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.one_mul, sub_self]

lemma projM_mem (M : Matrix (Fin d) ι ℝ) (v : Fin d → ℝ) :
    (WithLp.toLp 2 (projM M *ᵥ v) : En d) ∈ colS M :=
  mem_colS.2 ⟨((M.transpose * M)⁻¹ * M.transpose) *ᵥ v, by rw [Matrix.mulVec_mulVec]; rfl⟩

omit [DecidableEq ι] [DecidableEq ν] in
/-- a vector orthogonal to two planes that span the space is zero -/
lemma eq_zero_of_perp {M : Matrix (Fin d) ι ℝ} {C : Matrix (Fin d) ν ℝ}
    (hs : colS M ⊔ colS C = ⊤) {u : Fin d → ℝ} (h1 : M.transpose *ᵥ u = 0)
    (h2 : C.transpose *ᵥ u = 0) : u = 0 := by
  have h3 : (WithLp.toLp 2 u : En d) ∈ colS M ⊔ colS C := by rw [hs]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h3
  obtain ⟨c, rfl⟩ := mem_colS.1 ha
  obtain ⟨c', rfl⟩ := mem_colS.1 hb
  have h4 : M *ᵥ c + C *ᵥ c' = u := congrArg WithLp.ofLp hab
  refine dotProduct_self_eq_zero.1 ?_
  nth_rewrite 2 [← h4]
  rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, h1, h2]
  simp

/-- the matrix `Fᵀ(1 - Π_C)`: it kills `colS C` -/
noncomputable def annM (F : Matrix (Fin d) k ℝ) (C : Matrix (Fin d) ι ℝ) :
    Matrix k (Fin d) ℝ := F.transpose * (1 - projM C)

/-- **The graph increment along `colS C`** (tex 4169–4185): `F' (A F')⁻¹ (A F) - F`, `A = annM F C` -/
noncomputable def gInc (F F' : Matrix (Fin d) k ℝ) (C : Matrix (Fin d) ι ℝ) :
    Matrix (Fin d) k ℝ := F' * (annM F C * F')⁻¹ * (annM F C * F) - F

lemma annM_unit {F F' : Matrix (Fin d) k ℝ} {C : Matrix (Fin d) ι ℝ}
    (hC : Function.Injective C.mulVec) (hF' : Function.Injective F'.mulVec)
    (hs : colS F ⊔ colS C = ⊤) (hd : Disjoint (colS F') (colS C)) :
    IsUnit (annM F C * F').det := by
  have hCu := gram_unit hC
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (annM F C * F'))).2 fun c hc => ?_
  have h1 : (annM F C * F') *ᵥ c = 0 := hc
  rw [annM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
  have h2 := eq_zero_of_perp hs h1 (transpose_sub_projM hCu _)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h2
  have h3 : (WithLp.toLp 2 (F' *ᵥ c) : En d) ∈ colS C := by
    rw [h2]; exact projM_mem C _
  have h4 := (Submodule.disjoint_def.1 hd) _ (toLp_mem_colS F' c) h3
  have h5 : F' *ᵥ c = 0 := congrArg WithLp.ofLp h4
  exact hF' (by rw [h5, Matrix.mulVec_zero])

/-- **the increment takes values in the complement** -/
theorem gInc_mem {F F' : Matrix (Fin d) k ℝ} {C : Matrix (Fin d) ι ℝ}
    (hC : Function.Injective C.mulVec) (hF' : Function.Injective F'.mulVec)
    (hs : colS F ⊔ colS C = ⊤) (hd : Disjoint (colS F') (colS C)) (c : k → ℝ) :
    (WithLp.toLp 2 (gInc F F' C *ᵥ c) : En d) ∈ colS C := by
  have hu := annM_unit hC hF' hs hd
  have h1 : annM F C *ᵥ (gInc F F' C *ᵥ c) = 0 := by
    have e : annM F C * (F' * (annM F C * F')⁻¹ * (annM F C * F)) = annM F C * F := by
      rw [Matrix.mul_assoc F', ← Matrix.mul_assoc (annM F C) F', ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [gInc, Matrix.mulVec_mulVec, Matrix.mul_sub, e, sub_self, Matrix.zero_mulVec]
  rw [annM, ← Matrix.mulVec_mulVec] at h1
  have h2 := eq_zero_of_perp hs h1 (transpose_sub_projM (gram_unit hC) _)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h2
  rw [h2]
  exact projM_mem C _

/-- **the projection of `𝒩_a ⊕ Q'` onto `Q'`** (`N, Z` frames of `𝒩_a`, `Q'`) -/
noncomputable def qPart (N : Matrix (Fin d) ν ℝ) (Z : Matrix (Fin d) ζ ℝ) :
    Matrix (Fin d) (Fin d) ℝ := Z * ((annM Z N * Z)⁻¹ * annM Z N)

omit [DecidableEq ζ] [DecidableEq ν] in
lemma inj_left {N : Matrix (Fin d) ν ℝ} {Z : Matrix (Fin d) ζ ℝ}
    (h : Function.Injective (Matrix.fromCols N Z).mulVec) : Function.Injective N.mulVec := by
  intro a b hab
  have h1 := @h (Sum.elim a 0) (Sum.elim b 0) (by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, hab])
  funext i
  exact congrFun h1 (Sum.inl i)

omit [DecidableEq ζ] [DecidableEq ν] in
lemma inj_right {N : Matrix (Fin d) ν ℝ} {Z : Matrix (Fin d) ζ ℝ}
    (h : Function.Injective (Matrix.fromCols N Z).mulVec) : Function.Injective Z.mulVec := by
  intro a b hab
  have h1 := @h (Sum.elim 0 a) (Sum.elim 0 b) (by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, hab])
  funext i
  exact congrFun h1 (Sum.inr i)

lemma annM_ZN_unit {N : Matrix (Fin d) ν ℝ} {Z : Matrix (Fin d) ζ ℝ}
    (h : Function.Injective (Matrix.fromCols N Z).mulVec) : IsUnit (annM Z N * Z).det := by
  have hNu := gram_unit (inj_left h)
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (annM Z N * Z))).2 fun c hc => ?_
  have h1 : (annM Z N * Z) *ᵥ c = 0 := hc
  rw [annM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
  set u := (1 - projM N) *ᵥ (Z *ᵥ c) with hu
  have h2 : N.transpose *ᵥ u = 0 := transpose_sub_projM hNu _
  obtain ⟨a, ha⟩ := mem_colS.1 (projM_mem N (Z *ᵥ c))
  have ha' : projM N *ᵥ (Z *ᵥ c) = N *ᵥ a := congrArg WithLp.ofLp ha
  have h3 : u = Z *ᵥ c - N *ᵥ a := by rw [hu, Matrix.sub_mulVec, Matrix.one_mulVec, ha']
  have h4 : u = 0 := by
    refine dotProduct_self_eq_zero.1 ?_
    nth_rewrite 2 [h3]
    rw [dotProduct_sub, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, h1, h2]
    simp
  have h5 := @h (Sum.elim (-a) c) 0 (by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, Matrix.mulVec_neg, neg_add_eq_sub,
      ← h3, h4])
  funext i
  exact congrFun h5 (Sum.inr i)

/-- `qPart` is the identity on `Q'` -/
lemma qPart_frame {N : Matrix (Fin d) ν ℝ} {Z : Matrix (Fin d) ζ ℝ}
    (h : Function.Injective (Matrix.fromCols N Z).mulVec) (c : ζ → ℝ) :
    qPart N Z *ᵥ (Z *ᵥ c) = Z *ᵥ c := by
  rw [qPart, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (annM_ZN_unit h), Matrix.mul_one]

/-- `qPart` kills `𝒩_a` -/
lemma qPart_compl {N : Matrix (Fin d) ν ℝ} {Z : Matrix (Fin d) ζ ℝ}
    (h : Function.Injective (Matrix.fromCols N Z).mulVec) (c : ν → ℝ) :
    qPart N Z *ᵥ (N *ᵥ c) = 0 := by
  have h1 : annM Z N *ᵥ (N *ᵥ c) = 0 := by
    rw [annM, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      projM_frame (gram_unit (inj_left h)), sub_self, Matrix.mulVec_zero]
  rw [qPart, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
  simp

/-- `qPart` takes values in `Q'` (no condition) -/
lemma qPart_mem (N : Matrix (Fin d) ν ℝ) (Z : Matrix (Fin d) ζ ℝ) (v : Fin d → ℝ) :
    (WithLp.toLp 2 (qPart N Z *ᵥ v) : En d) ∈ colS Z :=
  mem_colS.2 ⟨((annM Z N * Z)⁻¹ * annM Z N) *ᵥ v, by rw [Matrix.mulVec_mulVec]; rfl⟩

/-- the part `H` of the graph (into `𝒩_a`), in the frame `F` -/
noncomputable def gH (F F' : Matrix (Fin d) k ℝ) (N : Matrix (Fin d) ν ℝ)
    (Z : Matrix (Fin d) ζ ℝ) : Matrix (Fin d) k ℝ :=
  (1 - qPart N Z) * gInc F F' (Matrix.fromCols N Z)

/-- the part `Δ` of the graph (into `Q'`), in the frame `F` -/
noncomputable def gD (F F' : Matrix (Fin d) k ℝ) (N : Matrix (Fin d) ν ℝ)
    (Z : Matrix (Fin d) ζ ℝ) : Matrix (Fin d) k ℝ :=
  qPart N Z * gInc F F' (Matrix.fromCols N Z)

lemma gH_add_gD (F F' : Matrix (Fin d) k ℝ) (N : Matrix (Fin d) ν ℝ) (Z : Matrix (Fin d) ζ ℝ) :
    gH F F' N Z + gD F F' N Z = gInc F F' (Matrix.fromCols N Z) := by
  rw [gH, gD, ← Matrix.add_mul, sub_add_cancel, Matrix.one_mul]

/-- **`Δ` takes values in `Q'`** (no condition) -/
theorem gD_mem (F F' : Matrix (Fin d) k ℝ) (N : Matrix (Fin d) ν ℝ) (Z : Matrix (Fin d) ζ ℝ)
    (c : k → ℝ) : (WithLp.toLp 2 (gD F F' N Z *ᵥ c) : En d) ∈ colS Z := by
  rw [gD, ← Matrix.mulVec_mulVec]
  exact qPart_mem N Z _

/-- **`H` takes values in `𝒩_a`** -/
theorem gH_mem {F F' : Matrix (Fin d) k ℝ} {N : Matrix (Fin d) ν ℝ} {Z : Matrix (Fin d) ζ ℝ}
    (hC : Function.Injective (Matrix.fromCols N Z).mulVec) (hF' : Function.Injective F'.mulVec)
    (hs : colS F ⊔ colS (Matrix.fromCols N Z) = ⊤)
    (hd : Disjoint (colS F') (colS (Matrix.fromCols N Z))) (c : k → ℝ) :
    (WithLp.toLp 2 (gH F F' N Z *ᵥ c) : En d) ∈ colS N := by
  obtain ⟨b, hb⟩ := mem_colS.1 (gInc_mem hC hF' hs hd c)
  have hb' : gInc F F' (Matrix.fromCols N Z) *ᵥ c = N *ᵥ (b ∘ Sum.inl) + Z *ᵥ (b ∘ Sum.inr) := by
    rw [← Matrix.fromCols_mulVec_sumElim, Sum.elim_comp_inl_inr]
    exact congrArg WithLp.ofLp hb
  refine mem_colS.2 ⟨b ∘ Sum.inl, ?_⟩
  rw [gH, ← Matrix.mulVec_mulVec, hb', Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    qPart_compl hC, qPart_frame hC]
  simp

omit [DecidableEq ν] [DecidableEq ζ] in
/-- `colS (N | Z) = colS N ⊔ colS Z` -/
lemma colS_fromCols (N : Matrix (Fin d) ν ℝ) (Z : Matrix (Fin d) ζ ℝ) :
    colS (Matrix.fromCols N Z) = colS N ⊔ colS Z := by
  apply le_antisymm
  · intro v hv
    obtain ⟨b, rfl⟩ := mem_colS.1 hv
    rw [← Sum.elim_comp_inl_inr b, Matrix.fromCols_mulVec_sumElim, WithLp.toLp_add]
    exact Submodule.add_mem_sup (toLp_mem_colS _ _) (toLp_mem_colS _ _)
  · refine sup_le (fun v hv => ?_) (fun v hv => ?_)
    · obtain ⟨b, rfl⟩ := mem_colS.1 hv
      exact mem_colS.2 ⟨Sum.elim b 0, by rw [Matrix.fromCols_mulVec_sumElim]; simp⟩
    · obtain ⟨b, rfl⟩ := mem_colS.1 hv
      exact mem_colS.2 ⟨Sum.elim 0 b, by rw [Matrix.fromCols_mulVec_sumElim]; simp⟩

omit [DecidableEq ν] [DecidableEq ζ] in
/-- the columns of `(F | Z)` are independent if those of `F` and `Z` are and the planes meet in zero -/
lemma inj_fromCols {F : Matrix (Fin d) ν ℝ} {Z : Matrix (Fin d) ζ ℝ}
    (h1 : Function.Injective F.mulVec) (h2 : Function.Injective Z.mulVec)
    (hd : Disjoint (colS F) (colS Z)) :
    Function.Injective (Matrix.fromCols F Z).mulVec := by
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (Matrix.fromCols F Z))).2 fun b hb => ?_
  have h3 : F *ᵥ (b ∘ Sum.inl) + Z *ᵥ (b ∘ Sum.inr) = 0 := by
    rw [← Matrix.fromCols_mulVec_sumElim, Sum.elim_comp_inl_inr]; exact hb
  have h4 : F *ᵥ (b ∘ Sum.inl) = Z *ᵥ (-(b ∘ Sum.inr)) := by
    rw [Matrix.mulVec_neg]; exact eq_neg_of_add_eq_zero_left h3
  have h5 := (Submodule.disjoint_def.1 hd) _ (toLp_mem_colS F (b ∘ Sum.inl))
    (by rw [h4]; exact toLp_mem_colS Z _)
  have h6 : F *ᵥ (b ∘ Sum.inl) = 0 := congrArg WithLp.ofLp h5
  have h7 : Z *ᵥ (b ∘ Sum.inr) = 0 := by rwa [h6, zero_add] at h3
  have h8 := h1 (h6.trans (Matrix.mulVec_zero F).symm)
  have h9 := h2 (h7.trans (Matrix.mulVec_zero Z).symm)
  funext i
  cases i with
  | inl i => exact congrFun h8 i
  | inr i => exact congrFun h9 i

end Split

end Sat9Mix
end RationalBilliards
