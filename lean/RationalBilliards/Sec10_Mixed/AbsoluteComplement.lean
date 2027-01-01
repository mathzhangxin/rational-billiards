/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PartnerBorelFunction
import RationalBilliards.Sec09_Counting.IncrementsOfMessageCode
import RationalBilliards.Sec10_Mixed.TerminalAngle

/-!
# The complement `𝒩_a ⊕ Q'` of the enlarged plane

At late visits `|α| → 0`, so the enlarged plane `D̃` comes close to `z₀ ∈ K`. The complement
`N = 𝒩_a ⊕ Q'` (tex 4157) is still transversal to it: the graph of the partner's plane splits
according to the two meshes (`hN_split`, `graphOp_N`, tex 4170–4186), and `SupplyN` is the partner
equation at a pair of labels with this complement.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat16Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat10Rel Sat14Com Sat15Com Sat15Disc
open RelPrefix58 StageIncV3
open Thm18.Cover Thm18.Cover.FlatBundle

section LinN

variable {n q k : ℕ}

/-- the left inverse of the frame `[F, Z]` -/
noncomputable def linv (F : Matrix (Fin n) (Fin q) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin q ⊕ Fin k) (Fin n) ℝ :=
  ((Matrix.fromCols F Z).transpose * Matrix.fromCols F Z)⁻¹ * (Matrix.fromCols F Z).transpose

/-- the coefficients of the projection to `range F` along `N ⊃ range Z` -/
noncomputable def coN (F : Matrix (Fin n) (Fin q) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin q) (Fin n) ℝ := (linv F Z).submatrix Sum.inl id

/-- the graph operator of `range F'` over `range F` along `N` -/
noncomputable def hN (F F' : Matrix (Fin n) (Fin q) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (F' * (coN F Z * F')⁻¹ - F) * coN F Z

/-- the complement `N` -/
noncomputable def nN (F : Matrix (Fin n) (Fin q) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) :
    Submodule ℝ (Fin n → ℝ) := LinearMap.ker (coN F Z).mulVecLin

variable {F F' : Matrix (Fin n) (Fin q) ℝ} {Z : Matrix (Fin n) (Fin k) ℝ}

lemma linv_mul (h : Function.Injective (Matrix.fromCols F Z).mulVec) :
    linv F Z * Matrix.fromCols F Z = 1 := by
  rw [linv, Matrix.mul_assoc]
  refine Matrix.nonsing_inv_mul _ ?_
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
  have h1 : ((Matrix.fromCols F Z).transpose * Matrix.fromCols F Z) *ᵥ c = 0 := hc
  have h2 : (Matrix.fromCols F Z *ᵥ c) ⬝ᵥ (Matrix.fromCols F Z *ᵥ c) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h1, zero_dotProduct]
  exact h (by rw [dotProduct_self_eq_zero.1 h2, mulVec_zero])

lemma coN_mulVec (v : Fin n → ℝ) : coN F Z *ᵥ v = fun i => (linv F Z *ᵥ v) (Sum.inl i) := rfl

lemma coN_frame (h : Function.Injective (Matrix.fromCols F Z).mulVec) (c : Fin q → ℝ) :
    coN F Z *ᵥ (F *ᵥ c) = c := by
  have h1 : Matrix.fromCols F Z *ᵥ Sum.elim c 0 = F *ᵥ c := by
    rw [Matrix.fromCols_mulVec]; simp
  funext i
  rw [coN_mulVec, ← h1, mulVec_mulVec, linv_mul h, one_mulVec]; rfl

lemma coN_rel (h : Function.Injective (Matrix.fromCols F Z).mulVec) (c : Fin k → ℝ) :
    coN F Z *ᵥ (Z *ᵥ c) = 0 := by
  have h1 : Matrix.fromCols F Z *ᵥ Sum.elim 0 c = Z *ᵥ c := by
    rw [Matrix.fromCols_mulVec]; simp
  funext i
  rw [coN_mulVec, ← h1, mulVec_mulVec, linv_mul h, one_mulVec]; rfl

/-- the orthogonal projection to `range F ⊕ range Z` -/
lemma proj_split (v : Fin n → ℝ) :
    Matrix.fromCols F Z *ᵥ (linv F Z *ᵥ v) =
      F *ᵥ (coN F Z *ᵥ v) + Z *ᵥ fun i => (linv F Z *ᵥ v) (Sum.inr i) := by
  rw [Matrix.fromCols_mulVec]; rfl

lemma proj_orth (h : Function.Injective (Matrix.fromCols F Z).mulVec) (v : Fin n → ℝ)
    (c : Fin q ⊕ Fin k → ℝ) :
    (v - Matrix.fromCols F Z *ᵥ (linv F Z *ᵥ v)) ⬝ᵥ (Matrix.fromCols F Z *ᵥ c) = 0 := by
  have h1 : (Matrix.fromCols F Z).transpose *ᵥ (Matrix.fromCols F Z *ᵥ (linv F Z *ᵥ v)) =
      (Matrix.fromCols F Z).transpose *ᵥ v := by
    have h2 : IsUnit ((Matrix.fromCols F Z).transpose * Matrix.fromCols F Z).det := by
      by_contra hn
      have h3 := linv_mul h
      rw [linv, Matrix.nonsing_inv_apply_not_isUnit _ hn, Matrix.zero_mul, Matrix.zero_mul] at h3
      have h4 : ∀ c : Fin q ⊕ Fin k → ℝ, c = 0 := fun c => by
        have := congrArg (· *ᵥ c) h3
        simpa using this.symm
      refine hn ?_
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
      exact fun a b _ => (h4 a).trans (h4 b).symm
    rw [mulVec_mulVec, linv, mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2,
      Matrix.one_mul]
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, h1, sub_self, zero_dotProduct]

lemma eucl_proj_le (h : Function.Injective (Matrix.fromCols F Z).mulVec) (v : Fin n → ℝ) :
    eucl (Matrix.fromCols F Z *ᵥ (linv F Z *ᵥ v)) ≤ eucl v := by
  have h1 := proj_orth h v (linv F Z *ᵥ v)
  have h2 := eucl_le_of_perp (u := Matrix.fromCols F Z *ᵥ (linv F Z *ᵥ v))
    (w := v - Matrix.fromCols F Z *ᵥ (linv F Z *ᵥ v)) (by rw [dotProduct_comm]; exact h1)
  rwa [add_sub_cancel] at h2

/-- the distance to `range F ⊕ range Z` -/
lemma eucl_sub_proj (h : Function.Injective (Matrix.fromCols F Z).mulVec) (v : Fin n → ℝ) :
    eucl (v - Matrix.fromCols F Z *ᵥ (linv F Z *ᵥ v)) ≤
      distTo (LinearMap.range F.mulVecLin ⊔ LinearMap.range Z.mulVecLin) v := by
  refine le_distTo fun e he => ?_
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 he
  have h1 := proj_orth h v (linv F Z *ᵥ v - Sum.elim a b)
  have h2 := eucl_le_of_perp h1
  refine h2.trans (le_of_eq ?_)
  congr 1
  rw [mulVec_sub, Matrix.fromCols_mulVec _ _ (Sum.elim a b)]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVecLin_apply]
  abel

section Bd

variable {Cs δ₁ δ₂ : ℝ}

/-- the distance function is attained up to a factor -/
lemma le_of_distTo {n : ℕ} {E : Submodule ℝ (Fin n → ℝ)} {v : Fin n → ℝ} {a b : ℝ}
    (h : ∀ e ∈ E, a ≤ eucl (v - e)) (hb : distTo E v ≤ b) : a ≤ b := (le_distTo h).trans hb

/-- the part in `N` of a vector of the nearby plane -/
lemma part_N (h : Function.Injective (Matrix.fromCols F Z).mulVec) (hCs : 0 ≤ Cs)
    (hs : ∀ e ∈ LinearMap.range F.mulVecLin, ∀ w ∈ LinearMap.range Z.mulVecLin,
      eucl w ≤ Cs * eucl (e + w)) {u : Fin n → ℝ}
    (h1 : distTo (LinearMap.range F.mulVecLin ⊔ LinearMap.range Z.mulVecLin) u ≤ δ₁ * eucl u)
    (h2 : distTo (LinearMap.range F.mulVecLin) u ≤ δ₂ * eucl u) :
    eucl (u - Matrix.fromCols F Z *ᵥ (linv F Z *ᵥ u)) ≤ δ₁ * eucl u ∧
      eucl (Z *ᵥ fun i => (linv F Z *ᵥ u) (Sum.inr i)) ≤ Cs * (δ₂ * eucl u) := by
  refine ⟨(eucl_sub_proj h u).trans h1, ?_⟩
  rcases hCs.eq_or_lt with h0 | h0
  · subst h0
    have := hs 0 (Submodule.zero_mem _) _ ⟨fun i => (linv F Z *ᵥ u) (Sum.inr i), rfl⟩
    simpa using this
  rw [← div_le_iff₀' h0]
  refine le_of_distTo (E := LinearMap.range F.mulVecLin) ?_ h2
  rintro _ ⟨a, rfl⟩
  rw [div_le_iff₀' h0]
  have e1 : Matrix.fromCols F Z *ᵥ (linv F Z *ᵥ (u - F *ᵥ a)) =
      F *ᵥ (coN F Z *ᵥ u - a) + Z *ᵥ fun i => (linv F Z *ᵥ u) (Sum.inr i) := by
    have h3 : Matrix.fromCols F Z *ᵥ Sum.elim a 0 = F *ᵥ a := by
      rw [Matrix.fromCols_mulVec]; simp
    rw [mulVec_sub, mulVec_sub, proj_split, ← h3, mulVec_mulVec _ (linv F Z), linv_mul h,
      one_mulVec, h3, mulVec_sub]
    abel
  refine (hs _ ⟨coN F Z *ᵥ u - a, rfl⟩ _ ⟨_, rfl⟩).trans (mul_le_mul_of_nonneg_left ?_ hCs)
  rw [mulVecLin_apply, mulVecLin_apply, ← e1]
  exact eucl_proj_le h _

/-- the planes are transverse to `N` -/
lemma isUnit_coN (h : Function.Injective (Matrix.fromCols F Z).mulVec)
    (hF' : Function.Injective F'.mulVec) (hCs : 0 ≤ Cs)
    (hs : ∀ e ∈ LinearMap.range F.mulVecLin, ∀ w ∈ LinearMap.range Z.mulVecLin,
      eucl w ≤ Cs * eucl (e + w))
    (h1 : ∀ c, distTo (LinearMap.range F.mulVecLin ⊔ LinearMap.range Z.mulVecLin) (F' *ᵥ c) ≤
      δ₁ * eucl (F' *ᵥ c))
    (h2 : ∀ c, distTo (LinearMap.range F.mulVecLin) (F' *ᵥ c) ≤ δ₂ * eucl (F' *ᵥ c))
    (hδ : δ₁ + Cs * δ₂ ≤ 1 / 2) : IsUnit (coN F Z * F').det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
  have h0 : coN F Z *ᵥ (F' *ᵥ c) = 0 := by rw [mulVec_mulVec]; exact hc
  obtain ⟨p1, p2⟩ := part_N h hCs hs (h1 c) (h2 c)
  have e := proj_split (F := F) (Z := Z) (F' *ᵥ c)
  rw [h0, mulVec_zero, zero_add] at e
  have h3 : eucl (F' *ᵥ c) ≤ δ₁ * eucl (F' *ᵥ c) + Cs * (δ₂ * eucl (F' *ᵥ c)) := by
    calc eucl (F' *ᵥ c) = eucl ((F' *ᵥ c - Matrix.fromCols F Z *ᵥ (linv F Z *ᵥ (F' *ᵥ c))) +
          Z *ᵥ fun i => (linv F Z *ᵥ (F' *ᵥ c)) (Sum.inr i)) := by rw [e, sub_add_cancel]
      _ ≤ _ := (eucl_add_le _ _).trans (add_le_add p1 p2)
  have h4 := eucl_nonneg (F' *ᵥ c)
  have h5 : eucl (F' *ᵥ c) = 0 := by nlinarith
  have h6 : F' *ᵥ c = 0 := by
    by_contra hn
    rw [eucl_eq_norm] at h5
    exact hn (by simpa using congrArg WithLp.ofLp (norm_eq_zero.1 h5))
  exact hF' (by rw [h6, mulVec_zero])

/-- **the graph over the enlarged plane from the two meshes** (tex 4170–4186, eq:h0mixed) -/
theorem hN_split (h : Function.Injective (Matrix.fromCols F Z).mulVec)
    (hF' : Function.Injective F'.mulVec) (hCs : 0 ≤ Cs)
    (hs : ∀ e ∈ LinearMap.range F.mulVecLin, ∀ w ∈ LinearMap.range Z.mulVecLin,
      eucl w ≤ Cs * eucl (e + w)) (hδ1 : 0 ≤ δ₁) (hδ2 : 0 ≤ δ₂)
    (h1 : ∀ c, distTo (LinearMap.range F.mulVecLin ⊔ LinearMap.range Z.mulVecLin) (F' *ᵥ c) ≤
      δ₁ * eucl (F' *ᵥ c))
    (h2 : ∀ c, distTo (LinearMap.range F.mulVecLin) (F' *ᵥ c) ≤ δ₂ * eucl (F' *ᵥ c))
    (hδ : δ₁ + Cs * δ₂ ≤ 1 / 2) :
    ∃ H Δ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), (∀ v, hN F F' Z *ᵥ v = H v + Δ v) ∧
      (∀ v, ‖H v‖ ≤ 2 * (1 + Cs) * (n + 1) * δ₁ * ‖v‖) ∧
      (∀ v, Δ v ∈ LinearMap.range Z.mulVecLin) ∧
      ∀ v, ‖Δ v‖ ≤ 2 * (1 + Cs) * (n + 1) * Cs * δ₂ * ‖v‖ := by
  have hA := isUnit_coN h hF' hCs hs h1 h2 hδ
  set A := coN F Z * F' with hAd
  -- the point of the nearby plane over `v`
  let U : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (F' * (A⁻¹ * coN F Z)).mulVecLin
  have hU : ∀ v, U v = F' *ᵥ (A⁻¹ *ᵥ (coN F Z *ᵥ v)) := fun v => by
    show (F' * (A⁻¹ * coN F Z)) *ᵥ v = _
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hcU : ∀ v, coN F Z *ᵥ U v = coN F Z *ᵥ v := fun v => by
    rw [hU, mulVec_mulVec, ← hAd, mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, one_mulVec]
  have hh : ∀ v, hN F F' Z *ᵥ v = U v - F *ᵥ (coN F Z *ᵥ v) := fun v => by
    rw [hN, ← mulVec_mulVec, sub_mulVec, ← mulVec_mulVec, hU]
  let Pr : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Matrix.fromCols F Z * linv F Z).mulVecLin
  have hPr : ∀ v, Pr v = Matrix.fromCols F Z *ᵥ (linv F Z *ᵥ v) := fun v => by
    show (Matrix.fromCols F Z * linv F Z) *ᵥ v = _
    rw [mulVec_mulVec]
  let H : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := U - Pr ∘ₗ U
  let Δ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (hN F F' Z).mulVecLin - H
  have hH : ∀ v, H v = U v - Matrix.fromCols F Z *ᵥ (linv F Z *ᵥ U v) := fun v => by
    show U v - Pr (U v) = _
    rw [hPr]
  have hΔ : ∀ v, Δ v = Z *ᵥ fun i => (linv F Z *ᵥ U v) (Sum.inr i) := fun v => by
    show hN F F' Z *ᵥ v - H v = _
    rw [hh, hH, proj_split, hcU]
    abel
  have hb := fun v => part_N h hCs hs (h1 (A⁻¹ *ᵥ (coN F Z *ᵥ v))) (h2 (A⁻¹ *ᵥ (coN F Z *ᵥ v)))
  have hF1 : ∀ v, eucl (F *ᵥ (coN F Z *ᵥ v)) ≤ (1 + Cs) * eucl v := fun v => by
    have a1 := eucl_proj_le h v
    rw [proj_split] at a1
    have a2 := hs _ ⟨coN F Z *ᵥ v, rfl⟩ _ ⟨fun i => (linv F Z *ᵥ v) (Sum.inr i), rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply] at a2
    set e := F *ᵥ (coN F Z *ᵥ v)
    set w := Z *ᵥ fun i => (linv F Z *ᵥ v) (Sum.inr i)
    have a3 : eucl e ≤ eucl (e + w) + eucl w := by
      have := eucl_sub_le (e + w) w
      rwa [add_sub_cancel_right] at this
    have a4 := mul_le_mul_of_nonneg_left a1 hCs
    linarith
  have hUb : ∀ v, eucl (U v) ≤ 2 * ((1 + Cs) * eucl v) := fun v => by
    obtain ⟨p1, p2⟩ := hb v
    rw [← hU] at p1 p2
    have e : U v = F *ᵥ (coN F Z *ᵥ v) + (H v + Δ v) := by
      have : Δ v = hN F F' Z *ᵥ v - H v := rfl
      rw [this, hh]; abel
    rw [← hH] at p1; rw [← hΔ] at p2
    have a1 : eucl (U v) ≤ eucl (F *ᵥ (coN F Z *ᵥ v)) + (eucl (H v) + eucl (Δ v)) := by
      conv_lhs => rw [e]
      exact (eucl_add_le _ _).trans (add_le_add le_rfl (eucl_add_le _ _))
    have a2 := hF1 v
    have a3 := eucl_nonneg (U v)
    nlinarith
  refine ⟨H, Δ, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · show _ = H v + (hN F F' Z *ᵥ v - H v); abel
  · obtain ⟨p1, -⟩ := hb v
    rw [← hU, ← hH] at p1
    refine (StageTestsV4.norm_le_eucl _).trans (p1.trans ?_)
    calc _ ≤ δ₁ * (2 * ((1 + Cs) * ((n + 1) * ‖v‖))) := by
          have := hUb v; have := euclLeNorm v
          gcongr
          exact (hUb v).trans (by gcongr)
      _ = _ := by ring
  · rw [hΔ]; exact ⟨_, rfl⟩
  · obtain ⟨-, p2⟩ := hb v
    rw [← hU, ← hΔ] at p2
    refine (StageTestsV4.norm_le_eucl _).trans (p2.trans ?_)
    calc _ ≤ Cs * (δ₂ * (2 * ((1 + Cs) * ((n + 1) * ‖v‖)))) := by
          have := euclLeNorm v
          gcongr
          exact (hUb v).trans (by gcongr)
      _ = _ := by ring

end Bd

end LinN

section RelZ

variable {V : VModel} {q k : ℕ}

/-- the frame of `Q'` moved along `S` into `K ⊖ S` -/
noncomputable def relZ (V : VModel) (F : Matrix (Fin V.dV) (Fin q) ℝ)
    (Z : Matrix (Fin V.dV) (Fin k) ℝ) : Matrix (Fin V.dV) (Fin k) ℝ := Z - F * (coFm V F * Z)

lemma relZ_mulVec (F : Matrix (Fin V.dV) (Fin q) ℝ) (Z : Matrix (Fin V.dV) (Fin k) ℝ)
    (c : Fin k → ℝ) : relZ V F Z *ᵥ c = Z *ᵥ c - F *ᵥ coF F (Z *ᵥ c) := by
  rw [relZ, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, coFm_mulVec]

lemma relZ_spec {F : Matrix (Fin V.dV) (Fin q) ℝ} (hF : Function.Injective F.mulVec)
    {Z : Matrix (Fin V.dV) (Fin k) ℝ} (hZ : LinearMap.range Z.mulVecLin ≤ V.K) (c : Fin k → ℝ) :
    relZ V F Z *ᵥ c ∈ relQ V F ∧ V.absP (F *ᵥ coF F (Z *ᵥ c)) = 0 := by
  rw [relZ_mulVec]
  set z := Z *ᵥ c with hz
  have h0 : V.absP z = 0 := hZ ⟨c, rfl⟩
  have hn := sub_coF_mem hF z
  obtain ⟨p1, p2⟩ := perp_of_annB V hn
  set n := z - F *ᵥ coF F z with hnd
  have e : z = F *ᵥ coF F z + n := by rw [hnd]; abel
  have h1 : V.absP (F *ᵥ coF F z) = -V.absP n := by
    have h0' := h0
    rw [e, map_add] at h0'; exact eq_neg_of_add_eq_zero_left h0'
  have h2 : V.absP n = 0 := by
    have h3 := p1 (coF F z)
    rw [h1, neg_dotProduct, neg_eq_zero] at h3
    exact dotProduct_self_eq_zero.1 h3
  exact ⟨⟨h2, p2⟩, by rw [h1, h2, neg_zero]⟩

/-- the sum with the plane is the same -/
lemma sup_relZ (F : Matrix (Fin V.dV) (Fin q) ℝ) (Z : Matrix (Fin V.dV) (Fin k) ℝ) :
    LinearMap.range F.mulVecLin ⊔ LinearMap.range Z.mulVecLin ≤
      LinearMap.range F.mulVecLin ⊔ LinearMap.range (relZ V F Z).mulVecLin := by
  refine sup_le le_sup_left ?_
  rintro _ ⟨c, rfl⟩
  have e : Z.mulVecLin c = F *ᵥ coF F (Z *ᵥ c) + relZ V F Z *ᵥ c := by
    rw [relZ_mulVec, mulVecLin_apply]; abel
  rw [e]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩

/-- the bound of the direct sum -/
lemma split_relZ {F : Matrix (Fin V.dV) (Fin q) ℝ} (hF : Function.Injective F.mulVec)
    {Z : Matrix (Fin V.dV) (Fin k) ℝ} (hZ : LinearMap.range Z.mulVecLin ≤ V.K) {Cs : ℝ}
    (hs : ∀ e ∈ LinearMap.range F.mulVecLin, ∀ w ∈ LinearMap.range Z.mulVecLin,
      eucl w ≤ Cs * eucl (e + w)) :
    ∀ e ∈ LinearMap.range F.mulVecLin, ∀ w ∈ LinearMap.range (relZ V F Z).mulVecLin,
      eucl w ≤ Sat15Com.cRI V * Sat15Com.cRP V * Cs * eucl (e + w) := by
  rintro e he _ ⟨c, rfl⟩
  obtain ⟨a1, a2⟩ := relZ_spec hF hZ c
  have e1 : relZ V F Z *ᵥ c + F *ᵥ coF F (Z *ᵥ c) = Z *ᵥ c := by rw [relZ_mulVec]; abel
  have h1 := angle_relQ (V := V) (F := F) ⟨coF F (Z *ᵥ c), rfl⟩ a2 a1
  rw [mulVecLin_apply, add_comm, e1] at h1
  have h2 := hs (e - F *ᵥ coF F (Z *ᵥ c)) (Submodule.sub_mem _ he ⟨_, rfl⟩) _ ⟨c, rfl⟩
  have e2 : e - F *ᵥ coF F (Z *ᵥ c) + Z.mulVecLin c = e + (relZ V F Z).mulVecLin c := by
    rw [mulVecLin_apply, mulVecLin_apply, relZ_mulVec]; abel
  rw [e2] at h2
  have h3 := mul_nonneg (Sat15Com.cRI_nonneg V) (Sat15Com.cRP_nonneg V)
  calc _ ≤ Sat15Com.cRI V * Sat15Com.cRP V * eucl (Z *ᵥ c) := h1
    _ ≤ Sat15Com.cRI V * Sat15Com.cRP V * (Cs * eucl (e + (relZ V F Z).mulVecLin c)) :=
        mul_le_mul_of_nonneg_left h2 h3
    _ = _ := by ring

/-- the frame `[F, Z']` is independent, if `Z` is independent modulo the plane -/
lemma inj_relZ {F : Matrix (Fin V.dV) (Fin q) ℝ} {Z : Matrix (Fin V.dV) (Fin k) ℝ}
    (h : Function.Injective (Matrix.fromCols F Z).mulVec) :
    Function.Injective (Matrix.fromCols F (relZ V F Z)).mulVec := by
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
  have h1 : F *ᵥ (c ∘ Sum.inl) + relZ V F Z *ᵥ (c ∘ Sum.inr) = 0 := by
    rw [← Matrix.fromCols_mulVec]; exact hc
  rw [relZ_mulVec] at h1
  have h2 : Matrix.fromCols F Z *ᵥ
      Sum.elim (c ∘ Sum.inl - coF F (Z *ᵥ (c ∘ Sum.inr))) (c ∘ Sum.inr) = 0 := by
    rw [Matrix.fromCols_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_sub]
    rw [← h1]; abel
  have h3 := h (h2.trans (mulVec_zero _).symm)
  have h4 : c ∘ Sum.inr = 0 := by funext i; exact congrFun h3 (Sum.inr i)
  have h5 : c ∘ Sum.inl = 0 := by
    funext i
    have h6 := congrFun h3 (Sum.inl i)
    rw [h4, mulVec_zero, map_zero, sub_zero] at h6
    exact h6
  funext i
  rcases i with i | i
  · exact congrFun h5 i
  · exact congrFun h4 i

end RelZ

section Meas

variable {Ω : Type*} [MeasurableSpace Ω] {V : VModel} {n q k p : ℕ}

/-- the inverse of a Borel matrix is Borel -/
lemma measurable_inv_gen {ι : Type} [Fintype ι] [DecidableEq ι] {M : Ω → Matrix ι ι ℝ}
    (hM : Measurable M) : Measurable fun z => (M z)⁻¹ := by
  have h1 : Measurable fun z => (M z).det :=
    (continuous_id.matrix_det (A := fun N : Matrix ι ι ℝ => N)).measurable.comp hM
  have h2 : Measurable fun z => (M z).adjugate :=
    (continuous_id.matrix_adjugate (A := fun N : Matrix ι ι ℝ => N)).measurable.comp hM
  have e : (fun z => (M z)⁻¹) = fun z => (M z).det⁻¹ • (M z).adjugate := by
    funext z; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  refine Measurable.of_eval_matrix _ fun i j => ?_
  exact h1.inv.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp h2))

lemma measurable_coN {F : Ω → Matrix (Fin n) (Fin q) ℝ} {Z : Ω → Matrix (Fin n) (Fin k) ℝ}
    (hF : Measurable F) (hZ : Measurable Z) : Measurable fun z => coN (F z) (Z z) := by
  have hM : Measurable fun z => Matrix.fromCols (F z) (Z z) := by
    refine Measurable.of_eval_matrix _ fun i c => ?_
    rcases c with c | c
    · exact (measurable_pi_apply c).comp ((measurable_pi_apply i).comp hF)
    · exact (measurable_pi_apply c).comp ((measurable_pi_apply i).comp hZ)
  have hc : ∀ {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {M : Ω → Matrix a b ℝ}
      {N : Ω → Matrix b c ℝ}, Measurable M → Measurable N → Measurable fun z => M z * N z := by
    intro a b c _ _ _ M N h1 h2
    refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ =>
      ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp h1)).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply l).comp h2))
  have ht : Measurable fun z => (Matrix.fromCols (F z) (Z z)).transpose :=
    Measurable.of_eval_matrix _ fun i j =>
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hM)
  have hi : Measurable fun z => ((Matrix.fromCols (F z) (Z z)).transpose *
      Matrix.fromCols (F z) (Z z))⁻¹ := measurable_inv_gen (hc ht hM)
  have h1 : Measurable fun z => linv (F z) (Z z) := hc hi ht
  exact measurable_pi_iff.2 fun i => (measurable_pi_apply (Sum.inl i)).comp h1

lemma measurable_hN {F F' : Ω → Matrix (Fin n) (Fin q) ℝ} {Z : Ω → Matrix (Fin n) (Fin k) ℝ}
    (hF : Measurable F) (hF' : Measurable F') (hZ : Measurable Z) :
    Measurable fun z => hN (F z) (F' z) (Z z) := by
  have h1 := measurable_coN hF hZ
  exact meas_mul ((meas_mul hF' (measurable_matrix_inv (meas_mul h1 hF'))).sub hF) h1

lemma measurable_relZ {F : Ω → Matrix (Fin V.dV) (Fin q) ℝ} {Z : Ω → Matrix (Fin V.dV) (Fin k) ℝ}
    (hF : Measurable F) (hZ : Measurable Z) : Measurable fun z => relZ V (F z) (Z z) :=
  hZ.sub (meas_mul hF (meas_mul (measurable_coFm.comp hF) hZ))

/-- `x + v₀ = (1 - T⁻¹ P_Y T h)⁻¹ x` (tex 3126–3131), for any graph operator `h` -/
noncomputable def vH (V : VModel) {p : ℕ} (T T' : Matrix (Fin V.dV) (Fin V.dV) ℝ)
    (F : Matrix (Fin V.dV) (Fin (p + 1)) ℝ) (h : Matrix (Fin V.dV) (Fin V.dV) ℝ)
    (x y : Fin V.dV → ℝ) : Fin V.dV → ℝ :=
  (1 - T' * (PYB V T F y * (T * h)))⁻¹ *ᵥ x

lemma measurable_vH {T T' : Ω → Matrix (Fin V.dV) (Fin V.dV) ℝ}
    {F : Ω → Matrix (Fin V.dV) (Fin (p + 1)) ℝ} {h : Ω → Matrix (Fin V.dV) (Fin V.dV) ℝ}
    {x y : Ω → Fin V.dV → ℝ} (hT : Measurable T)
    (hT' : Measurable T') (hF : Measurable F) (hh : Measurable h) (hx : Measurable x)
    (hy : Measurable y) :
    Measurable fun z => vH V (T z) (T' z) (F z) (h z) (x z) (y z) :=
  meas_mulVec (measurable_matrix_inv (meas_oneSub (meas_mul hT'
    (meas_mul (measurable_PYB hT hF hy) (meas_mul hT hh))))) hx

end Meas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the corrected partner for the graph operator `h`** (D; tex 3126–3141, 4281–4288), in the cube
coordinate of `a'` -/
noncomputable def PhiH {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) (j : ℕ)
    (h : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ) (a a' : ℕ × P.𝒜) (x : Fin p → ℝ) : Fin p → ℝ :=
  cubeB G.V (labFrame G P a') (labRow G P a')
    (vH G.V (flatHom G (gB G j (P.plaqueEv (a.2, x)))⁻¹) (flatHom G (gB G j (P.plaqueEv (a.2, x))))
      (labFrame G P a) h (rowX P a.2 x) (labRow G P a))

/-- **the partner is one Borel function** of the source, the label of the partner and the graph
operator -/
theorem measurable_PhiH {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) (j : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {h : Ω → Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ}
    {f f' : Ω → ℕ × P.𝒜} {x : Ω → Fin p → ℝ} (hh : Measurable h) (hf : Measurable f)
    (hf' : Measurable f') (hx : Measurable x) :
    Measurable fun z => PhiH P j (h z) (f z) (f' z) (x z) := by
  have hev : Measurable fun z => P.plaqueEv ((f z).2, x z) :=
    P.measurable_plaqueEv.comp (hf.snd.prodMk hx)
  have hX : Measurable fun z => rowX P (f z).2 (x z) :=
    measurable_fst.comp (G.dev_cont.measurable.comp hev)
  have hg : ∀ u : G.Γ → Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ,
      Measurable fun z => u (gB G j (P.plaqueEv ((f z).2, x z))) := fun u =>
    (measurable_from_top (f := u)).comp ((G.measurable_deckElt _).comp
      (G.pr_cont.measurable.comp hev))
  exact measurable_cubeB ((measurable_labFrame G P).comp hf') ((measurable_labRow G P).comp hf')
    (measurable_vH (hg fun γ => flatHom G γ⁻¹) (hg fun γ => flatHom G γ)
      ((measurable_labFrame G P).comp hf) hh hX ((measurable_labRow G P).comp hf))

/-- **the operators of the correction** for a complement `N ⊃ Q` -/
theorem corrOps_H {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p}
    {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) {N Q : Submodule ℝ (Fin G.V.dV → ℝ)}
    {hM : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ} (hQN : Q ≤ N) (hQ : Q ≤ relQ G.V (labFrame G P a))
    (hh : GraphOp P a.2 a'.2 N hM.mulVecLin) (γ : G.Γ) :
    CorrOps P a.2 a'.2 N Q γ
      (PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a)).mulVecLin hM.mulVecLin := by
  have H := pyOK_lab (P := P) ha γ
  refine ⟨hh.compl, hQN, hh.hN, hh.h0, hh.graph, H.proj, fun v => (H.ker v).trans ?_,
    fun v => ?_, fun v hv => ?_⟩
  · rw [planeX_eq_labFrame P ha]
    constructor
    · rintro ⟨t, c, rfl⟩
      refine ⟨Fin.cons t c, ?_⟩
      rw [mulVecLin_apply, frame_split, ← mulVec_smul, ← mulVec_mulVec, ← mulVec_add,
        flatHom_mulVec, rho_cancel]
      simp
    · rintro ⟨c, hc⟩
      refine ⟨c 0, fun i => c i.succ, ?_⟩
      rw [← mulVec_smul, ← mulVec_mulVec, ← mulVec_add, ← frame_split, flatHom_mulVec]
      rw [mulVecLin_apply] at hc
      rw [hc, rho_cancel']
  · have h1 := H.im v
    rw [omR_dot] at h1
    rw [← flatHom_mulVec]
    exact h1
  · obtain ⟨c, rfl⟩ := (range_relFr _ _).1 (hQ hv)
    exact H.fix c

/-- **the graph operator of two enlarged planes along `N`** (tex 4170–4186) with its sizes: `δ₁` the
distance to `D̃ + Q'`, `δ₂` the distance to `D̃` -/
theorem graphOp_N {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p k : ℕ} {P : PlaqueAtlas I.G Wf p}
    {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ I.G.completeC) (ha' : P.cmp a'.2 ∈ I.G.completeC)
    {Z : Matrix (Fin I.G.V.dV) (Fin k) ℝ} (hZ : LinearMap.range Z.mulVecLin ≤ I.G.V.K)
    (hZi : Function.Injective (Matrix.fromCols (labFrame I.G P a) Z).mulVec) {Cs : ℝ}
    (hCs : 0 ≤ Cs) (hs : ∀ e ∈ planeX P a.2, ∀ w ∈ LinearMap.range Z.mulVecLin,
      eucl w ≤ Cs * eucl (e + w)) {δ₁ δ₂ : ℝ} (hδ1 : 0 ≤ δ₁) (hδ0 : 0 ≤ δ₂)
    (hδ : δ₁ + Sat15Com.cRI I.G.V * Sat15Com.cRP I.G.V * Cs * δ₂ ≤ 1 / 2)
    (h2 : ∀ v ∈ planeX P a'.2, distTo (planeX P a.2) v ≤ δ₂ * eucl v)
    (h1 : ∀ v ∈ planeX P a'.2,
      distTo (planeX P a.2 ⊔ LinearMap.range Z.mulVecLin) v ≤ δ₁ * eucl v) :
    ∃ N Q : Submodule ℝ (Fin I.G.V.dV → ℝ), Q ≤ N ∧ Q ≤ relQ I.G.V (labFrame I.G P a) ∧
      GraphOp P a.2 a'.2 N (hN (labFrame I.G P a) (labFrame I.G P a')
        (relZ I.G.V (labFrame I.G P a) Z)).mulVecLin ∧
      ∀ {j : ℕ} {Y : unitAreaLocus A} {d₁ d₂ : ℝ},
        δ₁ ≤ d₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) → δ₂ ≤ d₂ * Real.exp (-(j : ℝ)) →
        SizeH I FI Fl hr1 j Y Q (hN (labFrame I.G P a) (labFrame I.G P a')
          (relZ I.G.V (labFrame I.G P a) Z)).mulVecLin
          (2 * (1 + Sat15Com.cRI I.G.V * Sat15Com.cRP I.G.V * Cs) * (I.G.V.dV + 1) * d₁)
          (2 * (1 + Sat15Com.cRI I.G.V * Sat15Com.cRP I.G.V * Cs) * (I.G.V.dV + 1) *
            (Sat15Com.cRI I.G.V * Sat15Com.cRP I.G.V * Cs) * d₂) := by
  have hF := labFrame_inj I.G P ha
  have hF' := labFrame_inj I.G P ha'
  have e := planeX_eq_labFrame P ha
  have e' := planeX_eq_labFrame P ha'
  set F := labFrame I.G P a with hFd
  set F' := labFrame I.G P a' with hFd'
  set Z' := relZ I.G.V F Z with hZ'
  set C' := Sat15Com.cRI I.G.V * Sat15Com.cRP I.G.V * Cs with hC'
  have hC0 : 0 ≤ C' := mul_nonneg (mul_nonneg (Sat15Com.cRI_nonneg _) (Sat15Com.cRP_nonneg _)) hCs
  have hi : Function.Injective (Matrix.fromCols F Z').mulVec := inj_relZ hZi
  rw [e] at hs h1 h2
  rw [e'] at h1 h2
  have hs' := split_relZ hF hZ hs
  have k2 : ∀ c, distTo (LinearMap.range F.mulVecLin) (F' *ᵥ c) ≤ δ₂ * eucl (F' *ᵥ c) :=
    fun c => h2 _ ⟨c, rfl⟩
  have k1 : ∀ c, distTo (LinearMap.range F.mulVecLin ⊔ LinearMap.range Z'.mulVecLin) (F' *ᵥ c) ≤
      δ₁ * eucl (F' *ᵥ c) := fun c => (distTo_anti (sup_relZ F Z) _).trans (h1 _ ⟨c, rfl⟩)
  have hA := isUnit_coN hi hF' hC0 hs' k1 k2 hδ
  have hsub : LinearMap.range Z'.mulVecLin ≤ nN F Z' := by
    rintro _ ⟨c, rfl⟩; exact coN_rel hi c
  refine ⟨nN F Z', LinearMap.range Z'.mulVecLin, hsub, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨c, rfl⟩; exact (relZ_spec hF hZ c).1
  · rw [e]
    refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)⟩
    · rintro _ ⟨c, rfl⟩ hv
      have hv' : coN F Z' *ᵥ (F *ᵥ c) = 0 := hv
      rw [coN_frame hi] at hv'
      rw [hv', map_zero]
    · have e3 : v = F *ᵥ (coN F Z' *ᵥ v) + (v - F *ᵥ (coN F Z' *ᵥ v)) := by abel
      rw [e3]
      refine Submodule.add_mem_sup ⟨_, rfl⟩ ?_
      show coN F Z' *ᵥ (v - F *ᵥ (coN F Z' *ᵥ v)) = 0
      rw [mulVec_sub, coN_frame hi, sub_self]
  · intro v
    show coN F Z' *ᵥ (hN F F' Z' *ᵥ v) = 0
    rw [hN, ← mulVec_mulVec, sub_mulVec, mulVec_sub, coN_frame hi, mulVec_mulVec,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, one_mulVec, sub_self]
  · intro v hv
    have hv' : coN F Z' *ᵥ v = 0 := hv
    show hN F F' Z' *ᵥ v = 0
    rw [hN, ← mulVec_mulVec, hv', mulVec_zero]
  · rw [e, e']
    rintro _ ⟨c, rfl⟩
    refine ⟨(coN F Z' * F')⁻¹ *ᵥ c, ?_⟩
    have e4 : hN F F' Z' *ᵥ (F *ᵥ c) = F' *ᵥ ((coN F Z' * F')⁻¹ *ᵥ c) - F *ᵥ c := by
      rw [hN, ← mulVec_mulVec, coN_frame hi, sub_mulVec, ← mulVec_mulVec]
    rw [mulVecLin_apply, mulVecLin_apply, mulVecLin_apply, e4]
    abel
  · intro j Y d₁ d₂ hd1 hd2
    obtain ⟨H, Δ, g1, g2, g3, g4⟩ := hN_split hi hF' hC0 hs' hδ1 hδ0 k1 k2 hδ
    refine ⟨H, Δ, g1, fun v => (g2 v).trans ?_, g3, fun v => (g4 v).trans ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc _ ≤ 2 * (1 + C') * (I.G.V.dV + 1) *
            (d₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y)) :=
            mul_le_mul_of_nonneg_left hd1 (by positivity)
        _ = _ := by ring
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc _ ≤ 2 * (1 + C') * (I.G.V.dV + 1) * C' * (d₂ * Real.exp (-(j : ℝ))) :=
            mul_le_mul_of_nonneg_left hd2 (by positivity)
        _ = _ := by ring

/-- **the partner equation of the mixed case** at one pair of labels, for a complement `N ⊃ Q'`, as
a statement on all plaque atlases -/
def SupplyN (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (ℓ : ℕ) (K L : Set I.G.Mt) (Cq c₀ : ℝ) (Bad : ℕ → Set (unitAreaLocus A))
    (C₈ Cσ δ r₀ θ : ℝ) : Prop :=
  ∀ {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ} (P : PlaqueAtlas I.G Wf q)
    (a a' : ℕ × P.𝒜), P.cmp a.2 ∈ I.G.completeC → P.cmp a'.2 ∈ I.G.completeC →
    ‖labRow I.G P a' - labRow I.G P a‖ ≤ r₀ →
    ∀ (N Q : Submodule ℝ (Fin I.G.V.dV → ℝ)) (hM : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ),
    Q ≤ N → Q ≤ relQ I.G.V (labFrame I.G P a) → GraphOp P a.2 a'.2 N hM.mulVecLin →
    ∀ (j : ℕ) (Dom : Set (Fin q → ℝ)) (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ →
    Cσ * Real.exp (-(δ * j)) * (C₈ * c₁ + c₂) ≤ θ →
    (∀ x ∈ Dom, P.plaqueEv (a.2, x) ∈ K ∧ I.G.pr (P.plaqueEv (a.2, x)) ∈ I.G.good ∧
      I.G.sec (I.G.pr (P.plaqueEv (a.2, x))) = P.plaqueEv (a.2, x) ∧
      SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x)) ∉ Bad j ∧
      I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))) ∈ L ∧
      I.qnPin FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))) ≤ Cq ∧
      (I.G.dev (P.plaqueEv (a.2, x))).2 ∈ planeX P a.2 ∧
      (∀ u, I.ptLift FI Fl ℓ (P.plaqueEv (a.2, x)) *ᵥ u ∈ planeX P a.2) ∧
      TermAng I.G P a x j c₀ ∧
      SizeH I FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))) Q hM.mulVecLin c₁ c₂) →
    Partner P j a.2 a'.2 Dom (PhiH P j hM a a') (C₈ * c₁ + c₂) (Cσ * Real.exp (-(δ * j)))

end Sat16Com
end RationalBilliards
