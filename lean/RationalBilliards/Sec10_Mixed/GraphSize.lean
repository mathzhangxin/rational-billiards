/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.SuccessorStageFacts

/-!
# The size of the graph of a pair of labels in one cell

Paper, tex 4171–4184, (10.2): "Two labels in the same cells give a graph from the first enlarged
plane to the second of the form `h₀ = H + Δ`, `‖H‖ ≪ cd|α|`, `‖Δ‖ ≪ c_r d + cd|α|`".

* `graph_size`: the two bounds, from the flat splitting and the closeness of the projectors;
* `bar_of_cell`: the projectors to `D̃ + Q'` of two labels in one cell are near at mesh `cd|α|`;
* `size_of_lcode`: (10.2) for two labels with the same matching cell, in the scales `H₀ = H/(dα)`,
  `Δ₀ = Δ/d`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal Topology InnerProductSpace

namespace RationalBilliards
namespace Sat16Mix

open StageMixedV7 StageGraphObjs StageMixedV6 StageMixedV8 LabelMeas StageDiscV7 MixedCase Sat9Mix
  Sat14Mix Sat15Mix MixedForecast MixedAssembly

variable {d k na nq : ℕ}

/-- a vector of `colS M` is fixed by `projM M` when `projM M` is not zero -/
lemma projM_fix {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix (Fin d) ι ℝ}
    (h : projM M ≠ 0) {v : En d} (hv : v ∈ colS M) :
    (WithLp.toLp 2 (projM M *ᵥ WithLp.ofLp v) : En d) = v := by
  have hu : IsUnit (M.transpose * M).det := by
    by_contra hn
    refine h ?_
    rw [projM, Matrix.nonsing_inv_apply_not_isUnit _ hn, Matrix.zero_mul, Matrix.mul_zero]
  obtain ⟨c, rfl⟩ := mem_colS.1 hv
  rw [WithLp.ofLp_toLp, projM_frame hu]

/-- **the size of the graph** (tex 4178–4184, (10.2)): `ε` the distance of the projectors to `D̃`,
`εb` of those to `D̃ + Q'` -/
theorem graph_size {F F' : Matrix (Fin d) (Fin k) ℝ} {N : Matrix (Fin d) (Fin na) ℝ}
    {Z Z' : Matrix (Fin d) (Fin nq) ℝ} {Cs ε εb : ℝ} (hF : IsUnit (F.transpose * F).det)
    (hs : SplitBd F N Z Cs) (hCs : 1 ≤ Cs) (htr : trM F F' N Z)
    (hc : ∀ v, eucl (projM F *ᵥ v - projM F' *ᵥ v) ≤ ε * eucl v)
    (hb : ∀ v, eucl (projM (Matrix.fromCols F Z) *ᵥ v - projM (Matrix.fromCols F' Z') *ᵥ v) ≤
      εb * eucl v) (hl : Cs * ε ≤ 1 / 2) (hbe : εb ≤ ε) (hε0 : 0 ≤ ε)
    (hgZ : IsUnit ((Matrix.fromCols F Z).transpose * Matrix.fromCols F Z).det)
    {u : En d} (hu : u ∈ colS F) :
    ‖mCLM (graphMat F (gH F F' N Z)) u‖ ≤ 2 * Cs * εb * ‖u‖ ∧
      ‖mCLM (graphMat F (gD F F' N Z)) u‖ ≤ 2 * Cs * ε * ‖u‖ := by
  have hCs0 : 0 < Cs := one_pos.trans_le hCs
  have hε1 : ε ≤ 1 / 2 := (le_mul_of_one_le_left hε0 hCs).trans hl
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  obtain ⟨t1, t2, t3, t4⟩ := htr
  have hcE : ∀ v : En d, ‖(WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp v) : En d) -
      WithLp.toLp 2 (projM F' *ᵥ WithLp.ofLp v)‖ ≤ ε * ‖v‖ := fun v => by
    have := hc (WithLp.ofLp v)
    rwa [eucl_eq_norm, eucl_eq_norm] at this
  have hbE : ∀ v : En d, ‖(WithLp.toLp 2 (projM (Matrix.fromCols F Z) *ᵥ WithLp.ofLp v) : En d) -
      WithLp.toLp 2 (projM (Matrix.fromCols F' Z') *ᵥ WithLp.ofLp v)‖ ≤ εb * ‖v‖ := fun v => by
    have := hb (WithLp.ofLp v)
    rwa [eucl_eq_norm, eucl_eq_norm] at this
  obtain ⟨c, rfl⟩ := mem_colS.1 hu
  have eH : mCLM (graphMat F (gH F F' N Z)) (WithLp.toLp 2 (F *ᵥ c)) =
      WithLp.toLp 2 (gH F F' N Z *ᵥ c) := by
    rw [mCLM_apply, WithLp.ofLp_toLp, graphMat_mulVec _ hF]
  have eD : mCLM (graphMat F (gD F F' N Z)) (WithLp.toLp 2 (F *ᵥ c)) =
      WithLp.toLp 2 (gD F F' N Z *ᵥ c) := by
    rw [mCLM_apply, WithLp.ofLp_toLp, graphMat_mulVec _ hF]
  rw [eH, eD]
  set u : En d := WithLp.toLp 2 (F *ᵥ c) with hud
  set n : En d := WithLp.toLp 2 (gH F F' N Z *ᵥ c) with hn
  set q : En d := WithLp.toLp 2 (gD F F' N Z *ᵥ c) with hq
  have hnN : n ∈ colS N := gH_mem t1 t2 t3.sup_eq_top t4.disjoint c
  have hqZ : q ∈ colS Z := gD_mem F F' N Z c
  set u' : En d := u + q + n with hu'
  have hu'F : u' ∈ colS F' := by
    refine mem_colS.2 ⟨((annM F (Matrix.fromCols N Z) * F')⁻¹ *
      (annM F (Matrix.fromCols N Z) * F)) *ᵥ c, ?_⟩
    have e1 : u' = WithLp.toLp 2 (F *ᵥ c + gInc F F' (Matrix.fromCols N Z) *ᵥ c) := by
      rw [hu', ← gH_add_gD, Matrix.add_mulVec, hud, hn, hq, add_assoc, add_comm q n]; rfl
    rw [e1, gInc, Matrix.sub_mulVec, add_sub_cancel, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  -- the partner vector is at most twice as long
  have h1 : (WithLp.toLp 2 (projM F' *ᵥ WithLp.ofLp u') : En d) = u' := by
    obtain ⟨c', hc'⟩ := mem_colS.1 hu'F
    rw [hc', WithLp.ofLp_toLp, projM_frame (gram_unit t2)]
  have h2 := hcE u'
  rw [h1, norm_sub_rev] at h2
  have h3 : ‖q‖ + ‖n‖ ≤ Cs * (ε * ‖u'‖) := by
    have h4 := hs _ (Submodule.sub_mem _ hu (projM_mem F (WithLp.ofLp u'))) q hqZ n hnN
    have e : u - WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp u') + q + n =
        u' - WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp u') := by rw [hu']; abel
    rw [e] at h4
    have := mul_le_mul_of_nonneg_left h2 hCs0.le
    have := norm_nonneg (u - WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp u') : En d)
    linarith
  have h5 : ‖u'‖ ≤ 2 * ‖u‖ := by
    have h6 : ‖u'‖ ≤ ‖u‖ + (‖q‖ + ‖n‖) := by
      rw [hu', add_assoc]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    have h7 : Cs * (ε * ‖u'‖) ≤ 1 / 2 * ‖u'‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    linarith
  refine ⟨?_, ?_⟩
  · -- the absolute part, from the cell of `D̃ + Q'`
    have hFZ : u ∈ colS (Matrix.fromCols F Z) := by
      rw [colS_fromCols]; exact Submodule.mem_sup_left hu
    have hF'Z : u' ∈ colS (Matrix.fromCols F' Z') := by
      rw [colS_fromCols]; exact Submodule.mem_sup_left hu'F
    have hne : projM (Matrix.fromCols F' Z') ≠ 0 := by
      intro h0
      have h6 := hbE u
      obtain ⟨b, hb'⟩ := mem_colS.1 hFZ
      have h7 : (WithLp.toLp 2 (projM (Matrix.fromCols F Z) *ᵥ WithLp.ofLp u) : En d) = u := by
        rw [hb', WithLp.ofLp_toLp, projM_frame hgZ]
      rw [h7, h0, Matrix.zero_mulVec, WithLp.toLp_zero, sub_zero] at h6
      nlinarith
    have h8 := hbE u'
    rw [projM_fix hne hF'Z, norm_sub_rev] at h8
    have hm := projM_mem (Matrix.fromCols F Z) (WithLp.ofLp u')
    rw [colS_fromCols] at hm
    obtain ⟨x₁, hx₁, q₁, hq₁, hxq⟩ := Submodule.mem_sup.1 hm
    have h9 := hs _ (Submodule.sub_mem _ hu hx₁) _ (Submodule.sub_mem _ hqZ hq₁) n hnN
    have e : u - x₁ + (q - q₁) + n =
        u' - WithLp.toLp 2 (projM (Matrix.fromCols F Z) *ᵥ WithLp.ofLp u') := by
      rw [← hxq, hu']; abel
    rw [e] at h9
    have h10 := norm_nonneg (u - x₁)
    have h11 := norm_nonneg (q - q₁)
    have hεb : 0 ≤ εb := by
      by_contra hn'
      have := (norm_nonneg _).trans (hbE u)
      nlinarith
    calc ‖n‖ ≤ Cs * ‖u' - WithLp.toLp 2 (projM (Matrix.fromCols F Z) *ᵥ WithLp.ofLp u')‖ := by
          linarith
      _ ≤ Cs * (εb * (2 * ‖u‖)) := by gcongr; exact h8.trans (by gcongr)
      _ = _ := by ring
  · calc ‖q‖ ≤ Cs * (ε * ‖u'‖) := by linarith [norm_nonneg n]
      _ ≤ Cs * (ε * (2 * ‖u‖)) := by gcongr
      _ = _ := by ring

/-- the projector depends on the plane only (any index type) -/
lemma projM_eq_of_colS_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {F F' : Matrix (Fin d) ι ℝ}
    (hF : IsUnit (F.transpose * F).det) (hF' : IsUnit (F'.transpose * F').det)
    (h : colS F = colS F') : projM F = projM F' := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have key : ∀ (V : Submodule ℝ (En d)) [V.HasOrthogonalProjection], V = colS F' → ∀ v,
      V.starProjection v = WithLp.toLp 2 (projM F' *ᵥ WithLp.ofLp v) := by
    rintro V _ rfl v; exact starProjection_colS hF' v
  have h1 := key _ h (WithLp.toLp 2 (Pi.single i 1))
  rw [starProjection_colS hF] at h1
  exact congrArg WithLp.ofLp h1

/-- a matrix with the column space of an injective one of the same size is injective -/
lemma inj_of_colS_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {F F' : Matrix (Fin d) ι ℝ}
    (hF : Function.Injective F.mulVec) (h : colS F' = colS F) : Function.Injective F'.mulVec := by
  let f : (Fin d → ℝ) ≃ₗ[ℝ] En d := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  have hr : LinearMap.range F'.mulVecLin = LinearMap.range F.mulVecLin := by
    ext v
    have := SetLike.ext_iff.1 h (WithLp.toLp 2 v)
    rw [mem_colS, mem_colS] at this
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨c', hc'⟩ := this.1 ⟨c, by rw [← hc]; rfl⟩
      exact ⟨c', (congrArg WithLp.ofLp hc').symm⟩
    · rintro ⟨c, hc⟩
      obtain ⟨c', hc'⟩ := this.2 ⟨c, by rw [← hc]; rfl⟩
      exact ⟨c', (congrArg WithLp.ofLp hc').symm⟩
  have h1 := F'.mulVecLin.finrank_range_add_finrank_ker
  have h2 := LinearMap.finrank_range_of_inj (f := F.mulVecLin) hF
  rw [hr, h2] at h1
  have h3 : Module.finrank ℝ (LinearMap.ker F'.mulVecLin) = 0 := by omega
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h3)

/-- the graph matrix acts through the projector to the plane -/
lemma graphMat_proj {F A : Matrix (Fin d) (Fin k) ℝ} (hF : IsUnit (F.transpose * F).det) (v : En d)
    :
    mCLM (graphMat F A) v = mCLM (graphMat F A) (WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp v)) := by
  rw [mCLM_apply, mCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  congr 2
  rw [graphMat, projM, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc F.transpose F,
    ← Matrix.mul_assoc _ (F.transpose * F), Matrix.nonsing_inv_mul _ hF, Matrix.one_mul]

/-- the bound of a graph map from its bound on the plane -/
lemma norm_graphMat_le {F A : Matrix (Fin d) (Fin k) ℝ} (hF : IsUnit (F.transpose * F).det) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ u ∈ colS F, ‖mCLM (graphMat F A) u‖ ≤ C * ‖u‖) :
    ‖mCLM (graphMat F A)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  rw [graphMat_proj hF]
  refine (h _ (projM_mem F _)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have := eucl_projM_le hF (WithLp.ofLp v)
  rwa [eucl_eq_norm, eucl_eq_norm] at this

/-- the bracket is bounded -/
lemma norm_barM_le {F : Matrix (Fin d) (Fin k) ℝ} {Z : Matrix (Fin d) (Fin nq) ℝ}
    (hF : IsUnit ((Matrix.fromCols F Z).transpose * Matrix.fromCols F Z).det) :
    ‖mCLM (barM F Z)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have h1 := eucl_projM_le hF (WithLp.ofLp v)
  rw [eucl_eq_norm, eucl_eq_norm] at h1
  have e : mCLM (barM F Z) v =
      v - WithLp.toLp 2 (projM (Matrix.fromCols F Z) *ᵥ WithLp.ofLp v) := by
    rw [mCLM_apply, barM, Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h2 : ‖(WithLp.toLp 2 (WithLp.ofLp v) : En d)‖ = ‖v‖ := rfl
  linarith

/-- the projection onto `D̃` along `𝒩_a ⊕ Q'` is bounded by the constant of the splitting -/
lemma norm_projAlong_le {F : Matrix (Fin d) (Fin k) ℝ} {N : Matrix (Fin d) (Fin na) ℝ}
    {Z : Matrix (Fin d) (Fin nq) ℝ} {Cs : ℝ} (hCs : 0 ≤ Cs) (hs : SplitBd F N Z Cs)
    (h : IsCompl (colS F) (colS (Matrix.fromCols N Z))) :
    ‖projAlong (colS F) (colS (Matrix.fromCols N Z))‖ ≤ Cs := by
  refine ContinuousLinearMap.opNorm_le_bound _ hCs fun v => ?_
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1
    (h.sup_eq_top ▸ Submodule.mem_top : v ∈ colS F ⊔ colS (Matrix.fromCols N Z))
  rw [projAlong_add h ha hc]
  rw [colS_fromCols] at hc
  obtain ⟨n, hn, q, hq, rfl⟩ := Submodule.mem_sup.1 hc
  have h1 := hs a ha q hq n hn
  rw [show a + q + n = a + (n + q) by abel] at h1
  linarith [norm_nonneg q, norm_nonneg n]

/-- the bound of the rows of the cube of a label from one of its rows -/
lemma rowB_le {n q : ℕ} {x₀ x : En n} {w : Fin (q + 1) → En n} {C L : ℝ} (hx : ‖x‖ ≤ C)
    (hw : ∀ k, ‖w k‖ = L) {t : Fin (q + 1) → ℝ} (ht : t ∈ Icc (0 : Fin (q + 1) → ℝ) 1)
    (hr : cubeRow x₀ w t = x) : rowB x₀ w ≤ C + 2 * ((q + 1 : ℕ) * L) := by
  have h1 : ∑ k, ‖w k‖ = (q + 1 : ℕ) * L := by
    simp only [hw]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ‖∑ k, t k • w k‖ ≤ (q + 1 : ℕ) * L := by
    rw [← h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht.1 k)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht.2 k)
  have h3 : x₀ = x - ∑ k, t k • w k := by rw [← hr, cubeRow, add_sub_cancel_right]
  have h4 : ‖x₀‖ ≤ ‖x‖ + ‖∑ k, t k • w k‖ := by
    conv_lhs => rw [h3]
    exact norm_sub_le _ _
  rw [rowB, h1]; linarith

section Cell
variable {𝒜 : Type} {p : ℕ} {K : MixedConstants}

/-- **the projectors to `D̃ + Q'` of two labels in one cell are near** (tex 4171–4174): the mesh of
the cell of `D̄` is comparable to `cd|α|` -/
theorem bar_of_cell {C : CellDat 𝒜 p K.d} {Fr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin k) ℝ}
    {Zr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin nq) ℝ} (hcz : 0 < C.cz)
    (hZb : ∀ a i, C.Zb a i = projM (Matrix.fromCols (Fr a) (Zr a)) (finProdFinEquiv.symm i).1
      (finProdFinEquiv.symm i).2) {a a' : ℕ × 𝒜} (hα : C.al a ≠ 0) (h : C.lcode a' = C.lcode a)
    (v : Fin K.d → ℝ) : eucl (projM (Matrix.fromCols (Fr a) (Zr a)) *ᵥ v -
      projM (Matrix.fromCols (Fr a') (Zr a')) *ᵥ v) ≤
        K.d * (C.cz * Real.exp (-(a.1 : ℝ)) * |C.al a|) * eucl v := by
  have hαp := abs_pos.2 hα
  have hj : a'.1 = a.1 := congrArg (fun x => x.1.1) h
  have hs : sgnBin (C.al a') = sgnBin (C.al a) := congrArg (fun x => x.1.2.1) h
  have hmb : C.mb a' = C.mb a := by rw [CellDat.mb, CellDat.mb, hj, hs]
  have hmb0 : 0 < C.mb a := mul_pos (mul_pos hcz (Real.exp_pos _)) (Real.exp_pos _)
  have hmb1 : C.mb a ≤ C.cz * Real.exp (-(a.1 : ℝ)) * |C.al a| := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hcz (Real.exp_pos _)).le
    calc Real.exp ((sgnBin (C.al a)).1 : ℝ) ≤ Real.exp (Real.log |C.al a|) :=
          Real.exp_le_exp.2 (Int.floor_le _)
      _ = _ := Real.exp_log hαp
  have hcode2 : bin (C.mb a') (C.Zb a') = bin (C.mb a) (C.Zb a) := congrArg (fun x => x.2.1) h
  refine eucl_sub_le_of_entries (fun r c => ?_) v
  set i : Fin (K.d * K.d) := finProdFinEquiv (r, c) with hi
  have hrc : finProdFinEquiv.symm i = (r, c) := finProdFinEquiv.symm_apply_apply _
  rw [hmb] at hcode2
  have h1 := abs_sub_le_of_bin hmb0 hcode2 i
  rw [hZb, hZb, hrc, abs_sub_comm] at h1
  exact h1.trans hmb1

/-- **(10.2) of the paper** (tex 4178–4184) for two labels with the same matching cell, `F₁` another
frame of the plane of the source: `‖H₀‖ ≤ 2 C_s d c_z`, `‖Δ₀‖ ≤ 2 C_s d (c_z |α| + c_t)`, and the
bound of the projection to `D̃` -/
theorem size_of_lcode {C : CellDat 𝒜 p K.d} {J : Matrix (Fin K.d) (Fin K.d) ℝ}
    {Kf : Submodule ℝ (Fin K.d → ℝ)} {Fr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin k) ℝ}
    {Nr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin na) ℝ} {Zr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin nq) ℝ}
    (hcz : 0 < C.cz) (hct : 0 < C.ct)
    (hZt : ∀ a i, C.Zt a i = projM (Fr a) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
    (hZb : ∀ a i, C.Zb a i = projM (Matrix.fromCols (Fr a) (Zr a)) (finProdFinEquiv.symm i).1
      (finProdFinEquiv.symm i).2)
    (hq : C.q = false → nq = 0) (hdim : k + nq + na = K.d) {Db Dt : Submodule ℝ (Fin K.d → ℝ)}
    {a a' : ℕ × 𝒜} (F : SrcFr J Kf Fr Zr C.al Db Dt a) {Cs : ℝ} (hCs : 1 ≤ Cs)
    (hs : SplLab K Fr Nr Zr C.al C.cz C.ct Cs a) (h : C.lcode a' = C.lcode a)
    {F₁ : Matrix (Fin K.d) (Fin k) ℝ} (hg : IsUnit (F₁.transpose * F₁).det)
    (hc : colS F₁ = colS (Fr a)) :
    ‖mCLM ((dj a.1 * C.al a)⁻¹ • graphMat F₁ (gH F₁ (Fr a') (Nr a) (Zr a)))‖ ≤
        2 * Cs * (K.d * C.cz) ∧
      ‖mCLM ((dj a.1)⁻¹ • graphMat F₁ (gD F₁ (Fr a') (Nr a) (Zr a)))‖ ≤
        2 * Cs * (K.d * (C.cz * |C.al a| + C.ct)) ∧
      ‖projAlong (colS F₁) (colS (Matrix.fromCols (Nr a) (Zr a)))‖ ≤ Cs := by
  have htr := trM_of_lcode hcz hct hZt hZb hq hdim F hCs hs h
  have hcl := close_of_cell hcz hct hZt hZb hq F.hα h
  have hbar := bar_of_cell hcz hZb F.hα h
  have hdj : dj a.1 = Real.exp (-(a.1 : ℝ)) := rfl
  have hd := dj_pos a.1
  have hα := abs_pos.2 F.hα
  have hd0 : (0 : ℝ) ≤ K.d := Nat.cast_nonneg _
  have hCs0 : 0 ≤ Cs := zero_le_one.trans hCs
  have h1 : trM F₁ (Fr a') (Nr a) (Zr a) := ⟨htr.1, htr.2.1, hc ▸ htr.2.2.1, htr.2.2.2⟩
  have h2 : SplitBd F₁ (Nr a) (Zr a) Cs := fun x hx => hs.spl x (hc ▸ hx)
  have e1 : projM F₁ = projM (Fr a) := projM_eq_of_colS hg F.gF hc
  have hc2 : colS (Matrix.fromCols F₁ (Zr a)) = colS (Matrix.fromCols (Fr a) (Zr a)) := by
    rw [colS_fromCols, colS_fromCols, hc]
  have hg2 : IsUnit ((Matrix.fromCols F₁ (Zr a)).transpose * Matrix.fromCols F₁ (Zr a)).det :=
    gram_unit (inj_of_colS_sum (inj_of_gram_unit F.gFZ) hc2)
  have e2 : projM (Matrix.fromCols F₁ (Zr a)) = projM (Matrix.fromCols (Fr a) (Zr a)) :=
    projM_eq_of_colS_sum hg2 F.gFZ hc2
  have hl := hs.late
  rw [← hdj] at hl hcl hbar
  have hb0 : (K.d : ℝ) * (C.cz * dj a.1 * |C.al a|) ≤
      K.d * (C.cz * dj a.1 * |C.al a| + C.ct * dj a.1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hd0
  have key := fun u hu => graph_size (u := u) hg h2 hCs h1 (by rw [e1]; exact hcl)
    (by rw [e2]; exact hbar) hl hb0 (by positivity) hg2 hu
  refine ⟨?_, ?_, norm_projAlong_le hCs0 h2 h1.2.2.1⟩
  · have h3 := norm_graphMat_le hg (by positivity) fun u hu => (key u hu).1
    rw [mCLM_smul, norm_smul, norm_inv, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hd, inv_mul_le_iff₀ (by positivity)]
    exact h3.trans (le_of_eq (by ring))
  · have h3 := norm_graphMat_le hg (by positivity) fun u hu => (key u hu).2
    rw [mCLM_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd,
      inv_mul_le_iff₀ (by positivity)]
    exact h3.trans (le_of_eq (by ring))

end Cell

end Sat16Mix
end RationalBilliards
