/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PairSetting

/-!
# Graphs of partner planes from equal cells, and the two tests on moving domains

Paper, tex 4157-4185, 4300-4327, 4460-4484.  Linear algebra in `ℝ^d` with frames `F, F'` of the
planes `D̃, D̃'`, `N` of `𝒩_a`, `Z` of `Q'`.

* `SplitBd`: the flat splitting `V = D̃ ⊕ Q' ⊕ 𝒩_a` with one constant (tex 4153-4168: "Compactness
  gives a finite family"; "The inverse stays bounded at the earlier hits");
* `trM_of_close`: **"Two labels in the same cells give a graph"** (tex 4181): if the projector of
  the frame `F'` is near that of `F`, then `F'` is independent and `𝒩_a ⊕ Q'` is complementary to
  `D̃'`;
* `graph_bar`: from the first test of Lemma 10.2, the plane `D̃' + Q'` is a graph over `D̃ + Q'`
  with
  main term `Ω(v, y) u p̂` (the data of the first application of Lemma 9.6, "in `V̄`");
* `graph_full`: from both tests, `D̃'` is a graph over `D̃` with main term `Ω(v, y) w`, `w = Δ x`
  (the second application, "in `V` to the full graph, with main vector `w` alone").
-/

open Set Filter Matrix
open scoped Topology InnerProductSpace

namespace RationalBilliards
namespace Sat15Mix

open StageMixedV7 StageGraphObjs StageMixedV6 StageMixedV8 LabelMeas StageDiscV7 MixedCase Sat9Mix
  Sat14Mix

variable {d k na nq : ℕ}

/-- **the flat splitting `V = D̃ ⊕ Q' ⊕ 𝒩_a` with bound `Cs`** (tex 4153-4168) -/
def SplitBd (F : Matrix (Fin d) (Fin k) ℝ) (N : Matrix (Fin d) (Fin na) ℝ)
    (Z : Matrix (Fin d) (Fin nq) ℝ) (Cs : ℝ) : Prop :=
  ∀ x ∈ colS F, ∀ q ∈ colS Z, ∀ n ∈ colS N, ‖x‖ + ‖q‖ + ‖n‖ ≤ Cs * ‖x + q + n‖

lemma finrank_colS {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix (Fin d) ι ℝ}
    (h : Function.Injective M.mulVec) : Module.finrank ℝ (colS M) = Fintype.card ι := by
  have h3 : LinearMap.range M.mulVecLin =
      (colS M).map (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap := by
    ext v
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨_, mem_colS.2 ⟨c, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, rfl⟩ := mem_colS.1 hw
      exact ⟨c, rfl⟩
  have h4 := LinearMap.finrank_range_of_inj (f := M.mulVecLin) h
  rw [h3, LinearEquiv.finrank_map_eq, Module.finrank_fintype_fun_eq_card] at h4
  exact h4

lemma inj_of_finrank_colS {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix (Fin d) ι ℝ}
    (h : Fintype.card ι ≤ Module.finrank ℝ (colS M)) : Function.Injective M.mulVec := by
  have h3 : LinearMap.range M.mulVecLin =
      (colS M).map (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap := by
    ext v
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨_, mem_colS.2 ⟨c, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, rfl⟩ := mem_colS.1 hw
      exact ⟨c, rfl⟩
  have h5 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [h3, LinearEquiv.finrank_map_eq, Module.finrank_fintype_fun_eq_card] at h5
  have h6 : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1
    (Nat.le_zero.1 (Nat.le_of_add_le_add_left (h5.le.trans h)))
  exact LinearMap.ker_eq_bot.1 h6

/-- the frame of `𝒩_a ⊕ Q'` is independent, and it is a complement of `D̃` -/
theorem SplitBd.compl {F : Matrix (Fin d) (Fin k) ℝ} {N : Matrix (Fin d) (Fin na) ℝ}
    {Z : Matrix (Fin d) (Fin nq) ℝ} {Cs : ℝ} (H : SplitBd F N Z Cs)
    (hF : Function.Injective F.mulVec) (hN : Function.Injective N.mulVec)
    (hZ : Function.Injective Z.mulVec) (hdim : k + nq + na = d) :
    Function.Injective (Matrix.fromCols N Z).mulVec ∧
      IsCompl (colS F) (colS (Matrix.fromCols N Z)) := by
  have hNZ : Disjoint (colS N) (colS Z) := by
    refine Submodule.disjoint_def.2 fun v h1 h2 => ?_
    have h := H 0 (Submodule.zero_mem _) (-v) (Submodule.neg_mem _ h2) v h1
    rw [zero_add, neg_add_cancel, norm_zero, mul_zero, norm_neg] at h
    exact norm_le_zero_iff.1 (by linarith [norm_nonneg v])
  have h1 := inj_fromCols hN hZ hNZ
  have h2 : Disjoint (colS F) (colS (Matrix.fromCols N Z)) := by
    refine Submodule.disjoint_def.2 fun v hv hv' => ?_
    rw [colS_fromCols] at hv'
    obtain ⟨n, hn, q, hq, rfl⟩ := Submodule.mem_sup.1 hv'
    have h := H _ hv (-q) (Submodule.neg_mem _ hq) (-n) (Submodule.neg_mem _ hn)
    rw [show n + q + -q + -n = 0 by abel, norm_zero, mul_zero, norm_neg, norm_neg] at h
    exact norm_le_zero_iff.1 (by linarith [norm_nonneg q, norm_nonneg n])
  refine ⟨h1, Submodule.isCompl_iff_disjoint _ _ ?_ |>.2 h2⟩
  rw [finrank_colS hF, finrank_colS h1, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-- **"Two labels in the same cells give a graph"** (tex 4164-4168, 4181): `𝒩_a ⊕ Q'` is
complementary to both planes, if the projectors of their frames are near -/
theorem trM_of_close {F F' : Matrix (Fin d) (Fin k) ℝ} {N : Matrix (Fin d) (Fin na) ℝ}
    {Z : Matrix (Fin d) (Fin nq) ℝ} {Cs ε : ℝ} (H : SplitBd F N Z Cs)
    (hF : Function.Injective F.mulVec) (hN : Function.Injective N.mulVec)
    (hZ : Function.Injective Z.mulVec) (hdim : k + nq + na = d) (hε : ε < 1) (hεC : Cs * ε < 1)
    (hc : ∀ v, eucl (projM F *ᵥ v - projM F' *ᵥ v) ≤ ε * eucl v) : trM F F' N Z := by
  obtain ⟨h1, h2⟩ := H.compl hF hN hZ hdim
  have hc' : ∀ v : En d, ‖(WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp v) : En d) -
      WithLp.toLp 2 (projM F' *ᵥ WithLp.ofLp v)‖ ≤ ε * ‖v‖ := fun v => by
    have := hc (WithLp.ofLp v)
    rwa [eucl_eq_norm, eucl_eq_norm] at this
  have hFu := gram_unit hF
  -- the partner frame is independent
  have hF' : Function.Injective F'.mulVec := by
    refine inj_of_finrank_colS ?_
    let P : colS F →ₗ[ℝ] colS F' :=
      { toFun := fun v => ⟨WithLp.toLp 2 (projM F' *ᵥ WithLp.ofLp (v : En d)), projM_mem F' _⟩
        map_add' := fun a b => Subtype.ext (by simp [Matrix.mulVec_add])
        map_smul' := fun c a => Subtype.ext (by simp [Matrix.mulVec_smul]) }
    have hP : Function.Injective P := by
      refine (injective_iff_map_eq_zero P).2 fun v hv => ?_
      have h3 : (WithLp.toLp 2 (projM F' *ᵥ WithLp.ofLp (v : En d)) : En d) = 0 :=
        congrArg Subtype.val hv
      obtain ⟨c, hcv⟩ := mem_colS.1 v.2
      have h4 : (WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp (v : En d)) : En d) = v := by
        rw [hcv, WithLp.ofLp_toLp, projM_frame hFu]
      have h5 := hc' v
      rw [h3, h4, sub_zero] at h5
      by_contra hn
      have h6 : 0 < ‖(v : En d)‖ := norm_pos_iff.2 fun h => hn (Subtype.ext h)
      nlinarith
    have h7 := LinearMap.finrank_le_finrank_of_injective hP
    rwa [finrank_colS hF] at h7
  refine ⟨h1, hF', h2, ?_⟩
  have h3 : Disjoint (colS F') (colS (Matrix.fromCols N Z)) := by
    refine Submodule.disjoint_def.2 fun w hw hw' => ?_
    obtain ⟨c, hcw⟩ := mem_colS.1 hw
    have h4 : (WithLp.toLp 2 (projM F' *ᵥ WithLp.ofLp w) : En d) = w := by
      rw [hcw, WithLp.ofLp_toLp, projM_frame (gram_unit hF')]
    have h5 := hc' w
    rw [h4] at h5
    rw [colS_fromCols] at hw'
    obtain ⟨n, hn, q, hq, rfl⟩ := Submodule.mem_sup.1 hw'
    have h := H _ (projM_mem F (WithLp.ofLp (n + q))) (-q) (Submodule.neg_mem _ hq) (-n)
      (Submodule.neg_mem _ hn)
    rw [show (WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp (n + q)) : En d) + -q + -n =
      WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp (n + q)) - (n + q) by abel, norm_neg, norm_neg] at h
    by_contra hne
    have h6 : 0 < ‖n + q‖ := norm_pos_iff.2 hne
    have h7 := norm_add_le n q
    have hCs : 0 ≤ Cs := by
      by_contra hC
      have h8 : Cs * ‖(WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp (n + q)) : En d) - (n + q)‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_le.1 hC).le (norm_nonneg _)
      linarith [norm_nonneg (WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp (n + q)) : En d)]
    have h9 := mul_le_mul_of_nonneg_left h5 hCs
    have h10 := norm_nonneg (WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp (n + q)) : En d)
    nlinarith
  refine Submodule.isCompl_iff_disjoint _ _ ?_ |>.2 h3
  rw [finrank_colS hF', finrank_colS h1, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-- entries that differ by at most `δ` give an operator that is small: `|Σ| ≤ d δ` -/
lemma eucl_sub_le_of_entries {P P' : Matrix (Fin d) (Fin d) ℝ} {δ : ℝ}
    (h : ∀ r c, |P r c - P' r c| ≤ δ) (v : Fin d → ℝ) :
    eucl (P *ᵥ v - P' *ᵥ v) ≤ d * δ * eucl v := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [eucl]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h ⟨0, hd⟩ ⟨0, hd⟩)
  have h1 : ∀ r, |(P *ᵥ v - P' *ᵥ v) r| ≤ δ * (Real.sqrt d * eucl v) := fun r => by
    have e : (P *ᵥ v - P' *ᵥ v) r = ∑ c, (P r c - P' r c) * v c := by
      simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [e]
    calc |∑ c, (P r c - P' r c) * v c| ≤ ∑ c, δ * |v c| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h r c) (abs_nonneg _))
      _ = δ * ∑ c, 1 * |v c| := by rw [Finset.mul_sum]; simp
      _ ≤ δ * (Real.sqrt d * eucl v) := by
          refine mul_le_mul_of_nonneg_left ?_ hδ
          have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ))
            fun c => |v c|
          have h3 : (∑ c, 1 * |v c|) ^ 2 ≤ (Real.sqrt d * eucl v) ^ 2 := by
            refine h2.trans (le_of_eq ?_)
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), eucl_sq]
            simp [dotProduct, ← pow_two]
          exact abs_le_of_sq_le_sq' h3 (mul_nonneg (Real.sqrt_nonneg _) (eucl_nonneg _)) |>.2
  set B := δ * (Real.sqrt d * eucl v) with hB
  have hB0 : 0 ≤ B := mul_nonneg hδ (mul_nonneg (Real.sqrt_nonneg _) (eucl_nonneg _))
  have h4 : eucl (P *ᵥ v - P' *ᵥ v) ^ 2 ≤ (Real.sqrt d * B) ^ 2 := by
    rw [eucl_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ExperimentCore.nsq (P *ᵥ v - P' *ᵥ v) = ∑ r, (P *ᵥ v - P' *ᵥ v) r ^ 2 := by
          simp [ExperimentCore.nsq, dotProduct, ← pow_two]
      _ ≤ ∑ _r : Fin d, B ^ 2 := Finset.sum_le_sum fun r _ => sq_le_sq' (by
          linarith [neg_abs_le ((P *ᵥ v - P' *ᵥ v) r), h1 r]) ((le_abs_self _).trans (h1 r))
      _ = d * B ^ 2 := by simp
  have h5 := (abs_le_of_sq_le_sq' h4 (mul_nonneg (Real.sqrt_nonneg _) hB0)).2
  refine h5.trans (le_of_eq ?_)
  rw [hB, show Real.sqrt d * (δ * (Real.sqrt d * eucl v)) =
    (Real.sqrt d * Real.sqrt d) * δ * eucl v by ring, Real.mul_self_sqrt (Nat.cast_nonneg d)]

/-! ## The two tests on moving domains -/

section Tests

variable {J : Matrix (Fin d) (Fin d) ℝ}
  {F F' : Matrix (Fin d) (Fin k) ℝ} {N : Matrix (Fin d) (Fin na) ℝ}
  {Z : Matrix (Fin d) (Fin nq) ℝ} {y pv : Fin d → ℝ}

/-- the distance of a vector of `𝒩_a` from `D̃ + Q'` controls its norm: the bound `C_N` of the
bracket on the values of `H₀` (tex 4158-4167; the condition `Sat14Mix.BrBd`) -/
theorem norm_le_barM {Cs : ℝ} (hs : SplitBd F N Z Cs) {n : En d}
    (hn : n ∈ colS N) : ‖n‖ ≤ Cs * ‖mCLM (barM F Z) n‖ := by
  have h1 := projM_mem (Matrix.fromCols F Z) (WithLp.ofLp n)
  rw [colS_fromCols] at h1
  obtain ⟨x, hx, q, hq, hxq⟩ := Submodule.mem_sup.1 h1
  have h := hs (-x) (Submodule.neg_mem _ hx) (-q) (Submodule.neg_mem _ hq) n hn
  have e : mCLM (barM F Z) n = -x + -q + n := by
    have e1 : mCLM (barM F Z) n = n - WithLp.toLp 2 (projM (Matrix.fromCols F Z) *ᵥ
        WithLp.ofLp n) := by
      rw [mCLM_apply, barM, Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
    rw [e1, ← hxq]; abel
  rw [e]
  exact (by linarith [norm_nonneg (-x), norm_nonneg (-q)] : ‖n‖ ≤ ‖-x‖ + ‖-q‖ + ‖n‖).trans h

/-- the bracket does not increase the norm: `1 - Π` is an orthogonal projection -/
theorem norm_barM_le (hu : IsUnit ((Matrix.fromCols F Z).transpose * Matrix.fromCols F Z).det)
    (v : En d) : ‖mCLM (barM F Z) v‖ ≤ ‖v‖ := by
  have e1 : mCLM (barM F Z) v = v - WithLp.toLp 2 (projM (Matrix.fromCols F Z) *ᵥ
      WithLp.ofLp v) := by
    rw [mCLM_apply, barM, Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  set w : En d := WithLp.toLp 2 (projM (Matrix.fromCols F Z) *ᵥ WithLp.ofLp v) with hw
  have h1 : ⟪v - w, w⟫_ℝ = 0 := by
    obtain ⟨c, hc⟩ := mem_colS.1 (projM_mem (Matrix.fromCols F Z) (WithLp.ofLp v))
    have h2 := transpose_sub_projM hu (WithLp.ofLp v)
    have e2 : v - w = WithLp.toLp 2 ((1 - projM (Matrix.fromCols F Z)) *ᵥ WithLp.ofLp v) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
    rw [e2, hw, hc, inner_toLp_eq_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h2,
      zero_dotProduct]
  rw [e1]
  have h3 : ‖v‖ ^ 2 = ‖v - w‖ ^ 2 + ‖w‖ ^ 2 := by
    have := norm_add_sq_real (v - w) w
    rw [sub_add_cancel, h1] at this
    linarith
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖w‖]) (norm_nonneg _) |>.2

/-- the distance from `D̃ + Q'` is the norm of the bracket -/
theorem barM_dist (v : En d) : ∃ e ∈ colS (Matrix.fromCols F Z), ‖v - e‖ = ‖mCLM (barM F Z) v‖ :=
  ⟨_, projM_mem (Matrix.fromCols F Z) (WithLp.ofLp v), by
    rw [mCLM_apply, barM, Matrix.sub_mulVec, Matrix.one_mulVec]; rfl⟩

/-- the size `C_N (C_φ C_u ‖p̂‖ + τ) r` of the part `H` of the graph (tex 4305-4317) -/
noncomputable def hSize (Cs Cφ Cu Cp τ : ℝ) : ℝ := Cs * (Cφ * Cu * Cp + τ)

variable {dd α c cr τ Cu Cw Cs Cφ Cp : ℝ}

/-- **the part `H` of the graph is `O(r_j)`** (tex 4181-4183, 4300-4317), from the first test -/
theorem norm_H_le (hF : IsUnit (F.transpose * F).det) (hs : SplitBd F N Z Cs)
    (hu : IsUnit ((Matrix.fromCols F Z).transpose * Matrix.fromCols F Z).det)
    (htr : trM F F' N Z) (hCs : 0 ≤ Cs) (hCφ : 0 ≤ Cφ) (hCu : 0 ≤ Cu) (hrj : 0 ≤ c * dd * |α|)
    (hne : dd * α ≠ 0)
    (hφb : ∀ v : En d, |dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v| ≤ Cφ * ‖v‖)
    (hp : ‖(WithLp.toLp 2 pv : En d)‖ ≤ Cp) {u : ℝ} (hu1 : |u| ≤ Cu * (c * dd * |α|))
    (hu2 : ∀ v, ‖((dd * α) • mCLM ((dd * α)⁻¹ • (barM F Z * graphMat F (gH F F' N Z)))) v -
      dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v • (u • WithLp.toLp 2 (barM F Z *ᵥ pv))‖ ≤
        τ * (c * dd * |α|) * ‖v‖) {v : En d} (hv : v ∈ colS F) :
    ‖mCLM (barM F Z) (mCLM (graphMat F (gH F F' N Z)) v) -
        dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v • (u • mCLM (barM F Z) (WithLp.toLp 2 pv))‖ ≤
          τ * (c * dd * |α|) * ‖v‖ ∧
      ‖mCLM (graphMat F (gH F F' N Z)) v‖ ≤ hSize Cs Cφ Cu Cp τ * (c * dd * |α|) * ‖v‖ := by
  have e1 : ((dd * α) • mCLM ((dd * α)⁻¹ • (barM F Z * graphMat F (gH F F' N Z)))) v =
      mCLM (barM F Z) (mCLM (graphMat F (gH F F' N Z)) v) := by
    rw [mCLM_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, mCLM_apply, mCLM_apply, mCLM_apply,
      WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  have h1 := hu2 v
  rw [e1] at h1
  have e2 : (WithLp.toLp 2 (barM F Z *ᵥ pv) : En d) = mCLM (barM F Z) (WithLp.toLp 2 pv) := rfl
  rw [e2] at h1
  refine ⟨h1, ?_⟩
  obtain ⟨t1, t2, t3, t4⟩ := htr
  have h2 : mCLM (graphMat F (gH F F' N Z)) v ∈ colS N := by
    obtain ⟨a, rfl⟩ := mem_colS.1 hv
    rw [mCLM_apply, WithLp.ofLp_toLp, graphMat_mulVec _ hF]
    exact gH_mem t1 t2 t3.sup_eq_top t4.disjoint a
  have h3 := norm_le_barM hs h2
  have h4 : ‖dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v • (u • mCLM (barM F Z)
      (WithLp.toLp 2 pv))‖ ≤ Cφ * ‖v‖ * (Cu * (c * dd * |α|) * Cp) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hφb v) (mul_le_mul hu1 ((norm_barM_le hu _).trans hp) (norm_nonneg _)
      (mul_nonneg hCu hrj)) (by positivity) (by positivity)
  have h5 : ‖mCLM (barM F Z) (mCLM (graphMat F (gH F F' N Z)) v)‖ ≤
      τ * (c * dd * |α|) * ‖v‖ + Cφ * ‖v‖ * (Cu * (c * dd * |α|) * Cp) := by
    have := norm_add_le (mCLM (barM F Z) (mCLM (graphMat F (gH F F' N Z)) v) -
      dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v • (u • mCLM (barM F Z) (WithLp.toLp 2 pv)))
      (dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v • (u • mCLM (barM F Z) (WithLp.toLp 2 pv)))
    rw [sub_add_cancel] at this
    exact this.trans (add_le_add h1 h4)
  calc _ ≤ Cs * _ := h3
    _ ≤ Cs * _ := mul_le_mul_of_nonneg_left h5 hCs
    _ = _ := by rw [hSize]; ring

/-- the matrix of a linear map on the Euclidean model -/
lemma exists_mat (L : En d →L[ℝ] En d) :
    ∃ M : Matrix (Fin d) (Fin d) ℝ, ∀ v : Fin d → ℝ, (WithLp.toLp 2 (M *ᵥ v) : En d) =
      L (WithLp.toLp 2 v) := by
  let T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap ∘ₗ
    L.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
  refine ⟨LinearMap.toMatrix' T, fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]; rfl

/-- a vector of the partner plane is on the graph `x + H x + Δ x`, `x ∈ D̃` (tex 4181) -/
theorem exists_graph_sum {dd α : ℝ} (hF : IsUnit (F.transpose * F).det) (htr : trM F F' N Z)
    (hdd : dd ≠ 0) (hα : α ≠ 0) {y' : En d} (hy : y' ∈ colS F') : ∃ x ∈ colS F,
      y' = x + (mCLM (graphMat F (gH F F' N Z)) x + mCLM (graphMat F (gD F F' N Z)) x) := by
  obtain ⟨x, hx, h1⟩ := exists_graph (J := 0) (D0 := (0 : Matrix (Fin d) (Fin 0) ℝ)) (y := 0)
    (pv := 0) (z₀ := 0) hF htr hdd hα hy
  refine ⟨x, hx, h1.trans ?_⟩
  have hne : dd * α ≠ 0 := mul_ne_zero hdd hα
  have e1 : graphMap (geoOf 0 (0 : Matrix (Fin d) (Fin 0) ℝ) F F' N Z 0 0 0 (dd * α)).H₀
      (mCLM (dd⁻¹ • graphMat F (gD F F' N Z))) α dd =
      mCLM (graphMat F (gH F F' N Z)) + mCLM (graphMat F (gD F F' N Z)) := by
    rw [graphMap]
    change (dd * α) • mCLM ((dd * α)⁻¹ • _) + dd • mCLM (dd⁻¹ • _) = _
    rw [mCLM_smul, mCLM_smul, smul_smul, smul_smul, mul_inv_cancel₀ hne,
      mul_inv_cancel₀ hdd, one_smul, one_smul]
  rw [e1]; rfl

/-- **The first comparison, "in `V̄` to the projected graph, with main vector `u p̂`"** (tex
4460-4462): `D̃' + Q'` is the graph over `D̃ + Q'` of a map `L`, of size `O(r_j)`, equal to
`Ω(·, y) u p̂` up to `τ r_j` modulo `D̃ + Q'` -/
theorem graph_bar (hF : IsUnit (F.transpose * F).det) (hs : SplitBd F N Z Cs)
    (hu : IsUnit ((Matrix.fromCols F Z).transpose * Matrix.fromCols F Z).det)
    (htr : trM F F' N Z) (hCs : 0 ≤ Cs) (hCφ : 0 ≤ Cφ) (hCu : 0 ≤ Cu) (hrj : 0 ≤ c * dd * |α|)
    (hdd : 0 < dd) (hα : α ≠ 0) (hτ : 0 ≤ τ) (hCp : 0 ≤ Cp)
    (hφb : ∀ v : En d, |dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v| ≤ Cφ * ‖v‖)
    (hφ : ∀ v ∈ colS F, dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v = omCLM J v (WithLp.toLp 2 y))
    (hQ : ∀ q ∈ colS Z, ∀ v, omCLM J q v = 0)
    (hp : ‖(WithLp.toLp 2 pv : En d)‖ ≤ Cp) {u : ℝ} (hu1 : |u| ≤ Cu * (c * dd * |α|))
    (hu2 : ∀ v, ‖((dd * α) • mCLM ((dd * α)⁻¹ • (barM F Z * graphMat F (gH F F' N Z)))) v -
      dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v • (u • WithLp.toLp 2 (barM F Z *ᵥ pv))‖ ≤
        τ * (c * dd * |α|) * ‖v‖) :
    ∃ L : En d →L[ℝ] En d,
      (∀ v ∈ colS (Matrix.fromCols F Z),
        ‖L v‖ ≤ hSize Cs Cφ Cu Cp τ * (c * dd * |α|) * (Cs * ‖v‖)) ∧
      (∀ v ∈ colS (Matrix.fromCols F Z), ∃ e ∈ colS (Matrix.fromCols F Z),
        ‖L v - omCLM J v (WithLp.toLp 2 y) • (u • WithLp.toLp 2 pv) - e‖ ≤
          τ * (c * dd * |α|) * (Cs * ‖v‖)) ∧
      (∀ x ∈ colS F' ⊔ colS Z, ∃ v ∈ colS (Matrix.fromCols F Z), x = v + L v) ∧
      Module.finrank ℝ (colS F' ⊔ colS Z : Submodule ℝ (En d)) =
        Module.finrank ℝ (colS (Matrix.fromCols F Z)) := by
  have hne : dd * α ≠ 0 := mul_ne_zero hdd.ne' hα
  have hZle : colS Z ≤ colS (Matrix.fromCols N Z) := by rw [colS_fromCols]; exact le_sup_right
  have hL : ∀ x ∈ colS F, ∀ q ∈ colS Z,
      projAlong (colS F) (colS (Matrix.fromCols N Z)) (x + q) = x := fun x hx q hq =>
    projAlong_add htr.2.2.1 hx (hZle hq)
  have hb := fun {v} => norm_H_le (J := J) (y := y) (v := v) hF hs hu htr hCs hCφ hCu hrj hne hφb hp
    hu1 hu2
  have hxq : ∀ x ∈ colS F, ∀ q ∈ colS Z, ‖x‖ ≤ Cs * ‖x + q‖ := fun x hx q hq => by
    have := hs x hx q hq 0 (Submodule.zero_mem _)
    rw [add_zero, norm_zero, add_zero] at this
    linarith [norm_nonneg q]
  have hSz : 0 ≤ hSize Cs Cφ Cu Cp τ * (c * dd * |α|) :=
    mul_nonneg (mul_nonneg hCs (add_nonneg (mul_nonneg (mul_nonneg hCφ hCu) hCp) hτ)) hrj
  refine ⟨(mCLM (graphMat F (gH F F' N Z))).comp
    (projAlong (colS F) (colS (Matrix.fromCols N Z))), fun v hv => ?_, fun v hv => ?_,
      fun x hx => ?_, ?_⟩
  · rw [colS_fromCols] at hv
    obtain ⟨x, hx, q, hq, rfl⟩ := Submodule.mem_sup.1 hv
    rw [ContinuousLinearMap.comp_apply, hL x hx q hq]
    exact (hb hx).2.trans (mul_le_mul_of_nonneg_left (hxq x hx q hq) hSz)
  · rw [colS_fromCols] at hv
    obtain ⟨x, hx, q, hq, rfl⟩ := Submodule.mem_sup.1 hv
    rw [ContinuousLinearMap.comp_apply, hL x hx q hq, map_add, _root_.add_apply, hQ q hq, add_zero,
      ← hφ x hx]
    obtain ⟨e, he, h1⟩ := barM_dist (F := F) (Z := Z) (mCLM (graphMat F (gH F F' N Z)) x -
      dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) x • (u • WithLp.toLp 2 pv))
    refine ⟨e, he, h1.le.trans ?_⟩
    rw [map_sub, map_smul, map_smul]
    exact (hb hx).1.trans (mul_le_mul_of_nonneg_left (hxq x hx q hq) (mul_nonneg hτ hrj))
  · obtain ⟨y', hy', q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨x, hx, h1⟩ := exists_graph_sum hF htr hdd.ne' hα hy'
    have hD : mCLM (graphMat F (gD F F' N Z)) x ∈ colS Z := by
      rw [mCLM_apply, graphMat, ← Matrix.mulVec_mulVec]; exact gD_mem F F' N Z _
    refine ⟨x + (mCLM (graphMat F (gD F F' N Z)) x + q), ?_, ?_⟩
    · rw [colS_fromCols]
      exact Submodule.add_mem_sup hx (Submodule.add_mem _ hD hq)
    · rw [ContinuousLinearMap.comp_apply, hL x hx _ (Submodule.add_mem _ hD hq), h1]
      abel
  · have hZi := inj_right htr.1
    have hd1 : Disjoint (colS F') (colS Z) := htr.2.2.2.disjoint.mono_right hZle
    have hd2 : Disjoint (colS F) (colS Z) := htr.2.2.1.disjoint.mono_right hZle
    have h1 := finrank_colS (inj_fromCols htr.2.1 hZi hd1)
    have h2 := finrank_colS (inj_fromCols (inj_of_gram_unit hF) hZi hd2)
    rw [← colS_fromCols, h1, h2]

/-- **The second comparison, "in `V` to the full graph, with main vector `w` alone"** (tex
4463-4465, 4478-4480): `D̃'` is the graph over `D̃` of a map `L = H + Δ`, small, equal to `Ω(·, y)
w`
up to `τ t_j + O(r_j)`, with `w = Δ x ∈ Q'`, `‖w‖ ≪ t_j` -/
theorem graph_full (hF : IsUnit (F.transpose * F).det) (hs : SplitBd F N Z Cs)
    (hu : IsUnit ((Matrix.fromCols F Z).transpose * Matrix.fromCols F Z).det)
    (htr : trM F F' N Z) (hCs : 0 ≤ Cs) (hCφ : 0 ≤ Cφ) (hCu : 0 ≤ Cu) (hrj : 0 ≤ c * dd * |α|)
    (hdd : 0 < dd) (hα : α ≠ 0)
    (hφb : ∀ v : En d, |dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v| ≤ Cφ * ‖v‖)
    (hφ : ∀ v ∈ colS F, dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v = omCLM J v (WithLp.toLp 2 y))
    (hp : ‖(WithLp.toLp 2 pv : En d)‖ ≤ Cp) {x₀ : En d} {u : ℝ} (hu1 : |u| ≤ Cu * (c * dd * |α|))
    (hu2 : ∀ v, ‖((dd * α) • mCLM ((dd * α)⁻¹ • (barM F Z * graphMat F (gH F F' N Z)))) v -
      dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v • (u • WithLp.toLp 2 (barM F Z *ᵥ pv))‖ ≤
        τ * (c * dd * |α|) * ‖v‖)
    (hw1 : ‖(dd • mCLM (dd⁻¹ • graphMat F (gD F F' N Z))) x₀‖ ≤ Cw * (cr * dd))
    (hw2 : ∀ v, ‖(dd • mCLM (dd⁻¹ • graphMat F (gD F F' N Z))) v -
      dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v •
        (dd • mCLM (dd⁻¹ • graphMat F (gD F F' N Z))) x₀‖ ≤ τ * (cr * dd) * ‖v‖) :
    ∃ (L : En d →L[ℝ] En d) (w : En d), w ∈ colS Z ∧ ‖w‖ ≤ Cw * (cr * dd) ∧
      (∀ v ∈ colS F, ‖L v‖ ≤ (hSize Cs Cφ Cu Cp τ * (c * dd * |α|) +
        (Cφ * Cw + τ) * (cr * dd)) * ‖v‖) ∧
      (∀ v ∈ colS F, ‖L v - omCLM J v (WithLp.toLp 2 y) • w‖ ≤
        (τ * (cr * dd) + hSize Cs Cφ Cu Cp τ * (c * dd * |α|)) * ‖v‖) ∧
      (∀ x ∈ colS F', ∃ v ∈ colS F, x = v + L v) ∧
      Module.finrank ℝ (colS F') = Module.finrank ℝ (colS F) := by
  have hne : dd * α ≠ 0 := mul_ne_zero hdd.ne' hα
  have e0 : dd • mCLM (dd⁻¹ • graphMat F (gD F F' N Z)) = mCLM (graphMat F (gD F F' N Z)) := by
    rw [mCLM_smul, smul_smul, mul_inv_cancel₀ hdd.ne', one_smul]
  rw [e0] at hw1 hw2
  have hb := fun {v} => norm_H_le (J := J) (y := y) (v := v) hF hs hu htr hCs hCφ hCu hrj hne hφb hp
    hu1 hu2
  set H := mCLM (graphMat F (gH F F' N Z)) with hH
  set Del := mCLM (graphMat F (gD F F' N Z)) with hDel
  have hDe : ∀ v, ‖Del v‖ ≤ (Cφ * Cw + τ) * (cr * dd) * ‖v‖ := fun v => by
    have h1 := norm_add_le (Del v - dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v • Del x₀)
      (dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v • Del x₀)
    rw [sub_add_cancel] at h1
    have h2 : ‖dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v • Del x₀‖ ≤
        Cφ * ‖v‖ * (Cw * (cr * dd)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hφb v) hw1 (norm_nonneg _) (by positivity)
    calc _ ≤ _ := h1.trans (add_le_add (hw2 v) h2)
      _ = _ := by ring
  refine ⟨H + Del, Del x₀, ?_, hw1, fun v hv => ?_, fun v hv => ?_, fun y' hy' => ?_, ?_⟩
  · rw [hDel, mCLM_apply, graphMat, ← Matrix.mulVec_mulVec]; exact gD_mem F F' N Z _
  · rw [_root_.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hb hv).2 (hDe v))
  · rw [_root_.add_apply, ← hφ v hv, add_sub_assoc, add_mul, add_comm (τ * (cr * dd) * ‖v‖)]
    exact (norm_add_le _ _).trans (add_le_add (hb hv).2 (hw2 v))
  · obtain ⟨x, hx, h1⟩ := exists_graph_sum hF htr hdd.ne' hα hy'
    exact ⟨x, hx, h1⟩
  · rw [finrank_colS htr.2.1, finrank_colS (inj_of_gram_unit hF)]

end Tests

end Sat15Mix
end RationalBilliards
