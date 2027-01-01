/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.SuccessorMainTerm

/-!
# Planes close to a plane are small graphs over it

Paper, tex 3063–3080: "Use a common small second-row patch.  Write `P'` as the graph of
`H : P → 𝒩_a` … and `D'` as the graph of `h₀ = H + Δ : D → 𝒩_a ⊕ Q`,
`‖H‖ ≪ c D_j, ‖Δ‖ ≪ c_r d + c D_j`".

Here they are linear algebra, for two frames `F`, `F'` (the planes `D`, `D'`) and a number `κ` with
`|F c| ≤ κ |πF c|` on the complement of `ker (πF)` ("compact lifted flag bounds", tex 3081–3083).

* `exists_near`: the vector of `D` that has the same pairings as `u` is at most `c_V (1 + κ) |u|`;
* `isUnit_annL_of_near`: if every vector of `D'` has distance `≤ δ |v|` to `D` and `δ` is small
against
  `κ`, then `D'` is transversal to `𝒩_a ⊕ Q'`;
* `gIncN_le_of_near`: then `|h₀ c| ≤ 2 (1 + c_V (1 + κ)) δ |F c|`;
* `absP_gIncN_le_of_near`: if the absolute planes are within `δ_A`, `|π h₀ c| ≤ C δ_A |πF c|`.

* `distTo_le_of_projCoord`, `abs_projCoord_le`, `abs_mid_sub_le`: planes in the entries of their
  projectors (as in `Sec11_Relative/MessageKeys.lean`, which is later in the import order).
-/

open Set Matrix
open scoped Topology

namespace RationalBilliards
namespace Sat15Disc

open Dynamics Thm18 Sat10Len Sat13Disc RelPrefix58 StageIncV3 ChartRestStage

section Proj

variable {d : ℕ}

/-- **planes with close projectors are close**: if the entries of the orthogonal projectors differ
by
at most `s`, every vector of `F` has distance at most `d² s ‖v‖` to `E` -/
theorem distTo_le_of_projCoord {E F : Submodule ℝ (Fin d → ℝ)} {s : ℝ}
    (h : ∀ i, |projCoord rfl E i - projCoord rfl F i| ≤ s) :
    ∀ v ∈ F, distTo E v ≤ (d * d * s) * eucl v := by
  intro v hv
  set PE := (E.map (toE d).toLinearMap).starProjection with hPE
  set PF := (F.map (toE d).toLinearMap).starProjection with hPF
  set x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v with hx
  have h1 : PF x = x := Submodule.starProjection_eq_self_iff.2 ⟨v, hv, rfl⟩
  obtain ⟨e, he, hee⟩ := (E.map (toE d).toLinearMap).starProjection_apply_mem x
  have h2 : distTo E v ≤ ‖x - PE x‖ := by
    refine (distTo_le E v he).trans (le_of_eq ?_)
    rw [eucl_eq_norm, WithLp.toLp_sub]
    exact congrArg (fun y => ‖x - y‖) hee
  have h3 : ∀ r c : Fin d, |(PE (EuclideanSpace.single c 1)) r -
      (PF (EuclideanSpace.single c 1)) r| ≤ s := fun r c => by
    have h4 := h (finProdFinEquiv (r, c))
    simpa [projCoord, hPE, hPF] using h4
  have hxs : x = ∑ c, v c • EuclideanSpace.single c (1 : ℝ) := by
    ext r
    simp [hx, Finset.sum_apply, Pi.single_apply]
  have h5 : ∀ r : Fin d, |(PF x - PE x) r| ≤ d * s * eucl v := fun r => by
    have e1 : (PF x - PE x) r = ∑ c, v c * ((PF (EuclideanSpace.single c 1)) r -
        (PE (EuclideanSpace.single c 1)) r) := by
      conv_lhs => rw [hxs]
      simp [map_sum, map_smul, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib]
    rw [e1]
    calc _ ≤ ∑ c, |v c * ((PF (EuclideanSpace.single c 1)) r -
          (PE (EuclideanSpace.single c 1)) r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c : Fin d, eucl v * s := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul]
          refine mul_le_mul ?_ (by rw [abs_sub_comm]; exact h3 r c) (abs_nonneg _) (eucl_nonneg v)
          rw [eucl_eq_norm]
          exact PiLp.norm_apply_le x c
      _ = _ := by simp; ring
  have h6 : ‖PF x - PE x‖ ≤ ∑ r, |(PF x - PE x) r| := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    simp_rw [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  calc distTo E v ≤ ‖x - PE x‖ := h2
    _ = ‖PF x - PE x‖ := by rw [h1]
    _ ≤ ∑ r, |(PF x - PE x) r| := h6
    _ ≤ ∑ _r : Fin d, d * s * eucl v := Finset.sum_le_sum fun r _ => h5 r
    _ = _ := by simp; ring

/-- the entries of an orthogonal projector are bounded by one -/
theorem abs_projCoord_le (Pl : Submodule ℝ (Fin d → ℝ)) (i : Fin (d * d)) :
    |projCoord rfl Pl i| ≤ 1 := by
  unfold projCoord
  simp only
  refine (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le _ _).trans ?_)
  refine (Submodule.norm_starProjection_apply_le _ _).trans ?_
  simp

/-- the middle of the cell of a number is within the side of the number -/
lemma abs_mid_sub_le {M : ℝ} (hM : 0 < M) (x : ℝ) : |((⌊x / M⌋ : ℝ) + 1 / 2) * M - x| ≤ M := by
  have h1 := Int.floor_le (x / M)
  have h2 := Int.lt_floor_add_one (x / M)
  rw [le_div_iff₀ hM] at h1
  rw [div_lt_iff₀ hM] at h2
  rw [abs_le]
  constructor <;> nlinarith

end Proj

/-- the distance to a subspace is attained -/
lemma exists_eucl_sub_eq {d : ℕ} (E : Submodule ℝ (Fin d → ℝ)) (v : Fin d → ℝ) :
    ∃ e ∈ E, eucl (v - e) = distTo E v := by
  set E' := E.map (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap with hE'
  obtain ⟨e, he, hee⟩ := E'.starProjection_apply_mem (WithLp.toLp 2 v)
  have hee' : WithLp.toLp 2 e = E'.starProjection (WithLp.toLp 2 v) := hee
  refine ⟨e, he, le_antisymm (le_distTo fun e' he' => ?_) (distTo_le E v he)⟩
  have h1 := E'.starProjection_minimal (WithLp.toLp 2 v)
  have h2 : eucl (v - e) = ‖WithLp.toLp 2 v - E'.starProjection (WithLp.toLp 2 v)‖ := by
    rw [eucl_eq_norm, WithLp.toLp_sub, hee']
  rw [h2, h1, eucl_eq_norm, WithLp.toLp_sub]
  exact ciInf_le (f := fun x : E' => ‖WithLp.toLp 2 v - (x : EuclideanSpace ℝ (Fin d))‖)
    ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ ⟨WithLp.toLp 2 e', ⟨e', he', rfl⟩⟩

variable (V : VModel) {q : ℕ}

/-- the vector of `K` with given kernel coordinates -/
def relIn : (Fin V.r → ℝ) →ₗ[ℝ] (Fin V.dV → ℝ) :=
  V.adapt.symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _

/-- a vector is the sum of its two parts -/
lemma split_eq (v : Fin V.dV → ℝ) : v = V.incl (V.absP v) + relIn V (relP V v) := by
  show v = V.adapt.symm ((V.adapt v).1, 0) + V.adapt.symm (0, (V.adapt v).2)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, LinearEquiv.symm_apply_apply]

/-- the constants of the linear model -/
noncomputable def cRP : ℝ := entrySum (LinearMap.toMatrix' (relP V))

/-- the constants of the linear model -/
noncomputable def cRI : ℝ := entrySum (LinearMap.toMatrix' (relIn V))

lemma cRP_nonneg : 0 ≤ cRP V := entrySum_nonneg _
lemma cRI_nonneg : 0 ≤ cRI V := entrySum_nonneg _

lemma eucl_relP_le (v : Fin V.dV → ℝ) : eucl (relP V v) ≤ cRP V * eucl v := by
  have h := eucl_mulVec_le (LinearMap.toMatrix' (relP V)) v
  rwa [LinearMap.toMatrix'_mulVec] at h

lemma eucl_relIn_le (a : Fin V.r → ℝ) : eucl (relIn V a) ≤ cRI V * eucl a := by
  have h := eucl_mulVec_le (LinearMap.toMatrix' (relIn V)) a
  rwa [LinearMap.toMatrix'_mulVec] at h

/-- the constant of `exists_near` -/
noncomputable def cV : ℝ :=
  (1 + cRI V * cRP V) * (cIn V * cAP V) + cRI V * cRP V

lemma cV_nonneg : 0 ≤ cV V := by
  have := cRP_nonneg V; have := cRI_nonneg V; have := cIn_nonneg V; have := cAP_nonneg V
  unfold cV; positivity

/-- a vector is orthogonal to a difference: the size of a projection -/
lemma eucl_le_of_dot {n : ℕ} {x u : Fin n → ℝ} (h : x ⬝ᵥ x = x ⬝ᵥ u) : eucl x ≤ eucl u := by
  have h1 : eucl x ^ 2 ≤ eucl x * eucl u := by
    rw [MixedCase.eucl_sq, h, eucl_eq_norm, eucl_eq_norm]
    have h2 := real_inner_le_norm (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 u)
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using h2
  rcases (eucl_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]; exact eucl_nonneg u
  · nlinarith

variable {V}
variable {F F' : Matrix (Fin V.dV) (Fin q) ℝ} {κ : ℝ}

/-- the lower bound of `π` on the complement of `ker (πF)` in the coefficients of the frame -/
def LowBd (V : VModel) (F : Matrix (Fin V.dV) (Fin q) ℝ) (κ : ℝ) : Prop :=
  ∀ c : Fin q → ℝ, (∀ z, V.absP (F *ᵥ z) = 0 → c ⬝ᵥ z = 0) →
    eucl (F *ᵥ c) ≤ κ * eucl (V.incl (V.absP (F *ᵥ c)))

/-- the coefficients split along `ker (πF)` -/
lemma exists_split (F : Matrix (Fin V.dV) (Fin q) ℝ) (c : Fin q → ℝ) :
    ∃ z c₂, c = c₂ + z ∧ V.absP (F *ᵥ z) = 0 ∧
      ∀ z', V.absP (F *ᵥ z') = 0 → c₂ ⬝ᵥ z' = 0 := by
  set N := (LinearMap.ker (V.absP ∘ₗ F.mulVecLin)).map
    (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toLinearMap with hN
  obtain ⟨z, hz, hzz⟩ := N.starProjection_apply_mem (WithLp.toLp 2 c)
  have hzz' : WithLp.toLp 2 z = N.starProjection (WithLp.toLp 2 c) := hzz
  refine ⟨z, c - z, by abel, hz, fun z' hz' => ?_⟩
  have h1 := N.sub_starProjection_mem_orthogonal (WithLp.toLp 2 c)
  have h2 := (Submodule.mem_orthogonal _ _).1 h1 (WithLp.toLp 2 z') ⟨z', hz', rfl⟩
  rw [← hzz', ← WithLp.toLp_sub] at h2
  simpa [PiLp.inner_apply, dotProduct, mul_comm] using h2

/-- **the vector of `D` with the pairings of `u`** is bounded by `u` -/
theorem exists_near (hF : Function.Injective F.mulVec) (hκ0 : 0 ≤ κ) (hκ : LowBd V F κ)
    (u : Fin V.dV → ℝ) : ∃ c, (∀ e, annB V F e (u - F *ᵥ c) = 0) ∧
      eucl (F *ᵥ c) ≤ cV V * (1 + κ) * eucl u := by
  have hU := isUnit_annL_self V hF
  set b : Fin q → ℝ := fun i => annB V F (Pi.single i 1) u with hb
  have hbe : ∀ e, annB V F e u = e ⬝ᵥ b := fun e => by
    conv_lhs => rw [show e = ∑ i, e i • (Pi.single i 1 : Fin q → ℝ) by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rfl
  set c := (annL V F F)⁻¹ *ᵥ b with hc
  have h0 : ∀ e, annB V F e (u - F *ᵥ c) = 0 := fun e => by
    rw [map_sub, hbe, ← annL_mulVec, hc, mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, one_mulVec,
      sub_self]
  refine ⟨c, h0, ?_⟩
  obtain ⟨p1, p2⟩ := perp_of_annB V h0
  obtain ⟨z, c₂, hcz, hz, hc₂⟩ := exists_split F c
  have a1 : F *ᵥ c = F *ᵥ c₂ + F *ᵥ z := by rw [hcz, mulVec_add]
  have a2 : V.absP (F *ᵥ c) = V.absP (F *ᵥ c₂) := by rw [a1, map_add, hz, add_zero]
  have b1 : eucl (V.absP (F *ᵥ c)) ≤ eucl (V.absP u) := eucl_le_of_dot (by
    have := p1 c
    rw [map_sub, dotProduct_sub] at this; linarith)
  have b2 : eucl (F *ᵥ c₂) ≤ κ * (cIn V * (cAP V * eucl u)) :=
    (hκ c₂ hc₂).trans (mul_le_mul_of_nonneg_left ((eucl_incl_le V _).trans
      (mul_le_mul_of_nonneg_left (by rw [← a2]; exact b1.trans (eucl_absP_le V u))
        (cIn_nonneg V))) hκ0)
  have b3 : eucl (relP V (F *ᵥ z)) ≤ eucl (relP V (u - F *ᵥ c₂)) := eucl_le_of_dot (by
    have := p2 z hz
    rw [a1, ← sub_sub, map_sub, dotProduct_sub] at this; linarith)
  have b4 : eucl (u - F *ᵥ c₂) ≤ eucl u + eucl (F *ᵥ c₂) := by
    rw [eucl_eq_norm, eucl_eq_norm, eucl_eq_norm, WithLp.toLp_sub]; exact norm_sub_le _ _
  have b5 : eucl (F *ᵥ z) ≤ cRI V * (cRP V * (eucl u + eucl (F *ᵥ c₂))) := by
    have e : F *ᵥ z = relIn V (relP V (F *ᵥ z)) := by
      conv_lhs => rw [split_eq V (F *ᵥ z), hz, map_zero, zero_add]
    rw [e]
    refine (eucl_relIn_le V _).trans (mul_le_mul_of_nonneg_left ?_ (cRI_nonneg V))
    exact b3.trans ((eucl_relP_le V _).trans (mul_le_mul_of_nonneg_left b4 (cRP_nonneg V)))
  have hu := eucl_nonneg u
  have n1 := cRP_nonneg V; have n2 := cRI_nonneg V; have n3 := cIn_nonneg V
  have n4 := cAP_nonneg V
  rw [a1]
  refine (eucl_add_le _ _).trans ?_
  have n5 : 0 ≤ cRI V * cRP V := mul_nonneg n2 n1
  have n6 : 0 ≤ cIn V * cAP V := mul_nonneg n3 n4
  calc eucl (F *ᵥ c₂) + eucl (F *ᵥ z)
      ≤ (1 + cRI V * cRP V) * eucl (F *ᵥ c₂) + cRI V * cRP V * eucl u := by nlinarith
    _ ≤ (1 + cRI V * cRP V) * (κ * (cIn V * (cAP V * eucl u))) + cRI V * cRP V * eucl u := by
        gcongr
    _ ≤ _ := by
        have h1 : 0 ≤ (1 + cRI V * cRP V) * (cIn V * cAP V) * eucl u := by positivity
        have h2 : 0 ≤ cRI V * cRP V * κ * eucl u := by positivity
        unfold cV
        nlinarith

/-- the loss factor of the graph over a close plane -/
noncomputable def θV (V : VModel) (κ : ℝ) : ℝ := 1 + cV V * (1 + κ)

lemma one_le_θV (hκ0 : 0 ≤ κ) : 1 ≤ θV V κ := by
  have := cV_nonneg V
  unfold θV
  have : 0 ≤ cV V * (1 + κ) := by positivity
  linarith

/-- a vector of a close plane, split along `D ⊕ (𝒩_a ⊕ Q')` -/
lemma exists_graph (hF : Function.Injective F.mulVec) (hκ0 : 0 ≤ κ) (hκ : LowBd V F κ) {δ : ℝ}
    {v : Fin V.dV → ℝ} (hv : distTo (LinearMap.range F.mulVecLin) v ≤ δ * eucl v) :
    ∃ c, (∀ e, annB V F e (v - F *ᵥ c) = 0) ∧ eucl (v - F *ᵥ c) ≤ θV V κ * δ * eucl v := by
  obtain ⟨_, ⟨c₀, rfl⟩, hd⟩ := exists_eucl_sub_eq (LinearMap.range F.mulVecLin) v
  have hd' : eucl (v - F *ᵥ c₀) = distTo (LinearMap.range F.mulVecLin) v := hd
  obtain ⟨c₁, h1, h2⟩ := exists_near hF hκ0 hκ (v - F *ᵥ c₀)
  have e : v - F *ᵥ (c₀ + c₁) = v - F *ᵥ c₀ - F *ᵥ c₁ := by rw [mulVec_add]; abel
  refine ⟨c₀ + c₁, fun e' => by rw [e]; exact h1 e', ?_⟩
  have h3 : eucl (v - F *ᵥ c₀ - F *ᵥ c₁) ≤ eucl (v - F *ᵥ c₀) + eucl (F *ᵥ c₁) := by
    rw [eucl_eq_norm, eucl_eq_norm, eucl_eq_norm, WithLp.toLp_sub]; exact norm_sub_le _ _
  rw [e]
  calc _ ≤ eucl (v - F *ᵥ c₀) + cV V * (1 + κ) * eucl (v - F *ᵥ c₀) := by linarith
    _ = θV V κ * eucl (v - F *ᵥ c₀) := by unfold θV; ring
    _ ≤ θV V κ * (δ * eucl v) :=
        mul_le_mul_of_nonneg_left (hd'.trans_le hv) (zero_le_one.trans (one_le_θV hκ0))
    _ = _ := by ring

/-- a vector of `D` in `𝒩_a ⊕ Q'` is zero -/
lemma eq_zero_of_annB (hF : Function.Injective F.mulVec) {c : Fin q → ℝ}
    (h : ∀ e, annB V F e (F *ᵥ c) = 0) : c = 0 := by
  obtain ⟨h2, h3⟩ := perp_of_annB V h
  have h4 := dotProduct_self_eq_zero.1 (h2 c)
  have h5 := dotProduct_self_eq_zero.1 (h3 c h4)
  exact hF (by rw [eq_zero_of_parts V h4 h5, mulVec_zero])

/-- **a close plane is transversal to `𝒩_a ⊕ Q'`** (tex 3063–3067) -/
theorem isUnit_annL_of_near (hF : Function.Injective F.mulVec) (hF' : Function.Injective F'.mulVec)
    (hκ0 : 0 ≤ κ) (hκ : LowBd V F κ) {δ : ℝ} (hδ : θV V κ * δ ≤ 1 / 2)
    (h : ∀ c, distTo (LinearMap.range F.mulVecLin) (F' *ᵥ c) ≤ δ * eucl (F' *ᵥ c)) :
    IsUnit (annL V F F').det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (annL V F F'))).2 fun c' hc => ?_
  have h1 : ∀ e, annB V F e (F' *ᵥ c') = 0 := fun e => by
    rw [← annL_mulVec]
    have : annL V F F' *ᵥ c' = 0 := hc
    rw [this, dotProduct_zero]
  obtain ⟨c, h2, h3⟩ := exists_graph hF hκ0 hκ (h c')
  have h4 : c = 0 := eq_zero_of_annB hF fun e => by
    have := h2 e
    rw [map_sub, h1 e, zero_sub, neg_eq_zero] at this
    exact this
  rw [h4, mulVec_zero, sub_zero] at h3
  have h5 : eucl (F' *ᵥ c') = 0 := by
    have := eucl_nonneg (F' *ᵥ c')
    nlinarith
  rw [eucl_eq_norm] at h5
  have h6 : F' *ᵥ c' = 0 := by simpa using congrArg WithLp.ofLp (norm_eq_zero.1 h5)
  exact hF' (by rw [h6, mulVec_zero])

/-- the partner vector of `F c`: `F c + h₀ c = F' c'` -/
lemma gIncN_split {c : Fin q → ℝ} : ∃ c', F *ᵥ c + gIncN V F F' *ᵥ c = F' *ᵥ c' :=
  ⟨_, gIncN_graph V F F' c⟩

/-- **the increment over a close plane is small** (tex 3065–3068, `‖h₀‖ ≪` the distance) -/
theorem gIncN_le_of_near (hF : Function.Injective F.mulVec) (hF' : Function.Injective F'.mulVec)
    (hκ0 : 0 ≤ κ) (hκ : LowBd V F κ) {δ₀ δ : ℝ} (hδ₀ : θV V κ * δ₀ ≤ 1 / 2)
    (h₀ : ∀ c, distTo (LinearMap.range F.mulVecLin) (F' *ᵥ c) ≤ δ₀ * eucl (F' *ᵥ c))
    (h : ∀ c, distTo (LinearMap.range F.mulVecLin) (F' *ᵥ c) ≤ δ * eucl (F' *ᵥ c))
    (c : Fin q → ℝ) : eucl (gIncN V F F' *ᵥ c) ≤ 2 * θV V κ * δ * eucl (F *ᵥ c) := by
  have htr := isUnit_annL_of_near hF hF' hκ0 hκ hδ₀ h₀
  obtain ⟨c', hc'⟩ := gIncN_split (V := V) (F := F) (F' := F') (c := c)
  obtain ⟨m1, m2⟩ := gIncN_mem V htr c
  have hw : ∀ e, annB V F e (gIncN V F F' *ᵥ c) = 0 := annB_eq_zero V m1 m2
  have key : ∀ {δ}, (∀ c, distTo (LinearMap.range F.mulVecLin) (F' *ᵥ c) ≤ δ * eucl (F' *ᵥ c)) →
      eucl (gIncN V F F' *ᵥ c) ≤ θV V κ * δ * eucl (F' *ᵥ c') := fun {δ} h => by
    obtain ⟨c₁, h2, h3⟩ := exists_graph hF hκ0 hκ (h c')
    have h4 : c - c₁ = 0 := eq_zero_of_annB hF fun e => by
      have h5 := h2 e
      rw [← hc', add_sub_right_comm, map_add, hw e, add_zero, ← mulVec_sub] at h5
      exact h5
    rw [← sub_eq_zero.1 h4, ← hc', add_sub_cancel_left, hc'] at h3
    exact h3
  have a1 := key h₀
  have a2 := key h
  have a3 : eucl (F' *ᵥ c') ≤ eucl (F *ᵥ c) + eucl (gIncN V F F' *ᵥ c) := by
    rw [← hc']; exact eucl_add_le _ _
  have p0 := eucl_nonneg (F *ᵥ c)
  have p1 := eucl_nonneg (gIncN V F F' *ᵥ c)
  have p2 := eucl_nonneg (F' *ᵥ c')
  have a4 : eucl (F' *ᵥ c') ≤ 2 * eucl (F *ᵥ c) := by nlinarith
  rcases le_or_gt 0 δ with hδ | hδ
  · have hθ := zero_le_one.trans (one_le_θV (V := V) hκ0)
    calc _ ≤ θV V κ * δ * eucl (F' *ᵥ c') := a2
      _ ≤ θV V κ * δ * (2 * eucl (F *ᵥ c)) := mul_le_mul_of_nonneg_left a4 (mul_nonneg hθ hδ)
      _ = _ := by ring
  · -- a negative bound: everything vanishes
    have b1 := (distTo_nonneg _ _).trans (h c')
    have b2 : eucl (F' *ᵥ c') = 0 := by nlinarith
    have b3 : F' *ᵥ c' = 0 := by
      rw [eucl_eq_norm] at b2
      simpa using congrArg WithLp.ofLp (norm_eq_zero.1 b2)
    have b4 : c = 0 := eq_zero_of_annB hF fun e => by
      have h5 : F *ᵥ c = -(gIncN V F F' *ᵥ c) := eq_neg_of_add_eq_zero_left (hc'.trans b3)
      rw [h5, map_neg, hw e, neg_zero]
    rw [b4, mulVec_zero, mulVec_zero]
    simp [eucl]

/-- the constant of the absolute part -/
noncomputable def cAbsV (V : VModel) : ℝ := 2 * (cIn V * cAP V)

/-- **the absolute part of the increment is bounded by the distance of the absolute planes**
(tex 3065–3068, `‖H‖ ≪ c D_j`) -/
theorem absP_gIncN_le_of_near (htr : IsUnit (annL V F F').det) {δ₀ δ : ℝ}
    (hδ₀ : cIn V * cAP V * δ₀ ≤ 1 / 2)
    (h₀ : ∀ c, distTo (LinearMap.range (V.incl ∘ₗ V.absP ∘ₗ F.mulVecLin))
      (V.incl (V.absP (F' *ᵥ c))) ≤ δ₀ * eucl (V.incl (V.absP (F' *ᵥ c))))
    (h : ∀ c, distTo (LinearMap.range (V.incl ∘ₗ V.absP ∘ₗ F.mulVecLin))
      (V.incl (V.absP (F' *ᵥ c))) ≤ δ * eucl (V.incl (V.absP (F' *ᵥ c))))
    (hδ : 0 ≤ δ) (c : Fin q → ℝ) : eucl (V.incl (V.absP (gIncN V F F' *ᵥ c))) ≤
      cAbsV V * δ * eucl (V.incl (V.absP (F *ᵥ c))) := by
  obtain ⟨c', hc'⟩ := gIncN_split (V := V) (F := F) (F' := F') (c := c)
  obtain ⟨m1, -⟩ := gIncN_mem V htr c
  set w := V.absP (gIncN V F F' *ᵥ c) with hw
  have e1 : V.absP (F' *ᵥ c') = V.absP (F *ᵥ c) + w := by rw [← hc', map_add]
  have n3 := cIn_nonneg V
  have n4 := cAP_nonneg V
  have key : ∀ {δ}, (∀ c, distTo (LinearMap.range (V.incl ∘ₗ V.absP ∘ₗ F.mulVecLin))
      (V.incl (V.absP (F' *ᵥ c))) ≤ δ * eucl (V.incl (V.absP (F' *ᵥ c)))) →
      eucl (V.incl w) ≤ cIn V * cAP V * δ * eucl (V.incl (V.absP (F' *ᵥ c'))) := fun {δ} h => by
    obtain ⟨_, ⟨c₁, rfl⟩, h2⟩ := exists_eucl_sub_eq (LinearMap.range
      (V.incl ∘ₗ V.absP ∘ₗ F.mulVecLin)) (V.incl (V.absP (F' *ᵥ c')))
    have h3 : eucl (V.incl (V.absP (F' *ᵥ c')) - V.incl (V.absP (F *ᵥ c₁))) ≤
        δ * eucl (V.incl (V.absP (F' *ᵥ c'))) := h2.trans_le (h c')
    have h4 : V.absP (V.incl (V.absP (F' *ᵥ c')) - V.incl (V.absP (F *ᵥ c₁))) =
        w + V.absP (F *ᵥ (c - c₁)) := by
      rw [map_sub, VModel.absP_incl, VModel.absP_incl, e1, mulVec_sub, map_sub]; abel
    have h5 : eucl w ≤ eucl (w + V.absP (F *ᵥ (c - c₁))) := eucl_le_of_dot (by
      rw [dotProduct_add, show w ⬝ᵥ V.absP (F *ᵥ (c - c₁)) = 0 from
        (dotProduct_comm _ _).trans (m1 _), add_zero])
    refine (eucl_incl_le V w).trans ?_
    calc cIn V * eucl w ≤ cIn V * (cAP V * (δ * eucl (V.incl (V.absP (F' *ᵥ c'))))) := by
          refine mul_le_mul_of_nonneg_left (h5.trans ?_) n3
          rw [← h4]
          exact (eucl_absP_le V _).trans (mul_le_mul_of_nonneg_left h3 n4)
      _ = _ := by ring
  have a1 := key h₀
  have a2 := key h
  have a3 : eucl (V.incl (V.absP (F' *ᵥ c'))) ≤ eucl (V.incl (V.absP (F *ᵥ c))) +
      eucl (V.incl w) := by rw [e1, map_add]; exact eucl_add_le _ _
  have p0 := eucl_nonneg (V.incl (V.absP (F *ᵥ c)))
  have p1 := eucl_nonneg (V.incl w)
  have p2 := eucl_nonneg (V.incl (V.absP (F' *ᵥ c')))
  have a4 : eucl (V.incl (V.absP (F' *ᵥ c'))) ≤ 2 * eucl (V.incl (V.absP (F *ᵥ c))) := by nlinarith
  calc _ ≤ cIn V * cAP V * δ * eucl (V.incl (V.absP (F' *ᵥ c'))) := a2
    _ ≤ cIn V * cAP V * δ * (2 * eucl (V.incl (V.absP (F *ᵥ c)))) :=
        mul_le_mul_of_nonneg_left a4 (by positivity)
    _ = _ := by unfold cAbsV; ring

end Sat15Disc
end RationalBilliards
