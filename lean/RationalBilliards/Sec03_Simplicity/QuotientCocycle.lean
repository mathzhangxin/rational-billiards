/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.GrowthFlags

/-!
# The quotient cocycle on `L'/H'` and the transversality of the flags (Section 3.2)

* `quot_bounded`: the quotient cocycle of the growth flag is bounded along `ū_s`, `0 ≤ s ≤ 1` (tex
  1188–1190), at every point.
* `RegularAt`: the decompositions of `ℝ^{2n}` into growth sets at an Oseledets regular point, for
  the
  exponent `λ` (`regularAt_of_metData`: from the Oseledets splitting).
* `quot_subexp`: at a regular point the condition number of the quotient cocycle along `a_{-t}` is
  subexponential (tex 1190–1191: "Each quotient has just one diagonal exponent …, so its condition
  number grows subexponentially").  The bound of the inverse uses the invariance of the symplectic
  form in place of a volume computation.
* `blocks_isUnit`: the backward and the forward flag are transverse at a regular point (tex
  1156–1158).
-/

open MeasureTheory Set Filter Matrix Topology Module
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat7

open Dynamics Moduli Ruelle79 Thm18

/-- the Euclidean norm of `Ruelle79` (there is a second `eucl` in the project) -/
local notation "eucl" => Ruelle79.eucl

lemma aSL_val_01 (t : ℝ) : (SL2.aSL t).1 0 1 = 0 := by simp [SL2.aSL, SL2.a]

section Abstract

variable {d p k : ℕ}

lemma injective_of_orth {Φ : Matrix (Fin d) (Fin p ⊕ Fin k) ℝ} (h : Φᵀ * Φ = 1) :
    Function.Injective Φ.mulVec := by
  intro v w hvw
  have := congrArg (fun u => Φᵀ *ᵥ u) hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

lemma col_dot_of_orth {Φ : Matrix (Fin d) (Fin p ⊕ Fin k) ℝ} (h : Φᵀ * Φ = 1)
    (s t : Fin p ⊕ Fin k) : Φ.col s ⬝ᵥ Φ.col t = if s = t then 1 else 0 := by
  have := congrFun (congrFun h s) t
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  exact this

lemma eucl_col_of_orth {Φ : Matrix (Fin d) (Fin p ⊕ Fin k) ℝ} (h : Φᵀ * Φ = 1)
    (s : Fin p ⊕ Fin k) : eucl (Φ.col s) = 1 := by
  unfold Ruelle79.eucl; rw [col_dot_of_orth h]; simp

/-- the entries of the quotient map in orthonormal frames -/
lemma qCoc_apply {M : Matrix (Fin d) (Fin d) ℝ} {Φx Φy : Matrix (Fin d) (Fin p ⊕ Fin k) ℝ}
    (hy : Φyᵀ * Φy = 1) (i j : Fin k) :
    qCoc M Φx Φy i j = Φy.col (Sum.inr i) ⬝ᵥ (M *ᵥ Φx.col (Sum.inr j)) := by
  have e : (Φy.transpose * Φy)⁻¹ * Φy.transpose * M * Φx = Φyᵀ * (M * Φx) := by
    rw [hy, inv_one, Matrix.one_mul, Matrix.mul_assoc]
  rw [qCoc, e]
  simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.mul_apply]
  rfl

/-- the entries of the inverse quotient map in orthonormal frames -/
lemma qCoc_inv_apply {M M' : Matrix (Fin d) (Fin d) ℝ}
    {Φx Φy : Matrix (Fin d) (Fin p ⊕ Fin k) ℝ} (hx : Φxᵀ * Φx = 1) (hy : Φyᵀ * Φy = 1)
    (hM : M' * M = 1) {gh : Matrix (Fin p) (Fin p) ℝ} {y : Matrix (Fin p) (Fin k) ℝ}
    {gl : Matrix (Fin k) (Fin k) ℝ} (hgh : IsUnit gh.det)
    (h : M * Φx = Φy * frameChange gh y gl) (i j : Fin k) :
    (qCoc M Φx Φy)⁻¹ i j = Φx.col (Sum.inr i) ⬝ᵥ (M' *ᵥ Φy.col (Sum.inr j)) := by
  set C := Φxᵀ * (M' * Φy) with hC
  have h1 : C * frameChange gh y gl = 1 := by
    rw [hC, Matrix.mul_assoc, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc M', hM, Matrix.one_mul, hx]
  rw [← Matrix.fromBlocks_toBlocks C, frameChange, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h1
  obtain ⟨-, -, h21, h22⟩ := h1
  rw [Matrix.mul_zero, add_zero] at h21
  have h3 : C.toBlocks₂₁ = 0 := by
    have := congrArg (· * gh⁻¹) h21
    simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hgh, Matrix.zero_mul] using this
  rw [h3, Matrix.zero_mul, zero_add] at h22
  rw [qCoc_eq_of_frameChange (injective_of_orth hy) h, Matrix.inv_eq_left_inv h22]
  simp only [hC, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.mul_apply]
  rfl

lemma absSum_le_of_entry {M : Matrix (Fin k) (Fin k) ℝ} {b : ℝ} (h : ∀ i j, |M i j| ≤ b) :
    absSum M ≤ (k : ℝ) * (k * b) := by
  unfold absSum
  calc ∑ i, ∑ j, |M i j| ≤ ∑ _i : Fin k, ∑ _j : Fin k, b :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]

/-- `1 ≤ |M| |M⁻¹|` -/
lemma one_le_absSum_mul (hk : 0 < k) {M N : Matrix (Fin k) (Fin k) ℝ} (h : M * N = 1) :
    1 ≤ absSum M * absSum N := by
  let i₀ : Fin k := ⟨0, hk⟩
  have h1 : (1 : ℝ) = ∑ l, M i₀ l * N l i₀ := by
    rw [← Matrix.mul_apply, h, Matrix.one_apply_eq]
  have hM : ∀ l, |M i₀ l| ≤ absSum M := fun l =>
    (Finset.single_le_sum (f := fun j => |M i₀ j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i₀))
  have hN : ∑ l, |N l i₀| ≤ absSum N := Finset.sum_le_sum fun l _ =>
    Finset.single_le_sum (f := fun j => |N l j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i₀)
  calc (1 : ℝ) = |∑ l, M i₀ l * N l i₀| := by rw [← h1, abs_one]
    _ ≤ ∑ l, |M i₀ l * N l i₀| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, absSum M * |N l i₀| := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM l) (abs_nonneg _)
    _ = absSum M * ∑ l, |N l i₀| := by rw [Finset.mul_sum]
    _ ≤ absSum M * absSum N := mul_le_mul_of_nonneg_left hN (absSum_nonneg M)

/-- **Transversality of two flags from the nondegeneracy of the pairings** `H × H'`, `L × L'`. -/
theorem blocks_isUnit {J : Matrix (Fin d) (Fin d) ℝ} {Φ Φ' : Matrix (Fin d) (Fin p ⊕ Fin k) ℝ}
    (hH : ∀ c : Fin p → ℝ, (∀ i, Φ.col (Sum.inl i) ⬝ᵥ
      (J *ᵥ (Φ' *ᵥ Sum.elim c 0)) = 0) → c = 0)
    (hL : ∀ c : Fin p ⊕ Fin k → ℝ, (∀ s, Φ.col s ⬝ᵥ (J *ᵥ (Φ' *ᵥ c)) = 0) → c = 0) :
    IsUnit (gram J Φ Φ').toBlocks₁₁.det ∧ IsUnit (schurAdj J Φ Φ').det := by
  set W := gram J Φ Φ' with hW
  have happ : ∀ (c : Fin p ⊕ Fin k → ℝ) s, (W *ᵥ c) s = Φ.col s ⬝ᵥ (J *ᵥ (Φ' *ᵥ c)) := by
    intro c s
    rw [hW, gram, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hWu : IsUnit W.det := by
    refine (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 ?_)
    intro v w hvw
    refine sub_eq_zero.1 (hL _ fun s => ?_)
    rw [← happ, Matrix.mulVec_sub]
    exact sub_eq_zero.2 (congrFun hvw s)
  have hau : IsUnit W.toBlocks₁₁.det := by
    refine (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 ?_)
    intro v w hvw
    refine sub_eq_zero.1 (hH _ fun i => ?_)
    rw [← happ, ← Matrix.fromBlocks_toBlocks W, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero,
      Matrix.mulVec_sub]
    exact sub_eq_zero.2 (congrFun hvw i)
  refine ⟨hau, ?_⟩
  set a := W.toBlocks₁₁
  have hinv : Invertible a := Matrix.invertibleOfIsUnitDet a hau
  have h1 : W.det = a.det * (W.toBlocks₂₂ - W.toBlocks₂₁ * ⅟a * W.toBlocks₁₂).det := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks W]
    exact Matrix.det_fromBlocks₁₁ _ _ _ _
  have h2 : schurAdj J Φ Φ' = a.det • (W.toBlocks₂₂ - W.toBlocks₂₁ * ⅟a * W.toBlocks₁₂) := by
    have h3 : a.adjugate = a.det • ⅟a := by
      rw [Matrix.invOf_eq_nonsing_inv, Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hau,
        one_smul]
    rw [schurAdj, ← hW, smul_sub]
    congr 1
    change W.toBlocks₂₁ * a.adjugate * W.toBlocks₁₂ = _
    rw [h3, Matrix.mul_smul, Matrix.smul_mul]
  rw [h2, Matrix.det_smul]
  refine (hau.pow _).mul ?_
  rw [h1] at hWu
  exact isUnit_of_mul_isUnit_right hWu

end Abstract

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

section Flag

variable {p k : ℕ} {cH cL : ℝ} {Φ : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin p ⊕ Fin k) ℝ}
  (hΦ : ∀ x ∈ flagSet G cH cL p k, IsFlagFrame (Φ x) (slowSub G cH x) (slowSub G cL x))
include hΦ

lemma col_mem {x : unitAreaLocus A} (hx : x ∈ flagSet G cH cL p k) (s : Fin p ⊕ Fin k) :
    (Φ x).col s ∈ slowSub G cL x := by
  rw [← (hΦ x hx).spanL, Matrix.range_mulVecLin]; exact Submodule.subset_span ⟨s, rfl⟩

/-- the vectors of `H'` are orthogonal to the last `k` columns of the frame -/
lemma inr_dot_of_mem {x : unitAreaLocus A} (hx : x ∈ flagSet G cH cL p k) (i : Fin k)
    {v : Fin (G.V.N - 2) → ℝ} (hv : v ∈ slowSub G cH x) : (Φ x).col (Sum.inr i) ⬝ᵥ v = 0 := by
  rw [← (hΦ x hx).spanH] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [Matrix.mulVecLin_apply, LabelGenFlags.submatrix_inl_mulVec, Matrix.dotProduct_mulVec,
    dotProduct]
  refine Finset.sum_eq_zero fun s _ => ?_
  have e : ((Φ x).col (Sum.inr i) ᵥ* Φ x) s = (Φ x).col (Sum.inr i) ⬝ᵥ (Φ x).col s := rfl
  rw [e, col_dot_of_orth (hΦ x hx).orth]
  rcases s with s | s <;> simp

/-- **the growth flag is equivariant under the lower triangular group** (tex 1186–1187) -/
theorem frame_lower {h : SL(2, ℝ)} (hh : h.1 0 1 = 0) {x : unitAreaLocus A}
    (hx : x ∈ flagSet G cH cL p k) : ∃ gh y gl, IsUnit (gh : Matrix (Fin p) (Fin p) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      G.balCocycle h x * Φ x = Φ (h • x) * frameChange gh y gl := by
  have h1 := hΦ x hx
  have h2 := hΦ _ (smul_mem_flagSet hh hx)
  refine LabelGenFlags.exists_frameChange_of_maps (G.injective_balCocycle h x)
    (injective_of_orth h1.orth) (injective_of_orth h2.orth) (fun c => ?_) (fun c => ?_)
  · have h3 : Φ x *ᵥ c ∈ slowSub G cL x := by rw [← h1.spanL]; exact ⟨c, rfl⟩
    have h4 := mulVec_mem_slowSub hh h3
    rw [← h2.spanL] at h4
    exact h4
  · have h3 : ((Φ x).submatrix id Sum.inl) *ᵥ c ∈ slowSub G cH x := by
      rw [← h1.spanH]; exact ⟨c, rfl⟩
    have h4 := mulVec_mem_slowSub hh h3
    rw [← h2.spanH] at h4
    exact h4

end Flag

/-- **the quotient cocycle is bounded along `ū_s`, `|s| ≤ 1`** (tex 1188–1190), in any orthonormal
frames -/
theorem quot_bounded {p k : ℕ}
    {Φ : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin p ⊕ Fin k) ℝ}
    (horth : ∀ x, (Φ x)ᵀ * Φ x = 1) {s : ℝ} (hs : |s| ≤ 4) (x y : unitAreaLocus A) :
    absSum (qCoc (G.balCocycle (SL2.ubarSL s) x) (Φ x) (Φ y)) ≤ (k : ℝ) * (k * 9) := by
  refine absSum_le_of_entry fun i j => ?_
  rw [qCoc_apply (horth _)]
  refine (SpecBridge.abs_dot_le_eucl _ _).trans ?_
  rw [eucl_col_of_orth (horth _), one_mul]
  refine (G.eucl_balCocycle_ubarSL_le hs x _).trans ?_
  rw [eucl_col_of_orth (horth _), mul_one]

/-- the vectors orthogonal to `L` for the symplectic form -/
def perpForm (L : Submodule ℝ (Fin (G.V.N - 2) → ℝ)) : Submodule ℝ (Fin (G.V.N - 2) → ℝ) where
  carrier := {v | ∀ l ∈ L, l ⬝ᵥ (G.V.Jb *ᵥ v) = 0}
  zero_mem' := fun l _ => by rw [Matrix.mulVec_zero, dotProduct_zero]
  add_mem' := fun {v w} hv hw l hl => by
    rw [Matrix.mulVec_add, dotProduct_add, hv l hl, hw l hl, add_zero]
  smul_mem' := fun a v hv l hl => by
    rw [Matrix.mulVec_smul, dotProduct_smul, hv l hl, smul_zero]

/-- the form is antisymmetric -/
lemma form_swap (v w : Fin (G.V.N - 2) → ℝ) :
    v ⬝ᵥ (G.V.Jb *ᵥ w) = -(w ⬝ᵥ (G.V.Jb *ᵥ v)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.V.Jb_anti, Matrix.neg_mulVec,
    neg_dotProduct, dotProduct_comm]

/-- the form is nondegenerate -/
lemma eq_zero_of_form {S T : Submodule ℝ (Fin (G.V.N - 2) → ℝ)} (hST : ⊤ ≤ S ⊔ T)
    {v : Fin (G.V.N - 2) → ℝ} (h1 : ∀ w ∈ S, w ⬝ᵥ (G.V.Jb *ᵥ v) = 0)
    (h2 : ∀ w ∈ T, w ⬝ᵥ (G.V.Jb *ᵥ v) = 0) : v = 0 := by
  have h3 : ∀ w, w ⬝ᵥ (G.V.Jb *ᵥ v) = 0 := fun w => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hST (Submodule.mem_top (x := w)))
    rw [add_dotProduct, h1 a ha, h2 b hb, add_zero]
  have h4 : G.V.Jb *ᵥ v = 0 := dotProduct_self_eq_zero.1 (h3 _)
  have h5 := congrArg (fun u => G.V.Jbᵀ *ᵥ u) h4
  simpa only [Matrix.mulVec_mulVec, G.V.Jb_orth, Matrix.one_mulVec, Matrix.mulVec_zero] using h5

variable (G) in
/-- **Regularity at a point for the exponent `lam`** (thresholds `cH = -lam - δ`, `cL = -lam + δ`):
the space is a sum of growth sets, in the four ways used below. -/
structure RegularAt (lam δ : ℝ) (x : unitAreaLocus A) : Prop where
  low : slowSub G (-lam + δ) x ≤ slowSub G (-lam - δ) x ⊔ bslowSub G lam x
  dual : ⊤ ≤ bslowSub G (-lam) x ⊔ perpForm (slowSub G (-lam + δ) x)
  transH : ⊤ ≤ slowSub G lam x ⊔ bslowSub G (-lam - δ) x
  transL : ⊤ ≤ slowSub G (lam - 2 * δ) x ⊔ bslowSub G (-lam + δ) x

/-! ### Regularity from the Oseledets splitting -/

section MET

variable (D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) (G.balCocycle (SL2.aSL 1)))
  {x : unitAreaLocus A} (hx : x ∈ D.Δ)
include hx

lemma W_le_slowSub {r : ℕ} {c : ℝ} (hc : D.lam x r ≤ c) : D.W x r ≤ slowSub G c x := by
  intro v hv
  by_cases hv0 : v = 0
  · rw [hv0]; exact Submodule.zero_mem _
  refine G.mem_slowB_of_rate (a := D.lam x r) ?_ hc
  refine (D.rate_nat hx hv hv0).congr fun n => ?_
  have e : iter (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
      (G.balCocycle (SL2.aSL 1)) n x = G.balCocycle (SL2.aSL (n : ℝ)) x := G.iter_balCocycle x n
  rw [e]

lemma W_le_bslowSub {r : ℕ} {c : ℝ} (hc : -D.lam x r ≤ c) : D.W x r ≤ bslowSub G c x := by
  intro v hv
  by_cases hv0 : v = 0
  · rw [hv0]; exact Submodule.zero_mem _
  refine mem_bslowSub.2 (G.mem_slowB_of_rate (a := -D.lam x r) ?_ hc)
  have h := (D.rate_atBot x hx r v hv hv0).comp
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℤ)))
  refine h.neg.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [eucl_bwd, G.iterZ_neg_balCocycle x n]
  push_cast
  rw [div_neg, neg_neg]

lemma top_le_of_W {S : Submodule ℝ (Fin (G.V.N - 2) → ℝ)} (h : ∀ r < D.s x, D.W x r ≤ S) :
    ⊤ ≤ S := by
  rw [← D.iSup_eq_top x hx]
  refine iSup_le fun r => ?_
  by_cases hr : r < D.s x
  · exact h r hr
  · rw [D.W_eq_bot x hx r (not_lt.1 hr)]; exact bot_le

/-- **Regularity from the Oseledets splitting**, when the exponents at `x` avoid the punctured
`2δ`-neighbourhoods of `±lam`. -/
theorem regularAt_of_metData {lam δ : ℝ} (hδ : 0 < δ) (hlam : 2 * δ < lam)
    (h1 : ∀ r < D.s x, D.lam x r ≤ lam - 2 * δ ∨ D.lam x r = lam ∨ lam + 2 * δ ≤ D.lam x r)
    (h2 : ∀ r < D.s x, D.lam x r ≤ -lam - 2 * δ ∨ D.lam x r = -lam ∨ -lam + 2 * δ ≤ D.lam x r) :
    RegularAt G lam δ x where
  low := by
    -- `P` the sum of the summands with exponents above `-lam`, `N` the rest
    have hN : ⊤ ≤ (⨆ r : {r // r < D.s x ∧ -lam + 2 * δ ≤ D.lam x r}, D.W x r) ⊔
        (⨆ r : {r // r < D.s x ∧ D.lam x r ≤ -lam}, D.W x r) := by
      refine top_le_of_W D hx fun r hr => ?_
      rcases h2 r hr with h | h | h
      · exact le_sup_of_le_right (le_iSup (fun r : {r // r < D.s x ∧ D.lam x r ≤ -lam} => D.W x r)
          ⟨r, hr, by linarith⟩)
      · exact le_sup_of_le_right (le_iSup (fun r : {r // r < D.s x ∧ D.lam x r ≤ -lam} => D.W x r)
          ⟨r, hr, h.le⟩)
      · exact le_sup_of_le_left (le_iSup
          (fun r : {r // r < D.s x ∧ -lam + 2 * δ ≤ D.lam x r} => D.W x r) ⟨r, hr, h⟩)
    have hNs : (⨆ r : {r // r < D.s x ∧ D.lam x r ≤ -lam}, D.W x r) ≤ slowSub G (-lam) x :=
      iSup_le fun r => W_le_slowSub D hx r.2.2
    have hPb : (⨆ r : {r // r < D.s x ∧ -lam + 2 * δ ≤ D.lam x r}, D.W x r) ≤
        bslowSub G (lam - 2 * δ) x := iSup_le fun r => W_le_bslowSub D hx (by linarith [r.2.2])
    intro v hv
    obtain ⟨q, hq, n, hn, rfl⟩ := Submodule.mem_sup.1 (hN (Submodule.mem_top (x := v)))
    have hq' : q ∈ slowSub G (-lam + δ) x := by
      have h3 := Submodule.sub_mem _ hv (slowSub_mono (by linarith) x (hNs hn))
      rwa [add_sub_cancel_right] at h3
    have hS : ⊤ ≤ slowSub G (lam - 2 * δ) x ⊔ bslowSub G (-lam) x := by
      refine top_le_of_W D hx fun r hr => ?_
      rcases h1 r hr with h | h | h
      · exact le_sup_of_le_left (W_le_slowSub D hx h)
      · exact le_sup_of_le_right (W_le_bslowSub D hx (by linarith))
      · exact le_sup_of_le_right (W_le_bslowSub D hx (by linarith))
    have hq0 : q = 0 := eq_zero_of_form hS
      (fun w hw => form_eq_zero_of_slow (by linarith) hw hq')
      (fun w hw => form_eq_zero_of_bslow (by linarith) hw (hPb hq))
    rw [hq0, zero_add]
    refine (iSup_le fun r => ?_ : (⨆ r : {r // r < D.s x ∧ D.lam x r ≤ -lam}, D.W x r) ≤ _) hn
    rcases h2 r r.2.1 with h | h | h
    · exact le_sup_of_le_left (W_le_slowSub D hx (by linarith))
    · exact le_sup_of_le_right (W_le_bslowSub D hx (by linarith))
    · exact absurd r.2.2 (by linarith)
  dual := by
    refine top_le_of_W D hx fun r hr => ?_
    rcases h1 r hr with h | h | h
    · refine le_sup_of_le_right fun v hv l hl => ?_
      exact form_eq_zero_of_slow (by linarith) hl (W_le_slowSub D hx h hv)
    · exact le_sup_of_le_left (W_le_bslowSub D hx (by linarith))
    · exact le_sup_of_le_left (W_le_bslowSub D hx (by linarith))
  transH := by
    refine top_le_of_W D hx fun r hr => ?_
    rcases h1 r hr with h | h | h
    · exact le_sup_of_le_left (W_le_slowSub D hx (by linarith))
    · exact le_sup_of_le_left (W_le_slowSub D hx h.le)
    · exact le_sup_of_le_right (W_le_bslowSub D hx (by linarith))
  transL := by
    refine top_le_of_W D hx fun r hr => ?_
    rcases h1 r hr with h | h | h
    · exact le_sup_of_le_left (W_le_slowSub D hx h)
    · exact le_sup_of_le_right (W_le_bslowSub D hx (by linarith))
    · exact le_sup_of_le_right (W_le_bslowSub D hx (by linarith))

/-- **the dimension of a growth set** at a regular point: the number of exponents below the
threshold -/
theorem finrank_slowSub {c : ℝ} (hc : ∀ r < D.s x, D.lam x r ≠ c) :
    finrank ℝ (slowSub G c x) = ∑ r ∈ (Finset.range (D.s x)).filter (fun r => D.lam x r < c),
      finrank ℝ (D.W x r) := by
  classical
  have hex : ∃ l, ∀ r, l ≤ r → r < D.s x → c < D.lam x r := ⟨D.s x, fun r h h' => by omega⟩
  set l := Nat.find hex with hl
  have hhigh := Nat.find_spec hex
  have hls : l ≤ D.s x := Nat.find_min' hex fun r h h' => by omega
  have hlow : ∀ r < l, D.lam x r < c := by
    intro r hr
    have h1 := Nat.find_min hex hr
    push Not at h1
    obtain ⟨r', hr', hr's, hle⟩ := h1
    have h2 : D.lam x r' < c := lt_of_le_of_ne hle (hc r' hr's)
    rcases hr'.lt_or_eq with h | h
    · exact (D.lam_strictMono x hx r r' h hr's).trans h2
    · rwa [h]
  have h1 : slowSub G c x = D.fwd x l := by
    ext v; exact Cover.slowB_iff_fwd D hx hlow hhigh v
  rw [h1, D.finrank_fwd hx hls]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [Finset.mem_range, Finset.mem_filter]
  constructor
  · intro h; exact ⟨h.trans_le hls, hlow r h⟩
  · rintro ⟨h, h'⟩
    by_contra hcon
    exact absurd h' (not_lt.2 (hhigh r (not_lt.1 hcon) h).le)

end MET

/-! ### Subexponential condition number -/

section Quot

variable {p k : ℕ} {lam δ : ℝ}
  {Φ : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin p ⊕ Fin k) ℝ}
  (hΦ : ∀ x ∈ flagSet G (-lam - δ) (-lam + δ) p k,
    IsFlagFrame (Φ x) (slowSub G (-lam - δ) x) (slowSub G (-lam + δ) x))
include hΦ

/-- the entries of the quotient cocycle along `a_{-t}` grow at most like `e^{(lam + ε) t}` -/
theorem quot_upper {x : unitAreaLocus A} (hx : x ∈ flagSet G (-lam - δ) (-lam + δ) p k)
    (hr : RegularAt G lam δ x) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
      ∀ i j, |qCoc (G.balCocycle (SL2.aSL (-t)) x) (Φ x) (Φ (SL2.aSL (-t) • x)) i j| ≤
        C * Real.exp ((lam + ε) * t) := by
  have h1 : ∀ j : Fin k, ∃ h ∈ slowSub G (-lam - δ) x, ∃ e ∈ bslowSub G lam x,
      h + e = (Φ x).col (Sum.inr j) := fun j =>
    Submodule.mem_sup.1 (hr.low (col_mem hΦ hx (Sum.inr j)))
  choose h hh e he hhe using h1
  choose C hC using fun j => bslow_growth (he j) ε hε
  refine ⟨∑ j, |C j|, ?_⟩
  filter_upwards [Filter.eventually_all.2 hC] with t ht i j
  have hy := smul_mem_flagSet (aSL_val_01 (-t)) hx
  rw [qCoc_apply (hΦ _ hy).orth, ← hhe j, Matrix.mulVec_add, dotProduct_add,
    inr_dot_of_mem hΦ hy i (mulVec_mem_slowSub (aSL_val_01 (-t)) (hh j)), zero_add]
  refine (SpecBridge.abs_dot_le_eucl _ _).trans ?_
  rw [eucl_col_of_orth (hΦ _ hy).orth, one_mul]
  refine (ht j).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ j))

/-- the entries of the inverse quotient cocycle along `a_{-t}` are at most `e^{(-lam + ε) t}` -/
theorem quot_lower {x : unitAreaLocus A} (hx : x ∈ flagSet G (-lam - δ) (-lam + δ) p k)
    (hr : RegularAt G lam δ x) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
      ∀ i j, |(qCoc (G.balCocycle (SL2.aSL (-t)) x) (Φ x) (Φ (SL2.aSL (-t) • x)))⁻¹ i j| ≤
        C * Real.exp ((-lam + ε) * t) := by
  have h1 : ∀ i : Fin k, ∃ e ∈ bslowSub G (-lam) x, ∃ q ∈ perpForm (slowSub G (-lam + δ) x),
      e + q = G.V.Jb *ᵥ (Φ x).col (Sum.inr i) := fun i =>
    Submodule.mem_sup.1 (hr.dual Submodule.mem_top)
  choose e he q hq heq using h1
  choose C hC using fun i => bslow_growth (he i) ε hε
  refine ⟨∑ i, |C i|, ?_⟩
  filter_upwards [Filter.eventually_all.2 hC] with t ht i j
  set y := SL2.aSL (-t) • x with hydef
  have hy : y ∈ flagSet G (-lam - δ) (-lam + δ) p k := smul_mem_flagSet (aSL_val_01 (-t)) hx
  obtain ⟨gh, z, gl, hgh, -, hfr⟩ := frame_lower hΦ (aSL_val_01 (-t)) hx
  have hinv : G.balCocycle (SL2.aSL t) y * G.balCocycle (SL2.aSL (-t)) x = 1 := by
    rw [hydef, ← G.balCocycle_mul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, G.balCocycle_one]
  rw [qCoc_inv_apply (hΦ x hx).orth (hΦ y hy).orth hinv hgh hfr]
  set u := (Φ x).col (Sum.inr i) with hu
  set w := (Φ y).col (Sum.inr j) with hw
  set M := G.balCocycle (SL2.aSL (-t)) x with hM
  set M' := G.balCocycle (SL2.aSL t) y with hM'
  have hMM' : M * M' = 1 := mul_eq_one_comm.1 hinv
  have hxy : SL2.aSL t • y = x := by
    rw [hydef, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  have hw' : M' *ᵥ w ∈ slowSub G (-lam + δ) x := by
    have := mulVec_mem_slowSub (aSL_val_01 t) (col_mem hΦ hy (Sum.inr j))
    rwa [hxy] at this
  have e1 : u ⬝ᵥ (M' *ᵥ w) = (G.V.Jb *ᵥ u) ⬝ᵥ (G.V.Jb *ᵥ (M' *ᵥ w)) := by
    rw [Matrix.dotProduct_mulVec (G.V.Jb *ᵥ u), ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      G.V.Jb_orth, Matrix.one_mulVec]
  have e2 : (q i) ⬝ᵥ (G.V.Jb *ᵥ (M' *ᵥ w)) = 0 := by
    rw [form_swap, hq i _ hw', neg_zero]
  have e3 : (e i) ⬝ᵥ (G.V.Jb *ᵥ (M' *ᵥ w)) = (M *ᵥ e i) ⬝ᵥ (G.V.Jb *ᵥ w) := by
    rw [← form_balCocycle (SL2.aSL (-t)) x (e i) (M' *ᵥ w), Matrix.mulVec_mulVec w, ← hM, hMM',
      Matrix.one_mulVec]
  rw [e1, ← heq i, add_dotProduct, e2, add_zero, e3]
  refine (SpecBridge.abs_dot_le_eucl _ _).trans ?_
  rw [eucl_Jb, eucl_col_of_orth (hΦ y hy).orth, mul_one]
  refine (ht i).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i))

/-- **The condition number of the quotient cocycle along `a_{-t}` is subexponential** (tex
1190–1191), along the times `t_j`. -/
theorem quot_subexp (hk : 0 < k) {x : unitAreaLocus A}
    (hx : x ∈ flagSet G (-lam - δ) (-lam + δ) p k) (hr : RegularAt G lam δ x) :
    Tendsto (fun j : ℕ => Real.log
      (absSum (qCoc (G.balCocycle (SL2.aSL (-tj j)) x) (Φ x) (Φ (SL2.aSL (-tj j) • x))) *
        absSum (qCoc (G.balCocycle (SL2.aSL (-tj j)) x) (Φ x) (Φ (SL2.aSL (-tj j) • x)))⁻¹) / j)
      atTop (𝓝 0) := by
  set P : ℝ → ℝ := fun t =>
    absSum (qCoc (G.balCocycle (SL2.aSL (-t)) x) (Φ x) (Φ (SL2.aSL (-t) • x))) *
      absSum (qCoc (G.balCocycle (SL2.aSL (-t)) x) (Φ x) (Φ (SL2.aSL (-t) • x)))⁻¹ with hP
  have hP1 : ∀ t, 1 ≤ P t := by
    intro t
    refine one_le_absSum_mul hk ?_
    obtain ⟨gh, z, gl, -, hgl, hfr⟩ := frame_lower hΦ (aSL_val_01 (-t)) hx
    have hy := smul_mem_flagSet (aSL_val_01 (-t)) hx
    rw [qCoc_eq_of_frameChange (injective_of_orth (hΦ _ hy).orth) hfr]
    exact Matrix.mul_nonsing_inv _ hgl
  have hPu : ∀ ε > 0, ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop, P t ≤ K * Real.exp (ε * t) := by
    intro ε hε
    obtain ⟨C, hC⟩ := quot_upper hΦ hx hr (half_pos hε)
    obtain ⟨C', hC'⟩ := quot_lower hΦ hx hr (half_pos hε)
    refine ⟨(k * (k * |C|)) * (k * (k * |C'|)) + 1, by positivity, ?_⟩
    filter_upwards [hC, hC'] with t h1 h2
    have h3 := absSum_le_of_entry fun i j => (h1 i j).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    have h4 := absSum_le_of_entry fun i j => (h2 i j).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos _).le)
    refine (mul_le_mul h3 h4 (absSum_nonneg _) (by positivity)).trans ?_
    have e : (k : ℝ) * (k * (|C| * Real.exp ((lam + ε / 2) * t))) *
        (k * (k * (|C'| * Real.exp ((-lam + ε / 2) * t)))) =
        (k * (k * |C|)) * (k * (k * |C'|)) * Real.exp (ε * t) := by
      have e' : Real.exp (ε * t) =
          Real.exp ((lam + ε / 2) * t) * Real.exp ((-lam + ε / 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e']; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have htj : Tendsto tj atTop atTop := by
    have h1 : Tendsto (fun j : ℕ => (j : ℝ) * (Real.log 2 / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by have := Real.log_pos one_lt_two; positivity)
    refine h1.congr fun j => ?_
    unfold tj; ring
  have htjle : ∀ j : ℕ, 0 ≤ tj j ∧ tj j ≤ j := by
    intro j
    have h1 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    unfold tj
    constructor
    · positivity
    · nlinarith
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨K, hK, hKt⟩ := hPu (ε / 2) (half_pos hε)
  have h5 : Tendsto (fun j : ℕ => Real.log K / j) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((htj.eventually hKt).and
    ((h5.eventually (gt_mem_nhds (half_pos hε))).and (eventually_gt_atTop 0)))
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨h6, h7, h8⟩ := hN j hj.le
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 h8
  have h9 : 0 ≤ Real.log (P (tj j)) := Real.log_nonneg (hP1 _)
  have h10 : Real.log (P (tj j)) ≤ Real.log K + ε / 2 * tj j := by
    have := Real.log_le_log (lt_of_lt_of_le one_pos (hP1 _)) h6
    rwa [Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h9 hj0.le), div_lt_iff₀ hj0]
  rw [div_lt_iff₀ hj0] at h7
  have h11 := (htjle j).2
  nlinarith

end Quot

end Sat7
end RationalBilliards
