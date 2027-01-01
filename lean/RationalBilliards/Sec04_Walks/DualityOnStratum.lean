/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.FlagsComplete
import RationalBilliards.Sec02_Criterion.Labels
import RationalBilliards.Sec05_Flags.RelativeCocycleOnStratum
import RationalBilliards.Sec04_Walks.FrameMapOnStratum

/-!
# The planes of `B` on the stratum: estimate (4.1) and duality

If `|A v|² ≤ c |v|²` then `det(PᵀAᵀAP) ≤ c^l det(PᵀP)` for every `l`-frame `P`, which gives (4.1)
for the volumes along the flow. `FlatBundle.perpB`: the symplectic complement of a plane of `B`;
`ae_perpB_eq`: `F_k^⊥ = F_{2n-k}` for the canonical flag (Proposition 5.3 (i)).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped Matrix MatrixGroups ENNReal

namespace RationalBilliards

/-- `x ⬝ (Yᵀ Y x) = |Y x|²` -/
lemma dot_gram_mulVec {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) (x : Fin k → ℝ) :
    x ⬝ᵥ ((Y.transpose * Y) *ᵥ x) = (Y *ᵥ x) ⬝ᵥ (Y *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- `(V x) ⬝ (M (V x)) = x ⬝ (Vᵀ M V x)` -/
lemma dot_conj_mulVec {n k : ℕ} (V : Matrix (Fin n) (Fin k) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin k → ℝ) : (V *ᵥ x) ⬝ᵥ (M *ᵥ (V *ᵥ x)) = x ⬝ᵥ ((V.transpose * M * V) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (v := x),
    Matrix.vecMul_transpose]

/-- determinant of an orthogonal matrix squares to one -/
lemma det_sq_of_orth {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.transpose * W = 1) :
    W.det ^ 2 = 1 := by
  have h := congrArg Matrix.det hW
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [sq]; exact h

/-- **Step 2**: an orthonormal `l`-frame `Q` and `|A v|² ≤ c |v|²` give `vol(A Q)² ≤ c^l`. -/
lemma gramDet_mul_le_pow_of_orth {N l : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {c : ℝ}
    (hA : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ c * (v ⬝ᵥ v)) {Q : Matrix (Fin N) (Fin l) ℝ}
    (hQ : Q.transpose * Q = 1) : gramDet (A * Q) ≤ c ^ l := by
  obtain ⟨V, σ, hV, hσ, -, hG⟩ := exists_orthogonal_diag_sorted_of_gram (A * Q)
  have hV' : V * V.transpose = 1 := mul_eq_one_comm.1 hV
  have hdet : gramDet (A * Q) = ∏ i, σ i := by
    rw [gramDet, hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
      mul_comm, ← mul_assoc, ← sq, det_sq_of_orth hV, one_mul]
  have hσc : ∀ j, σ j ≤ c := by
    intro j
    set w := V *ᵥ Pi.single j 1 with hw
    have h1 : w ⬝ᵥ (((A * Q).transpose * (A * Q)) *ᵥ w) = σ j := by
      rw [hw, dot_conj_mulVec, hG]
      have e : V.transpose * (V * diagonal σ * V.transpose) * V = diagonal σ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_assoc, hV,
          Matrix.mul_one]
      rw [e]
      simp [dotProduct, Pi.single_apply]
    have h2 : w ⬝ᵥ w = 1 := by
      rw [hw, ← dot_gram_mulVec, hV, Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply]
    rw [← h1, dot_gram_mulVec, ← Matrix.mulVec_mulVec]
    calc (A *ᵥ (Q *ᵥ w)) ⬝ᵥ (A *ᵥ (Q *ᵥ w)) ≤ c * ((Q *ᵥ w) ⬝ᵥ (Q *ᵥ w)) := hA _
      _ = c := by rw [← dot_gram_mulVec, hQ, Matrix.one_mulVec, h2, mul_one]
  rw [hdet]
  calc ∏ i, σ i ≤ ∏ _i : Fin l, c := Finset.prod_le_prod₀ (fun i _ => hσ i) fun i _ => hσc i
    _ = c ^ l := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The determinant inequality** (Loewner monotonicity of the determinant, in Gram form): if
`AᵀA ≤ c · 1` in the Loewner order, i.e. `|A v|² ≤ c |v|²` for all `v`, then for every
`N × l` matrix `P`, `det (Pᵀ Aᵀ A P) ≤ c ^ l · det (Pᵀ P)`. -/
theorem gramDet_mul_le_pow {N l : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {c : ℝ}
    (hA : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ c * (v ⬝ᵥ v)) (P : Matrix (Fin N) (Fin l) ℝ) :
    gramDet (A * P) ≤ c ^ l * gramDet P := by
  rcases (gramDet_nonneg P).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, gramDet_mul_left_eq_zero A h0.symm]
  obtain ⟨W, τ, hW, hτ, -, hG⟩ := exists_orthogonal_diag_sorted_of_gram P
  have hW' : W * W.transpose = 1 := mul_eq_one_comm.1 hW
  have hprod : gramDet P = ∏ i, τ i := by
    rw [gramDet, hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
      mul_comm, ← mul_assoc, ← sq, det_sq_of_orth hW, one_mul]
  have hτpos : ∀ i, 0 < τ i := by
    intro i
    refine lt_of_le_of_ne (hτ i) fun h => ?_
    rw [hprod, Finset.prod_eq_zero (Finset.mem_univ i) h.symm] at hpos
    exact lt_irrefl _ hpos
  set D := Matrix.diagonal fun i => (Real.sqrt (τ i))⁻¹ with hD
  set S := W * D with hS
  have hQ : (P * S).transpose * (P * S) = 1 := by
    have e : (P * S).transpose * (P * S) = D * (W.transpose * (P.transpose * P) * W) * D := by
      rw [hS, Matrix.transpose_mul, Matrix.transpose_mul, hD, Matrix.diagonal_transpose]
      simp only [Matrix.mul_assoc]
    rw [e, hG]
    have e2 : W.transpose * (W * Matrix.diagonal τ * W.transpose) * W = Matrix.diagonal τ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_assoc, hW,
        Matrix.mul_one]
    rw [e2, hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    have hs := Real.sq_sqrt (hτpos i).le
    have hs0 : Real.sqrt (τ i) ≠ 0 := (Real.sqrt_pos.2 (hτpos i)).ne'
    field_simp
    nlinarith [hs]
  have hSdet : 0 < S.det ^ 2 := by
    have : S.det ≠ 0 := by
      rw [hS, Matrix.det_mul, hD, Matrix.det_diagonal]
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero
        (Real.sqrt_pos.2 (hτpos i)).ne')
      intro h0
      have := det_sq_of_orth hW
      rw [h0] at this
      norm_num at this
    positivity
  have h1 := gramDet_mul_le_pow_of_orth hA hQ
  rw [← Matrix.mul_assoc, gramDet_mul_right] at h1
  have h2 : S.det ^ 2 * gramDet P = 1 := by
    have := congrArg Matrix.det hQ
    rw [Matrix.det_one] at this
    rw [← this, ← gramDet_mul_right]
    rfl
  have h3 : S.det ^ 2 * gramDet (A * P) ≤ S.det ^ 2 * (c ^ l * gramDet P) := by
    calc S.det ^ 2 * gramDet (A * P) ≤ c ^ l := h1
      _ = c ^ l * (S.det ^ 2 * gramDet P) := by rw [h2, mul_one]
      _ = S.det ^ 2 * (c ^ l * gramDet P) := by ring
  exact le_of_mul_le_mul_left h3 hSdet

/-- a frame with more columns than rows has volume zero -/
lemma gramDet_eq_zero_of_lt {N l : ℕ} (h : N < l) (P : Matrix (Fin N) (Fin l) ℝ) :
    gramDet P = 0 := by
  by_contra hne
  have hinj := (gramDet_pos_iff P).1 (lt_of_le_of_ne (gramDet_nonneg P) (Ne.symm hne))
  have := LinearMap.finrank_le_finrank_of_injective (f := P.mulVecLin) hinj
  simp only [Module.finrank_fin_fun] at this
  omega

/-- **Exterior norms from the operator bound**: `|A v|² ≤ c |v|²` with `1 ≤ c` gives
`‖∧^l A‖² ≤ c ^ N` in every degree `l`. -/
theorem extNormSq_le_of_quad_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hA : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ c * (v ⬝ᵥ v)) (l : ℕ) : extNormSq l A ≤ c ^ N := by
  have hc0 : 0 ≤ c ^ N := pow_nonneg (zero_le_one.trans hc) N
  refine extNormSq_le_of_forall hc0 fun P => ?_
  rcases le_or_gt l N with hl | hl
  · calc gramDet (A * P) ≤ c ^ l * gramDet P := gramDet_mul_le_pow hA P
      _ ≤ c ^ N * gramDet P :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hl) (gramDet_nonneg P)
  · rw [gramDet_eq_zero_of_lt hl (A * P), gramDet_eq_zero_of_lt hl P, mul_zero]

/-- exterior norms are invariant under orthogonal changes of frame -/
lemma extNormSq_orth_mul_le {N l : ℕ} {O₁ O₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : O₁.transpose * O₁ = 1) (h₂ : O₂.transpose * O₂ = 1) (M : Matrix (Fin N) (Fin N) ℝ) :
    extNormSq l (O₂ * M * O₁) ≤ extNormSq l M := by
  refine extNormSq_le_of_forall (extNormSq_nonneg M) fun P => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, gramDet_orthogonal_mul h₂, ← gramDet_orthogonal_mul h₁ P]
  exact gramDet_mul_le_extNormSq M (O₁ * P)

/-- exterior norms are invariant under orthogonal changes of frame -/
theorem extNormSq_orth_mul {N l : ℕ} {O₁ O₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : O₁.transpose * O₁ = 1) (h₂ : O₂.transpose * O₂ = 1) (M : Matrix (Fin N) (Fin N) ℝ) :
    extNormSq l (O₂ * M * O₁) = extNormSq l M := by
  refine le_antisymm (extNormSq_orth_mul_le h₁ h₂ M) ?_
  have h₁' : O₁ * O₁.transpose = 1 := mul_eq_one_comm.1 h₁
  have h₂' : O₂ * O₂.transpose = 1 := mul_eq_one_comm.1 h₂
  have e : M = O₂.transpose * (O₂ * M * O₁) * O₁.transpose := by
    simp only [← Matrix.mul_assoc, h₂, Matrix.one_mul]
    rw [Matrix.mul_assoc, h₁', Matrix.mul_one]
  conv_lhs => rw [e]
  refine extNormSq_orth_mul_le ?_ ?_ _
  · rw [Matrix.transpose_transpose]; exact h₁'
  · rw [Matrix.transpose_transpose]; exact h₂'

/-- matrix inversion is measurable -/
lemma measurable_matrix_inv' {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : Measurable f) : Measurable fun x => (f x)⁻¹ := by
  have e : (fun x => (f x)⁻¹) = fun x => (f x).det⁻¹ • (f x).adjugate := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (((continuous_id.matrix_det).measurable.comp hf).inv).smul
    ((continuous_id.matrix_adjugate).measurable.comp hf)

namespace FlatGr

variable {N : ℕ}

/-- the zero projection, the unique point of `Gr N 0` -/
def gr0 : Gr N 0 := ⟨0, ⟨by simp, by simp⟩, by simp⟩

lemma gr0_eq (P : Gr N 0) : P = gr0 := by
  apply Subtype.ext
  have h := finrank_range_of_isOrthProj P.2.1 P.2.2
  rw [Submodule.finrank_eq_zero] at h
  refine mat_ext_mulVec fun v => ?_
  have hv : P.1 *ᵥ v ∈ LinearMap.range P.1.mulVecLin := ⟨v, rfl⟩
  rw [h, Submodule.mem_bot] at hv
  rw [hv]
  simp [gr0]

instance : Subsingleton (Gr N 0) := ⟨fun P Q => (gr0_eq P).trans (gr0_eq Q).symm⟩

/-- the range of the chosen frame of an orthogonal projection of trace `k` is its range -/
lemma range_colFrame {k : ℕ} (P : Gr N k) :
    LinearMap.range (colFrame k P.1).mulVecLin = LinearMap.range P.1.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact colFrame_mem _ v
  · rw [LinearMap.finrank_range_of_inj (colFrame_injective P.2.1 P.2.2), Module.finrank_fin_fun,
      finrank_range_of_isOrthProj P.2.1 P.2.2]

/-- **Two planes with proportional chosen frames are equal.** -/
theorem eq_of_colFrame_eq_mul {k : ℕ} {P P' : Gr N k} {c : Matrix (Fin k) (Fin k) ℝ}
    (hc : IsUnit c.det) (h : colFrame k P'.1 = colFrame k P.1 * c) : P = P' := by
  have hrange : LinearMap.range P.1.mulVecLin = LinearMap.range P'.1.mulVecLin := by
    rw [← range_colFrame, ← range_colFrame, h]
    have hc' : IsUnit c := (Matrix.isUnit_iff_isUnit_det c).2 hc
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      obtain ⟨u, hu⟩ := hc'
      refine ⟨(u⁻¹ : (Matrix (Fin k) (Fin k) ℝ)ˣ).1 *ᵥ v, ?_⟩
      change (colFrame k P.1 * c) *ᵥ _ = _
      rw [← hu, Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      rfl
    · rintro _ ⟨v, rfl⟩
      exact ⟨c *ᵥ v, by change _ = (colFrame k P.1 * c) *ᵥ v; rw [← Matrix.mulVec_mulVec]; rfl⟩
  -- each projection fixes the range of the other
  have fix : ∀ {Q Q' : Gr N k}, LinearMap.range Q.1.mulVecLin ≤ LinearMap.range Q'.1.mulVecLin →
      Q'.1 * Q.1 = Q.1 := by
    intro Q Q' hle
    refine mat_ext_mulVec fun v => ?_
    obtain ⟨w, hw⟩ := hle ⟨v, rfl⟩
    change Q'.1 *ᵥ w = Q.1 *ᵥ v at hw
    rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, Q'.2.1.idem]
  have h1 : P'.1 * P.1 = P.1 := fix hrange.le
  have h2 : P.1 * P'.1 = P'.1 := fix hrange.ge
  apply Subtype.ext
  calc P.1 = (P'.1 * P.1).transpose := by rw [h1, P.2.1.symm]
    _ = P.1 * P'.1 := by rw [Matrix.transpose_mul, P.2.1.symm, P'.2.1.symm]
    _ = P'.1 := h2

/-- the orthogonal projection onto the span of the columns of `M` (for `gramDet M > 0`) -/
noncomputable def projOf {k : ℕ} (M : Matrix (Fin N) (Fin k) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  M * (M.transpose * M)⁻¹ * M.transpose

lemma projOf_mul_self {k : ℕ} {M : Matrix (Fin N) (Fin k) ℝ} (hM : 0 < gramDet M) :
    projOf M * M = M := by
  have hu : IsUnit (M.transpose * M).det := isUnit_iff_ne_zero.2 hM.ne'
  rw [projOf, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

lemma projOf_mem {k : ℕ} {M : Matrix (Fin N) (Fin k) ℝ} (hM : 0 < gramDet M) :
    projOf M ∈ grSet N k := by
  have hu : IsUnit (M.transpose * M).det := isUnit_iff_ne_zero.2 hM.ne'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hs : ((M.transpose * M)⁻¹).transpose = (M.transpose * M)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [projOf, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
      Matrix.mul_assoc]
  · have e : projOf M * projOf M = (projOf M * M) * ((M.transpose * M)⁻¹ * M.transpose) := by
      rw [projOf]; simp only [Matrix.mul_assoc]
    rw [e, projOf_mul_self hM, projOf, Matrix.mul_assoc]
  · rw [projOf, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.trace_one, Fintype.card_fin]

lemma measurable_projOf {α : Type*} [MeasurableSpace α] {k : ℕ}
    {f : α → Matrix (Fin N) (Fin k) ℝ} (hf : Measurable f) : Measurable fun x => projOf (f x) :=
  measurable_matrix_mul (measurable_matrix_mul hf (measurable_matrix_inv'
    (measurable_matrix_mul (measurable_matrix_transpose hf) hf))) (measurable_matrix_transpose hf)

/-- the chosen frame of the projection onto the span of `M` is `M` times an invertible matrix -/
lemma colFrame_projOf {k : ℕ} {M : Matrix (Fin N) (Fin k) ℝ} (hM : 0 < gramDet M) :
    ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧ colFrame k (projOf M) = M * c := by
  have hmem := projOf_mem hM
  exact exists_eq_mul_of_mem (LinearMap.range (projOf M).mulVecLin)
    (finrank_range_of_isOrthProj hmem.1 hmem.2) ((gramDet_pos_iff M).1 hM)
    (colFrame_injective hmem.1 hmem.2)
    (fun v => ⟨M *ᵥ v, by
      change projOf M *ᵥ (M *ᵥ v) = M *ᵥ v
      rw [Matrix.mulVec_mulVec, projOf_mul_self hM]⟩)
    (fun v => colFrame_mem _ v)

end FlatGr

namespace Thm18

open Dynamics Moduli FlatGr

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

namespace FlatBundle

variable (I : FlatInputs G)

/-! ### The base `M̃/Γ` and the projection of the bundle of planes -/

/-- the point of the base `M̃/Γ` (`= FlatBundle I 0`) under a point of `M̃` -/
noncomputable def toBase (p : G.Mt) : FlatBundle I 0 := mk I 0 (p, gr0)

lemma continuous_toBase : Continuous (toBase I) :=
  (continuous_mk I 0).comp (continuous_id.prodMk continuous_const)

lemma toBase_deck (γ : G.Γ) (p : G.Mt) : toBase I (γ • p) = toBase I p := by
  have e : ((γ • p, gr0) : G.Mt × Gr G.V.N 0) = γ • (p, gr0) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  rw [toBase, e, mk_smul]
  rfl

lemma toBase_smul (h : SL(2, ℝ)) (p : G.Mt) : toBase I (h • p) = h • toBase I p := rfl

lemma mk_eq_toBase (z : G.Mt × Gr G.V.N 0) : mk I 0 z = toBase I z.1 := by
  rw [toBase]; congr 1; exact Prod.ext rfl (Subsingleton.elim _ _)

lemma toBase_secB (ω : FlatBundle I 0) : toBase I (secB I ω) = ω := by
  have h := mk_bsec I 0 ω
  rw [mk_eq_toBase] at h
  exact h

lemma exists_dkB (p : G.Mt) : ∃ γ : G.Γ, γ • p = secB I (toBase I p) := by
  have e : mk I 0 (bsec I 0 (toBase I p)) = mk I 0 (p, gr0) := mk_bsec I 0 _
  obtain ⟨γ, hγ⟩ := Quotient.exact e
  exact ⟨γ, congrArg Prod.fst hγ⟩

/-- **the deck element carrying a point of `M̃` to the section point over its class**:
`δ(p) p = σ([p])` -/
noncomputable def dkB (p : G.Mt) : G.Γ := (exists_dkB I p).choose

lemma dkB_spec (p : G.Mt) : dkB I p • p = secB I (toBase I p) := (exists_dkB I p).choose_spec

lemma dkB_unique {p : G.Mt} {γ : G.Γ} (hγ : γ • p = secB I (toBase I p)) : dkB I p = γ := by
  have h1 := (dkB_spec I p).trans hγ.symm
  have h2 : (γ⁻¹ * dkB I p) • p = p := by rw [mul_smul, h1, inv_smul_smul]
  have := G.deck_free _ _ h2
  rw [inv_mul_eq_one] at this
  exact this.symm

lemma dkB_deck (γ : G.Γ) (p : G.Mt) : dkB I (γ • p) = dkB I p * γ⁻¹ := by
  refine dkB_unique I ?_
  rw [mul_smul, inv_smul_smul, dkB_spec, toBase_deck]

lemma dkB_smul (h : SL(2, ℝ)) (p : G.Mt) :
    dkB I (h • p) = (deckB I h (toBase I p))⁻¹ * dkB I p := by
  refine dkB_unique I ?_
  rw [toBase_smul, mul_smul, G.deck_comm, dkB_spec, ← deckB_spec I h (toBase I p),
    inv_smul_smul]

lemma dkB_secB (ω : FlatBundle I 0) : dkB I (secB I ω) = 1 :=
  dkB_unique I (by rw [one_smul, toBase_secB])

lemma measurableSet_dkB_preimage (γ : G.Γ) : MeasurableSet {p : G.Mt | dkB I p = γ} := by
  have e : {p : G.Mt | dkB I p = γ} = {p | γ • p = secB I (toBase I p)} := by
    ext p
    exact ⟨fun hp => hp ▸ dkB_spec I p, fun hp => dkB_unique I hp⟩
  rw [e]
  exact measurableSet_eq_fun (G.deck_cont γ).measurable
    ((measurable_secB I).comp (continuous_toBase I).measurable)

/-- the projection of the bundle of planes to the base `M̃/Γ`: `[p, P] ↦ [p]` -/
noncomputable def piB (k : ℕ) : FlatBundle I k → FlatBundle I 0 :=
  Quotient.lift (fun z : G.Mt × Gr G.V.N k => toBase I z.1) fun a b hab => by
    obtain ⟨γ, hγ⟩ := hab
    rw [← hγ]
    exact toBase_deck I γ b.1

lemma continuous_piB (k : ℕ) : Continuous (piB I k) :=
  (continuous_toBase I).comp continuous_fst |>.quotient_lift _

lemma piB_smul (k : ℕ) (h : SL(2, ℝ)) (z : FlatBundle I k) :
    piB I k (h • z) = h • piB I k z := by
  obtain ⟨z, rfl⟩ := mk_surjective I k z
  rfl

lemma proj_piB (k : ℕ) (z : FlatBundle I k) : proj I 0 (piB I k z) = proj I k z := by
  obtain ⟨z, rfl⟩ := mk_surjective I k z
  rfl

/-! ### The frame of a plane along the section `σ` of `M̃ → M̃/Γ` -/

variable (k : ℕ)

/-- the plane of `z = (p, P)` transported to the section point `σ([p])` -/
noncomputable def canS (z : G.Mt × Gr G.V.N k) : Gr G.V.N k := dkB I z.1 • z.2

lemma canS_deck (γ : G.Γ) (z : G.Mt × Gr G.V.N k) : canS I k (γ • z) = canS I k z := by
  change dkB I (γ • z.1) • γ • z.2 = dkB I z.1 • z.2
  rw [dkB_deck, mul_smul, inv_smul_smul]

lemma dkB_smul_eq (z : G.Mt × Gr G.V.N k) :
    dkB I z.1 • z = (secB I (toBase I z.1), canS I k z) :=
  Prod.ext (dkB_spec I z.1) rfl

lemma mk_sec_canS (z : G.Mt × Gr G.V.N k) :
    mk I k (secB I (toBase I z.1), canS I k z) = mk I k z := by
  rw [← dkB_smul_eq, mk_smul]

lemma planeInB_canS {z : G.Mt × Gr G.V.N k} (hB : G.planeInB z) :
    G.planeInB (secB I (toBase I z.1), canS I k z) := by
  rw [← dkB_smul_eq, G.planeInB_deck]
  exact hB

lemma measurable_canS : Measurable fun z : G.Mt × Gr G.V.N k => (canS I k z).1 := by
  refine measurable_comp_countable (fun z : G.Mt × Gr G.V.N k => dkB I z.1)
    (fun γ z => push (G.ρabs γ) z.2.1) (fun γ => ?_) (fun γ => ?_)
  · exact measurable_fst (measurableSet_dkB_preimage I γ)
  · exact (continuous_push (G.isUnit_ρabs γ) k).measurable.comp measurable_snd

/-- **the frame of a plane in the Hodge frame of `B` at the section point**:
`Ψ_B(σ ω)ᵀ H(σ ω) F(P')`, `P'` the plane transported to `σ ω`, `ω = [p]` -/
noncomputable def frL (z : G.Mt × Gr G.V.N k) : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ :=
  (G.bframe (secB I (toBase I z.1))).transpose * G.hodgeG (secB I (toBase I z.1)) *
    colFrame k (canS I k z).1

lemma frL_deck (γ : G.Γ) (z : G.Mt × Gr G.V.N k) : frL I k (γ • z) = frL I k z := by
  have e : toBase I (γ • z).1 = toBase I z.1 := toBase_deck I γ z.1
  simp only [frL, e, canS_deck]

lemma measurable_frL : Measurable (frL I k) := by
  have hs : Measurable fun z : G.Mt × Gr G.V.N k => secB I (toBase I z.1) :=
    (measurable_secB I).comp ((continuous_toBase I).measurable.comp measurable_fst)
  exact measurable_matrix_mul (measurable_matrix_mul
    (measurable_matrix_transpose (G.bframe_meas.comp hs)) (G.hodgeG_cont.measurable.comp hs))
    ((measurable_colFrame k).comp (measurable_canS I k))

/-- the frame map on the flat bundle of `k`-planes, along the section `σ` -/
noncomputable def frS : FlatBundle I k → Matrix (Fin (G.V.N - 2)) (Fin k) ℝ :=
  Quotient.lift (frL I k) fun a b hab => by
    obtain ⟨γ, hγ⟩ := hab
    rw [← hγ]
    exact frL_deck I k γ b

lemma frS_mk (z : G.Mt × Gr G.V.N k) : frS I k (mk I k z) = frL I k z := rfl

lemma measurable_frS : Measurable (frS I k) :=
  measurable_of_comp_mk I k (measurable_frL I k)

/-- the frame is injective on planes of `B` -/
lemma frL_injective {z : G.Mt × Gr G.V.N k} (hB : G.planeInB z) :
    Function.Injective (frL I k z).mulVec := by
  have hB' := planeInB_canS I k hB
  obtain ⟨M, hM⟩ := exists_colFrame_eq_mul k (canS I k z).1
  have hproj := G.bframe_proj_mul (q := secB I (toBase I z.1)) (Q := (canS I k z).1) hB' M
  rw [← hM] at hproj
  have hinj := colFrame_injective (canS I k z).2.1 (canS I k z).2.2
  intro v w hvw
  apply hinj
  rw [← hproj, ← Matrix.mulVec_mulVec, frL] at *
  rw [hvw, Matrix.mulVec_mulVec]

/-- **Equivariance of the frame for the cocycle `cocB`**: the frame of `h • z` is the image of
the frame of `z` under `cocB h`, up to an invertible change of frame. -/
theorem frL_smul (h : SL(2, ℝ)) {p : G.Mt} {P : Gr G.V.N k} (hB : G.planeInB (p, P)) :
    ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧
      frL I k (h • p, P) = cocB I h (toBase I p) * frL I k (p, P) * c := by
  set ω := toBase I p with hω
  set δ := deckB I h ω with hδ
  have hcan : canS I k (h • p, P) = δ⁻¹ • canS I k (p, P) := by
    change dkB I (h • p) • P = δ⁻¹ • dkB I p • P
    rw [dkB_smul, mul_smul]
  obtain ⟨c, hc, hcf⟩ := colFrame_push (G.isUnit_ρabs δ⁻¹) (canS I k (p, P)).2.1
    (canS I k (p, P)).2.2
  refine ⟨c, hc, ?_⟩
  have hB' := planeInB_canS I k (z := (p, P)) hB
  obtain ⟨M, hM⟩ := exists_colFrame_eq_mul k (canS I k (p, P)).1
  have hproj := G.bframe_proj_mul (q := secB I ω) (Q := (canS I k (p, P)).1) hB' M
  rw [← hM] at hproj
  have e1 : frL I k (h • p, P) = (G.bframe (secB I (h • ω))).transpose *
      G.hodgeG (secB I (h • ω)) * colFrame k (δ⁻¹ • canS I k (p, P)).1 := by
    rw [← hcan]; rfl
  have e2 : frL I k (p, P) = (G.bframe (secB I ω)).transpose *
      G.hodgeG (secB I ω) * colFrame k (canS I k (p, P)).1 := rfl
  rw [e1, e2, smul_gr_val, hcf, cocB, ← hδ]
  calc (G.bframe (secB I (h • ω))).transpose * G.hodgeG (secB I (h • ω)) *
        (G.ρabs δ⁻¹ * colFrame k (canS I k (p, P)).1 * c)
      = (G.bframe (secB I (h • ω))).transpose * G.hodgeG (secB I (h • ω)) *
        G.ρabs δ⁻¹ * (G.bframe (secB I ω) * ((G.bframe (secB I ω)).transpose *
          G.hodgeG (secB I ω) * colFrame k (canS I k (p, P)).1)) * c := by
        rw [hproj]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- the Gram matrix of `cocB` is that of the transport in Hodge frames at the section point -/
lemma cocB_gram (h : SL(2, ℝ)) (ω : FlatBundle I 0) :
    (cocB I h ω).transpose * cocB I h ω =
      (G.trB h (secB I ω)).transpose * G.trB h (secB I ω) := by
  set δ := deckB I h ω
  have e := bframe_mul_cocB I h ω
  have hsp : δ⁻¹ • (h • secB I ω) = secB I (h • ω) :=
    inv_smul_eq_iff.2 (deckB_spec I h ω).symm
  have hd := G.hodgeG_deck δ⁻¹ (h • secB I ω)
  rw [hsp] at hd
  calc (cocB I h ω).transpose * cocB I h ω
      = (cocB I h ω).transpose * ((G.bframe (secB I (h • ω))).transpose *
          G.hodgeG (secB I (h • ω)) * G.bframe (secB I (h • ω))) * cocB I h ω := by
        rw [G.bframe_orth, Matrix.mul_one]
    _ = (G.bframe (secB I (h • ω)) * cocB I h ω).transpose * G.hodgeG (secB I (h • ω)) *
          (G.bframe (secB I (h • ω)) * cocB I h ω) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (G.bframe (secB I ω)).transpose * ((G.ρabs δ⁻¹).transpose *
          G.hodgeG (secB I (h • ω)) * G.ρabs δ⁻¹) * G.bframe (secB I ω) := by
        rw [e, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]; rfl
    _ = (G.bframe (secB I ω)).transpose * G.hodgeG (h • secB I ω) * G.bframe (secB I ω) := by
        rw [← hd]
    _ = _ := G.bframe_gram_trB h (secB I ω)

/-- `logJac` depends only on the Gram matrix `MᵀM` -/
lemma logJac_eq_of_gram_eq {d l : ℕ} {M M' : Matrix (Fin d) (Fin d) ℝ}
    (h : M.transpose * M = M'.transpose * M') (F : Matrix (Fin d) (Fin l) ℝ) :
    logJac M F = logJac M' F := by
  have e : ∀ T : Matrix (Fin d) (Fin d) ℝ, gramDet (T * F) =
      (F.transpose * (T.transpose * T) * F).det := fun T => by
    rw [gramDet, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  simp only [logJac, e, h]

/-- **The cocycle of the growth lemma is the logarithmic Jacobian of `cocB` on the frame.** -/
theorem cT_eq_logJac_cocB (h : SL(2, ℝ)) {p : G.Mt} {P : Gr G.V.N k}
    (hB : G.planeInB (p, P)) :
    c I k h (mk I k (p, P)) = logJac (cocB I h (toBase I p)) (frL I k (p, P)) := by
  rw [← mk_sec_canS, c_mk, G.cT_eq_logJac_trB h (planeInB_canS I k (z := (p, P)) hB),
    logJac_eq_of_gram_eq (cocB_gram I h (toBase I p))]
  rfl

/-- **Planes with proportional frames over the same base point are equal.** -/
theorem eq_of_frS_eq_mul {z z' : G.Mt × Gr G.V.N k} (hB : G.planeInB z) (hB' : G.planeInB z')
    (hπ : toBase I z.1 = toBase I z'.1) {c : Matrix (Fin k) (Fin k) ℝ} (hc : IsUnit c.det)
    (he : frL I k z' = frL I k z * c) : mk I k z = mk I k z' := by
  rw [← mk_sec_canS I k z, ← mk_sec_canS I k z', hπ]
  have hb := planeInB_canS I k hB
  have hb' := planeInB_canS I k hB'
  obtain ⟨M, hM⟩ := exists_colFrame_eq_mul k (canS I k z).1
  obtain ⟨M', hM'⟩ := exists_colFrame_eq_mul k (canS I k z').1
  have hp := G.bframe_proj_mul (q := secB I (toBase I z.1)) (Q := (canS I k z).1) hb M
  have hp' := G.bframe_proj_mul (q := secB I (toBase I z'.1)) (Q := (canS I k z').1) hb' M'
  rw [← hM] at hp
  rw [← hM'] at hp'
  have key : colFrame k (canS I k z').1 = colFrame k (canS I k z).1 * c := by
    rw [← hp', ← hp]
    change G.bframe _ * frL I k z' = G.bframe _ * frL I k z * c
    rw [he, hπ, Matrix.mul_assoc]
  rw [eq_of_colFrame_eq_mul hc key]

/-! ### The plane over a base point spanned by a frame -/

open Classical in
/-- the frame itself if it is injective, the standard frame otherwise -/
noncomputable def defFrame (Q : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ) :
    Matrix (Fin (G.V.N - 2)) (Fin k) ℝ :=
  if 0 < gramDet Q then Q else stdFrame (G.V.N - 2) k

lemma gramDet_defFrame_pos (hk : k ≤ G.V.N - 2) (Q : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ) :
    0 < gramDet (defFrame (G := G) k Q) := by
  unfold defFrame
  split_ifs with h
  · exact h
  · exact (gramDet_pos_iff _).2 (stdFrame_injective hk)

lemma measurable_defFrame : Measurable (defFrame (G := G) k) := by
  have hg : Continuous fun Q : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ => gramDet Q :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det
  exact Measurable.ite (isOpen_lt continuous_const hg).measurableSet measurable_id
    measurable_const

lemma gramDet_bframe_defFrame_pos (hk : k ≤ G.V.N - 2) (q : G.Mt)
    (Q : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ) : 0 < gramDet (G.bframe q * defFrame k Q) := by
  refine (gramDet_pos_iff _).2 fun v w hvw => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hvw
  exact (gramDet_pos_iff _).1 (gramDet_defFrame_pos k hk Q) (G.bframe_injective q hvw)

/-- the plane at `σ ω` spanned by the frame `Q` (read in `bframe (σ ω)`) -/
noncomputable def planeOf (hk : k ≤ G.V.N - 2) (ω : FlatBundle I 0)
    (Q : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ) : Gr G.V.N k :=
  ⟨projOf (G.bframe (secB I ω) * defFrame k Q),
    projOf_mem (gramDet_bframe_defFrame_pos k hk _ Q)⟩

lemma planeInB_planeOf (hk : k ≤ G.V.N - 2) (ω : FlatBundle I 0)
    (Q : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ) :
    G.planeInB (secB I ω, planeOf I k hk ω Q) := by
  intro v
  change G.inB (secB I ω) (projOf (G.bframe (secB I ω) * defFrame k Q) *ᵥ v)
  rw [projOf, ← Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  exact G.bframe_perp _ _

/-- **the plane over `ω` spanned by the frame `Q`** (`ofFrame` of `PlaneBundle`) -/
noncomputable def ofFrame (hk : k ≤ G.V.N - 2) (ω : FlatBundle I 0)
    (Q : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ) : bSub I k :=
  ⟨mk I k (secB I ω, planeOf I k hk ω Q),
    (mem_bSub_mk I k _).2 (planeInB_planeOf I k hk ω Q)⟩

lemma measurable_ofFrame (hk : k ≤ G.V.N - 2) :
    Measurable fun p : FlatBundle I 0 × Matrix (Fin (G.V.N - 2)) (Fin k) ℝ =>
      ofFrame I k hk p.1 p.2 := by
  refine Measurable.subtype_mk ((continuous_mk I k).measurable.comp
    (((measurable_secB I).comp measurable_fst).prodMk (Measurable.subtype_mk ?_)))
  exact measurable_projOf (measurable_matrix_mul
    (G.bframe_meas.comp ((measurable_secB I).comp measurable_fst))
    ((measurable_defFrame k).comp measurable_snd))

lemma piB_ofFrame (hk : k ≤ G.V.N - 2) (ω : FlatBundle I 0)
    (Q : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ) : piB I k (ofFrame I k hk ω Q).1 = ω :=
  toBase_secB I ω

lemma frS_ofFrame (hk : k ≤ G.V.N - 2) (ω : FlatBundle I 0)
    (Q : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ) :
    ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧
      frS I k (ofFrame I k hk ω Q).1 = defFrame k Q * c := by
  obtain ⟨c, hc, he⟩ := colFrame_projOf (gramDet_bframe_defFrame_pos k hk (secB I ω) Q)
  refine ⟨c, hc, ?_⟩
  have hcan : canS I k (secB I ω, planeOf I k hk ω Q) = planeOf I k hk ω Q := by
    change dkB I (secB I ω) • _ = _
    rw [dkB_secB, one_smul]
  change frL I k (secB I ω, planeOf I k hk ω Q) = _
  rw [frL, hcan]
  change (G.bframe (secB I (toBase I (secB I ω)))).transpose *
    G.hodgeG (secB I (toBase I (secB I ω))) *
    colFrame k (projOf (G.bframe (secB I ω) * defFrame k Q)) = _
  rw [toBase_secB, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, G.bframe_orth, Matrix.one_mul]

/-! ### Joint measurability and bounds of the cocycle `cocB` -/

/-- the cocycle along the unipotent flow is jointly measurable (field `A_meas_u`) -/
theorem measurable_cocB_u :
    Measurable fun p : ℝ × FlatBundle I 0 => cocB I (SL2.uSL p.1) p.2 := by
  have hact : Measurable fun p : ℝ × FlatBundle I 0 => SL2.uSL p.1 • p.2 :=
    ((SL2.continuous_uSL.comp continuous_fst).smul continuous_snd).measurable
  have hs := measurable_secB I
  have hhs : Measurable fun p : ℝ × FlatBundle I 0 => secB I (SL2.uSL p.1 • p.2) :=
    hs.comp hact
  have hs2 : Measurable fun p : ℝ × FlatBundle I 0 => secB I p.2 := hs.comp measurable_snd
  have hlev : ∀ γ : G.Γ, MeasurableSet
      ((fun p : ℝ × FlatBundle I 0 => deckB I (SL2.uSL p.1) p.2) ⁻¹' {γ}) := by
    intro γ
    have e : ((fun p : ℝ × FlatBundle I 0 => deckB I (SL2.uSL p.1) p.2) ⁻¹' {γ}) =
        {p | γ • secB I (SL2.uSL p.1 • p.2) = SL2.uSL p.1 • secB I p.2} := by
      ext p
      exact ⟨fun hp => hp ▸ deckB_spec I _ p.2, fun hp => deckB_unique I hp⟩
    rw [e]
    refine measurableSet_eq_fun ((G.deck_cont γ).measurable.comp hhs) ?_
    exact G.act_cont.measurable.comp
      ((SL2.continuous_uSL.measurable.comp measurable_fst).prodMk hs2)
  have hρ : Measurable fun p : ℝ × FlatBundle I 0 => G.ρabs (deckB I (SL2.uSL p.1) p.2)⁻¹ :=
    measurable_comp_countable (fun p : ℝ × FlatBundle I 0 => deckB I (SL2.uSL p.1) p.2)
      (fun γ _ => G.ρabs γ⁻¹) hlev (fun γ => measurable_const)
  exact measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul
    (measurable_matrix_transpose (G.bframe_meas.comp hhs)) (G.hodgeG_cont.measurable.comp hhs))
    hρ) (G.bframe_meas.comp hs2)

/-- **The operator bound for `cocB` from a Hodge norm bound**: if the Hodge norm grows by at
most the factor `C` under `h` at every point of `M̃`, then `|A(h, ω) v|² ≤ C |v|²` in the
Hodge-orthonormal frames. -/
theorem quad_cocB_le {h : SL(2, ℝ)} {C : ℝ}
    (hH : ∀ (p : G.Mt) (a : Fin G.V.N → ℝ),
      a ⬝ᵥ (G.hodgeG (h • p) *ᵥ a) ≤ C * (a ⬝ᵥ (G.hodgeG p *ᵥ a)))
    (ω : FlatBundle I 0) (v : Fin (G.V.N - 2) → ℝ) :
    (cocB I h ω *ᵥ v) ⬝ᵥ (cocB I h ω *ᵥ v) ≤ C * (v ⬝ᵥ v) := by
  set q := secB I ω
  have e1 : (cocB I h ω *ᵥ v) ⬝ᵥ (cocB I h ω *ᵥ v) =
      (G.bframe q *ᵥ v) ⬝ᵥ (G.hodgeG (h • q) *ᵥ (G.bframe q *ᵥ v)) := by
    rw [← dot_gram_mulVec, cocB_gram, dot_conj_mulVec, ← G.bframe_gram_trB]
  have e2 : v ⬝ᵥ v = (G.bframe q *ᵥ v) ⬝ᵥ (G.hodgeG q *ᵥ (G.bframe q *ᵥ v)) := by
    rw [dot_conj_mulVec, G.bframe_orth, Matrix.one_mulVec]
  rw [e1, e2]
  exact hH q _

lemma quad_hodge_nonneg (p : G.Mt) (a : Fin G.V.N → ℝ) : 0 ≤ a ⬝ᵥ (G.hodgeG p *ᵥ a) := by
  rw [G.hodgeG_eq, dot_gram_mulVec]
  exact dot_self_nonneg' _

lemma hodge_aSL_le (t : ℝ) (p : G.Mt) (a : Fin G.V.N → ℝ) :
    a ⬝ᵥ (G.hodgeG (SL2.aSL t • p) *ᵥ a) ≤ Real.exp (2 * |t|) * (a ⬝ᵥ (G.hodgeG p *ᵥ a)) := by
  have h := G.forni t p (G.V.incl a)
  rwa [G.quad_incl, G.quad_incl] at h

lemma hodge_rSL_eq (θ : ℝ) (p : G.Mt) (a : Fin G.V.N → ℝ) :
    a ⬝ᵥ (G.hodgeG (SL2.rSL θ • p) *ᵥ a) = a ⬝ᵥ (G.hodgeG p *ᵥ a) := by
  rw [G.hodgeG_rot]

/-- Hodge distortion along `u_s`, `|s| ≤ 2` (Cartan decomposition and [Fo02]) -/
lemma hodge_uSL_le_nine {s : ℝ} (hs : |s| ≤ 2) (p : G.Mt) (a : Fin G.V.N → ℝ) :
    a ⬝ᵥ (G.hodgeG (SL2.uSL s • p) *ᵥ a) ≤ 9 * (a ⬝ᵥ (G.hodgeG p *ᵥ a)) := by
  obtain ⟨α, τ, he, hτ⟩ := uSL_eq_kak s
  rw [he, mul_smul, mul_smul, hodge_rSL_eq]
  calc a ⬝ᵥ (G.hodgeG (SL2.aSL τ • SL2.rSL (α - Real.pi / 2) • p) *ᵥ a)
      ≤ Real.exp (2 * |τ|) * (a ⬝ᵥ (G.hodgeG (SL2.rSL (α - Real.pi / 2) • p) *ᵥ a)) :=
        hodge_aSL_le _ _ _
    _ ≤ 9 * (a ⬝ᵥ (G.hodgeG p *ᵥ a)) := by
        rw [hodge_rSL_eq]
        exact mul_le_mul_of_nonneg_right (hτ hs) (quad_hodge_nonneg _ _)

/-- Hodge distortion along `u_s`, `|s| ≤ 4` -/
lemma hodge_uSL_le {s : ℝ} (hs : |s| ≤ 4) (p : G.Mt) (a : Fin G.V.N → ℝ) :
    a ⬝ᵥ (G.hodgeG (SL2.uSL s • p) *ᵥ a) ≤ 81 * (a ⬝ᵥ (G.hodgeG p *ᵥ a)) := by
  have hs2 : |s / 2| ≤ 2 := by rw [abs_div, abs_two]; linarith
  have e : SL2.uSL s = SL2.uSL (s / 2) * SL2.uSL (s / 2) := by rw [SL2.uSL_mul]; ring_nf
  rw [e, mul_smul]
  calc a ⬝ᵥ (G.hodgeG (SL2.uSL (s / 2) • SL2.uSL (s / 2) • p) *ᵥ a)
      ≤ 9 * (a ⬝ᵥ (G.hodgeG (SL2.uSL (s / 2) • p) *ᵥ a)) := hodge_uSL_le_nine hs2 _ _
    _ ≤ 9 * (9 * (a ⬝ᵥ (G.hodgeG p *ᵥ a))) :=
        mul_le_mul_of_nonneg_left (hodge_uSL_le_nine hs2 _ _) (by norm_num)
    _ = 81 * (a ⬝ᵥ (G.hodgeG p *ᵥ a)) := by ring

/-- the unit diagonal step: `e^{2} ≤ 81` -/
lemma hodge_aSL_neg_one_le (p : G.Mt) (a : Fin G.V.N → ℝ) :
    a ⬝ᵥ (G.hodgeG (SL2.aSL (-1) • p) *ᵥ a) ≤ 81 * (a ⬝ᵥ (G.hodgeG p *ᵥ a)) := by
  refine (hodge_aSL_le (-1) p a).trans (mul_le_mul_of_nonneg_right ?_ (quad_hodge_nonneg _ _))
  rw [abs_neg, abs_one, mul_one]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

/-- **bounded distortion of `cocB` along bounded unipotent parameters** (field `A_bdd_u`) -/
theorem extNormSq_cocB_uSL_le (l : ℕ) {s : ℝ} (hs : |s| ≤ 4) (ω : FlatBundle I 0) :
    extNormSq l (cocB I (SL2.uSL s) ω) ≤ 81 ^ (G.V.N - 2) :=
  extNormSq_le_of_quad_le (by norm_num) (quad_cocB_le I (hodge_uSL_le hs) ω) l

/-- **bounded distortion of `cocB` along the unit diagonal step** (field `A_bdd_a`, [Fo02]) -/
theorem extNormSq_cocB_aSL_le (l : ℕ) (ω : FlatBundle I 0) :
    extNormSq l (cocB I (SL2.aSL (-1)) ω) ≤ 81 ^ (G.V.N - 2) :=
  extNormSq_le_of_quad_le (by norm_num) (quad_cocB_le I hodge_aSL_neg_one_le ω) l

/-! ### The bundle of `k`-planes of `B` over `M̃/Γ` -/

lemma gramDet_coordFrame {d l : ℕ} (S : {S : Finset (Fin d) // S.card = l}) :
    0 < gramDet ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)) := by
  refine (gramDet_pos_iff _).2 fun v w hvw => funext fun j => ?_
  have h := congrFun hvw (subsetEmb S j)
  have e : ∀ u : Fin l → ℝ,
      ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S) *ᵥ u) (subsetEmb S j) = u j := by
    intro u
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.one_apply,
      (subsetEmb_injective S).eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [e, e] at h
  exact h

/-- **The bundle of `k`-planes of `B` over the base `M̃/Γ`** (`PlaneBundle`, the setup of
Section 5 and of Lemma 4.2's estimate (4.1) on the stratum): the growth setup is
`bGrowthSetup` (the flat bundle of planes of `B`, with the regularized heights `F` of
Lemma 2.1), the base is `M̃/Γ = FlatBundle I 0` with the projection `[p, P] ↦ [p]`, the cocycle
is the Kontsevich–Zorich cocycle on `B` in Hodge-orthonormal frames along the Borel section `σ`
of `M̃ → M̃/Γ` (`cocB`), the frames are read in `bframe (σ ω)` (`frS`), and the coordinate planes
are the planes spanned by the coordinate frames.  The distortion bound `Cu = 81^{N-2}` comes from
[Fo02] (`forni`) and the isometric action of rotations (`hodge_rot`), via the determinant
inequality `gramDet_mul_le_pow`.

Hypothesis `hk : k ≤ N - 2` (D): the planes are `k`-planes of `B`, `dim B = N - 2`. -/
noncomputable def stratumPlaneBundle {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι)
    (hk : k ≤ G.V.N - 2) : PlaneBundle (FlatBundle I 0) (bSub I k) ι (G.V.N - 2) k where
  toGrowthSetup := bGrowthSetup I k Nset F hF a₀
  actΩ_meas g := (continuous_const_smul g).measurable
  actΩ_meas_u := ((SL2.continuous_uSL.comp continuous_fst).smul continuous_snd).measurable
  π z := piB I k z.1
  π_cont := (continuous_piB I k).comp continuous_subtypeVal
  π_eq g z := piB_smul I k g z.1
  fΩ a ω := F a (proj I 0 ω)
  fΩ_meas a := (hF a).lsc.measurable.comp (continuous_proj I 0).measurable
  f_eq a z := by
    change F a (proj I k z.1) = F a (proj I 0 (piB I k z.1))
    rw [proj_piB]
  A := cocB I
  A_mul := cocB_mul I
  A_one := cocB_one I
  A_meas := measurable_cocB I
  A_meas_u := measurable_cocB_u I
  J := G.V.Jb
  J_orth := G.V.Jb_orth
  A_symp := cocB_symp I
  Cu := 81 ^ (G.V.N - 2)
  A_bdd_u l _ hs x := extNormSq_cocB_uSL_le I l hs x
  A_bdd_a l x := extNormSq_cocB_aSL_le I l x
  frame z := frS I k z.1
  frame_meas := (measurable_frS I k).comp measurable_subtypeVal
  frame_pos z := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨⟨p, P⟩, rfl⟩ := mk_surjective I k z
    exact (gramDet_pos_iff _).2 (frL_injective I k ((mem_bSub_mk I k _).1 hz))
  frame_smul h z := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨⟨p, P⟩, rfl⟩ := mk_surjective I k z
    exact frL_smul I k h ((mem_bSub_mk I k _).1 hz)
  c_eq h z := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨⟨p, P⟩, rfl⟩ := mk_surjective I k z
    exact cT_eq_logJac_cocB I k h ((mem_bSub_mk I k _).1 hz)
  frame_ext z z' hπ hc := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨⟨p, P⟩, rfl⟩ := mk_surjective I k z
    obtain ⟨z', hz'⟩ := z'
    obtain ⟨⟨p', P'⟩, rfl⟩ := mk_surjective I k z'
    obtain ⟨c, hc, he⟩ := hc
    exact Subtype.ext (eq_of_frS_eq_mul I k ((mem_bSub_mk I k _).1 hz)
      ((mem_bSub_mk I k _).1 hz') hπ hc he)
  ofFrame ω Q := ofFrame I k hk ω Q
  ofFrame_meas := measurable_ofFrame I k hk
  π_ofFrame ω Q := piB_ofFrame I k hk ω Q
  frame_ofFrame ω Q hQ := by
    obtain ⟨c, hc, he⟩ := frS_ofFrame I k hk ω Q
    refine ⟨c, hc, ?_⟩
    rw [he, defFrame]
    simp only [hQ, ↓reduceIte]
  sec S ω := ofFrame I k hk ω ((1 : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ).submatrix id
    (subsetEmb S))
  sec_meas S := (measurable_ofFrame I k hk).comp (measurable_id.prodMk measurable_const)
  π_sec S ω := piB_ofFrame I k hk ω _
  frame_sec S ω := by
    obtain ⟨c, hc, he⟩ := frS_ofFrame I k hk ω
      ((1 : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ).submatrix id (subsetEmb S))
    refine ⟨c, hc, ?_⟩
    rw [he, defFrame]
    simp only [gramDet_coordFrame S, ↓reduceIte]

/-! ### Comparison with the cocycle `balCocycle` on `M` -/

/-- the point of `M̃/Γ` over the fundamental-domain point `s(x)` -/
noncomputable def τB (x : unitAreaLocus A) : FlatBundle I 0 := toBase I (G.sec x)

lemma measurable_τB : Measurable (τB I) :=
  (continuous_toBase I).measurable.comp G.sec_meas

lemma proj_τB {x : unitAreaLocus A} (hx : x ∈ G.good) : proj I 0 (τB I x) = x :=
  G.pr_sec x hx.2

lemma τB_smul (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    τB I (h • x) = h • τB I x := by
  rw [τB, τB, ← toBase_deck I (G.deckElt h x), G.deckElt_spec h hx, toBase_smul]

/-- the orthogonal change of Hodge frames of `B` between `s(x)` and `σ([s(x)])` -/
noncomputable def orthB (x : unitAreaLocus A) :
    Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ :=
  (G.bframe (secB I (τB I x))).transpose * G.hodgeG (secB I (τB I x)) *
    G.ρabs (dkB I (G.sec x)) * G.bframe (G.sec x)

lemma bframe_mul_orthB (x : unitAreaLocus A) :
    G.bframe (secB I (τB I x)) * orthB I x = G.ρabs (dkB I (G.sec x)) * G.bframe (G.sec x) := by
  refine mat_ext_mulVec fun c => ?_
  have hin : G.inB (secB I (τB I x)) (G.ρabs (dkB I (G.sec x)) *ᵥ (G.bframe (G.sec x) *ᵥ c)) := by
    rw [τB, ← dkB_spec I (G.sec x), G.inB_deck_iff]
    exact G.bframe_perp _ c
  have hp := G.bframe_proj hin
  simp only [Matrix.mulVec_mulVec] at hp
  rw [orthB]
  refine Eq.trans ?_ hp
  simp only [Matrix.mul_assoc]

lemma orthB_orth (x : unitAreaLocus A) : (orthB I x).transpose * orthB I x = 1 := by
  set q := secB I (τB I x)
  set d := dkB I (G.sec x)
  have hd := G.hodgeG_deck d (G.sec x)
  have hq : d • G.sec x = q := dkB_spec I (G.sec x)
  rw [hq] at hd
  calc (orthB I x).transpose * orthB I x
      = (orthB I x).transpose * ((G.bframe q).transpose * G.hodgeG q * G.bframe q) *
          orthB I x := by rw [G.bframe_orth, Matrix.mul_one]
    _ = (G.bframe q * orthB I x).transpose * G.hodgeG q * (G.bframe q * orthB I x) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (G.bframe (G.sec x)).transpose * ((G.ρabs d).transpose * G.hodgeG q * G.ρabs d) *
          G.bframe (G.sec x) := by
        rw [bframe_mul_orthB, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]; rfl
    _ = 1 := by rw [← hd, G.bframe_orth]

lemma dkB_sec_smul (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    dkB I (G.sec (h • x)) = (deckB I h (τB I x))⁻¹ * dkB I (G.sec x) * G.deckElt h x := by
  refine dkB_unique I ?_
  have e : toBase I (G.sec (h • x)) = h • τB I x := τB_smul I h hx
  rw [e, mul_smul, mul_smul, G.deckElt_spec h hx, G.deck_comm, dkB_spec, ← τB,
    ← deckB_spec I h (τB I x), inv_smul_smul]

/-- **`balCocycle` and `cocB` are conjugate by orthogonal changes of frame** on the good
locus: `A(h, τ x) O(x) = O(h x) A_B(h, x)`. -/
theorem cocB_mul_orthB (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    cocB I h (τB I x) * orthB I x = orthB I (h • x) * G.balCocycle h x := by
  set q' := secB I (τB I (h • x))
  have hq' : q' = secB I (h • τB I x) := by
    change secB I (τB I (h • x)) = _
    rw [τB_smul I h hx]
  have left : ∀ M : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ,
      M = ((G.bframe q').transpose * G.hodgeG q') * (G.bframe q' * M) := by
    intro M; rw [← Matrix.mul_assoc, G.bframe_orth, Matrix.one_mul]
  rw [left (cocB I h (τB I x) * orthB I x), left (orthB I (h • x) * G.balCocycle h x)]
  congr 1
  have e1 : G.bframe q' * (cocB I h (τB I x) * orthB I x) =
      G.ρabs (deckB I h (τB I x))⁻¹ * (G.ρabs (dkB I (G.sec x)) * G.bframe (G.sec x)) := by
    rw [← Matrix.mul_assoc, hq', bframe_mul_cocB, Matrix.mul_assoc, bframe_mul_orthB]
  have e2 : G.bframe q' * (orthB I (h • x) * G.balCocycle h x) =
      G.ρabs (dkB I (G.sec (h • x))) * (G.ρabs (G.deckElt h x)⁻¹ * G.bframe (G.sec x)) := by
    rw [← Matrix.mul_assoc, bframe_mul_orthB, Matrix.mul_assoc, G.bframe_mul_balCocycle h hx]
  rw [e1, e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← G.ρabs_mul, ← G.ρabs_mul,
    dkB_sec_smul I h hx]
  congr 2
  group

/-- **Exterior norms of `balCocycle` and `cocB` agree** on the good locus. -/
theorem extNormSq_balCocycle_eq (l : ℕ) (h : SL(2, ℝ)) {x : unitAreaLocus A}
    (hx : x ∈ G.good) : extNormSq l (G.balCocycle h x) = extNormSq l (cocB I h (τB I x)) := by
  have hO := orthB_orth I x
  have hO' := orthB_orth I (h • x)
  have hO'' : orthB I (h • x) * (orthB I (h • x)).transpose = 1 := mul_eq_one_comm.1 hO'
  have e : G.balCocycle h x =
      (orthB I (h • x)).transpose * cocB I h (τB I x) * orthB I x := by
    rw [Matrix.mul_assoc, cocB_mul_orthB I h hx, ← Matrix.mul_assoc, hO', Matrix.one_mul]
  rw [e, extNormSq_orth_mul hO (by rw [Matrix.transpose_transpose]; exact hO'')]

/-! ### Estimate (4.1) on the stratum and the norm rates of the cocycle on `B` -/

/-- **Estimate (4.1) of Lemma 4.2 on the stratum** (tex 1386–1390, "Return to the deterministic
segment", tex 1517–1527): for a `U`-invariant probability measure `ρ` on the base `M̃/Γ` (a
"finite cover" of `M`, tex 1308) whose push-backs `ρ_s = (a_{-s})_* ρ` have mean heights at most
`Cb` (equation (4.4)), the logarithm of the norm of `∧^k A(a_{-N}, ω)` on `B` is within `εN` of
`NΛ` outside a set of probability `C e^{-cN}`, uniformly in `N` and `ρ`.

Hypotheses:
* `hrate` (Lemma 4.2, step "A bounded walk", tex 1508–1516: "At an affine-regular point a simple
  wedge of the plane either has forward rate `Λ_l` or lies in `L_l` … Hence the diagonal
  logarithmic volume has integral `Λ_l`"): every `U`- and `a_1`-invariant probability measure on
  the planes of `B` avoiding the loci has almost sure forward rate `Λ`. It has the form of the
  growth rate of Lemma 4.2 (for `Nset := (·.1)`).
* `Nset, F, hF, a₀` (Lemma 2.1, the regularized heights); `Cb, hCb` ((4.4), `eq:heightbound`
  "`sup_i ∫ f_𝒩 dρ_i < ∞`"); `hk` (D). -/
theorem growth_norm_stratum {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι)
    (hk : k ≤ G.V.N - 2) (Λ : ℝ)
    (hrate : ∀ ν : Measure (bSub I k), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | (bGrowthSetup I k Nset F hF a₀).f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => (bGrowthSetup I k Nset F hF a₀).c (SL2.aSL n) z / n)
        atTop (𝓝 Λ))
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ρ : Measure (FlatBundle I 0)), IsProbabilityMeasure ρ →
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) →
      (∀ (s : ℕ) (a : ι),
        ∫⁻ x, F a (proj I 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a) →
      ρ.real {ω | ε * N <
        |Real.log (extNormSq k (cocB I (SL2.aSL (-(N : ℝ))) ω)) / 2 - N * Λ|} ≤
        C * Real.exp (-c * N) :=
  (stratumPlaneBundle I k Nset F hF a₀ hk).backward_norm_bound hk Λ hrate hε Cb hCb

/-- **Estimate (4.2) of Lemma 4.2 on the stratum, for lifts to the planes** (tex 1391–1394:
"For any `U`-invariant lift of `ρ_i` to `l`-planes `F ⊂ B`"): on every `U`-invariant lift `ν` of
`ρ` to the planes of `B`, the backward logarithmic volume `c(a_{-N}, z)` is within `εN` of
`-NΛ` outside probability `C e^{-cN}`.  Hypotheses as in `growth_norm_stratum`. -/
theorem growth_jac_stratum {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι)
    (hk : k ≤ G.V.N - 2) (Λ : ℝ)
    (hrate : ∀ ν : Measure (bSub I k), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | (bGrowthSetup I k Nset F hF a₀).f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => (bGrowthSetup I k Nset F hF a₀).c (SL2.aSL n) z / n)
        atTop (𝓝 Λ))
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ρ : Measure (FlatBundle I 0)), IsProbabilityMeasure ρ →
      (∀ (s : ℕ) (a : ι),
        ∫⁻ x, F a (proj I 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a) →
      ∀ ν : Measure (bSub I k), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => piB I k z.1) = ρ →
      ν.real {z | ε * N <
        |(bGrowthSetup I k Nset F hF a₀).c (SL2.aSL (-(N : ℝ))) z + N * Λ|} ≤
        C * Real.exp (-c * N) :=
  (stratumPlaneBundle I k Nset F hF a₀ hk).backward_volume_bound Λ hrate hε Cb hCb

/-- **The hypothesis `NormRates` of Section 5 on the stratum** (hypothesis `hnorm` of
`StratumInputs.ae_eventually_contraction`, `ae_yperpEventually`, `ae_complete` in
`StratumFlags`), for the relative cocycle `Cover.relCocycle` on `M` (absolute part
`balCocycle`), uniformly over any class `Good` of `U`-invariant probability measures on `M`
carried by the single-branch locus and satisfying the height bounds (4.4).

Proof: lift `ρ` to `M̃/Γ` by the fundamental-domain section (`τB`; injective over the
single-branch locus), where the lift is `U`-invariant with the same height bounds, apply estimate
(4.1) for the bundle of `b`-planes (`growth_norm_stratum`), and compare exterior norms:
`balCocycle` and `cocB` are conjugate by orthogonal changes of Hodge frames
(`extNormSq_balCocycle_eq`).  The exceptional sets need not be measurable (outer measure,
`Measure.le_map_apply`).

Hypotheses:
* `hrate` (Lemma 4.2, tex 1508–1516, for every `1 ≤ l ≤ 2n` as in the statement of the lemma, tex
  1386): as in `growth_norm_stratum`, for each degree `b ≤ N - 2`. Note: Lemma 4.2 gives it only
  for `2b ≤ N - 2`; the degrees above `n` would follow by symplectic duality
  `‖∧^b A‖ = ‖∧^{2n-b} A‖`, which is not formalized.
* `Nset, F, hF, a₀` (Lemma 2.1); `Cb, hCb` ((4.4)).
* `hGood`: the class consists of `U`-invariant probability measures ("Let `ρ` be a `U`-invariant
  probability measure on … `𝓜`", tex 1306) satisfying (4.4) (tex 1308–1311), and giving no mass to
  the multiple-branch set ("Its multiple-branch set can be discarded on every limit considered
  here", tex 1008–1012; this is StratumFlags' hypothesis `hgood`). -/
theorem normRates_relCocycle {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι)
    (Λ : ℕ → ℝ)
    (hrate : ∀ b ≤ G.V.N - 2, ∀ ν : Measure (bSub I b), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | (bGrowthSetup I b Nset F hF a₀).f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => (bGrowthSetup I b Nset F hF a₀).c (SL2.aSL n) z / n)
        atTop (𝓝 (Λ b)))
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (Good : Measure (unitAreaLocus A) → Prop)
    (hGood : ∀ ρ, Good ρ → IsProbabilityMeasure ρ ∧
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) ∧ (∀ᵐ x ∂ρ, x ∈ G.good) ∧
      ∀ (s : ℕ) (a : ι), ∫⁻ x, F a x ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a) :
    G.relCocycle.NormRates Good Λ := by
  intro b hb ε hε
  obtain ⟨C, c, hc, hbound⟩ :=
    growth_norm_stratum I b Nset F hF a₀ hb (Λ b) (hrate b hb) hε Cb hCb
  refine ⟨C, c, hc, fun N ρ hρ => ?_⟩
  obtain ⟨hprob, hU, hgood, hH⟩ := hGood ρ hρ
  have hτ := measurable_τB I
  have hact : ∀ g : SL(2, ℝ), Measurable fun x : unitAreaLocus A => g • x :=
    fun g => (continuous_const_smul g).measurable
  have hactB : ∀ g : SL(2, ℝ), Measurable fun ω : FlatBundle I 0 => g • ω :=
    fun g => (continuous_const_smul g).measurable
  set ρ' := ρ.map (τB I) with hρ'
  have hprob' : IsProbabilityMeasure ρ' :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).2 hprob
  -- the lift commutes with the action, almost surely
  have hcomm : ∀ g : SL(2, ℝ), (fun x => g • τB I x) =ᵐ[ρ] fun x => τB I (g • x) :=
    fun g => hgood.mono fun x hx => (τB_smul I g hx).symm
  have hU' : ∀ t : ℝ, ρ'.map (fun x => SL2.uSL t • x) = ρ' := by
    intro t
    rw [hρ', Measure.map_map (hactB _) hτ]
    change ρ.map (fun x => SL2.uSL t • τB I x) = _
    rw [Measure.map_congr (hcomm _), show (fun x => τB I (SL2.uSL t • x)) =
      τB I ∘ (fun x => SL2.uSL t • x) from rfl, ← Measure.map_map hτ (hact _), hU]
  have hH' : ∀ (s : ℕ) (a : ι),
      ∫⁻ x, F a (proj I 0 x) ∂(ρ'.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a := by
    intro s a
    have hFm : Measurable (F a) := (hF a).lsc.measurable
    have hFp : Measurable fun ω : FlatBundle I 0 => F a (proj I 0 ω) :=
      hFm.comp (continuous_proj I 0).measurable
    have h := hH s a
    rw [lintegral_map hFm (hact _)] at h
    rw [hρ', Measure.map_map (hactB _) hτ, lintegral_map hFp ((hactB _).comp hτ)]
    refine le_of_eq_of_le (lintegral_congr_ae ?_) h
    filter_upwards [hgood] with x hx
    change F a (proj I 0 (SL2.aSL (-(s : ℝ)) • τB I x)) = F a (SL2.aSL (-(s : ℝ)) • x)
    rw [← τB_smul I _ hx, proj_τB I ((G.smul_mem_good_iff _ x).2 hx)]
  have h1 := hbound N ρ' hprob' hU' hH'
  set S' := {ω : FlatBundle I 0 | ε * N <
    |Real.log (extNormSq b (cocB I (SL2.aSL (-(N : ℝ))) ω)) / 2 - N * Λ b|}
  have hsub : {x | ε * N <
      |Real.log (extNormSq b (G.relCocycle.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λ b|}
      ≤ᵐ[ρ] τB I ⁻¹' S' := by
    filter_upwards [hgood] with x hx hxS
    change ε * N < |Real.log (extNormSq b (G.balCocycle (SL2.aSL (-(N : ℝ))) x)) / 2 -
      N * Λ b| at hxS
    change ε * N < |Real.log (extNormSq b (cocB I (SL2.aSL (-(N : ℝ))) (τB I x))) / 2 -
      N * Λ b|
    rwa [← extNormSq_balCocycle_eq I b _ hx]
  have h2 : ρ {x | ε * N <
      |Real.log (extNormSq b (G.relCocycle.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λ b|} ≤ ρ' S' :=
    (measure_mono_ae hsub).trans (Measure.le_map_apply hτ.aemeasurable S')
  refine le_trans ?_ h1
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top ρ' S') h2

/-! ### Proposition 5.3 (i)–(ii) on the stratum: the canonical planes -/

/-- the bundle of planes of `B` is a standard Borel space (closed in a locally compact second
countable Hausdorff space) -/
instance standardBorelSpace_bSub : StandardBorelSpace (bSub I k) := by
  have : PolishSpace (FlatBundle I k) := Labels.polishSpace_of_locallyCompact _
  have : PolishSpace (bSub I k) := (isClosed_bSub I k).polishSpace
  infer_instance

/-- **Almost sure backward exterior norms on the base `M̃/Γ`** (Lemma 4.2, (4.1), almost surely):
for a `U`-invariant `ρ` with height bounds (4.4), `log ‖∧^l A(a_{-N}, ω)‖ / N → Λ_l` for every
`l ≤ 2n`, `ρ`-almost surely.  Hypotheses as in `growth_norm_stratum`, for every degree. -/
theorem ae_tendsto_backward_norm_stratum {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι)
    (Λ : ℕ → ℝ)
    (hrate : ∀ b ≤ G.V.N - 2, ∀ ν : Measure (bSub I b), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | (bGrowthSetup I b Nset F hF a₀).f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => (bGrowthSetup I b Nset F hF a₀).c (SL2.aSL n) z / n)
        atTop (𝓝 (Λ b)))
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (ρ : Measure (FlatBundle I 0))
    [IsProbabilityMeasure ρ] (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ)
    (hH : ∀ (s : ℕ) (a : ι),
      ∫⁻ x, F a (proj I 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a) :
    ∀ᵐ ω ∂ρ, ∀ l ≤ G.V.N - 2, Tendsto
      (fun N : ℕ => Real.log (extNormSq l (cocB I (SL2.aSL (-(N : ℝ))) ω)) / (2 * N))
      atTop (𝓝 (Λ l)) := by
  refine ae_all_iff.2 fun l => ?_
  by_cases hl : l ≤ G.V.N - 2
  · exact ((stratumPlaneBundle I l Nset F hF a₀ hl).ae_tendsto_backward_norm hl (Λ l)
      (hrate l hl) Cb hCb ρ hρ hH).mono fun ω hω _ => hω
  · exact ae_of_all _ fun ω h => absurd h hl

/-- **Proposition 5.3 (i)–(ii) on the stratum, for one dimension `k`: the canonical plane**
(tex 1698–1728).  Over the base `M̃/Γ`, for a `U`-invariant probability measure `ρ` with the height
bounds (4.4), there is a measurable field of `k`-planes of `B` (a section `Fk` of the bundle of
planes), whose graph measure is `U`-invariant and is the only `U`-invariant lift of `ρ` to the
`k`-planes of `B` ("any two lifts coupled over the same point agree almost surely"), which is
`U`-equivariant almost surely, and whose backward volume decays at the rate `Λ (2n - k)`
("The backward volume on `F_i` over time `j` is `exp(-jΛ_i+o(j))`", here with the symplectic
symmetry `Λ (2n - k) = Λ k`).  From `PlaneBundle.exists_canonical_plane` applied to
`stratumPlaneBundle`.

Hypotheses:
* `hrate` (Lemma 4.2, tex 1508–1516), as in `ae_tendsto_backward_norm_stratum`;
* `hsymm` (D): `Λ k = Λ (2n - k)`, symmetry of the Lyapunov spectrum of the symplectic cocycle on
  `B` ("Symplecticity", tex 1301; `Λ_l = Σ_{j ≤ l} λ_j` with `λ_{2n+1-j} = -λ_j`, tex 1318–1319);
* `hgap` (Theorem 1.11 / 3.1, simplicity: "`λ_i > λ_{i+1}` by Theorem 3.1", tex 1717–1718), in the
  concavity form `Λ_{2n-k-1} + Λ_{2n-k+1} < 2 Λ_{2n-k}`;
* `Nset, F, hF, a₀, Cb, hCb, hρ, hH` (Lemma 2.1, (4.4); D: `ρ` is `U`-invariant, tex 1306). -/
theorem canonical_plane_stratum {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι)
    (hk : k ≤ G.V.N - 2) (Λ : ℕ → ℝ)
    (hrate : ∀ b ≤ G.V.N - 2, ∀ ν : Measure (bSub I b), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | (bGrowthSetup I b Nset F hF a₀).f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => (bGrowthSetup I b Nset F hF a₀).c (SL2.aSL n) z / n)
        atTop (𝓝 (Λ b)))
    (hsymm : Λ k = Λ (G.V.N - 2 - k))
    (hgap : 0 < k → k < G.V.N - 2 →
      Λ (G.V.N - 2 - k - 1) + Λ (G.V.N - 2 - k + 1) < 2 * Λ (G.V.N - 2 - k))
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (ρ : Measure (FlatBundle I 0))
    [IsProbabilityMeasure ρ] (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ)
    (hH : ∀ (s : ℕ) (a : ι),
      ∫⁻ x, F a (proj I 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a) :
    ∃ Fk : FlatBundle I 0 → bSub I k, Measurable Fk ∧ (∀ ω, piB I k (Fk ω).1 = ω) ∧
      (∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk) ∧
      (∀ᵐ ω ∂ρ, Tendsto (fun N : ℕ =>
        (bGrowthSetup I k Nset F hF a₀).c (SL2.aSL (-(N : ℝ))) (Fk ω) / N) atTop
        (𝓝 (-Λ (G.V.N - 2 - k)))) ∧
      (∀ t : ℝ, ∀ᵐ ω ∂ρ, Fk (SL2.uSL t • ω) = SL2.uSL t • Fk ω) ∧
      ∀ ν : Measure (bSub I k), IsProbabilityMeasure ν →
        (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) →
        ν.map (fun z => piB I k z.1) = ρ → ν = ρ.map Fk := by
  have hrk := hrate k hk
  rw [hsymm] at hrk
  exact (stratumPlaneBundle I k Nset F hF a₀ hk).exists_canonical_plane hk Λ hgap hrk Cb hCb ρ
    hρ hH (ae_tendsto_backward_norm_stratum I Nset F hF a₀ Λ hrate Cb hCb ρ hρ hH)

/-! ### Proposition 5.3 (i) on the stratum: symplectic complements and negative times -/

/-- a frame of the `J_B`-orthogonal complement of the span of `F` (`d - k` columns) -/
noncomputable def perpFrame {k' : ℕ} (F : Matrix (Fin (G.V.N - 2)) (Fin k') ℝ) :
    Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2 - k')) ℝ :=
  colFrame (G.V.N - 2 - k') (1 - projOf (G.V.Jb * F))

lemma perpFrame_spec {k' : ℕ} (hk' : k' ≤ G.V.N - 2) {F : Matrix (Fin (G.V.N - 2)) (Fin k') ℝ}
    (hF : 0 < gramDet F) :
    0 < gramDet (perpFrame (G := G) F) ∧ (perpFrame (G := G) F).transpose * G.V.Jb * F = 0 := by
  have hJF : 0 < gramDet (G.V.Jb * F) := by rw [gramDet_orthogonal_mul G.V.Jb_orth]; exact hF
  have hP := projOf_mem hJF
  have hQ : IsOrthProj (1 - projOf (G.V.Jb * F)) := hP.1.compl
  have htr : (1 - projOf (G.V.Jb * F)).trace = ((G.V.N - 2 - k' : ℕ) : ℝ) := by
    rw [Matrix.trace_sub, Matrix.trace_one, hP.2, Fintype.card_fin, Nat.cast_sub hk']
  refine ⟨(gramDet_pos_iff _).2 (colFrame_injective hQ htr), ?_⟩
  obtain ⟨M, hM⟩ := exists_colFrame_eq_mul (G.V.N - 2 - k') (1 - projOf (G.V.Jb * F))
  have key : (1 - projOf (G.V.Jb * F)) * (G.V.Jb * F) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, projOf_mul_self hJF, sub_self]
  rw [perpFrame, hM, Matrix.transpose_mul, hQ.symm]
  simp only [Matrix.mul_assoc, key, Matrix.mul_zero]

lemma measurable_perpFrame {k' : ℕ} :
    Measurable (perpFrame (G := G) (k' := k')) :=
  (measurable_colFrame _).comp (measurable_const.sub
    (measurable_projOf (measurable_matrix_mul measurable_const measurable_id)))

/-- **the symplectic complement in `B` of a plane of `B`**, a plane of dimension `2n - k` -/
noncomputable def perpB (z : bSub I k) : bSub I (G.V.N - 2 - k) :=
  ofFrame I (G.V.N - 2 - k) (Nat.sub_le _ _) (piB I k z.1) (perpFrame (frS I k z.1))

lemma measurable_perpB : Measurable (perpB I k) :=
  (measurable_ofFrame I _ (Nat.sub_le _ _)).comp
    (((continuous_piB I k).measurable.comp measurable_subtypeVal).prodMk
      (measurable_perpFrame.comp ((measurable_frS I k).comp measurable_subtypeVal)))

/-- **Proposition 5.3 (i) on the stratum: `F_k^{⊥_B} = F_{2n-k}`** ("Uniqueness also gives
`F_i^{⊥_B}=F_{2n-i}`, by taking the orthogonal flag", tex 1724–1725), from
`PlaneBundle.ae_perp_eq`: if `Fk` is a measurable section of the `k`-planes of `B` over `M̃/Γ` with
`U`-invariant graph measure, and `Fm` is the canonical field of `(2n-k)`-planes (every
`U`-invariant lift of `ρ` is its graph measure), then the symplectic complement of `Fk` is `Fm`
almost surely.  Hypotheses `hFU`, `huniq` (Proposition 5.3 (i), conclusions of
`canonical_plane_stratum`); the rest as in `stratumPlaneBundle`. -/
theorem ae_perpB_eq {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι)
    (hk : k ≤ G.V.N - 2) (ρ : Measure (FlatBundle I 0)) [IsProbabilityMeasure ρ]
    {Fk : FlatBundle I 0 → bSub I k} (hFk : Measurable Fk) (hπFk : ∀ ω, piB I k (Fk ω).1 = ω)
    (hFU : ∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk)
    {Fm : FlatBundle I 0 → bSub I (G.V.N - 2 - k)} (hFm : Measurable Fm)
    (hπFm : ∀ ω, piB I _ (Fm ω).1 = ω)
    (huniq : ∀ ν : Measure (bSub I (G.V.N - 2 - k)), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) →
      ν.map (fun z => piB I _ z.1) = ρ → ν = ρ.map Fm) :
    ∀ᵐ ω ∂ρ, perpB I k (Fk ω) = Fm ω := by
  refine PlaneBundle.ae_perp_eq (by omega) (stratumPlaneBundle I k Nset F hF a₀ hk)
    (stratumPlaneBundle I (G.V.N - 2 - k) Nset F hF a₀ (Nat.sub_le _ _)) rfl (perpB I k)
    (measurable_perpB I k) (fun z => piB_ofFrame I _ _ _ _) (fun z => ?_) ρ hFk hπFk hFU
    hFm hπFm huniq
  obtain ⟨hpos, horth⟩ := perpFrame_spec hk
    ((stratumPlaneBundle I k Nset F hF a₀ hk).frame_pos z)
  obtain ⟨c, hc, he⟩ := frS_ofFrame I (G.V.N - 2 - k) (Nat.sub_le _ _) (piB I k z.1)
    (perpFrame (frS I k z.1))
  have hpos' : 0 < gramDet (perpFrame (G := G) (frS I k z.1)) := hpos
  have horth' : (perpFrame (G := G) (frS I k z.1)).transpose * G.V.Jb * frS I k z.1 = 0 :=
    horth
  change (frS I _ (perpB I k z).1).transpose * G.V.Jb * frS I k z.1 = 0
  rw [perpB, he, defFrame]
  simp only [hpos', ↓reduceIte]
  rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ G.V.Jb,
    horth', Matrix.mul_zero]

end FlatBundle

end Cover

end Thm18

end RationalBilliards
