/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.LabelsGeneric

/-!
# Corollary 4.5 for the labels, and the equivariance of the growth flags

`ae_hgen_of_top17`: almost every label of `ν` is backward generic for all test functions at once
(Corollary 4.5). `mulVec_mem_growSet`: "The backward growth filtration `F` is equivariant under
upper unipotents, by conjugation into a bounded set in backward time and the Hodge bound" (tex
1183–1187), in abstract form.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace LabelGenFlags

section Growth

variable {Ω : Type*} [MulAction SL(2, ℝ) Ω] {N : ℕ}

/-- **The backward (or forward) growth set of exponent `≤ c`** along the one-parameter family
`d` (`d t = a_{-t}` for the backward filtration, `d t = a_t` for the forward one), measured in
the norm family `nrm` (the Hodge norm read in the frames of the cocycle): the vectors `v` with
`nrm(d_t x)(A(d_t, x) v) ≤ C e^{(c+ε)t}` for every `ε > 0` and all large `t`.  The steps of the
growth filtration of the paper ("the backward growth filtration `F`", tex 1183) are such sets
(`L = ⊕_{α ≥ λ} E^α` has backward exponents `≤ -λ`, tex 1150–1156). -/
def GrowSet (A : SL(2, ℝ) → Ω → Matrix (Fin N) (Fin N) ℝ) (nrm : Ω → (Fin N → ℝ) → ℝ)
    (d : ℝ → SL(2, ℝ)) (x : Ω) (c : ℝ) : Set (Fin N → ℝ) :=
  {v | ∀ ε > 0, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
    nrm (d t • x) (A (d t) x *ᵥ v) ≤ C * Real.exp ((c + ε) * t)}

/-- **Transport of growth sets by conjugation into a bounded set** (tex 1183–1184: "by conjugation
into a bounded set in backward time and the Hodge bound").  If `d_t g = h_t d_{t-s}` for large
`t`, and the cocycle over `h_t` is bounded by `K` in the norms at the points `d_{t-s} x`, then
`A(g, x)` maps the growth set of exponent `c` at `x` into the one at `g x`. -/
theorem mulVec_mem_growSet {A : SL(2, ℝ) → Ω → Matrix (Fin N) (Fin N) ℝ}
    (A_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x) {nrm : Ω → (Fin N → ℝ) → ℝ}
    {d : ℝ → SL(2, ℝ)} {g : SL(2, ℝ)} {x : Ω} {s K : ℝ} (hK : 0 ≤ K) (h : ℝ → SL(2, ℝ))
    (hcomm : ∀ᶠ t : ℝ in atTop, d t * g = h t * d (t - s))
    (hbd : ∀ᶠ t : ℝ in atTop, ∀ w, nrm (h t • d (t - s) • x) (A (h t) (d (t - s) • x) *ᵥ w) ≤
      K * nrm (d (t - s) • x) w)
    {c : ℝ} {v : Fin N → ℝ} (hv : v ∈ GrowSet A nrm d x c) :
    A g x *ᵥ v ∈ GrowSet A nrm d (g • x) c := by
  intro ε hε
  obtain ⟨C, hC⟩ := hv ε hε
  have hsh : Tendsto (fun t : ℝ => t - s) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-s) tendsto_id).congr fun t => by
      simp [sub_eq_add_neg]
  have hC' := hsh.eventually hC
  refine ⟨K * C * Real.exp (-((c + ε) * s)), ?_⟩
  filter_upwards [hcomm, hbd, hC'] with t h1 h2 h3
  have e1 : d t • g • x = h t • d (t - s) • x := by rw [← mul_smul, h1, mul_smul]
  have e2 : A (d t) (g • x) *ᵥ (A g x *ᵥ v) =
      A (h t) (d (t - s) • x) *ᵥ (A (d (t - s)) x *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← A_mul, ← A_mul, h1]
  rw [e1, e2]
  calc _ ≤ K * nrm (d (t - s) • x) (A (d (t - s)) x *ᵥ v) := h2 _
    _ ≤ K * (C * Real.exp ((c + ε) * (t - s))) := mul_le_mul_of_nonneg_left h3 hK
    _ = K * C * Real.exp (-((c + ε) * s)) * Real.exp ((c + ε) * t) := by
      rw [show (c + ε) * (t - s) = -((c + ε) * s) + (c + ε) * t by ring, Real.exp_add]
      ring

end Growth

section Frames

variable {N m k : ℕ}

/-- the frame of the first step `H` applied to `c` is the full frame applied to `(c, 0)` -/
lemma submatrix_inl_mulVec (Φ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (c : Fin m → ℝ) :
    (Φ.submatrix id Sum.inl) *ᵥ c = Φ *ᵥ Sum.elim c 0 := by
  ext a
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Linear algebra**: an injective map sending the spans of the two steps `H ⊂ L` of an
injective frame `Φ₁` into those of an injective frame `Φ₂` is, in these frames, a block upper
triangular change of frame with invertible diagonal blocks (`frameChange gh y gl`). -/
theorem exists_frameChange_of_maps {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : Function.Injective M.mulVec) {Φ₁ Φ₂ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ}
    (h₁ : Function.Injective Φ₁.mulVec) (h₂ : Function.Injective Φ₂.mulVec)
    (hL : ∀ c, ∃ c', Φ₂ *ᵥ c' = M *ᵥ (Φ₁ *ᵥ c))
    (hH : ∀ c, ∃ c', (Φ₂.submatrix id Sum.inl) *ᵥ c' =
      M *ᵥ ((Φ₁.submatrix id Sum.inl) *ᵥ c)) :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      M * Φ₁ = Φ₂ * frameChange gh y gl := by
  classical
  choose c hc using fun j : Fin m ⊕ Fin k => hL (Pi.single j 1)
  set Cm : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ := Matrix.of fun i j => c j i with hCm
  have hcol : ∀ j, Cm *ᵥ Pi.single j 1 = c j := by
    intro j; rw [mulVec_single_one]; ext i; rfl
  have hfac : Φ₂ * Cm = M * Φ₁ := by
    ext a j
    have e : ∀ P : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ, P a j = (P *ᵥ Pi.single j 1) a := by
      intro P; rw [mulVec_single_one]; rfl
    rw [e (Φ₂ * Cm), e (M * Φ₁), ← mulVec_mulVec, ← mulVec_mulVec, hcol]
    exact congrFun (hc j) a
  -- the lower left block vanishes: `H` is mapped into `H`
  have h21 : Cm.toBlocks₂₁ = 0 := by
    ext i j
    obtain ⟨c', hc'⟩ := hH (Pi.single j 1)
    rw [submatrix_inl_mulVec, submatrix_inl_mulVec] at hc'
    have hs : (Sum.elim (Pi.single j 1 : Fin m → ℝ) 0 : Fin m ⊕ Fin k → ℝ) =
        Pi.single (Sum.inl j) 1 := by
      ext l; rcases l with l | l <;> simp [Pi.single_apply]
    rw [hs, ← hc (Sum.inl j)] at hc'
    have := h₂ hc'
    have h0 := congrFun this (Sum.inr i)
    simp only [Sum.elim_inr, Pi.zero_apply] at h0
    simp [Matrix.toBlocks₂₁, hCm, ← h0]
  -- `Cm` is invertible
  have hinj : Function.Injective Cm.mulVec := by
    intro v w hvw
    have := congrArg (fun u => Φ₂ *ᵥ u) hvw
    rw [mulVec_mulVec, mulVec_mulVec, hfac, ← mulVec_mulVec, ← mulVec_mulVec] at this
    exact h₁ (hM this)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 hinj)
  have hblk : Cm = frameChange Cm.toBlocks₁₁ Cm.toBlocks₁₂ Cm.toBlocks₂₂ := by
    rw [frameChange, ← h21, fromBlocks_toBlocks]
  rw [hblk, frameChange, det_fromBlocks_zero₂₁, IsUnit.mul_iff] at hdet
  exact ⟨_, _, _, hdet.1, hdet.2, by rw [← hfac, ← hblk]⟩

end Frames

section Concrete

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {N m k : ℕ}

/-- `|e^{-2t} s| ≤ 1` once `t ≥ |s|` -/
lemma mem_Icc_of_ge_abs {s t : ℝ} (ht : |s| ≤ t) :
    Real.exp (2 * -t) * s ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (2 * -t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : |s| ≤ Real.exp (2 * t) := by
    have := Real.add_one_le_exp (2 * t)
    have : 0 ≤ |s| := abs_nonneg s
    linarith
  calc Real.exp (2 * -t) * |s| ≤ Real.exp (2 * -t) * Real.exp (2 * t) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = 1 := h1

variable {μ : Measure Ω} {A : SL(2, ℝ) → Ω → Matrix (Fin N) (Fin N) ℝ}
  (A_one : ∀ x, A 1 x = 1) (A_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x)

end Concrete

section Label

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **Backward genericity for almost every label** (Corollary 4.5, tex 1607–1612: "the projected
backward averages of almost every label converge to `μ` along all real times"), for every labelling
`lab` of `ν`. This is `ae_label_backward_generic_Cb` (Theorem18Top2), whose hypotheses are those of
the statement of Theorem 1.10 (`hμ, herg, hsupp, ν, hνM, hU, hheight`), `hdich`, `huniq`, `hmb`,
`FI`, `I`, and (D) `lab`, `hlab`. -/
theorem ae_hgen_of_top17 [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (hmb : MultBranchInLoci 𝔐 x₀ I.G) (FI : FlatInputs I.G)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hlab : IsLabelling ν lab) :
    ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) atTop
      (𝓝 (∫ x, f x ∂μ)) :=
  I.ae_label_backward_generic_Cb FI hg hκ x₀ hμ herg hsupp hdich huniq hmb ν hνM hU hheight
    lab hlab

end Label

end LabelGenFlags
end RationalBilliards
