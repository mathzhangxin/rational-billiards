/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.DisplacementGroup
import RationalBilliards.Sec09_Counting.IncidenceSectionMap

/-!
# The joint tests of Lemma 8.8 on the stratum

The graph tests (tex 3319–3331) in the frame of the source plane (`NearRank1`) and the row test
(tex 3339), with the success set of Definition 9.1(d) (tex 3610–3614). At a good source with a hit
the test objects are the actual rows (`stratum_rows`), and `Ω(x, y) = 1` (`stratum_hsec`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal MatrixGroups
open Matrix

namespace RationalBilliards
namespace StageTestsV4

section Closed

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- projecting a closed set along a compact set of parameters gives a closed set -/
theorem isClosed_exists_mem_of_isCompact {K : Set Y} (hK : IsCompact K) {C : Set (X × Y)}
    (hC : IsClosed C) : IsClosed {x | ∃ y ∈ K, (x, y) ∈ C} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have e : {x | ∃ y ∈ K, (x, y) ∈ C} =
      Prod.fst '' ((fun q : X × K => (q.1, (q.2 : Y))) ⁻¹' C) := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(x, ⟨y, hy⟩), h, rfl⟩
    · rintro ⟨⟨x', y⟩, h, rfl⟩
      exact ⟨y, y.2, h⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _
    (hC.preimage (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))

end Closed

section Eucl

variable {n : ℕ}

lemma continuous_eucl : Continuous (eucl : (Fin n → ℝ) → ℝ) := by
  unfold eucl
  exact Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)

/-- the sup norm is at most the Euclidean norm -/
lemma norm_le_eucl (v : Fin n → ℝ) : ‖v‖ ≤ eucl v := by
  refine (pi_norm_le_iff_of_nonneg (eucl_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs, eucl, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  simp only [dotProduct]
  rw [sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i))
    (Finset.mem_univ i)

/-- the Euclidean norm is at most `√n` times the sup norm -/
lemma eucl_le_sqrt_mul_norm (v : Fin n → ℝ) : eucl v ≤ Real.sqrt n * ‖v‖ := by
  rw [eucl, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ?_
  simp only [dotProduct]
  have h : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i => by
    have := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_mul_abs_self (v i), abs_nonneg (v i)]
  calc ∑ i, v i * v i ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = n * ‖v‖ ^ 2 := by simp

end Eucl

section Tests

variable {n k r g : ℕ}

/-- **The graph tests (eq:tests) in the frame of the source plane.**  `F` is a frame of the source
plane `D` (`x = F c`), `M` the matrix of a graph increment in these coordinates (`M c` is the
increment at `F c`), `ℓ_y = Ω(·, y)`.  The test asks that the increment be within `ε` of a map
`x ↦ Ω(x, y) Cg a` (which kills `D ∩ y^⊥`) with image in the range of `Cg` and a bounded
coefficient vector `a`. -/
def NearRank1 (Ω : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (B ε : ℝ)
    (F : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) (M : Matrix (Fin n) (Fin k) ℝ)
    (Cg : Matrix (Fin n) (Fin g) ℝ) : Prop :=
  ∃ a : Fin g → ℝ, ‖a‖ ≤ B ∧
    ∀ c : Fin k → ℝ, eucl (M *ᵥ c - Ω (F *ᵥ c) y • (Cg *ᵥ a)) ≤ ε * eucl (F *ᵥ c)

/-- **The row test (eq:rowtest)** `dist(y', ℝy + S) ≤ τ`, `S = D ∩ K` (`K = ker κP`), realized
by an approximant `s y + F c` with bounded coefficients. -/
def RowOK (κP : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (B τ : ℝ) (F : Matrix (Fin n) (Fin k) ℝ)
    (y y' : Fin n → ℝ) : Prop :=
  ∃ s : ℝ, ∃ c : Fin k → ℝ, |s| ≤ B ∧ ‖c‖ ≤ B ∧ κP (F *ᵥ c) = 0 ∧
    eucl (y' - s • y - F *ᵥ c) ≤ τ

lemma mem_closedBall_prod_iff {B s : ℝ} {c : Fin k → ℝ} :
    ((s, c) : ℝ × (Fin k → ℝ)) ∈ closedBall (0 : ℝ × (Fin k → ℝ)) B ↔ |s| ≤ B ∧ ‖c‖ ≤ B := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]

/-- the row test is a closed condition on `(F, y, y')` -/
theorem isClosed_rowOK (κP : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (B τ : ℝ) :
    IsClosed {x : Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) × (Fin n → ℝ) |
      RowOK κP B τ x.1 x.2.1 x.2.2} := by
  have hκ : Continuous κP := LinearMap.continuous_of_finiteDimensional κP
  set C : Set ((Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × (Fin k → ℝ))) :=
    {q | κP (q.1.1 *ᵥ q.2.2) = 0 ∧ eucl (q.1.2.2 - q.2.1 • q.1.2.1 - q.1.1 *ᵥ q.2.2) ≤ τ}
  have hmv : Continuous fun q : (Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ×
      (ℝ × (Fin k → ℝ)) => q.1.1 *ᵥ q.2.2 :=
    (continuous_fst.comp continuous_fst).matrix_mulVec (continuous_snd.comp continuous_snd)
  have h1 : Continuous fun q : (Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ×
      (ℝ × (Fin k → ℝ)) => q.1.2.2 - q.2.1 • q.1.2.1 :=
    (continuous_snd.comp (continuous_snd.comp continuous_fst)).sub
      ((continuous_fst.comp continuous_snd).smul
        (continuous_fst.comp (continuous_snd.comp continuous_fst)))
  have hC : IsClosed C :=
    (isClosed_eq (hκ.comp hmv) continuous_const).inter
      (isClosed_le (continuous_eucl.comp (h1.sub hmv)) continuous_const)
  have h := isClosed_exists_mem_of_isCompact (isCompact_closedBall (0 : ℝ × (Fin k → ℝ)) B) hC
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, RowOK, C, Prod.exists]
  constructor
  · rintro ⟨s, c, hs, hc, h1, h2⟩
    exact ⟨s, c, mem_closedBall_prod_iff.2 ⟨hs, hc⟩, h1, h2⟩
  · rintro ⟨s, c, hsc, h1, h2⟩
    obtain ⟨hs, hc⟩ := mem_closedBall_prod_iff.1 hsc
    exact ⟨s, c, hs, hc, h1, h2⟩

/-- the graph test is a closed condition on `(F, y, M, Cg)` -/
theorem isClosed_nearRank1 (Ω : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (B ε : ℝ) :
    IsClosed {x : Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin k) ℝ ×
      Matrix (Fin n) (Fin g) ℝ | NearRank1 Ω B ε x.1 x.2.1 x.2.2.1 x.2.2.2} := by
  set C : Set ((Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin k) ℝ ×
      Matrix (Fin n) (Fin g) ℝ) × (Fin g → ℝ)) :=
    ⋂ c : Fin k → ℝ, {q | eucl (q.1.2.2.1 *ᵥ c - Ω (q.1.1 *ᵥ c) q.1.2.1 • (q.1.2.2.2 *ᵥ q.2)) ≤
      ε * eucl (q.1.1 *ᵥ c)}
  have hC : IsClosed C := by
    refine isClosed_iInter fun c => isClosed_le ?_ ?_
    · have hF : Continuous fun q : (Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) ×
          Matrix (Fin n) (Fin k) ℝ × Matrix (Fin n) (Fin g) ℝ) × (Fin g → ℝ) => q.1.1 *ᵥ c :=
        (continuous_fst.comp continuous_fst).matrix_mulVec continuous_const
      have hΩ : Continuous fun q : (Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) ×
          Matrix (Fin n) (Fin k) ℝ × Matrix (Fin n) (Fin g) ℝ) × (Fin g → ℝ) =>
          Ω (q.1.1 *ᵥ c) q.1.2.1 :=
        Ω.continuous₂.comp (hF.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst)))
      refine continuous_eucl.comp (Continuous.sub ?_ (hΩ.smul ?_))
      · exact (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
          continuous_fst))).matrix_mulVec continuous_const
      · exact (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
          continuous_fst))).matrix_mulVec continuous_snd
    · exact continuous_const.mul (continuous_eucl.comp
        ((continuous_fst.comp continuous_fst).matrix_mulVec continuous_const))
  have h := isClosed_exists_mem_of_isCompact (isCompact_closedBall (0 : Fin g → ℝ) B) hC
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, NearRank1, C, mem_iInter, mem_closedBall_zero_iff]

end Tests

/-! ## From a failing test to the hypotheses of the strip estimates -/

section FailToStrip

open StratumDisc

variable {n k g : ℕ}

private lemma eucl_smul (t : ℝ) (v : Fin n → ℝ) : eucl (t • v) = |t| * eucl v := by
  rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

private lemma eucl_zero : eucl (0 : Fin n → ℝ) = 0 := by
  rw [eucl_eq_norm]; simp

private lemma eq_zero_of_eucl_eq_zero {v : Fin n → ℝ} (h : eucl v = 0) : v = 0 := by
  rw [eucl_eq_norm, norm_eq_zero] at h
  exact (WithLp.toLp_eq_zero 2).1 h

/-- **"If either graph test fails, at least one of these maps has norm at least `σ_τ`"**
(Lemma 8.8, step "Testing the graph increments", tex 3512–3523), then **"One coefficient of the
affine map on the unit cube has norm at least `c₀σ`"** (step "Linear strips", tex 3472–3473):
if the graph test `NearRank1` fails, `a` is an admissible coefficient vector, and the linear map
`𝖡` dominates `λ` times the residual of the allowed map `x ↦ Ω(x,y) Cg a`, then one coefficient
of `𝖡` in the cube frame `(c₀, cw)` has norm `≥ λε/C_b`.  Hypotheses: `hF` (G: the frame of the
plane is injective), `hbasis` (G: "the section origin and the direction frame form a basis with
bounded inverse", tex 3470–3471). -/
theorem big_of_not_nearRank1 {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (Ω : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) {B ε : ℝ} {F : Matrix (Fin n) (Fin k) ℝ}
    {y : Fin n → ℝ} {M : Matrix (Fin n) (Fin k) ℝ} {Cg : Matrix (Fin n) (Fin g) ℝ}
    (hfail : ¬ NearRank1 Ω B ε F y M Cg) {a : Fin g → ℝ} (ha : ‖a‖ ≤ B)
    (hF : ∀ c, F *ᵥ c = 0 → c = 0) (Bl : (Fin k → ℝ) →ₗ[ℝ] Λ) {lam : ℝ} (hlam : 0 < lam)
    (hB : ∀ c, lam * eucl (M *ᵥ c - Ω (F *ᵥ c) y • (Cg *ᵥ a)) ≤ ‖Bl c‖) {p : ℕ}
    (c₀ : Fin k → ℝ) (cw : Fin p → Fin k → ℝ) {Cb : ℝ} (hCb : 0 < Cb)
    (hbasis : ∀ c, eucl (F *ᵥ c) ≤ 1 → ∃ (a₀ : ℝ) (al : Fin p → ℝ),
      c = a₀ • c₀ + ∑ i, al i • cw i ∧ |a₀| + ∑ i, |al i| ≤ Cb) (hε : 0 < ε) :
    lam * ε / Cb ≤ ‖Bl c₀‖ ∨ ∃ i, lam * ε / Cb ≤ ‖Bl (cw i)‖ := by
  have h1 : ∃ c, ε * eucl (F *ᵥ c) < eucl (M *ᵥ c - Ω (F *ᵥ c) y • (Cg *ᵥ a)) := by
    by_contra hcon
    push Not at hcon
    exact hfail ⟨a, ha, hcon⟩
  obtain ⟨c, hc⟩ := h1
  have hFc : 0 < eucl (F *ᵥ c) := by
    rcases (eucl_nonneg (F *ᵥ c)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : c = 0 := hF c (eq_zero_of_eucl_eq_zero h.symm)
      subst h0
      simp [eucl_zero] at hc
  set e := eucl (F *ᵥ c) with he
  set c' := e⁻¹ • c with hc'
  have hFc' : eucl (F *ᵥ c') ≤ 1 := by
    rw [hc', Matrix.mulVec_smul, eucl_smul, abs_of_pos (inv_pos.2 hFc), ← he,
      inv_mul_cancel₀ hFc.ne']
  obtain ⟨a₀, al, hcl, hab⟩ := hbasis c' hFc'
  have hbig : lam * ε ≤ ‖Bl c'‖ := by
    have h2 := hB c
    have h3 : lam * (ε * e) ≤ ‖Bl c‖ := (mul_le_mul_of_nonneg_left hc.le hlam.le).trans h2
    rw [hc', map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hFc)]
    rw [le_inv_mul_iff₀ hFc]
    linarith
  exact exists_big_coeff Bl c₀ cw c' a₀ al hcl hCb hab (mul_pos hlam hε) hbig

/-- **"If `‖𝖡'‖ ≥ σ_τ`, the strip bound already suffices"** (tex 3552): when every cell of an
alternative contains a point at which the affine map is so small that the whole cell lies in the
strip `‖𝖡x‖ ≤ κ`, no point remains and the alternative is a graph alternative. -/
theorem graphAlt_of_strip {Λ : Type*} [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] {p N : ℕ}
    (b₀ : Λ) (b : Fin (p + 1) → Λ) {σ κ θ δ η h : ℝ}
    (hbig : σ ≤ ‖b₀‖ ∨ ∃ i, σ ≤ ‖b i‖) (A : Finset (Fin (p + 1) → Fin N))
    (hA : ∀ c ∈ A, ∃ t ∈ gridCell N c, ‖affineCube b₀ b t‖ + (∑ i, ‖b i‖) / N ≤ κ) :
    GraphAlt (Λ := Λ) σ κ θ δ η h A := by
  refine ⟨b₀, b, hbig, fun x hx => ?_⟩
  exfalso
  obtain ⟨hxU, hxs⟩ := hx
  simp only [mem_iUnion] at hxU
  obtain ⟨c, hc, hxc⟩ := hxU
  obtain ⟨t, ht, htκ⟩ := hA c hc
  apply hxs
  have h1 := norm_affine_sub_le_of_mem_gridCell b₀ b hxc ht
  have h2 := norm_sub_norm_le (affineCube b₀ b x) (affineCube b₀ b t)
  simp only [affineCube] at h1 h2 htκ ⊢
  show ‖b₀ + ∑ i, x i • b i‖ ≤ κ
  linarith

/-- an empty alternative is a graph alternative (in a nontrivial `Λ`) -/
theorem graphAlt_empty {Λ : Type*} [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [Nontrivial Λ]
    {p N : ℕ} {σ κ θ δ η h : ℝ} (hσ : 0 ≤ σ) :
    GraphAlt (Λ := Λ) (p := p) (N := N) σ κ θ δ η h ∅ := by
  obtain ⟨b₀, hb₀⟩ := exists_norm_eq Λ hσ
  refine ⟨b₀, 0, Or.inl hb₀.ge, fun x hx => ?_⟩
  exfalso
  obtain ⟨hxU, -⟩ := hx
  simp at hxU

/-- **The row test fails quantitatively** (Lemma 8.8, step "Testing the second row at `k = 2n`",
tex 3480–3482): if the bounded row test fails and (G, compact patches) every approximant of `y'`
within `τ/√n` by `ℝy + S` has bounded coefficients (`hcoef`: "the coefficient of `y_i` in an
approximation of `y'` by `ℝy_i + S` is bounded", tex 3814–3815, and the compact frame bounds),
then `y'` is at distance `≥ τ/√n` from `ℝy + S`, `S = D ∩ ker κP`. -/
theorem infDist_of_not_rowOK {r : ℕ} (κP : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)) {B τ : ℝ}
    {F : Matrix (Fin n) (Fin k) ℝ} {y y' : Fin n → ℝ} (hfail : ¬ RowOK κP B τ F y y')
    (hcoef : ∀ v ∈ (Submodule.span ℝ {y} ⊔
        (LinearMap.range F.mulVecLin ⊓ LinearMap.ker κP) : Submodule ℝ (Fin n → ℝ)),
      ‖y' - v‖ < τ / Real.sqrt n → ∃ (s : ℝ) (c : Fin k → ℝ), |s| ≤ B ∧ ‖c‖ ≤ B ∧
        κP (F *ᵥ c) = 0 ∧ v = s • y + F *ᵥ c) :
    τ / Real.sqrt n ≤ infDist y' ((Submodule.span ℝ {y} ⊔
      (LinearMap.range F.mulVecLin ⊓ LinearMap.ker κP) : Submodule ℝ (Fin n → ℝ)) :
        Set (Fin n → ℝ)) := by
  refine (le_infDist ⟨0, Submodule.zero_mem _⟩).2 fun v hv => ?_
  rw [dist_eq_norm]
  by_contra hlt
  push Not at hlt
  obtain ⟨s, c, hs, hc, hκ, rfl⟩ := hcoef v hv hlt
  apply hfail
  refine ⟨s, c, hs, hc, hκ, ?_⟩
  have h1 := eucl_le_sqrt_mul_norm (y' - (s • y + F *ᵥ c))
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have e : y' - s • y - F *ᵥ c = y' - (s • y + F *ᵥ c) := by abel
  rw [e]
  rcases hsq.lt_or_eq with hpos | h0
  · have h2 := (lt_div_iff₀ hpos).1 hlt
    nlinarith
  · rw [← h0, zero_mul] at h1
    rw [← h0, div_zero] at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))

end FailToStrip

/-! ## The joint tests at the source, as functions of the data value -/

section Objects

open StageChartsV2 StratumSkel

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ}

/-- **The objects of the joint tests, computed at the source** (eq:tests, eq:rowtest, tex
3319–3343: "All spaces in these tests are computed at the source").  They are functions of the
plaque labels of the source (`a`) and of the partner (`a'`), hence of the data value
`w = ((m, a), a')` of the pair.  On the stratum (`stratumTestObj`) they are the actual objects:
`Ω` the intersection form, `κP` the projection `π` (so `K = ker κP`), `F a` the frame of the plaque
plane `D` (`x = F c`), `yr a` the second row of the plaque, `Hm`, `Dm` the graph increments of
the partner plane over `D` (eq:h0) in the frame of `D`, `Cg a` a frame of the image space
`G^⊥/P` of the allowed maps. -/
structure TestObj (D : ChartsR ρ W Bst) where
  n : ℕ
  k : ℕ
  r : ℕ
  g : ℕ
  Ω : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ
  κP : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)
  F : D.𝒜 → Matrix (Fin n) (Fin k) ℝ
  hF : Measurable F
  yr : D.𝒜 → Fin n → ℝ
  hyr : Measurable yr
  Hm : D.𝒜 × D.𝒜 → Matrix (Fin n) (Fin k) ℝ
  hHm : Measurable Hm
  Dm : D.𝒜 × D.𝒜 → Matrix (Fin n) (Fin k) ℝ
  hDm : Measurable Dm
  Cg : D.𝒜 → Matrix (Fin n) (Fin g) ℝ
  hCg : Measurable Cg

/-- **The parameters of the joint tests** (D): the tolerance `τ` and the widths `c, c_r` of
(eq:tests) ("For `c, c_r > 0` and a tolerance `τ > 0` the desired tests are", tex 3319–3320),
the depth scale `D_j` of a bin (a function of `(j, m)`), the bound `B` of the allowed maps
(compact patches), whether the row test applies (`top`: `k = 2n`), its tolerance `τ_r` and the
bound `B_r` of its approximant. -/
structure TestPar where
  τ : ℝ
  c : ℝ
  cr : ℝ
  B : ℝ
  Dsc : ℕ → ℤ → ℝ
  top : Bool
  τr : ℝ
  Brow : ℝ

namespace TestObj

variable {D : ChartsR ρ W Bst} (O : TestObj D) (T : TestPar)

/-- the second graph test of (eq:tests): `Δ` within `τ c_r d` (`d = e^{-j}`) of a map killing
`D ∩ y^⊥` -/
def DOK (j : ℕ) (w : (ℤ × D.𝒜) × D.𝒜) : Prop :=
  NearRank1 O.Ω T.B (T.τ * T.cr * Real.exp (-(j : ℝ))) (O.F w.1.2) (O.yr w.1.2)
    (O.Dm (w.1.2, w.2)) (1 : Matrix (Fin O.n) (Fin O.n) ℝ)

/-- the row test (eq:rowtest) -/
def ROK (w : (ℤ × D.𝒜) × D.𝒜) : Prop :=
  RowOK O.κP T.Brow T.τr (O.F w.1.2) (O.yr w.1.2) (O.yr w.2)

lemma measurableSet_DOK (j : ℕ) : MeasurableSet {w : (ℤ × D.𝒜) × D.𝒜 | O.DOK T j w} := by
  have ha : Measurable fun w : (ℤ × D.𝒜) × D.𝒜 => w.1.2 := measurable_snd.comp measurable_fst
  have hm : Measurable fun w : (ℤ × D.𝒜) × D.𝒜 =>
      (O.F w.1.2, O.yr w.1.2, O.Dm (w.1.2, w.2), (1 : Matrix (Fin O.n) (Fin O.n) ℝ)) :=
    (O.hF.comp ha).prodMk ((O.hyr.comp ha).prodMk
      ((O.hDm.comp (ha.prodMk measurable_snd)).prodMk measurable_const))
  exact hm (isClosed_nearRank1 O.Ω T.B _).measurableSet

lemma measurableSet_ROK : MeasurableSet {w : (ℤ × D.𝒜) × D.𝒜 | O.ROK T w} := by
  have ha : Measurable fun w : (ℤ × D.𝒜) × D.𝒜 => w.1.2 := measurable_snd.comp measurable_fst
  have hm : Measurable fun w : (ℤ × D.𝒜) × D.𝒜 => (O.F w.1.2, O.yr w.1.2, O.yr w.2) :=
    (O.hF.comp ha).prodMk ((O.hyr.comp ha).prodMk (O.hyr.comp measurable_snd))
  exact hm (isClosed_rowOK O.κP T.Brow T.τr).measurableSet

end TestObj

end Objects

/-! ## The forecast with the pinned success set -/

section Forecast

open StageChartsV2 StratumSkel StageForecastV3

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {R : FirstRowData D.frame}

/-- **The displacement `ξ` of a pair** (tex 3398–3401: "Put `κ = Ω(x, y')` ... and consider
`ξ = (-log κ, Ω(H₀πx, q_j), Δ₀x)`"), with `x = F_a c_x` the first row of the source in the frame
of its plane (`srcC`), `y'` the partner row, `Δ₀ = Δ/d = e^j Δ`; the scalar coordinate `ξ₂` is a
parameter, not used by the tests below.-/
noncomputable def xiOf (O : TestObj D) (srcC : ℕ → Z → Fin O.k → ℝ) {Ξ₂ : Type}
    (ξ₂ : ℕ → ℕ → Z × D.𝒜 → Ξ₂) (N j : ℕ) (q : Z × D.𝒜) : ℝ × Ξ₂ × (Fin O.n → ℝ) :=
  (-Real.log (O.Ω (O.F (D.ι j q.1).1 *ᵥ srcC j q.1) (O.yr q.2)), ξ₂ N j q,
    Real.exp (j : ℝ) • (O.Dm ((D.ι j q.1).1, q.2) *ᵥ srcC j q.1))

/-- **The parameters of the strip estimates** (D, tex 3480–3565): the space `Λ` of the maps
`𝖡, 𝖡'`, the threshold `σ`, the strip width `κ_g`, the two-interval constants `θ_g, δ_g`, the
transported bound `η_g`, the chord length `h_g` with `m_g h_g ≥ 1`, the row bound `s_R`, `N₀`. -/
structure FcPar where
  Λ : Type
  [nΛ : NormedAddCommGroup Λ]
  [iΛ : InnerProductSpace ℝ Λ]
  σ : ℝ
  κg : ℝ
  θg : ℝ
  δg : ℝ
  ηg : ℝ
  hg : ℝ
  mg : ℕ
  hσ : 0 < σ
  hκg : 0 < κg
  hhg : 0 < hg
  hmg : 1 ≤ mg * hg
  hηg : ηg < κg * θg
  sR : ℝ
  N₀ : ℕ
  [ntΛ : Nontrivial Λ]

attribute [instance] FcPar.nΛ FcPar.iΛ FcPar.ntΛ

variable (D R)

/-- **The geometry of a row-test alternative** (Lemma 8.8, step "Testing the second row at
`k = 2n`", tex 3480–3490), at the labels `a` (source) and `a'` (partner), in the sup norm of
`ℝ^n`.  All (G) (compact patches), except the margin and the final bound (D, order of choices):
* `y ∈ D`, and `y' = u + e`, `u ∈ D`, `‖e‖ ≤ δ` (G: "`y' ∈ D'` is within `o(1)` of `D` by the
  graph meshes");
* `κ`, nondegeneracy (G + D: "`D = span(x,y,S)` has radical `S`, with the induced form uniformly
  nondegenerate on `D/S`");
* `C_b^R`, the cube basis (G: "the section origin and the direction frame form a basis with
  bounded inverse");
* the margin `κ(τ' - δ) - ‖Ω‖δ > 0`, `τ' = τ_r/√n` (D: `δ` small after `τ`);
* `hcoef` (G: the bounded coefficients of approximants, tex 3814–3815, see
  `infDist_of_not_rowOK`);
* the bound of the proportion by `s_R` for the possible centres `|r| ≤ L_κ + ζ` (D: "`O_τ(ζ +
  N⁻¹)`", `ζ` small and `N` large). -/
def RowGeom {D : ChartsR ρ W Bst} (O : TestObj D) (sR Brow τr ζ Lκ : ℝ) (N p : ℕ)
    (c₀ : Fin O.k → ℝ) (cw : Fin p → Fin O.k → ℝ) (a a' : D.𝒜) : Prop :=
  ∃ (u e : Fin O.n → ℝ) (κ δ CbR : ℝ),
    O.yr a ∈ LinearMap.range (O.F a).mulVecLin ∧ u ∈ LinearMap.range (O.F a).mulVecLin ∧
    O.yr a' = u + e ∧ 0 ≤ κ ∧ ‖e‖ ≤ δ ∧
    (∀ v ∈ LinearMap.range (O.F a).mulVecLin, ∃ x ∈ LinearMap.range (O.F a).mulVecLin,
      ‖x‖ ≤ 1 ∧ κ * infDist v ((LinearMap.range (O.F a).mulVecLin ⊓ LinearMap.ker O.κP :
        Submodule ℝ (Fin O.n → ℝ)) : Set (Fin O.n → ℝ)) ≤ |O.Ω x v|) ∧
    0 < CbR ∧
    (∀ x ∈ LinearMap.range (O.F a).mulVecLin, ‖x‖ ≤ 1 → ∃ (a₀ : ℝ) (al : Fin p → ℝ),
      x = a₀ • (O.F a *ᵥ c₀) + ∑ i, al i • (O.F a *ᵥ cw i) ∧ |a₀| + ∑ i, |al i| ≤ CbR) ∧
    0 < κ * (τr / Real.sqrt O.n - δ) - ‖O.Ω‖ * δ ∧
    (∀ v ∈ (Submodule.span ℝ {O.yr a} ⊔ (LinearMap.range (O.F a).mulVecLin ⊓
        LinearMap.ker O.κP) : Submodule ℝ (Fin O.n → ℝ)),
      ‖O.yr a' - v‖ < τr / Real.sqrt O.n → ∃ (s : ℝ) (c : Fin O.k → ℝ), |s| ≤ Brow ∧
        ‖c‖ ≤ Brow ∧ O.κP (O.F a *ᵥ c) = 0 ∧ v = s • O.yr a + O.F a *ᵥ c) ∧
    ∀ r : ℝ, |r| ≤ Lκ + ζ →
      (4 * (p : ℝ) + 4) * (2 * Real.exp (-r) * ζ +
        (∑ i, ‖O.Ω (O.F a *ᵥ cw i) (O.yr a') - Real.exp (-r) * O.Ω (O.F a *ᵥ cw i) (O.yr a)‖) /
          N) / ((κ * (τr / Real.sqrt O.n - δ) - ‖O.Ω‖ * δ) / CbR) ≤ sR

/-! ### The proportion bound `s_F` -/

end Forecast

section RowPlane

open MixedCase

variable {d i : ℕ}

lemma snocCol_mulVec_snoc (M : Matrix (Fin d) (Fin i) ℝ) (u : Fin d → ℝ) (a : Fin i → ℝ)
    (b : ℝ) : snocCol M u *ᵥ (Fin.snoc a b : Fin (i + 1) → ℝ) = M *ᵥ a + b • u := by
  ext x
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, snocCol, mul_comm]

lemma snocCol_orthonormal {M : Matrix (Fin d) (Fin i) ℝ} {u : Fin d → ℝ}
    (hM : M.transpose * M = 1) (hu : M.transpose *ᵥ u = 0) (hu1 : u ⬝ᵥ u = 1) :
    (snocCol M u).transpose * snocCol M u = 1 := by
  ext k l
  refine Fin.lastCases ?_ (fun k => ?_) k <;> refine Fin.lastCases ?_ (fun l => ?_) l
  · simpa [Matrix.mul_apply, dotProduct] using hu1
  · have h := congrFun hu l
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h
    simp [Matrix.mul_apply, mul_comm, h, (Fin.castSucc_ne_last l).symm]
  · have h := congrFun hu k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h
    simp [Matrix.mul_apply, h]
  · have h := congrFun (congrFun hM k) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using h

lemma gramDet_eq_one {M : Matrix (Fin d) (Fin i) ℝ} (hM : M.transpose * M = 1) :
    gramDet M = 1 := by
  rw [gramDet, hM, Matrix.det_one]

lemma dot_mulVec_orth {Q : Matrix (Fin d) (Fin i) ℝ} (hQ : Q.transpose * Q = 1)
    (w : Fin i → ℝ) : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec, dotProduct_comm]

open ExperimentCore

private lemma nsq_eq_eucl_sq (v : Fin d → ℝ) : nsq v = eucl v ^ 2 := by
  rw [MixedCase.eucl_sq]; rfl

private lemma abs_last_le {s : ℕ} (w : Fin (s + 1) → ℝ) : |w (Fin.last s)| ≤ eucl w := by
  rw [← Real.sqrt_sq_eq_abs, eucl]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  simp only [dotProduct]
  exact Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg (w i))
    (Finset.mem_univ _)

private lemma eucl_orth {d i : ℕ} {Q : Matrix (Fin d) (Fin i) ℝ} (hQ : Q.transpose * Q = 1)
    (w : Fin i → ℝ) : eucl (Q *ᵥ w) = eucl w := by
  rw [eucl, eucl, dot_mulVec_orth hQ]

/-- **The plane data of a list at `k = 2n` from the row test through success** (proof of Lemma
9.4, "The first discrete step", tex 3808–3822), for one list `T` of candidates successful with
one partner whose row is `y'`.  With `S` spanned by the orthonormal frame `Sf`:
* the row test (`hrow`, E: Lemma 8.8 through success, Def 9.1(d); `τ = e^{-6h}` in the paper)
  gives `y' ≈ t_i y_i + S`;
* "the coefficient of `y_i` in an approximation of `y'` by `ℝy_i + S` is bounded away from zero,
  by pairing with `x_i` in the common patch": `φ_i = Ω(x_i, ·)` with `φ_i(y_i) = 1`, `φ_i` kills
  `S` (G: `S ⊆ K`, the radical), `|φ_i| ≤ C_x` (G), `φ_i(y') ≥ κ₀` (G: "`κ = Ω(x, y')`, which is
  uniformly close to one");
* hence each `y_i` is within `2τ/κ₀` of `R = ℝy' + S`; **with `b = y_{i₀}`** (as `PlaneData`
  requires) instead of the paper's `b = y'`, the rows are within `4τ/κ₀` of `b + R`: the factor
  `2` is absorbed in the choice `4τ/κ₀ ≤ C₀ ρ_b e^{-4h}` (D);
* `R_i = ℝy_i + S` has gap `≤ τ/d₀` to `R` (`d₀` the transversality of `y'` and `y_i` to `S`, G:
  "`y_i` is uniformly transverse to `S`");
* "Since `A_i` fixes `S`, `e^h A_i y_i` is bounded and `y_i` is uniformly transverse to `S`, we
  get `Jac_{s+1}(A_i|_{R_i}) ≪ e^{-h}`": `hfix` (G: transport fixes the labelled kernel),
  `hAy` (G/D: `A_i y_i = e^{-h} y_{i,j+h}`, `codingOf_y_out`, with the radius bound) — **proved**
  here by base times height (`gramDet_snocCol_sub`, `gramDet_snocCol_of_orth`);
* `C_n`, `hA`, `hAi` (G): chart norms `C_n e^h`; the remaining conditions (D, `h` large). -/
theorem rowPlane_core {ι : Type*} (T : Finset ι) {s : ℕ} (Sf : Matrix (Fin d) (Fin s) ℝ)
    (hSf : Sf.transpose * Sf = 1) (Q₀ : Matrix (Fin d) (Fin (s + 1)) ℝ)
    (hQ₀ : Q₀.transpose * Q₀ = 1) (y : ι → Fin d → ℝ) (y' : Fin d → ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) {τ Cx κ₀ d₀ Cn Crad C₀ρ KJ γ : ℝ} (h : ℕ)
    (hrow : ∀ ω ∈ T, ∃ (t : ℝ) (c : Fin s → ℝ), eucl (y' - t • y ω - Sf *ᵥ c) ≤ τ)
    (φ : ι → (Fin d → ℝ) →ₗ[ℝ] ℝ) (hφy : ∀ ω ∈ T, φ ω (y ω) = 1)
    (hφS : ∀ ω ∈ T, ∀ c, φ ω (Sf *ᵥ c) = 0) (hCx : 0 ≤ Cx)
    (hφb : ∀ ω ∈ T, ∀ u, |φ ω u| ≤ Cx * eucl u) (hκ : ∀ ω ∈ T, κ₀ ≤ φ ω y')
    (hd₀ : 0 < d₀) (htrP : T.Nonempty → d₀ ≤ eucl (y' - Sf *ᵥ (Sf.transpose *ᵥ y')))
    (htr : ∀ ω ∈ T, d₀ ≤ eucl (y ω - Sf *ᵥ (Sf.transpose *ᵥ y ω))) (hCn : 0 ≤ Cn)
    (hA : ∀ ω ∈ T, ∀ v : Fin d → ℝ, nsq (A ω *ᵥ v) ≤ (Cn * Real.exp h) ^ 2 * nsq v)
    (hAi : ∀ ω ∈ T, ∀ v : Fin d → ℝ, nsq v ≤ (Cn * Real.exp h) ^ 2 * nsq (A ω *ᵥ v))
    (hfix : ∀ ω ∈ T, A ω * Sf = Sf)
    (hAy : ∀ ω ∈ T, eucl (A ω *ᵥ y ω) ≤ Crad * Real.exp (-(h : ℝ)))
    (hτ : 0 ≤ τ) (hκ₀ : 0 < κ₀) (hκτ : Cx * τ ≤ κ₀ / 2)
    (hrowC : 4 * τ / κ₀ ≤ C₀ρ * Real.exp (-(4 * h)))
    (hg1 : τ / d₀ ≤ 1 / 2) (hg2 : 2 * (Cn * Real.exp h) ^ 2 * (τ / d₀) ≤ 1)
    (hJ : Crad / d₀ ≤ KJ * Real.exp (γ * h)) :
    ∃ (Q : Matrix (Fin d) (Fin (s + 1)) ℝ) (b : Fin d → ℝ), Q.transpose * Q = 1 ∧
      (T.Nonempty → ∃ ω₀ ∈ T, b = y ω₀) ∧
      ∀ ω ∈ T,
        (∃ w : Fin (s + 1) → ℝ, nsq (b + Q *ᵥ w - y ω) ≤ (C₀ρ * Real.exp (-(4 * h))) ^ 2) ∧
        ∃ (Pi : Matrix (Fin d) (Fin (s + 1)) ℝ) (g an bn : ℝ), Pi.transpose * Pi = 1 ∧
          0 ≤ g ∧ g < 1 ∧
          (∀ w : Fin (s + 1) → ℝ,
            distTo (LinearMap.range Pi.mulVecLin) (Q *ᵥ w) ≤ g * eucl (Q *ᵥ w)) ∧
          0 ≤ an ∧ 0 ≤ bn ∧
          (∀ v : Fin d → ℝ, nsq (A ω *ᵥ v) ≤ an ^ 2 * nsq v) ∧
          (∀ v : Fin d → ℝ, nsq v ≤ bn ^ 2 * nsq (A ω *ᵥ v)) ∧
          an * bn * (g / (1 - g)) ≤ 1 ∧
          Real.sqrt (gramDet (A ω * Pi)) ≤ KJ * Real.exp ((-1 + γ) * h) := by
  classical
  by_cases hT : T.Nonempty
  swap
  · exact ⟨Q₀, 0, hQ₀, fun h' => absurd h' hT, fun ω hω => absurd ⟨ω, hω⟩ hT⟩
  obtain ⟨ω₀, hω₀⟩ := hT
  choose! t c hrow' using hrow
  -- the residuals and the frames
  set res : (Fin d → ℝ) → (Fin d → ℝ) := fun v => v - Sf *ᵥ (Sf.transpose *ᵥ v) with hres
  have hres_orth : ∀ v, Sf.transpose *ᵥ res v = 0 := fun v => (orth_split hSf v).1
  have hres_le : ∀ v, eucl (res v) ≤ eucl v := fun v => by
    have h1 := (orth_split hSf v).2
    rw [eucl, eucl]
    exact Real.sqrt_le_sqrt h1
  set u' := res y' with hu'
  have hu'pos : d₀ ≤ eucl u' := htrP ⟨ω₀, hω₀⟩
  have hu'0 : 0 < eucl u' := hd₀.trans_le hu'pos
  set Q := snocCol Sf ((eucl u')⁻¹ • u') with hQ
  have hunit : ∀ v : Fin d → ℝ, 0 < eucl v →
      (((eucl v)⁻¹ • v) ⬝ᵥ ((eucl v)⁻¹ • v)) = 1 := fun v hv => by
    rw [← MixedCase.eucl_sq, eucl_smul, abs_of_pos (inv_pos.2 hv), inv_mul_cancel₀ hv.ne',
      one_pow]
  have horthv : ∀ v : Fin d → ℝ, Sf.transpose *ᵥ ((eucl (res v))⁻¹ • res v) = 0 := fun v => by
    rw [Matrix.mulVec_smul, hres_orth, smul_zero]
  have hQo : Q.transpose * Q = 1 := snocCol_orthonormal hSf (horthv y') (hunit u' hu'0)
  -- each candidate: the coefficient, the deviation and the point of `R`
  have hdev : ∀ ω ∈ T, κ₀ / 2 ≤ t ω ∧
      eucl (y ω - (t ω)⁻¹ • (y' - Sf *ᵥ c ω)) ≤ 2 * τ / κ₀ := by
    intro ω hω
    have hr := hrow' ω hω
    have hφ : φ ω (y' - t ω • y ω - Sf *ᵥ c ω) = φ ω y' - t ω := by
      rw [map_sub, map_sub, map_smul, hφy ω hω, hφS ω hω, smul_eq_mul, mul_one, sub_zero]
    have h1 := hφb ω hω (y' - t ω • y ω - Sf *ᵥ c ω)
    rw [hφ] at h1
    have h2 : φ ω y' - t ω ≤ Cx * τ :=
      (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hr hCx))
    have ht : κ₀ / 2 ≤ t ω := by linarith [hκ ω hω]
    have htpos : 0 < t ω := lt_of_lt_of_le (half_pos hκ₀) ht
    refine ⟨ht, ?_⟩
    have e : y ω - (t ω)⁻¹ • (y' - Sf *ᵥ c ω) = -(t ω)⁻¹ • (y' - t ω • y ω - Sf *ᵥ c ω) := by
      rw [smul_sub, smul_sub, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ htpos.ne']
      module
    rw [e, eucl_smul, abs_neg, abs_of_pos (inv_pos.2 htpos)]
    rw [inv_mul_le_iff₀ htpos]
    calc eucl (y' - t ω • y ω - Sf *ᵥ c ω) ≤ τ := hr
      _ = t ω * (2 * τ / κ₀) * (κ₀ / (2 * t ω)) := by field_simp
      _ ≤ t ω * (2 * τ / κ₀) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          linarith
      _ = t ω * (2 * τ / κ₀) := mul_one _
  -- the points of `R` are values of `Q`
  have hQval : ∀ ω ∈ T, (t ω)⁻¹ • (y' - Sf *ᵥ c ω) =
      Q *ᵥ (Fin.snoc ((t ω)⁻¹ • (Sf.transpose *ᵥ y' - c ω)) ((t ω)⁻¹ * eucl u') :
        Fin (s + 1) → ℝ) := by
    intro ω _
    rw [hQ, snocCol_mulVec_snoc, smul_smul, mul_assoc, mul_inv_cancel₀ hu'0.ne', mul_one,
      Matrix.mulVec_smul, Matrix.mulVec_sub, hu', hres]
    module
  refine ⟨Q, y ω₀, hQo, fun _ => ⟨ω₀, hω₀, rfl⟩, fun ω hω => ⟨?_, ?_⟩⟩
  · -- the rows are close to `b + R`
    refine ⟨Fin.snoc ((t ω)⁻¹ • (Sf.transpose *ᵥ y' - c ω)) ((t ω)⁻¹ * eucl u') -
      Fin.snoc ((t ω₀)⁻¹ • (Sf.transpose *ᵥ y' - c ω₀)) ((t ω₀)⁻¹ * eucl u'), ?_⟩
    rw [Matrix.mulVec_sub, ← hQval ω hω, ← hQval ω₀ hω₀, nsq_eq_eucl_sq]
    have e : y ω₀ + ((t ω)⁻¹ • (y' - Sf *ᵥ c ω) - (t ω₀)⁻¹ • (y' - Sf *ᵥ c ω₀)) - y ω =
        (y ω₀ - (t ω₀)⁻¹ • (y' - Sf *ᵥ c ω₀)) - (y ω - (t ω)⁻¹ • (y' - Sf *ᵥ c ω)) := by
      abel
    rw [e]
    have h1 := (hdev ω₀ hω₀).2
    have h2 := (hdev ω hω).2
    have h3 := eucl_add_le (y ω₀ - (t ω₀)⁻¹ • (y' - Sf *ᵥ c ω₀))
      (-(y ω - (t ω)⁻¹ • (y' - Sf *ᵥ c ω)))
    rw [eucl_neg, ← sub_eq_add_neg] at h3
    have h0 := eucl_nonneg ((y ω₀ - (t ω₀)⁻¹ • (y' - Sf *ᵥ c ω₀)) -
      (y ω - (t ω)⁻¹ • (y' - Sf *ᵥ c ω)))
    have h4 : 4 * τ / κ₀ = 2 * τ / κ₀ + 2 * τ / κ₀ := by ring
    exact pow_le_pow_left₀ h0 (by linarith) 2
  · -- the frame of `R_i`, the gap, the norms and the Jacobian
    obtain ⟨ht, -⟩ := hdev ω hω
    have htpos : 0 < t ω := lt_of_lt_of_le (half_pos hκ₀) ht
    set uω := res (y ω) with huω
    have huω0 : 0 < eucl uω := hd₀.trans_le (htr ω hω)
    set Pi := snocCol Sf ((eucl uω)⁻¹ • uω) with hPi
    have hPio : Pi.transpose * Pi = 1 := snocCol_orthonormal hSf (horthv (y ω)) (hunit uω huω0)
    have hmemS : ∀ x, Sf *ᵥ x ∈ LinearMap.range Pi.mulVecLin := fun x =>
      ⟨Fin.snoc x 0, by rw [Matrix.mulVecLin_apply, hPi, snocCol_mulVec_snoc, zero_smul,
        add_zero]⟩
    have hmemy : y ω ∈ LinearMap.range Pi.mulVecLin :=
      ⟨Fin.snoc (Sf.transpose *ᵥ y ω) (eucl uω), by
        rw [Matrix.mulVecLin_apply, hPi, snocCol_mulVec_snoc, smul_smul,
          mul_inv_cancel₀ huω0.ne', one_smul, huω, hres]
        module⟩
    set g := τ / d₀ with hg
    have hg0 : 0 ≤ g := div_nonneg hτ hd₀.le
    refine ⟨Pi, g, Cn * Real.exp h, Cn * Real.exp h, hPio, hg0, by linarith, ?_,
      mul_nonneg hCn (Real.exp_pos _).le, mul_nonneg hCn (Real.exp_pos _).le, hA ω hω,
      hAi ω hω, ?_, ?_⟩
    · -- the gap
      intro w
      rw [← Fin.snoc_init_self w]
      set α := Fin.init w
      set β := w (Fin.last s)
      set k := β * (eucl u')⁻¹ with hk
      have hmem : Sf *ᵥ α + k • (t ω • y ω + Sf *ᵥ c ω - Sf *ᵥ (Sf.transpose *ᵥ y')) ∈
          LinearMap.range Pi.mulVecLin := by
        refine Submodule.add_mem _ (hmemS α) (Submodule.smul_mem _ k ?_)
        exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hmemy)
          (hmemS _)) (hmemS _)
      have hd := distTo_le _ (Q *ᵥ (Fin.snoc α β : Fin (s + 1) → ℝ)) hmem
      have e : Q *ᵥ (Fin.snoc α β : Fin (s + 1) → ℝ) - (Sf *ᵥ α +
          k • (t ω • y ω + Sf *ᵥ c ω - Sf *ᵥ (Sf.transpose *ᵥ y'))) =
          k • (y' - t ω • y ω - Sf *ᵥ c ω) := by
        rw [hQ, snocCol_mulVec_snoc, smul_smul, hk, hu', hres]
        module
      rw [e, eucl_smul] at hd
      refine hd.trans ?_
      have hβ : |β| ≤ eucl (Q *ᵥ (Fin.snoc α β : Fin (s + 1) → ℝ)) := by
        rw [eucl_orth hQo]
        have := abs_last_le (Fin.snoc α β : Fin (s + 1) → ℝ)
        rwa [Fin.snoc_last] at this
      have hr := hrow' ω hω
      rw [hk, abs_mul, abs_of_pos (inv_pos.2 hu'0), hg]
      calc |β| * (eucl u')⁻¹ * eucl (y' - t ω • y ω - Sf *ᵥ c ω)
          ≤ |β| * d₀⁻¹ * τ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              ((inv_le_inv₀ hu'0 hd₀).2 hu'pos) (abs_nonneg _)) hr (eucl_nonneg _)
              (mul_nonneg (abs_nonneg _) (inv_pos.2 hd₀).le)
        _ = τ / d₀ * |β| := by ring
        _ ≤ τ / d₀ * eucl (Q *ᵥ (Fin.snoc α β : Fin (s + 1) → ℝ)) :=
            mul_le_mul_of_nonneg_left hβ hg0
    · -- smallness
      have hdiv : g / (1 - g) ≤ 2 * g := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      calc Cn * Real.exp h * (Cn * Real.exp h) * (g / (1 - g))
          ≤ Cn * Real.exp h * (Cn * Real.exp h) * (2 * g) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 2 * (Cn * Real.exp h) ^ 2 * (τ / d₀) := by rw [hg]; ring
        _ ≤ 1 := hg2
    · -- the Jacobian (base times height)
      have hAP : A ω * Pi = snocCol Sf (A ω *ᵥ ((eucl uω)⁻¹ • uω)) := by
        rw [hPi, mul_snocCol, hfix ω hω]
      set v := A ω *ᵥ ((eucl uω)⁻¹ • uω) with hv
      have hg1' := gramDet_snocCol_sub Sf v (Sf.transpose *ᵥ v)
      have hg2' := gramDet_snocCol_of_orth Sf (v - Sf *ᵥ (Sf.transpose *ᵥ v))
        (hres_orth v)
      rw [gramDet_eq_one hSf, one_mul] at hg2'
      rw [hAP, ← hg1', hg2']
      -- the residual of `v` is that of `A y / |u|`
      have hresv : v - Sf *ᵥ (Sf.transpose *ᵥ v) =
          (eucl uω)⁻¹ • res (A ω *ᵥ y ω) := by
        have hAS : A ω *ᵥ (Sf *ᵥ (Sf.transpose *ᵥ y ω)) = Sf *ᵥ (Sf.transpose *ᵥ y ω) := by
          rw [Matrix.mulVec_mulVec, hfix ω hω]
        have hv' : v = (eucl uω)⁻¹ • (A ω *ᵥ y ω - Sf *ᵥ (Sf.transpose *ᵥ y ω)) := by
          rw [hv, huω, hres, Matrix.mulVec_smul, Matrix.mulVec_sub, hAS]
        have hkill : ∀ x, Sf.transpose *ᵥ (Sf *ᵥ x) = x := fun x => by
          rw [Matrix.mulVec_mulVec, hSf, Matrix.one_mulVec]
        rw [hv', hres]
        simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, hkill]
        module
      rw [hresv, ← MixedCase.eucl_sq, Real.sqrt_sq (eucl_nonneg _), eucl_smul,
        abs_of_pos (inv_pos.2 huω0)]
      have h1 := hres_le (A ω *ᵥ y ω)
      have h2 := hAy ω hω
      have hCr : 0 ≤ Crad := by
        have := (eucl_nonneg _).trans h2
        exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
      calc (eucl uω)⁻¹ * eucl (res (A ω *ᵥ y ω))
          ≤ d₀⁻¹ * (Crad * Real.exp (-(h : ℝ))) :=
            mul_le_mul ((inv_le_inv₀ huω0 hd₀).2 (htr ω hω)) (h1.trans h2) (eucl_nonneg _)
              (inv_pos.2 hd₀).le
        _ = Crad / d₀ * Real.exp (-(h : ℝ)) := by ring
        _ ≤ KJ * Real.exp (γ * h) * Real.exp (-(h : ℝ)) :=
            mul_le_mul_of_nonneg_right hJ (Real.exp_pos _).le
        _ = KJ * Real.exp ((-1 + γ) * h) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf

end RowPlane

section Stratum

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p)

/-- **The frame of the plaque plane `D`** of a (timed) plaque label: the first rows of the plaque
points at the section coordinates `0` and `e_i`, differenced.  On complete components its
columns are `coneV a (e_k)` (`labFrame_mulVec`), so its range is the plane `planeOf`. -/
noncomputable def labFrame (a : ℕ × P.𝒜) : Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ :=
  Matrix.of fun r k => (Fin.cons (G.dev (P.plaqueEv (a.2, 0))).1
    (fun i => (G.dev (P.plaqueEv (a.2, Pi.single i 1))).1 - (G.dev (P.plaqueEv (a.2, 0))).1) :
      Fin (p + 1) → Fin G.V.dV → ℝ) k r

/-- **The second row of a plaque** (constant on its component, `comp_fiber`) -/
noncomputable def labRow (a : ℕ × P.𝒜) : Fin G.V.dV → ℝ := (G.dev (P.plaqueEv (a.2, 0))).2

lemma measurable_rowAt (z : Fin p → ℝ) :
    Measurable fun a : ℕ × P.𝒜 => G.dev (P.plaqueEv (a.2, z)) :=
  G.dev_cont.measurable.comp (P.measurable_plaqueEv.comp (measurable_snd.prodMk measurable_const))

lemma measurable_labRow : Measurable (labRow G P) :=
  measurable_snd.comp (measurable_rowAt G P 0)

lemma measurable_labFrame : Measurable (labFrame G P) := by
  refine measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · exact (measurable_pi_apply r).comp (measurable_fst.comp (measurable_rowAt G P 0))
  · simp only [labFrame, Matrix.of_apply, Fin.cons_succ]
    exact ((measurable_pi_apply r).comp (measurable_fst.comp (measurable_rowAt G P _))).sub
      ((measurable_pi_apply r).comp (measurable_fst.comp (measurable_rowAt G P 0)))

/-- the cone map in plain coordinates -/
noncomputable def coneL (a : P.𝒜) : (Fin (p + 1) → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  (coneV G P a).comp (WithLp.linearEquiv 2 ℝ (Fin (p + 1) → ℝ)).symm.toLinearMap

lemma coneL_apply (a : P.𝒜) (e : Fin (p + 1) → ℝ) : coneL G P a e = coneV G P a (WithLp.toLp 2 e) :=
  rfl

/-- **The frame is the cone map** on complete components -/
theorem labFrame_eq {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) :
    labFrame G P a = LinearMap.toMatrix' (coneL G P a.2) := by
  have hrow : ∀ z : Fin p → ℝ, (G.dev (P.plaqueEv (a.2, z))).1 =
      coneL G P a.2 (Fin.cons 1 z) := fun z => by
    rw [dev_plaqueEv_fst G P ha z, coneL_apply]; rfl
  ext r k
  rw [LinearMap.toMatrix'_apply]
  refine Fin.cases ?_ (fun i => ?_) k
  · have e0 : (Fin.cons 1 0 : Fin (p + 1) → ℝ) = Pi.single 0 1 := by
      ext l
      refine Fin.cases ?_ (fun l => ?_) l <;> simp
    simp only [labFrame, Matrix.of_apply, Fin.cons_zero]
    rw [hrow, e0]
  · have e1 : (Fin.cons 1 (Pi.single i 1) - Fin.cons 1 0 : Fin (p + 1) → ℝ) =
        Pi.single i.succ 1 := by
      ext l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp
      · simp [Pi.single_apply, Fin.succ_inj]
    simp only [labFrame, Matrix.of_apply, Fin.cons_succ]
    rw [hrow, hrow, ← map_sub, e1]

theorem labFrame_mulVec {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (e : Fin (p + 1) → ℝ) :
    labFrame G P a *ᵥ e = coneV G P a.2 (WithLp.toLp 2 e) := by
  rw [labFrame_eq G P ha, LinearMap.toMatrix'_mulVec, coneL_apply]

/-- **The frame is injective** on complete components (`coneV_injective`) -/
theorem labFrame_injective {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (c : Fin (p + 1) → ℝ)
    (hc : labFrame G P a *ᵥ c = 0) : c = 0 := by
  rw [labFrame_mulVec G P ha, ← map_zero (coneV G P a.2)] at hc
  have := coneV_injective G P ha hc
  exact (WithLp.toLp_eq_zero 2).1 this

/-- **The frame applied to the cone coordinate `(1, z)` is the first row of the plaque point** -/
theorem labFrame_cons {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (z : Fin p → ℝ) :
    labFrame G P a *ᵥ Fin.cons 1 z = (G.dev (P.plaqueEv (a.2, z))).1 := by
  rw [labFrame_mulVec G P ha, dev_plaqueEv_fst G P ha z]; rfl

/-- **The second row of a plaque point is the plaque row** (`comp_fiber`) -/
theorem labRow_eq {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (z : Fin p → ℝ) :
    (G.dev (P.plaqueEv (a.2, z))).2 = labRow G P a := by
  refine G.comp_fiber _ _ ?_
  rw [P.comp_plaqueEv (y := (a.2, z)) ha, P.comp_plaqueEv (y := (a.2, 0)) ha]

/-- the matrix inverse is measurable -/
lemma measurable_matrix_inv {q : ℕ} :
    Measurable fun M : Matrix (Fin q) (Fin q) ℝ => M⁻¹ := by
  have e : (fun M : Matrix (Fin q) (Fin q) ℝ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (measurable_inv.comp (continuous_id.matrix_det).measurable).smul
    (continuous_id.matrix_adjugate).measurable

/-- **The graph increment of the partner plane over the source plane** (eq:h0), in the frame of
the source plane, for the orthogonal complement of `D` in the flat coordinates (D: "for a fixed
smooth absolute complement on the patch"; any fixed smooth complement is allowed):
`x = F c ↦ F'(FᵀF')⁻¹FᵀF c - F c`, the component orthogonal to `D` of the point of `D'` lying
over `x` (`gInc_graph`). -/
noncomputable def gInc (a a' : ℕ × P.𝒜) : Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ :=
  labFrame G P a' * ((labFrame G P a).transpose * labFrame G P a')⁻¹ *
    ((labFrame G P a).transpose * labFrame G P a) - labFrame G P a

lemma measurable_gInc : Measurable fun aa : (ℕ × P.𝒜) × (ℕ × P.𝒜) => gInc G P aa.1 aa.2 := by
  have hF1 : Measurable fun aa : (ℕ × P.𝒜) × (ℕ × P.𝒜) => labFrame G P aa.1 :=
    (measurable_labFrame G P).comp measurable_fst
  have hF2 : Measurable fun aa : (ℕ × P.𝒜) × (ℕ × P.𝒜) => labFrame G P aa.2 :=
    (measurable_labFrame G P).comp measurable_snd
  have hc1 : Continuous fun x : Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ ×
      Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ => x.1.transpose * x.2 :=
    continuous_fst.matrix_transpose.matrix_mul continuous_snd
  have hX : Measurable fun aa : (ℕ × P.𝒜) × (ℕ × P.𝒜) =>
      (labFrame G P aa.1).transpose * labFrame G P aa.2 :=
    hc1.measurable.comp (hF1.prodMk hF2)
  have hXi : Measurable fun aa : (ℕ × P.𝒜) × (ℕ × P.𝒜) =>
      ((labFrame G P aa.1).transpose * labFrame G P aa.2)⁻¹ :=
    measurable_matrix_inv.comp hX
  have hc2 : Continuous fun x : Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ ×
      Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ × Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ =>
      x.2.1 * x.2.2 * (x.1.transpose * x.1) - x.1 := by
    have h1 : Continuous fun x : Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ ×
        Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ × Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ =>
        x.2.1 * x.2.2 :=
      (continuous_fst.comp continuous_snd).matrix_mul (continuous_snd.comp continuous_snd)
    have h2 : Continuous fun x : Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ ×
        Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ × Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ =>
        x.1.transpose * x.1 :=
      continuous_fst.matrix_transpose.matrix_mul continuous_fst
    exact (h1.matrix_mul h2).sub continuous_fst
  have h := hc2.measurable.comp (hF1.prodMk (hF2.prodMk hXi))
  exact h

/-- **The graph property** (transversality `det(FᵀF') ≠ 0`, G: "Use a common small second-row
patch. Write `P'` as the graph ... and `D'` as the graph of `h₀`"): `F c + gInc c` lies in the
partner plane and `gInc c` is orthogonal to `D`. -/
theorem gInc_graph (a a' : ℕ × P.𝒜)
    (htr : IsUnit ((labFrame G P a).transpose * labFrame G P a').det) (c : Fin (p + 1) → ℝ) :
    labFrame G P a *ᵥ c + gInc G P a a' *ᵥ c ∈ LinearMap.range (labFrame G P a').mulVecLin ∧
      (labFrame G P a).transpose *ᵥ (gInc G P a a' *ᵥ c) = 0 := by
  constructor
  · refine ⟨(((labFrame G P a).transpose * labFrame G P a')⁻¹ *
      ((labFrame G P a).transpose * labFrame G P a)) *ᵥ c, ?_⟩
    rw [Matrix.mulVecLin_apply, gInc, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  · have hm : (labFrame G P a).transpose * gInc G P a a' = 0 := by
      simp only [gInc, Matrix.mul_sub, ← Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv _ htr, Matrix.one_mul, sub_self]
    rw [Matrix.mulVec_mulVec, hm, Matrix.zero_mulVec]

/-- the absolute part `v ↦ vec (π v) 0` in the adapted coordinates (D: "A smooth flat splitting is
understood") -/
noncomputable def absProj : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ :=
  LinearMap.toMatrix' (G.V.adapt.symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ G.V.absP)

/-- the intersection form `Ω` (pulled back to `V`) as a continuous bilinear map -/
noncomputable def ΩL : (Fin G.V.dV → ℝ) →L[ℝ] (Fin G.V.dV → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((Fin G.V.dV → ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
      ((Fin G.V.dV → ℝ) →L[ℝ] ℝ)).toLinearMap ∘ₗ G.V.Ωf)

lemma ΩL_apply (u v : Fin G.V.dV → ℝ) : ΩL G u v = G.V.Ωf u v := rfl

variable {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ}
  {Bst : ℝ} (hρM : ρ (μ.support)ᶜ = 0)
  (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC) (R : ChartRestV2 P ρ W Bst)

/-- **The objects of the joint tests on the stratum** (pinned): `Ω` the intersection form, `π`
(so `K = ker π`), the actual plaque frames `labFrame` and rows `labRow`, the graph increments
`gInc` split into absolute and relative parts; only the frame `Cg` of the image space `G^⊥/P` of
the allowed maps of the first graph test is a parameter (G: "with image in `G^⊥/P`"). -/
noncomputable def stratumTestObj {gq : ℕ} (Cg : ℕ × P.𝒜 → Matrix (Fin G.V.dV) (Fin gq) ℝ)
    (hCg : Measurable Cg) : TestObj (chartsROfAtlas P ρ hρM hρC R) where
  n := G.V.dV
  k := p + 1
  r := G.V.N
  g := gq
  Ω := ΩL G
  κP := G.V.absP
  F := labFrame G P
  hF := measurable_labFrame G P
  yr := labRow G P
  hyr := measurable_labRow G P
  Hm := fun aa => absProj G * gInc G P aa.1 aa.2
  hHm := (continuous_const.matrix_mul continuous_id).measurable.comp (measurable_gInc G P)
  Dm := fun aa => (1 - absProj G) * gInc G P aa.1 aa.2
  hDm := (continuous_const.matrix_mul continuous_id).measurable.comp (measurable_gInc G P)
  Cg := Cg
  hCg := hCg

/-- the cone coordinate `(1, z)` of the section coordinate of the source -/
noncomputable def srcCone (j : ℕ) (ω : unitAreaLocus A) : Fin (p + 1) → ℝ :=
  Fin.cons 1 (PlaqueAtlasT.earlyPt P j ω).2

/-- **The section identity `Ω(x, y) = 1` at every hit** (`dev_area` at the plaque point,
`labFrame_cons`, `labRow_eq`) -/
theorem stratum_hsec {gq : ℕ} (Cg : ℕ × P.𝒜 → Matrix (Fin G.V.dV) (Fin gq) ℝ) (hCg : Measurable Cg)
    (j : ℕ) (ω : unitAreaLocus A) (hω : ω ∈ (chartsROfAtlas P ρ hρM hρC R).Hs j) :
    (stratumTestObj G P hρM hρC R Cg hCg).Ω ((stratumTestObj G P hρM hρC R Cg hCg).F
      ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 *ᵥ srcCone G P j ω)
      ((stratumTestObj G P hρM hρC R Cg hCg).yr ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1) = 1 := by
  have hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC := hω.2
  change ΩL G (labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone G P j ω)
    (labRow G P (PlaqueAtlasT.earlyPt P j ω).1) = 1
  rw [srcCone, labFrame_cons G P hc, ← labRow_eq G P hc (PlaqueAtlasT.earlyPt P j ω).2, ΩL_apply]
  exact G.dev_area _

/-- **The test objects are the actual rows**: at a good source with a hit, `F_a (1, z)` and
`y_a` are the rows of the actual marked earlier point `sec(a_{-j} ω)` (`rows`). -/
theorem stratum_rows {j : ℕ} {ω : unitAreaLocus A} (hg : ω ∈ goodAt G j)
    (hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC) :
    labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone G P j ω = (rows G j ω).1 ∧
      labRow G P (PlaqueAtlasT.earlyPt P j ω).1 = (rows G j ω).2 := by
  have e : P.plaqueEv ((PlaqueAtlasT.earlyPt P j ω).1.2, (PlaqueAtlasT.earlyPt P j ω).2) =
      G.sec (SL2.aSL (-(j : ℝ)) • ω) := P.plaqueEv_earlyPt hg
  refine ⟨?_, ?_⟩
  · rw [srcCone, labFrame_cons G P hc, rows, ← e]
  · rw [← labRow_eq G P hc (PlaqueAtlasT.earlyPt P j ω).2, rows, ← e]

/-- the frame of a hit plane is injective -/
theorem stratum_hF {gq : ℕ} (Cg : ℕ × P.𝒜 → Matrix (Fin G.V.dV) (Fin gq) ℝ) (hCg : Measurable Cg)
    (j : ℕ) (ω : unitAreaLocus A) (hω : ω ∈ (chartsROfAtlas P ρ hρM hρC R).Hs j)
    (c : Fin (p + 1) → ℝ)
    (hc : (stratumTestObj G P hρM hρC R Cg hCg).F ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 *ᵥ c =
      0) : c = 0 :=
  labFrame_injective G P hω.2 c hc

end Stratum

end StageTestsV4
end RationalBilliards
