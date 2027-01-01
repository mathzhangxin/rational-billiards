/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.GrowthWalk

/-!
# Proposition 4.4: individual backward averages

Let `SL(2, ℝ)` act on `Z` as in `GrowthSetup`, and run the bounded walk `X_k = a_k u_{R_k} z`
with independent steps uniform on `[-2, 2]`.  Let `Y = X_N` be the endpoint after `N` steps and
let `h` be a bounded continuous function on `Z` which is uniformly continuous along `U`.  The
main result `GrowthSetup.backward_averages` says that the backward average
`N⁻¹ ∑_{j=1}^N h (a_{-j} Y)` is within `ε` of `m` outside a set of probability `C e^{-cN}`, as
soon as every probability measure invariant under `U` and `a_1` that avoids the loci gives `h`
the mean `m`.

The proof follows the paper.

* **Shift identity** (`stepProd_shift`, `aSL_neg_smul_stepProd`): `a_{-(N-k)} Y = u_{T_{k,N}} X_k`
  where `T_{k,N} = ∑_{i < N-k} e^{-2i} s_{k+i}` is the shear of the steps after time `k`.
* **Truncation** (`abs_bwΦ_sub_le`): replacing `T_{k,N}` by the sum `T_k` of its first `b₀`
  terms changes the shear by at most `4 · 2^{-b₀}`, hence `h` by little, by uniform continuity
  along `U`.  At most `b₀` values of `k` are too close to `N` for this.
* **Block martingale estimate** (`WalkSetup.integral_exp_blockSum_le`): along an arithmetic
  progression of times with difference `b₀` the terms `h (u_{T_k} X_k) - h₀ (X_k)` are bounded
  martingale differences, so their sums have Gaussian exponential moments; this is proved for a
  general function `Φ` of the future steps that depends only on the next `b₀` steps, by the
  Markov property and Hoeffding's lemma, and gives exponential tail bounds by Chernoff's
  argument (`measureReal_abs_ge_le`).
* **Concentration** (`concentration_bwMean`): `∑_{k<N} h₀ (X_k)` concentrates around `N m` by
  `WalkSetup.concentration`, applied to the walk with increment `h₀`; a stationary measure is
  invariant under `U` and `a_1` (`stationary_invariant`), and `∫ h₀ dν = ∫ h dν` for a
  `U`-invariant measure by Fubini's theorem (`integral_bwMean`).
* The pieces are assembled in `abs_backward_sum_sub_le` (a pointwise inequality) and in the
  main theorem (a union bound).
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-! ### Shifted sequences -/

/-- The sequence `s` from time `k` on. -/
def shiftSeq {S : Type*} (k : ℕ) (s : ℕ → S) : ℕ → S := fun i => s (k + i)

@[simp]
lemma shiftSeq_apply {S : Type*} (k : ℕ) (s : ℕ → S) (i : ℕ) : shiftSeq k s i = s (k + i) := rfl

lemma shiftSeq_splice {S : Type*} (k : ℕ) (s s' : ℕ → S) : shiftSeq k (splice k s s') = s' := by
  funext i
  simp

lemma measurable_shiftSeq {S : Type*} [MeasurableSpace S] (k : ℕ) :
    Measurable (shiftSeq (S := S) k) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (k + i)

/-! ### Chernoff's bound -/

/-- **Chernoff's bound**: exponential moments of `M` and `-M` control the tail of `|M|`. -/
theorem measureReal_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hM : Measurable M) {B : ℝ} (hB : ∀ ω, |M ω| ≤ B)
    {t κ : ℝ} (ht : 0 < t) (h1 : ∫ ω, Real.exp (t * M ω) ∂P ≤ Real.exp κ)
    (h2 : ∫ ω, Real.exp (-t * M ω) ∂P ≤ Real.exp κ) (x : ℝ) :
    P.real {ω | x ≤ |M ω|} ≤ 2 * Real.exp (κ - t * x) := by
  have key : ∀ τ : ℝ, ∫ ω, Real.exp (τ * M ω) ∂P ≤ Real.exp κ →
      P.real {ω | Real.exp (t * x) ≤ Real.exp (τ * M ω)} ≤ Real.exp (κ - t * x) := by
    intro τ hτ
    have hint : Integrable (fun ω => Real.exp (τ * M ω)) P :=
      Integrable.of_mem_Icc 0 (Real.exp (|τ| * B))
        (Real.measurable_exp.comp (hM.const_mul τ)).aemeasurable
        (Filter.Eventually.of_forall fun ω => ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (by
          calc τ * M ω ≤ |τ * M ω| := le_abs_self _
            _ = |τ| * |M ω| := abs_mul _ _
            _ ≤ |τ| * B := mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg τ))⟩)
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos (τ * M ω)).le) hint (Real.exp (t * x))
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmk.trans hτ
  have hsub : {ω | x ≤ |M ω|} ⊆ {ω | Real.exp (t * x) ≤ Real.exp (t * M ω)} ∪
      {ω | Real.exp (t * x) ≤ Real.exp (-t * M ω)} := by
    intro ω hω
    have hω' : x ≤ |M ω| := hω
    rcases le_abs.1 hω' with h | h
    · exact Or.inl (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h ht.le))
    · refine Or.inr (Real.exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_left h ht.le
      linarith
  calc P.real {ω | x ≤ |M ω|}
      ≤ P.real ({ω | Real.exp (t * x) ≤ Real.exp (t * M ω)} ∪
          {ω | Real.exp (t * x) ≤ Real.exp (-t * M ω)}) := measureReal_mono hsub
    _ ≤ P.real {ω | Real.exp (t * x) ≤ Real.exp (t * M ω)} +
          P.real {ω | Real.exp (t * x) ≤ Real.exp (-t * M ω)} := measureReal_union_le _ _
    _ ≤ Real.exp (κ - t * x) + Real.exp (κ - t * x) := add_le_add (key t h1) (key (-t) h2)
    _ = 2 * Real.exp (κ - t * x) := by ring

/-! ### The block martingale inequality -/

namespace WalkSetup

variable {Z S ι : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] (W : WalkSetup Z S ι)

/-- The mean of a function of the sequence of steps, as a function of the position. -/
noncomputable def seqMean (Φ : (ℕ → S) → Z → ℝ) (z : Z) : ℝ := ∫ s, Φ s z ∂W.seqMeasure

/-- The centred value at time `k` of a function `Φ` of the future steps and the position:
`Φ (s_k, s_{k+1}, …) (Z_k) - (∫ Φ) (Z_k)`. -/
noncomputable def blockDiff (Φ : (ℕ → S) → Z → ℝ) (k : ℕ) (p : (ℕ → S) × Z) : ℝ :=
  Φ (shiftSeq k p.1) (walk W.T k p.1 p.2) - W.seqMean Φ (walk W.T k p.1 p.2)

/-- The sum of the centred values at the times `r, r + b₀, …, r + (n - 1) b₀`. -/
noncomputable def blockSum (Φ : (ℕ → S) → Z → ℝ) (b₀ r n : ℕ) (p : (ℕ → S) × Z) : ℝ :=
  ∑ i ∈ Finset.range n, W.blockDiff Φ (r + i * b₀) p

variable {Φ : (ℕ → S) → Z → ℝ}

lemma measurable_seqMean (hΦ : Measurable fun q : (ℕ → S) × Z => Φ q.1 q.2) :
    Measurable (W.seqMean Φ) :=
  (hΦ.stronglyMeasurable.integral_prod_left' (μ := W.seqMeasure)).measurable

lemma abs_seqMean_le {c : ℝ} (hc : ∀ s z, |Φ s z| ≤ c) (z : Z) : |W.seqMean Φ z| ≤ c := by
  have h := norm_integral_le_of_norm_le_const (μ := W.seqMeasure) (f := fun s => Φ s z) (C := c)
    (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hc s z)
  simpa [seqMean, Real.norm_eq_abs] using h

lemma measurable_blockDiff (hΦ : Measurable fun q : (ℕ → S) × Z => Φ q.1 q.2) (k : ℕ) :
    Measurable (W.blockDiff Φ k) := by
  have h1 := hΦ.comp
    (((measurable_shiftSeq k).comp measurable_fst).prodMk (W.measurable_walk k))
  have h2 := (W.measurable_seqMean hΦ).comp (W.measurable_walk k)
  simp only [Function.comp_def] at h1 h2
  exact h1.sub h2

lemma abs_blockDiff_le {c : ℝ} (hc : ∀ s z, |Φ s z| ≤ c) (k : ℕ) (p : (ℕ → S) × Z) :
    |W.blockDiff Φ k p| ≤ 2 * c := by
  have h1 := abs_le.1 (hc (shiftSeq k p.1) (walk W.T k p.1 p.2))
  have h2 := abs_le.1 (W.abs_seqMean_le hc (walk W.T k p.1 p.2))
  exact abs_le.2 ⟨by unfold blockDiff; linarith [h1.1, h2.2],
    by unfold blockDiff; linarith [h1.2, h2.1]⟩

lemma measurable_blockSum (hΦ : Measurable fun q : (ℕ → S) × Z => Φ q.1 q.2) (b₀ r n : ℕ) :
    Measurable (W.blockSum Φ b₀ r n) :=
  Finset.measurable_sum _ fun i _ => W.measurable_blockDiff hΦ (r + i * b₀)

lemma abs_blockSum_le {c : ℝ} (hc : ∀ s z, |Φ s z| ≤ c) (b₀ r n : ℕ) (p : (ℕ → S) × Z) :
    |W.blockSum Φ b₀ r n p| ≤ 2 * c * n := by
  unfold blockSum
  calc |∑ i ∈ Finset.range n, W.blockDiff Φ (r + i * b₀) p|
      ≤ ∑ i ∈ Finset.range n, |W.blockDiff Φ (r + i * b₀) p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, 2 * c := Finset.sum_le_sum fun i _ => W.abs_blockDiff_le hc _ p
    _ = 2 * c * n := by simp [mul_comm]

/-- The exponential of a multiple of a block sum is integrable, being bounded. -/
lemma integrable_exp_blockSum (ν : Measure Z) [IsProbabilityMeasure ν]
    (hΦ : Measurable fun q : (ℕ → S) × Z => Φ q.1 q.2) {c : ℝ} (hc : ∀ s z, |Φ s z| ≤ c)
    (t : ℝ) (b₀ r n : ℕ) :
    Integrable (fun p => Real.exp (t * W.blockSum Φ b₀ r n p)) (W.law ν) := by
  refine Integrable.of_mem_Icc 0 (Real.exp (|t| * (2 * c * n)))
    (Real.measurable_exp.comp ((W.measurable_blockSum hΦ b₀ r n).const_mul t)).aemeasurable
    (Filter.Eventually.of_forall fun p => ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ?_⟩)
  calc t * W.blockSum Φ b₀ r n p ≤ |t * W.blockSum Φ b₀ r n p| := le_abs_self _
    _ = |t| * |W.blockSum Φ b₀ r n p| := abs_mul _ _
    _ ≤ |t| * (2 * c * n) :=
        mul_le_mul_of_nonneg_left (W.abs_blockSum_le hc b₀ r n p) (abs_nonneg t)

/-- The block sum with `n + 1` terms of the sequence spliced at the time `r + n b₀` of the last
term: the earlier terms only see the steps before that time, and the last term is the centred
value of `Φ` at the new steps. -/
lemma blockSum_succ_splice {b₀ : ℕ}
    (hdep : ∀ (s s' : ℕ → S) (z : Z), (∀ i < b₀, s i = s' i) → Φ s z = Φ s' z) (r n : ℕ)
    (p : (ℕ → S) × Z) (s' : ℕ → S) :
    W.blockSum Φ b₀ r (n + 1) (splice (r + n * b₀) p.1 s', p.2) = W.blockSum Φ b₀ r n p +
      (Φ s' (walk W.T (r + n * b₀) p.1 p.2) - W.seqMean Φ (walk W.T (r + n * b₀) p.1 p.2)) := by
  unfold blockSum
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n := Finset.mem_range.1 hi
    have hle : (i + 1) * b₀ ≤ n * b₀ := Nat.mul_le_mul_right b₀ hi'
    have hk : r + i * b₀ ≤ r + n * b₀ := by
      have := Nat.mul_le_mul_right b₀ hi'.le
      omega
    unfold blockDiff
    simp only [walk_splice_le W.T hk]
    rw [hdep (shiftSeq (r + i * b₀) (splice (r + n * b₀) p.1 s')) (shiftSeq (r + i * b₀) p.1)]
    intro j hj
    rw [shiftSeq_apply, shiftSeq_apply]
    refine splice_apply_lt ?_ _ _
    rw [Nat.add_mul, one_mul] at hle
    omega
  · unfold blockDiff
    simp only [walk_splice_le W.T le_rfl, shiftSeq_splice]

/-- The exponential moment of the centred value of `Φ` at a fixed position. -/
private lemma integral_exp_seq_le (hΦ : Measurable fun q : (ℕ → S) × Z => Φ q.1 q.2) {c : ℝ}
    (hc : ∀ s z, |Φ s z| ≤ c) (t : ℝ) (z : Z) :
    ∫ s', Real.exp (t * (Φ s' z - W.seqMean Φ z)) ∂W.seqMeasure ≤
      Real.exp (4 * t ^ 2 * c ^ 2) := by
  have hΦz : Measurable fun s => Φ s z := hΦ.comp (measurable_id.prodMk measurable_const)
  have hX : Measurable fun s => Φ s z - W.seqMean Φ z := hΦz.sub measurable_const
  have hΦi : Integrable (fun s => Φ s z) W.seqMeasure :=
    Integrable.of_mem_Icc (-c) c hΦz.aemeasurable
      (Filter.Eventually.of_forall fun s => abs_le.1 (hc s z))
  have hd : ∀ s, |Φ s z - W.seqMean Φ z| ≤ 2 * c := fun s => by
    have h1 := abs_le.1 (hc s z)
    have h2 := abs_le.1 (W.abs_seqMean_le hc z)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have h0 : ∫ s, (Φ s z - W.seqMean Φ z) ∂W.seqMeasure = 0 := by
    rw [integral_sub hΦi (integrable_const _)]
    simp [seqMean]
  calc ∫ s', Real.exp (t * (Φ s' z - W.seqMean Φ z)) ∂W.seqMeasure
      ≤ Real.exp (t ^ 2 * (2 * c) ^ 2) := integral_exp_le_of_abs_le W.seqMeasure hX hd h0 t
    _ = Real.exp (4 * t ^ 2 * c ^ 2) := by
        congr 1
        ring

/-- **Block martingale inequality.**  Let `Φ` be a bounded function of the future steps and the
position which depends only on the next `b₀` steps.  Its centred values at the times
`r, r + b₀, r + 2 b₀, …` are martingale differences, and their sums have Gaussian exponential
moments. -/
theorem integral_exp_blockSum_le (ν : Measure Z) [IsProbabilityMeasure ν]
    (hΦ : Measurable fun q : (ℕ → S) × Z => Φ q.1 q.2) {c : ℝ} (hc : ∀ s z, |Φ s z| ≤ c)
    {b₀ : ℕ} (hdep : ∀ (s s' : ℕ → S) (z : Z), (∀ i < b₀, s i = s' i) → Φ s z = Φ s' z)
    (t : ℝ) (r n : ℕ) :
    ∫ p, Real.exp (t * W.blockSum Φ b₀ r n p) ∂(W.law ν) ≤ Real.exp (4 * t ^ 2 * c ^ 2 * n) := by
  induction n with
  | zero => simp [blockSum]
  | succ n ih =>
    have hinner : ∀ p : (ℕ → S) × Z,
        ∫ s', Real.exp (t * W.blockSum Φ b₀ r (n + 1) (splice (r + n * b₀) p.1 s', p.2))
          ∂W.seqMeasure ≤
          Real.exp (t * W.blockSum Φ b₀ r n p) * Real.exp (4 * t ^ 2 * c ^ 2) := by
      intro p
      have h1 : ∀ s' : ℕ → S,
          Real.exp (t * W.blockSum Φ b₀ r (n + 1) (splice (r + n * b₀) p.1 s', p.2)) =
            Real.exp (t * W.blockSum Φ b₀ r n p) *
              Real.exp (t * (Φ s' (walk W.T (r + n * b₀) p.1 p.2) -
                W.seqMean Φ (walk W.T (r + n * b₀) p.1 p.2))) := fun s' => by
        rw [W.blockSum_succ_splice hdep, mul_add, Real.exp_add]
      simp only [h1]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (W.integral_exp_seq_le hΦ hc t _) (Real.exp_pos _).le
    calc ∫ p, Real.exp (t * W.blockSum Φ b₀ r (n + 1) p) ∂(W.law ν)
        = ∫ p, (∫ s', Real.exp (t * W.blockSum Φ b₀ r (n + 1)
            (splice (r + n * b₀) p.1 s', p.2)) ∂W.seqMeasure) ∂(W.law ν) :=
          W.integral_law_splice ν (r + n * b₀) (W.integrable_exp_blockSum ν hΦ hc t b₀ r (n + 1))
      _ ≤ ∫ p, Real.exp (t * W.blockSum Φ b₀ r n p) * Real.exp (4 * t ^ 2 * c ^ 2)
            ∂(W.law ν) :=
          integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun p => integral_nonneg fun _ => (Real.exp_pos _).le)
            ((W.integrable_exp_blockSum ν hΦ hc t b₀ r n).mul_const _)
            (Filter.Eventually.of_forall hinner)
      _ = (∫ p, Real.exp (t * W.blockSum Φ b₀ r n p) ∂(W.law ν)) *
            Real.exp (4 * t ^ 2 * c ^ 2) := integral_mul_const _ _
      _ ≤ Real.exp (4 * t ^ 2 * c ^ 2 * n) * Real.exp (4 * t ^ 2 * c ^ 2) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (4 * t ^ 2 * c ^ 2 * (n + 1 : ℕ)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- **Tail bound for block sums**, from the block martingale inequality by Chernoff's
argument. -/
theorem measureReal_abs_blockSum_ge_le (ν : Measure Z) [IsProbabilityMeasure ν]
    (hΦ : Measurable fun q : (ℕ → S) × Z => Φ q.1 q.2) {c : ℝ} (hc : ∀ s z, |Φ s z| ≤ c)
    {b₀ : ℕ} (hdep : ∀ (s s' : ℕ → S) (z : Z), (∀ i < b₀, s i = s' i) → Φ s z = Φ s' z)
    {t : ℝ} (ht : 0 < t) (r n : ℕ) (x : ℝ) :
    (W.law ν).real {p | x ≤ |W.blockSum Φ b₀ r n p|} ≤
      2 * Real.exp (4 * t ^ 2 * c ^ 2 * n - t * x) := by
  refine measureReal_abs_ge_le (W.law ν) (W.measurable_blockSum hΦ b₀ r n)
    (W.abs_blockSum_le hc b₀ r n) ht (W.integral_exp_blockSum_le ν hΦ hc hdep t r n) ?_ x
  have h := W.integral_exp_blockSum_le ν hΦ hc hdep (-t) r n
  rwa [neg_sq] at h

end WalkSetup

/-! ### The shift identity and the truncation of the shear -/

/-- The product of the first `k + n` steps: first `k` steps, then `n` steps of the shifted
sequence. -/
lemma stepProd_shift (k n : ℕ) (s : ℕ → ℝ) :
    stepProd (k + n) s = stepProd n (shiftSeq k s) * stepProd k s := by
  induction n with
  | zero => simp [stepProd]
  | succ n ih =>
    rw [← Nat.add_assoc, stepProd, ih, stepProd]
    simp only [shiftSeq_apply, mul_assoc]

/-- **Shift identity**: going back `j` steps of the diagonal flow from the endpoint after
`N = k + j` steps gives the position after `k` steps, sheared by the later steps. -/
lemma aSL_neg_smul_stepProd {Z : Type*} [MulAction SL(2, ℝ) Z] {k j N : ℕ} (hN : k + j = N)
    (s : ℕ → ℝ) (z : Z) :
    SL2.aSL (-(j : ℝ)) • stepProd N s • z =
      SL2.uSL (shearSum j (shiftSeq k s)) • stepProd k s • z := by
  subst hN
  rw [stepProd_shift, stepProd_eq j, mul_smul, mul_smul, ← mul_smul (SL2.aSL (-(j : ℝ))),
    SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]

private lemma exp_neg_two_mul_le_pow (i : ℕ) : Real.exp (-2 * i) ≤ (1 / 2) ^ i := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have h : Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  rw [mul_comm, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h i

/-- The shear is determined by its first `b₀` terms up to `4 · 2^{-b₀}`. -/
lemma abs_shearSum_sub_le {b₀ n : ℕ} (hn : b₀ ≤ n) {u : ℕ → ℝ} (hu : ∀ i, |u i| ≤ 2) :
    |shearSum n u - shearSum b₀ u| ≤ 4 * (1 / 2) ^ b₀ := by
  have key : |shearSum n u - shearSum b₀ u| ≤ 4 * ((1 / 2) ^ b₀ - (1 / 2) ^ n) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [shearSum_succ]
      have h1 : |Real.exp (-2 * n) * u n| ≤ (1 / 2) ^ n * 2 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (exp_neg_two_mul_le_pow n) (hu n) (abs_nonneg _) (by positivity)
      calc |shearSum n u + Real.exp (-2 * n) * u n - shearSum b₀ u|
          = |(shearSum n u - shearSum b₀ u) + Real.exp (-2 * n) * u n| := by
            congr 1
            ring
        _ ≤ |shearSum n u - shearSum b₀ u| + |Real.exp (-2 * n) * u n| := abs_add_le _ _
        _ ≤ 4 * ((1 / 2) ^ b₀ - (1 / 2) ^ n) + (1 / 2) ^ n * 2 := add_le_add ih h1
        _ = 4 * ((1 / 2) ^ b₀ - (1 / 2) ^ (n + 1)) := by ring
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith

/-- A sum over `range (n * b₀)` split into the `b₀` arithmetic progressions of difference
`b₀`. -/
private lemma sum_range_mul_blocks (f : ℕ → ℝ) (b₀ n : ℕ) :
    ∑ k ∈ Finset.range (n * b₀), f k =
      ∑ r ∈ Finset.range b₀, ∑ i ∈ Finset.range n, f (r + i * b₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_range_succ, Nat.add_comm (n * b₀) r]

/-! ### The sheared function and its conditional mean -/

/-- The function `h` at the point sheared by the first `n` (truncated) steps:
`h (u_{R_n (s)} z)`. -/
noncomputable def bwΦ {Z : Type*} [MulAction SL(2, ℝ) Z] (h : Z → ℝ) (n : ℕ) (s : ℕ → ℝ)
    (z : Z) : ℝ :=
  h (SL2.uSL (shearSum n (fun i => clamp2 (s i))) • z)

lemma abs_bwΦ_le {Z : Type*} [MulAction SL(2, ℝ) Z] {h : Z → ℝ} {b : ℝ} (hb : ∀ z, |h z| ≤ b)
    (n : ℕ) (s : ℕ → ℝ) (z : Z) : |bwΦ h n s z| ≤ b :=
  hb _

/-- `bwΦ h n` depends only on the first `n` steps. -/
lemma bwΦ_congr {Z : Type*} [MulAction SL(2, ℝ) Z] (h : Z → ℝ) (n : ℕ) (s s' : ℕ → ℝ) (z : Z)
    (hs : ∀ i < n, s i = s' i) : bwΦ h n s z = bwΦ h n s' z := by
  have e : shearSum n (fun i => clamp2 (s i)) = shearSum n (fun i => clamp2 (s' i)) :=
    Finset.sum_congr rfl fun i hi => by simp only [hs i (Finset.mem_range.1 hi)]
  unfold bwΦ
  rw [e]

/-- **Truncation**: if `h` moves by at most `ε₁` under `u_t`, `|t| < δ`, and `4 · 2^{-b₀} < δ`,
then the shear by `n ≥ b₀` steps can be replaced by the shear by `b₀` steps. -/
lemma abs_bwΦ_sub_le {Z : Type*} [MulAction SL(2, ℝ) Z] {h : Z → ℝ} {δ ε₁ : ℝ}
    (hδ : ∀ t : ℝ, |t| < δ → ∀ z, |h (SL2.uSL t • z) - h z| ≤ ε₁) {b₀ n : ℕ}
    (hb₀δ : 4 * (1 / 2 : ℝ) ^ b₀ < δ) (hn : b₀ ≤ n) (s : ℕ → ℝ) (z : Z) :
    |bwΦ h n s z - bwΦ h b₀ s z| ≤ ε₁ := by
  have hu : ∀ i, |clamp2 (s i)| ≤ 2 := fun i => abs_le.2 (clamp2_mem (s i))
  have hd := abs_shearSum_sub_le hn hu
  have e : SL2.uSL (shearSum n fun i => clamp2 (s i)) • z =
      SL2.uSL (shearSum n (fun i => clamp2 (s i)) - shearSum b₀ fun i => clamp2 (s i)) •
        SL2.uSL (shearSum b₀ fun i => clamp2 (s i)) • z := by
    rw [← mul_smul, SL2.uSL_mul, sub_add_cancel]
  unfold bwΦ
  rw [e]
  exact hδ _ (lt_of_le_of_lt hd hb₀δ) _

namespace GrowthSetup

variable {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] (G : GrowthSetup Z ι) {h : Z → ℝ} {b : ℝ}

include G in
lemma measurable_bwΦ (hh : Continuous h) (n : ℕ) :
    Measurable fun q : (ℕ → ℝ) × Z => bwΦ h n q.1 q.2 := by
  have hcl : Measurable fun s : ℕ → ℝ => fun i => clamp2 (s i) :=
    measurable_pi_iff.2 fun i => continuous_clamp2.measurable.comp (measurable_pi_apply i)
  have h1 : Measurable fun q : (ℕ → ℝ) × Z => (shearSum n (fun i => clamp2 (q.1 i)), q.2) :=
    (((measurable_shearSum n).comp hcl).comp measurable_fst).prodMk measurable_snd
  have h2 := hh.measurable.comp (G.act_cont_u.measurable.comp h1)
  simp only [Function.comp_def] at h2
  exact h2

/-- The conditional mean `h₀ z = ∫ h (u_{R_n} z)` is continuous. -/
lemma continuous_bwMean (hh : Continuous h) (hb : ∀ z, |h z| ≤ b) (n : ℕ) :
    Continuous (G.toWalkSetup.seqMean (bwΦ h n)) := by
  unfold WalkSetup.seqMean
  refine continuous_of_dominated (F := fun z s => bwΦ h n s z) (bound := fun _ => b)
    (fun z => ?_) (fun z => Filter.Eventually.of_forall fun s => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun s => ?_)
  · exact ((G.measurable_bwΦ hh n).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using abs_bwΦ_le hb n s z
  · exact hh.comp (G.act_cont _)

/-- For a `U`-invariant measure the conditional mean `h₀` has the same integral as `h`. -/
lemma integral_bwMean (hh : Continuous h) (hb : ∀ z, |h z| ≤ b) (n : ℕ) (ν : Measure Z)
    [IsProbabilityMeasure ν] (hU : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) :
    ∫ z, G.toWalkSetup.seqMean (bwΦ h n) z ∂ν = ∫ z, h z ∂ν := by
  have hint : Integrable (Function.uncurry fun (z : Z) (s : ℕ → ℝ) => bwΦ h n s z)
      (ν.prod G.toWalkSetup.seqMeasure) :=
    Integrable.of_mem_Icc (-b) b ((G.measurable_bwΦ hh n).comp measurable_swap).aemeasurable
      (Filter.Eventually.of_forall fun q => abs_le.1 (hb _))
  have hin : ∀ s : ℕ → ℝ, ∫ z, bwΦ h n s z ∂ν = ∫ z, h z ∂ν := fun s => by
    have h1 := integral_map (μ := ν)
      (G.act_cont (SL2.uSL (shearSum n fun i => clamp2 (s i)))).measurable.aemeasurable
      hh.aestronglyMeasurable
    rw [hU] at h1
    exact h1.symm
  unfold WalkSetup.seqMean
  rw [integral_integral_swap hint]
  simp only [hin]
  simp

/-- The walk of `G` with the increment replaced by the conditional mean `h₀`. -/
noncomputable def meanSetup (hh : Continuous h) (hb : ∀ z, |h z| ≤ b) (n : ℕ) :
    WalkSetup Z ℝ ι :=
  { G.toWalkSetup with
    φ := fun _ z => G.toWalkSetup.seqMean (bwΦ h n) z
    φ_cont := (G.continuous_bwMean hh hb n).comp continuous_snd
    Cφ := b
    φ_bdd := fun _ z => G.toWalkSetup.abs_seqMean_le (abs_bwΦ_le hb n) z }

/-- **Concentration of `∑ h₀ (X_k)`.** -/
theorem concentration_bwMean (hh : Continuous h) (hb : ∀ z, |h z| ≤ b) (n : ℕ) (m : ℝ)
    (hmean : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | G.f a z = ∞} = 0) → ∫ z, h z ∂ν = m)
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      G.toWalkSetup.Admissible Cb N ν →
      (G.toWalkSetup.law ν).real
        {p | ε * N < |∑ k ∈ Finset.range N,
          G.toWalkSetup.seqMean (bwΦ h n) (walk G.toWalkSetup.T k p.1 p.2) - N * m|} ≤
        C * Real.exp (-c * N) := by
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (G.act_cont g).measurable
  have hmeas_u : Measurable fun p : ℝ × Z => SL2.uSL p.1 • p.2 := G.act_cont_u.measurable
  have hstat : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (G.meanSetup hh hb n).IsStationary ν →
      (∀ a, ν {z | (G.meanSetup hh hb n).f a z = ∞} = 0) →
      ∫ z, (G.meanSetup hh hb n).D₁ z ∂ν = m := by
    intro ν hν hst havoid
    -- the truncation is invisible to the stationarity equation
    have hmem : ∀ᵐ p ∂(unifStep.prod ν), p.1 ∈ Set.Icc (-2 : ℝ) 2 :=
      (Measure.quasiMeasurePreserving_fst (μ := unifStep) (ν := ν)).ae ae_unifStep_mem
    have hae : (fun p : ℝ × Z => (SL2.aSL 1 * SL2.uSL p.1) • p.2) =ᵐ[unifStep.prod ν]
        fun p : ℝ × Z => (SL2.aSL 1 * SL2.uSL (clamp2 p.1)) • p.2 := by
      filter_upwards [hmem] with p hp
      rw [clamp2_of_mem hp]
    have hst' : (unifStep.prod ν).map (fun p : ℝ × Z => (SL2.aSL 1 * SL2.uSL p.1) • p.2) = ν := by
      rw [Measure.map_congr hae]
      exact hst
    obtain ⟨hU, hA⟩ := stationary_invariant hmeas hmeas_u ν hst'
    have e : ∀ z, (G.meanSetup hh hb n).D₁ z = G.toWalkSetup.seqMean (bwΦ h n) z := fun z => by
      change ∫ _s, G.toWalkSetup.seqMean (bwΦ h n) z ∂unifStep = _
      simp
    simp only [e]
    rw [G.integral_bwMean hh hb n ν hU]
    exact hmean ν hν hU hA havoid
  obtain ⟨C, c, hc, H⟩ := (G.meanSetup hh hb n).concentration m hstat hε Cb hCb
  exact ⟨C, c, hc, fun N ν hν hadm => H N ν hν hadm⟩

/-- **Pointwise decomposition.**  The backward sum differs from `N m` by at most the deviation
of `∑ h₀ (X_k)`, the `b₀` block sums of martingale differences, the truncation error `ε₁ N` and
a bounded boundary term. -/
theorem abs_backward_sum_sub_le (hb : ∀ z, |h z| ≤ b) {b₀ : ℕ} (hb₀ : 1 ≤ b₀) {δ ε₁ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hδ : ∀ t : ℝ, |t| < δ → ∀ z, |h (SL2.uSL t • z) - h z| ≤ ε₁)
    (hb₀δ : 4 * (1 / 2 : ℝ) ^ b₀ < δ) (m : ℝ) (N : ℕ) (p : (ℕ → ℝ) × Z) :
    |∑ j ∈ Finset.Icc 1 N,
        h (SL2.aSL (-(j : ℝ)) • stepProd N (fun i => clamp2 (p.1 i)) • p.2) - N * m| ≤
      |∑ k ∈ Finset.range N,
        G.toWalkSetup.seqMean (bwΦ h b₀) (walk G.toWalkSetup.T k p.1 p.2) - N * m| +
      ∑ r ∈ Finset.range b₀, |G.toWalkSetup.blockSum (bwΦ h b₀) b₀ r (N / b₀) p| +
      ε₁ * N + 4 * b * b₀ := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb p.2)
  obtain ⟨X, hX⟩ : ∃ X : ℕ → Z, ∀ k, X k = walk G.toWalkSetup.T k p.1 p.2 := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ k, A k = bwΦ h (N - k) (shiftSeq k p.1) (X k) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, ∀ k, E k = bwΦ h b₀ (shiftSeq k p.1) (X k) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, ∀ k, H k = G.toWalkSetup.seqMean (bwΦ h b₀) (X k) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ k, D k = G.toWalkSetup.blockDiff (bwΦ h b₀) k p :=
    ⟨_, fun _ => rfl⟩
  have hDEH : ∀ k, D k = E k - H k := fun k => by
    rw [hD, hE, hH, hX]
    rfl
  -- the shift identity
  have hmain : ∑ j ∈ Finset.Icc 1 N,
      h (SL2.aSL (-(j : ℝ)) • stepProd N (fun i => clamp2 (p.1 i)) • p.2) =
        ∑ k ∈ Finset.range N, A k := by
    refine Finset.sum_nbij' (fun j => N - j) (fun k => N - k) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_range]
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [hA, aSL_neg_smul_stepProd (k := N - j) (by omega : N - j + j = N),
        Nat.sub_sub_self hj.2, hX, G.walk_toWalkSetup]
      rfl
  -- the truncation
  have hAE : ∀ k ∈ Finset.range N, |A k - E k| ≤ ε₁ + if N - k < b₀ then 2 * b else 0 := by
    intro k _
    rw [hA, hE]
    split_ifs with hlt
    · have h1 := abs_le.1 (abs_bwΦ_le hb (N - k) (shiftSeq k p.1) (X k))
      have h2 := abs_le.1 (abs_bwΦ_le hb b₀ (shiftSeq k p.1) (X k))
      exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    · rw [add_zero]
      exact abs_bwΦ_sub_le hδ hb₀δ (not_lt.1 hlt) _ _
  have hcard : ((Finset.range N).filter (fun k => N - k < b₀)).card ≤ b₀ :=
    calc ((Finset.range N).filter (fun k => N - k < b₀)).card
        ≤ (Finset.Ico (N - b₀) N).card := Finset.card_le_card fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [Finset.mem_Ico]
          omega
      _ = N - (N - b₀) := Nat.card_Ico _ _
      _ ≤ b₀ := by omega
  have hAEsum : |∑ k ∈ Finset.range N, (A k - E k)| ≤ ε₁ * N + 2 * b * b₀ :=
    calc |∑ k ∈ Finset.range N, (A k - E k)|
        ≤ ∑ k ∈ Finset.range N, |A k - E k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, (ε₁ + if N - k < b₀ then 2 * b else 0) :=
          Finset.sum_le_sum hAE
      _ = ε₁ * N + ((Finset.range N).filter (fun k => N - k < b₀)).card * (2 * b) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_comm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
            nsmul_eq_mul]
      _ ≤ ε₁ * N + b₀ * (2 * b) := by
          have hc : (((Finset.range N).filter (fun k => N - k < b₀)).card : ℝ) ≤ b₀ := by
            exact_mod_cast hcard
          have := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ 2 * b)
          linarith
      _ = ε₁ * N + 2 * b * b₀ := by ring
  -- the martingale differences, by residue classes
  have hsplit : ∑ k ∈ Finset.range N, D k =
      ∑ r ∈ Finset.range b₀, G.toWalkSetup.blockSum (bwΦ h b₀) b₀ r (N / b₀) p +
        ∑ x ∈ Finset.range (N % b₀), D (N / b₀ * b₀ + x) := by
    have h1 := Finset.sum_range_add D (N / b₀ * b₀) (N % b₀)
    rw [Nat.div_add_mod'] at h1
    rw [h1, sum_range_mul_blocks]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold WalkSetup.blockSum
    exact Finset.sum_congr rfl fun i _ => hD _
  have hrest : |∑ x ∈ Finset.range (N % b₀), D (N / b₀ * b₀ + x)| ≤ 2 * b * b₀ :=
    calc |∑ x ∈ Finset.range (N % b₀), D (N / b₀ * b₀ + x)|
        ≤ ∑ x ∈ Finset.range (N % b₀), |D (N / b₀ * b₀ + x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Finset.range (N % b₀), 2 * b := Finset.sum_le_sum fun x _ => by
          rw [hD]
          exact G.toWalkSetup.abs_blockDiff_le (abs_bwΦ_le hb b₀) _ p
      _ = (N % b₀ : ℕ) * (2 * b) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ b₀ * (2 * b) := by
          have hc : ((N % b₀ : ℕ) : ℝ) ≤ b₀ := by
            exact_mod_cast (Nat.mod_lt N (by omega : 0 < b₀)).le
          exact mul_le_mul_of_nonneg_right hc (by linarith)
      _ = 2 * b * b₀ := by ring
  have hblocks : |∑ r ∈ Finset.range b₀, G.toWalkSetup.blockSum (bwΦ h b₀) b₀ r (N / b₀) p| ≤
      ∑ r ∈ Finset.range b₀, |G.toWalkSetup.blockSum (bwΦ h b₀) b₀ r (N / b₀) p| :=
    Finset.abs_sum_le_sum_abs _ _
  have hdecomp : ∑ k ∈ Finset.range N, A k =
      ∑ k ∈ Finset.range N, H k + ∑ k ∈ Finset.range N, D k +
        ∑ k ∈ Finset.range N, (A k - E k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hDEH k]
    ring
  have hHsum : ∑ k ∈ Finset.range N,
      G.toWalkSetup.seqMean (bwΦ h b₀) (walk G.toWalkSetup.T k p.1 p.2) =
        ∑ k ∈ Finset.range N, H k :=
    Finset.sum_congr rfl fun k _ => by rw [hH, hX]
  rw [hmain, hdecomp, hsplit, hHsum]
  have a1 := abs_le.1 hAEsum
  have a2 := abs_le.1 hrest
  have a3 := abs_le.1 hblocks
  have a4 := le_abs_self (∑ k ∈ Finset.range N, H k - N * m)
  have a5 := neg_abs_le (∑ k ∈ Finset.range N, H k - N * m)
  exact abs_le.2 ⟨by linarith [a1.1, a2.1, a3.1], by linarith [a1.2, a2.2, a3.2]⟩

end GrowthSetup

/-- **Proposition 4.4 (individual backward averages), abstract form.**  Let `h` be a bounded
continuous function that is uniformly continuous along `U`, and suppose every probability
measure invariant under `U` and `a_1` that avoids the loci gives `h` the mean `m`.  If `Y` is
the endpoint after `N` steps of the walk, the backward average `N⁻¹ ∑_{j=1}^N h (a_{-j} Y)` is
within `ε` of `m` outside a set of probability `C e^{-cN}`, uniformly in `N` and in the
admissible starting distribution. -/
theorem GrowthSetup.backward_averages {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z] (G : GrowthSetup Z ι)
    (h : Z → ℝ) (hh : Continuous h) {b : ℝ} (hb : ∀ z, |h z| ≤ b)
    (hunif : ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ z, |h (SL2.uSL t • z) - h z| ≤ ε)
    (m : ℝ)
    (hmean : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | G.f a z = ∞} = 0) → ∫ z, h z ∂ν = m)
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      G.toWalkSetup.Admissible Cb N ν →
      (G.toWalkSetup.law ν).real
        {p | ε * N ≤ |∑ j ∈ Finset.Icc 1 N,
            h (SL2.aSL (-(j : ℝ)) • stepProd N (fun i => clamp2 (p.1 i)) • p.2) - N * m|} ≤
        C * Real.exp (-c * N) := by
  -- a bound `b' ≥ 1` for `h`
  obtain ⟨b', hb'1, hb'⟩ : ∃ b' : ℝ, 1 ≤ b' ∧ ∀ z, |h z| ≤ b' :=
    ⟨max b 1, le_max_right _ _, fun z => (hb z).trans (le_max_left _ _)⟩
  have hb'pos : 0 < b' := by linarith
  -- the tolerance `ε₁ = ε / 5` and the block length `b₀`
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = ε / 5 := ⟨_, rfl⟩
  have hε₁pos : 0 < ε₁ := by
    rw [hε₁]
    positivity
  obtain ⟨δ, hδpos, hδ⟩ := hunif ε₁ hε₁pos
  obtain ⟨b₀, hb₀, hb₀δ⟩ : ∃ b₀ : ℕ, 1 ≤ b₀ ∧ 4 * (1 / 2 : ℝ) ^ b₀ < δ := by
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n₀ + 1, by omega, ?_⟩
    have h0 : (0 : ℝ) < (1 / 2) ^ n₀ := by positivity
    rw [pow_succ]
    linarith
  have hb₀R : (0 : ℝ) < b₀ := by exact_mod_cast hb₀
  -- the two exceptional events
  obtain ⟨C₂, c₂, hc₂, H₂⟩ := G.concentration_bwMean hh hb' b₀ m hmean hε₁pos Cb hCb
  obtain ⟨t, ht, htc⟩ : ∃ t : ℝ, 0 < t ∧ t * (ε₁ / b₀) = 2 * (4 * t ^ 2 * b' ^ 2) := by
    refine ⟨ε₁ / (8 * b' ^ 2 * b₀), by positivity, ?_⟩
    field_simp
    ring
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = 4 * t ^ 2 * b' ^ 2 := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := by
    rw [hc₁def]
    positivity
  rw [← hc₁def] at htc
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℝ, N₀ = 10 * b' * b₀ / ε := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min c₁ c₂ := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]
    exact lt_min hc₁ hc₂
  have hcc₁ : c ≤ c₁ := by
    rw [hcdef]
    exact min_le_left _ _
  have hcc₂ : c ≤ c₂ := by
    rw [hcdef]
    exact min_le_right _ _
  refine ⟨max C₂ 0 + 2 * b₀ + Real.exp (c * N₀), c, hc, fun N ν hν hadm => ?_⟩
  have := hν
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hexp0 : 0 < Real.exp (-c * N) := Real.exp_pos _
  by_cases hN : N₀ < N
  · -- the main case: a union bound
    have hεN : 10 * b' * b₀ < ε * N := by
      rw [hN₀, div_lt_iff₀ hε] at hN
      linarith
    have hΦ := G.measurable_bwΦ hh b₀
    have hblock : ∀ r : ℕ, (G.toWalkSetup.law ν).real
        {p | ε₁ * N / b₀ ≤ |G.toWalkSetup.blockSum (bwΦ h b₀) b₀ r (N / b₀) p|} ≤
          2 * Real.exp (-c * N) := by
      intro r
      refine (G.toWalkSetup.measureReal_abs_blockSum_ge_le ν hΦ (abs_bwΦ_le hb' b₀)
        (bwΦ_congr h b₀) ht r (N / b₀) (ε₁ * N / b₀)).trans ?_
      have hdiv : ((N / b₀ : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N b₀
      have e : t * (ε₁ * N / b₀) = 2 * c₁ * N := by
        rw [← htc]
        ring
      have hle : 4 * t ^ 2 * b' ^ 2 * ((N / b₀ : ℕ) : ℝ) - t * (ε₁ * N / b₀) ≤ -c * N := by
        rw [e, ← hc₁def]
        have h1 := mul_le_mul_of_nonneg_left hdiv hc₁.le
        have h2 := mul_le_mul_of_nonneg_right hcc₁ hN0
        linarith
      have := Real.exp_le_exp.2 hle
      linarith
    have hsub : {p : (ℕ → ℝ) × Z | ε * N ≤ |∑ j ∈ Finset.Icc 1 N,
          h (SL2.aSL (-(j : ℝ)) • stepProd N (fun i => clamp2 (p.1 i)) • p.2) - N * m|} ⊆
        {p | ε₁ * N < |∑ k ∈ Finset.range N,
          G.toWalkSetup.seqMean (bwΦ h b₀) (walk G.toWalkSetup.T k p.1 p.2) - N * m|} ∪
        ⋃ r ∈ Finset.range b₀,
          {p | ε₁ * N / b₀ ≤ |G.toWalkSetup.blockSum (bwΦ h b₀) b₀ r (N / b₀) p|} := by
      intro p hp
      have hp' : ε * N ≤ |∑ j ∈ Finset.Icc 1 N,
          h (SL2.aSL (-(j : ℝ)) • stepProd N (fun i => clamp2 (p.1 i)) • p.2) - N * m| := hp
      by_contra hcon
      rw [Set.mem_union, not_or] at hcon
      obtain ⟨h1, h2⟩ := hcon
      have h1' : |∑ k ∈ Finset.range N,
          G.toWalkSetup.seqMean (bwΦ h b₀) (walk G.toWalkSetup.T k p.1 p.2) - N * m| ≤
            ε₁ * N := not_lt.1 fun hlt => h1 hlt
      have h2' : ∀ r ∈ Finset.range b₀,
          |G.toWalkSetup.blockSum (bwΦ h b₀) b₀ r (N / b₀) p| ≤ ε₁ * N / b₀ := fun r hr =>
        le_of_not_ge fun hge => h2 (Set.mem_iUnion₂.2 ⟨r, hr, hge⟩)
      have hs := Finset.sum_le_sum h2'
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hb₀R.ne'] at hs
      have hpt := G.abs_backward_sum_sub_le hb' hb₀ hε₁pos.le hδ hb₀δ m N p
      rw [hε₁] at h1' hs hpt
      linarith
    calc (G.toWalkSetup.law ν).real {p | ε * N ≤ |∑ j ∈ Finset.Icc 1 N,
          h (SL2.aSL (-(j : ℝ)) • stepProd N (fun i => clamp2 (p.1 i)) • p.2) - N * m|}
        ≤ (G.toWalkSetup.law ν).real ({p | ε₁ * N < |∑ k ∈ Finset.range N,
            G.toWalkSetup.seqMean (bwΦ h b₀) (walk G.toWalkSetup.T k p.1 p.2) - N * m|} ∪
          ⋃ r ∈ Finset.range b₀,
            {p | ε₁ * N / b₀ ≤ |G.toWalkSetup.blockSum (bwΦ h b₀) b₀ r (N / b₀) p|}) :=
          measureReal_mono hsub
      _ ≤ (G.toWalkSetup.law ν).real {p | ε₁ * N < |∑ k ∈ Finset.range N,
            G.toWalkSetup.seqMean (bwΦ h b₀) (walk G.toWalkSetup.T k p.1 p.2) - N * m|} +
          (G.toWalkSetup.law ν).real (⋃ r ∈ Finset.range b₀,
            {p | ε₁ * N / b₀ ≤ |G.toWalkSetup.blockSum (bwΦ h b₀) b₀ r (N / b₀) p|}) :=
          measureReal_union_le _ _
      _ ≤ C₂ * Real.exp (-c₂ * N) + ∑ _r ∈ Finset.range b₀, 2 * Real.exp (-c * N) :=
          add_le_add (H₂ N ν hν hadm) ((measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun r _ => hblock r))
      _ ≤ (max C₂ 0 + 2 * b₀ + Real.exp (c * N₀)) * Real.exp (-c * N) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have h1 : Real.exp (-c₂ * N) ≤ Real.exp (-c * N) := Real.exp_le_exp.2 (by
            have := mul_le_mul_of_nonneg_right hcc₂ hN0
            linarith)
          have h2 : C₂ * Real.exp (-c₂ * N) ≤ max C₂ 0 * Real.exp (-c * N) :=
            (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (Real.exp_pos _).le).trans
              (mul_le_mul_of_nonneg_left h1 hC₂)
          have h3 : 0 ≤ Real.exp (c * N₀) * Real.exp (-c * N) := by positivity
          linarith
  · -- small `N`: the trivial bound
    have hN' : (N : ℝ) ≤ N₀ := not_lt.1 hN
    have h1 : (1 : ℝ) ≤ Real.exp (c * N₀) * Real.exp (-c * N) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left hN' hc.le
      linarith
    have h2 : 0 ≤ (max C₂ 0 + 2 * b₀) * Real.exp (-c * N) := by positivity
    calc (G.toWalkSetup.law ν).real {p | ε * N ≤ |∑ j ∈ Finset.Icc 1 N,
          h (SL2.aSL (-(j : ℝ)) • stepProd N (fun i => clamp2 (p.1 i)) • p.2) - N * m|}
        ≤ 1 := measureReal_le_one
      _ ≤ (max C₂ 0 + 2 * b₀ + Real.exp (c * N₀)) * Real.exp (-c * N) := by linarith

end RationalBilliards
