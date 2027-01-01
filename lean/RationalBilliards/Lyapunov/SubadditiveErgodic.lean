/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Basic.Birkhoff

/-!
# The subadditive ergodic theorem

Used for the multiplicative ergodic theorem [Ru79] (`Ruelle79.METStatement`).  `kingman`: for a
measure preserving map `τ` of a probability space and a subadditive sequence `g n` of measurable
functions bounded by the Birkhoff sums of one integrable function, `g n / n` converges almost
everywhere, to an invariant measurable function.  Proof of Katznelson and Weiss, from Birkhoff's
theorem (`Basic/Birkhoff.lean`).
-/

open Set Filter Topology MeasureTheory

namespace RationalBilliards
namespace Sat19Met

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Ω → Ω}

/-- a function that does not decrease along a measure preserving map is invariant -/
lemma ae_eq_of_le_comp (hτ : MeasurePreserving τ μ μ) {l : Ω → ℝ} (hl : Measurable l)
    (h : ∀ᵐ x ∂μ, l x ≤ l (τ x)) : ∀ᵐ x ∂μ, l (τ x) = l x := by
  have h1 : ∀ q : ℚ, ∀ᵐ x ∂μ, (q : ℝ) < l (τ x) → (q : ℝ) < l x := fun q => by
    let S : Set Ω := {x | (q : ℝ) < l x}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hl
    have h2 : S ≤ᵐ[μ] τ ⁻¹' S := by
      filter_upwards [h] with x hx hxS
      exact lt_of_lt_of_le (show (q : ℝ) < l x from hxS) hx
    have h3 : μ (τ ⁻¹' S) ≤ μ S := (hτ.measure_preimage hS.nullMeasurableSet).le
    have h4 := ae_eq_of_ae_subset_of_measure_ge h2 h3 hS.nullMeasurableSet (measure_ne_top _ _)
    filter_upwards [h4] with x hx hq
    have h5 : x ∈ S ↔ x ∈ τ ⁻¹' S := hx
    exact h5.2 hq
  filter_upwards [h, ae_all_iff.2 h1] with x h2 h3
  refine le_antisymm (not_lt.1 fun h4 => ?_) h2
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h4
  exact absurd (h3 q hq') (not_lt.2 hq.le)

omit [MeasurableSpace Ω] in
/-- the covering by good blocks -/
lemma block_bound {f : ℕ → Ω → ℝ} (h0 : ∀ n x, f n x ≤ 0)
    (hsub : ∀ n k x, f (n + k) x ≤ f n x + f k (τ^[n] x)) {l : Ω → ℝ} {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    {B : Set Ω} (hB : ∀ x ∉ B, ∃ n, 1 ≤ n ∧ n ≤ N ∧ f n x ≤ n * (l x + ε)) :
    ∀ k : ℕ, ∀ x, l x ≤ 0 → (∀ i, l (τ^[i] x) = l x) →
      f k x ≤ l x * (k - N - birkhoffSum τ (B.indicator fun _ => (1 : ℝ)) k x) + ε * k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hl hinv
  have hS0 : ∀ k x, 0 ≤ birkhoffSum τ (B.indicator fun _ => (1 : ℝ)) k x := fun k x =>
    Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  rcases Nat.lt_or_ge N k with hk | hk
  swap
  · have h1 : ((k : ℝ) - N - birkhoffSum τ (B.indicator fun _ => (1 : ℝ)) k x) ≤ 0 := by
      have : (k : ℝ) ≤ N := by exact_mod_cast hk
      linarith [hS0 k x]
    have h2 := mul_nonneg_of_nonpos_of_nonpos hl h1
    have h3 : 0 ≤ ε * (k : ℝ) := by positivity
    linarith [h0 k x]
  have hinv' : ∀ n i, l (τ^[i] (τ^[n] x)) = l (τ^[n] x) := fun n i => by
    rw [← Function.iterate_add_apply, hinv, hinv]
  by_cases hx : x ∈ B
  · obtain ⟨k', rfl⟩ : ∃ k', k = 1 + k' := ⟨k - 1, by omega⟩
    have h1 := ih k' (by omega) (τ^[1] x) (by rw [hinv]; exact hl) (hinv' 1)
    have h2 := hsub 1 k' x
    have h3 : birkhoffSum τ (B.indicator fun _ => (1 : ℝ)) (1 + k') x =
        1 + birkhoffSum τ (B.indicator fun _ => (1 : ℝ)) k' (τ^[1] x) := by
      rw [birkhoffSum_add_right_apply, birkhoffSum_one_apply, indicator_of_mem hx]
    rw [hinv] at h1
    rw [h3]
    push_cast
    have h4 := h0 1 x
    nlinarith
  · obtain ⟨n, hn1, hnN, hfn⟩ := hB x hx
    obtain ⟨k', rfl⟩ : ∃ k', k = n + k' := ⟨k - n, by omega⟩
    have h1 := ih k' (by omega) (τ^[n] x) (by rw [hinv]; exact hl) (hinv' n)
    have h2 := hsub n k' x
    have h3 : birkhoffSum τ (B.indicator fun _ => (1 : ℝ)) (n + k') x =
        birkhoffSum τ (B.indicator fun _ => (1 : ℝ)) n x +
          birkhoffSum τ (B.indicator fun _ => (1 : ℝ)) k' (τ^[n] x) :=
              birkhoffSum_add_right_apply _ _ _ _ _
    rw [hinv] at h1
    rw [h3]
    push_cast
    have h4 := mul_nonneg (neg_nonneg.2 hl) (hS0 n x)
    nlinarith

/-- **the subadditive ergodic theorem**, for a sequence bounded by Birkhoff sums -/
theorem kingman (hτ : MeasurePreserving τ μ μ) {g : ℕ → Ω → ℝ} (hgm : ∀ n, Measurable (g n))
    {φ : Ω → ℝ} (hφm : Measurable φ) (hφ : Integrable φ μ)
    (hsub : ∀ n k x, g (n + k) x ≤ g n x + g k (τ^[n] x))
    (hb : ∀ n x, |g n x| ≤ birkhoffSum τ φ n x) :
    ∃ L : Ω → ℝ, Measurable L ∧ (∀ᵐ x ∂μ, L (τ x) = L x) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => g n x / n) atTop (𝓝 (L x)) := by
  have hSm : ∀ n, Measurable (birkhoffSum τ φ n) := fun n =>
    Finset.measurable_sum _ fun i _ => hφm.comp (hτ.measurable.iterate i)
  let f : ℕ → Ω → ℝ := fun n x => g n x - birkhoffSum τ φ n x
  have hfm : ∀ n, Measurable (f n) := fun n => (hgm n).sub (hSm n)
  have hf0 : ∀ n x, f n x ≤ 0 := fun n x => sub_nonpos.2 ((le_abs_self _).trans (hb n x))
  have hfb : ∀ n x, -(2 * birkhoffSum τ φ n x) ≤ f n x := fun n x => by
    have := (abs_le.1 (hb n x)).1
    show _ ≤ g n x - _
    linarith
  have hfsub : ∀ n k x, f (n + k) x ≤ f n x + f k (τ^[n] x) := fun n k x => by
    have h1 := hsub n k x
    show g (n + k) x - birkhoffSum τ φ (n + k) x ≤ _
    rw [birkhoffSum_add_right_apply]
    show _ ≤ (g n x - _) + (g k (τ^[n] x) - _)
    linarith
  have hBk : ∀ {ψ : Ω → ℝ}, Integrable ψ μ → ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffSum τ ψ n x / n)
      atTop (𝓝 (birkhoffLimit τ ψ x)) := fun hψ => by
    filter_upwards [ae_tendsto_birkhoffLimit hτ hψ] with x hx
    refine hx.congr fun n => ?_
    rw [birkhoffAverage, smul_eq_mul, div_eq_inv_mul]
  -- the lower limit
  let l : Ω → ℝ := fun x => liminf (fun n : ℕ => f n x / n) atTop
  have hlm : Measurable l := Measurable.liminf fun n => (hfm n).div_const _
  have hup : ∀ x (n : ℕ), f n x / n ≤ 0 := fun x n =>
    div_nonpos_of_nonpos_of_nonneg (hf0 n x) n.cast_nonneg
  have hbdd : ∀ᵐ x ∂μ, IsBoundedUnder (· ≥ ·) atTop fun n : ℕ => f n x / n := by
    filter_upwards [hBk hφ] with x hx
    have h1 := (hx.const_mul (-2)).isBoundedUnder_ge
    refine h1.mono_ge (Eventually.of_forall fun n => ?_)
    show -2 * (birkhoffSum τ φ n x / n) ≤ f n x / n
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [hfb n x]) n.cast_nonneg
  have hcob : ∀ x, IsCoboundedUnder (· ≥ ·) atTop fun n : ℕ => f n x / n := fun x =>
    (isBoundedUnder_of ⟨0, fun n => hup x n⟩ : IsBoundedUnder (· ≤ ·) atTop _).isCoboundedUnder_ge
  have hl0 : ∀ᵐ x ∂μ, l x ≤ 0 := by
    filter_upwards [hbdd] with x hx
    exact liminf_le_of_frequently_le (Eventually.of_forall fun n => hup x n).frequently hx
  have hlt : ∀ᵐ x ∂μ, l (τ x) = l x := by
    refine ae_eq_of_le_comp hτ hlm ?_
    filter_upwards [hbdd, hτ.quasiMeasurePreserving.ae hbdd] with x hx hx'
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨c', hc', hc'l⟩ := exists_between hc
    refine hc'.trans_le (le_liminf_of_le (hcob _) ?_)
    obtain ⟨c'', hc'', hc''l⟩ := exists_between hc'l
    have h1 := eventually_lt_of_lt_liminf hc''l hx
    have h2 : Tendsto (fun n : ℕ => c'' * (((n + 1 : ℕ) : ℝ) / n)) atTop (𝓝 (c'' * 1)) := by
      refine Tendsto.const_mul _ ?_
      have h3 : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast; field_simp
    rw [mul_one] at h2
    filter_upwards [(tendsto_add_atTop_nat 1).eventually h1, h2.eventually (lt_mem_nhds hc''),
      eventually_gt_atTop 0] with n h3 h4 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h5 : f (n + 1) x ≤ f n (τ x) := by
      have := hfsub 1 n x
      rw [add_comm 1 n] at this
      exact this.trans (by linarith [hf0 1 x, show f n (τ^[1] x) = f n (τ x) from rfl])
    have h6 : c'' * ((n + 1 : ℕ) : ℝ) < f (n + 1) x := (lt_div_iff₀ hn1).1 h3
    refine h4.le.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h6.le.trans h5) hn0.le
  have hinv : ∀ᵐ x ∂μ, ∀ i, l (τ^[i] x) = l x := by
    have h1 : ∀ i, ∀ᵐ x ∂μ, l (τ (τ^[i] x)) = l (τ^[i] x) := fun i =>
      (hτ.iterate i).quasiMeasurePreserving.ae hlt
    filter_upwards [ae_all_iff.2 h1] with x hx i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hx i, ih]
  -- the bad sets
  let B : ℕ → ℕ → Set Ω := fun j N => {x | ∀ n, 1 ≤ n → n ≤ N → n * (l x + 1 / ((j : ℝ) +
      1)) < f n x}
  have hBm : ∀ j N, MeasurableSet (B j N) := fun j N => by
    have : B j N = ⋂ (n : ℕ), ⋂ (_ : 1 ≤ n), ⋂ (_ : n ≤ N),
        {x | n * (l x + 1 / ((j : ℝ) + 1)) < f n x} := by ext x; simp [B]
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_const.mul (hlm.add_const _)) (hfm n)
  have hBa : ∀ j, Antitone (B j) := fun j N N' h x hx n h1 h2 => hx n h1 (h2.trans h)
  have hBe : ∀ j, ∀ᵐ x ∂μ, x ∉ ⋂ N, B j N := fun j => by
    filter_upwards [hbdd] with x hx hxB
    have h1 : l x < l x + 1 / ((j : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    obtain ⟨n, h2, h3⟩ := ((frequently_lt_of_liminf_lt (hcob x) h1).and_eventually
      (eventually_ge_atTop 1)).exists
    have h4 := mem_iInter.1 hxB n n h3 le_rfl
    have hn : (0 : ℝ) < n := by exact_mod_cast h3
    rw [div_lt_iff₀ hn] at h2
    linarith
  have hBμ : ∀ j, Tendsto (fun N => μ.real (B j N)) atTop (𝓝 0) := fun j => by
    have h1 := tendsto_measure_iInter_atTop (μ := μ) (fun N => (hBm j N).nullMeasurableSet) (hBa j)
      ⟨0, measure_ne_top _ _⟩
    have h2 : μ (⋂ N, B j N) = 0 := measure_eq_zero_iff_ae_notMem.2 (hBe j)
    rw [h2] at h1
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have hBi : ∀ j N, Integrable ((B j N).indicator fun _ => (1 : ℝ)) μ := fun j N =>
    (integrable_const _).indicator (hBm j N)
  have hq : ∀ j, ∀ᵐ x ∂μ, ∀ i : ℕ, ∃ N, birkhoffLimit τ ((B j N).indicator fun _ => (1 : ℝ)) x <
      1 / ((i : ℝ) + 1) := fun j => by
    refine ae_all_iff.2 fun i => ?_
    have hi : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have hnn : ∀ N, ∀ᵐ x ∂μ, 0 ≤ birkhoffLimit τ ((B j N).indicator fun _ => (1 : ℝ)) x :=
        fun N => by
      filter_upwards [hBk (hBi j N)] with x hx
      refine ge_of_tendsto' hx fun n => div_nonneg (Finset.sum_nonneg fun k _ =>
        indicator_nonneg (fun _ _ => zero_le_one) _) n.cast_nonneg
    set D : Set Ω := {x | ¬ ∃ N, birkhoffLimit τ ((B j N).indicator fun _ => (1 : ℝ)) x <
      1 / ((i : ℝ) + 1)} with hD
    have h1 : ∀ N, μ.real D ≤ ((i : ℝ) + 1) * μ.real (B j N) := fun N => by
      have h2 := mul_meas_ge_le_integral_of_nonneg (hnn N)
        (integrable_birkhoffLimit hτ (hBi j N)) (1 / ((i : ℝ) + 1))
      rw [integral_birkhoffLimit hτ (hBi j N), integral_indicator_const _ (hBm j N), smul_eq_mul,
        mul_one] at h2
      have h3 : μ.real D ≤ μ.real {x | 1 / ((i : ℝ) + 1) ≤
          birkhoffLimit τ ((B j N).indicator fun _ => (1 : ℝ)) x} :=
        measureReal_mono fun x hx => by
          have hx : ¬ ∃ N, _ < _ := hx
          push Not at hx
          exact hx N
      have h4 := (mul_le_mul_of_nonneg_left h3 hi.le).trans h2
      rw [one_div, inv_mul_le_iff₀ (by positivity)] at h4
      exact h4
    have h2 : μ.real D ≤ 0 := by
      have h3 := (hBμ j).const_mul ((i : ℝ) + 1)
      rw [mul_zero] at h3
      exact ge_of_tendsto' h3 h1
    have h3 : μ.real D = 0 := le_antisymm h2 measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h3
  -- convergence
  have hf : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => f n x / n) atTop (𝓝 (l x)) := by
    filter_upwards [hbdd, hl0, hinv, ae_all_iff.2 hq,
      ae_all_iff.2 fun j => ae_all_iff.2 fun N => hBk (hBi j N)] with x h1 h2 h3 h4 h5
    refine Metric.tendsto_nhds.2 fun e he => ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < e / 2 by positivity)
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (show 0 < e / 2 / (-l x + 1) from
      div_pos (by positivity) (by linarith))
    obtain ⟨N, hN⟩ := h4 j i
    set q := birkhoffLimit τ ((B j N).indicator fun _ => (1 : ℝ)) x with hqd
    have h6 : Tendsto (fun k : ℕ => l x * (1 - (N : ℝ) / k -
        birkhoffSum τ ((B j N).indicator fun _ => (1 : ℝ)) k x / k) + 1 / ((j : ℝ) + 1)) atTop
        (𝓝 (l x * (1 - 0 - q) + 1 / ((j : ℝ) + 1))) := by
      refine (Tendsto.const_mul _ ?_).add_const _
      exact (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)).sub (h5 j N)
    have h7 : l x * (1 - 0 - q) + 1 / ((j : ℝ) + 1) < l x + e := by
      have h8 : q * (-l x + 1) < e / 2 := (lt_div_iff₀ (by linarith)).1 (hN.trans hi)
      have h9 : 0 ≤ q := by
        refine ge_of_tendsto' (h5 j N) fun n => div_nonneg (Finset.sum_nonneg fun k _ =>
          indicator_nonneg (fun _ _ => zero_le_one) _) n.cast_nonneg
      nlinarith
    filter_upwards [h6.eventually (gt_mem_nhds h7), eventually_gt_atTop 0,
      eventually_lt_of_lt_liminf (show l x - e < l x by linarith) h1] with k h8 hk h9
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h10 := block_bound hf0 hfsub (l := l) (ε := 1 / ((j : ℝ) + 1)) (by positivity) (N := N)
      (B := B j N) (fun y hy => by
        have hy : ¬ ∀ n, 1 ≤ n → n ≤ N → n * (l y + 1 / ((j : ℝ) + 1)) < f n y := hy
        push Not at hy
        exact hy) k x h2 h3
    have h11 : f k x / k ≤ l x * (1 - (N : ℝ) / k -
        birkhoffSum τ ((B j N).indicator fun _ => (1 : ℝ)) k x / k) + 1 / ((j : ℝ) + 1) := by
      rw [div_le_iff₀ hk0]
      refine h10.trans (le_of_eq ?_)
      field_simp
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun x => l x + birkhoffLimit τ φ x, hlm.add (measurable_birkhoffLimit hτ.measurable hφm),
    ?_, ?_⟩
  · filter_upwards [hlt] with x hx
    rw [hx, birkhoffLimit_comp]
  · filter_upwards [hf, hBk hφ] with x h1 h2
    refine (h1.add h2).congr fun n => ?_
    show (g n x - birkhoffSum τ φ n x) / n + birkhoffSum τ φ n x / n = _
    rw [← add_div, sub_add_cancel]

end Sat19Met
end RationalBilliards
