/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.InvarianceDefs
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Function.Floor

/-!
# The invariance lemma (Lemma 3.2): the rescaling identity

In the setting of `RationalBilliards.InvarianceDefs`, let `s` be uniform on `[0, 1)` and, given
`X = x` and `s`, let `v` have the law `S.mker (x, s) = (S.ψ s x)_* ν_{h_s x}`; the joint law of
`(s, v)` given `x` is `S.kap x`.  Write `q = pref j s = ⌊2^j s⌋` for the first `j` binary digits
of `s`, `p = q / 2^j`, `r = 2^j s - q ∈ [0, 1)` and `v_j = S.vj j x s v = D(d_{t_j} h_p, x) v`.

The main result, `InvarianceSetup.rescale`, says that conditionally on `q` the triple
`(d_{t_j} h_p X, r, v_j)` has the law of `(X, s, v)`: for almost every `x`, the image of
`S.kap x` restricted to `{pref j s = q}` under `(s, v) ↦ (r, v_j)` is `2^{-j} • S.kap x'`,
`x' = d_{t_j} h_p x`.

The idea: with `t = t_j` (so `e^{2t} = 2^j`) and `s = p + r / 2^j`, the commutation relation gives
`h_r x' = d_t h_s x` (`InvarianceSetup.h_rescale`) and the cocycle identities give
`D(d_t h_p, x) ∘ ψ s x = ψ r x' ∘ D(d_t, h_s x)` (`InvarianceSetup.φ_rescale`).  Hence, whenever
`ν` is `d_t`-equivariant at `h_s x`, the image of `S.mker (x, s)` under `v ↦ v_j` is
`S.mker (x', r)` (`InvarianceSetup.map_vj_mker`).  By Fubini the equivariance holds at `h_s x`
for almost every `x` and almost every `s` (`InvarianceSetup.ae_ae_equiv`), and the affine change
of variables `r = 2^j s - q` scales Lebesgue measure by `2^{-j}` (`map_rescale_volume`).

Consequences: `v_j` has the law `S.mbar` of `v` (`InvarianceSetup.law_vj`) and the base point
`h_p x` has the law `μ` (`InvarianceSetup.law_base`).  The file also contains the elementary
facts on the binary digits `pref`, `dig`, `pval` and their measurability.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RationalBilliards

/-! ### Binary digits -/

lemma pref_val {j : ℕ} {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (pref j s : ℕ) = ⌊(2 : ℝ) ^ j * s⌋₊ := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  change ⌊(2 : ℝ) ^ j * s⌋₊ % 2 ^ j = _
  apply Nat.mod_eq_of_lt
  rw [Nat.floor_lt (mul_nonneg h2.le hs.1)]
  push_cast
  nlinarith [hs.2]

lemma pref_eq_iff {j : ℕ} {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (q : Fin (2 ^ j)) :
    pref j s = q ↔ ((q : ℕ) : ℝ) / 2 ^ j ≤ s ∧ s < (((q : ℕ) : ℝ) + 1) / 2 ^ j := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rw [Fin.ext_iff, pref_val hs, Nat.floor_eq_iff (mul_nonneg h2.le hs.1), div_le_iff₀ h2,
    lt_div_iff₀ h2, mul_comm s]

lemma pval_eq_of_pref {j : ℕ} {s : ℝ} {q : Fin (2 ^ j)} (h : pref j s = q) :
    pval j s = ((q : ℕ) : ℝ) / 2 ^ j := by
  rw [pval, h]

lemma dig_eq (b j : ℕ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ((pref (j + b) s : ℕ)) = 2 ^ b * (pref j s : ℕ) + (dig b j s : ℕ) := by
  rw [pref_val hs, pref_val hs]
  change _ = _ + ⌊(2 : ℝ) ^ (j + b) * s⌋₊ % 2 ^ b
  have h : ⌊(2 : ℝ) ^ j * s⌋₊ = ⌊(2 : ℝ) ^ (j + b) * s⌋₊ / 2 ^ b := by
    rw [← Nat.floor_div_natCast]
    congr 1
    push_cast
    field_simp
    ring
  rw [h]
  exact (Nat.div_add_mod _ _).symm

lemma dig_rescale (b j : ℕ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) {q : Fin (2 ^ j)}
    (hq : pref j s = q) : dig b j s = dig b 0 ((2 : ℝ) ^ j * s - (q : ℕ)) := by
  have h1 := dig_eq b j hs
  rw [hq, pref_val hs] at h1
  apply Fin.ext
  change ⌊(2 : ℝ) ^ (j + b) * s⌋₊ % 2 ^ b = ⌊(2 : ℝ) ^ (0 + b) * (2 ^ j * s - (q : ℕ))⌋₊ % 2 ^ b
  have h2 : (2 : ℝ) ^ (0 + b) * (2 ^ j * s - (q : ℕ)) =
      (2 : ℝ) ^ (j + b) * s - ((2 ^ b * (q : ℕ) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [h2, Nat.floor_sub_natCast, h1, Nat.add_sub_cancel_left, Nat.mul_add_mod]

/-! ### Measurability -/

lemma measurable_pref (j : ℕ) : Measurable (pref j) := by
  have h1 : Measurable fun s : ℝ => ⌊(2 : ℝ) ^ j * s⌋₊ :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  have h2 : Measurable fun n : ℕ => (⟨n % 2 ^ j, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ j)) :=
    measurable_from_nat
  exact h2.comp h1

lemma measurable_dig (b j : ℕ) : Measurable (dig b j) := by
  have h1 : Measurable fun s : ℝ => ⌊(2 : ℝ) ^ (j + b) * s⌋₊ :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  have h2 : Measurable fun n : ℕ => (⟨n % 2 ^ b, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ b)) :=
    measurable_from_nat
  exact h2.comp h1

lemma measurable_pval (j : ℕ) : Measurable (pval j) := by
  have h : Measurable fun q : Fin (2 ^ j) => ((q : ℕ) : ℝ) / 2 ^ j := Measurable.of_discrete
  exact h.comp (measurable_pref j)

lemma measurableSet_pref (j : ℕ) (q : Fin (2 ^ j)) : MeasurableSet {s : ℝ | pref j s = q} :=
  measurable_pref j (measurableSet_singleton q)

lemma measurableSet_pref_fst {Y : Type*} [MeasurableSpace Y] (j : ℕ) (q : Fin (2 ^ j)) :
    MeasurableSet {p : ℝ × Y | pref j p.1 = q} :=
  measurable_fst (measurableSet_pref j q)

/-- The set of `s ∈ [0, 1)` with prefix `q` is the dyadic interval `[q/2^j, (q+1)/2^j)`. -/
lemma pref_inter_Ico (j : ℕ) (q : Fin (2 ^ j)) :
    {s : ℝ | pref j s = q} ∩ Ico 0 1 =
      Ico (((q : ℕ) : ℝ) / 2 ^ j) ((((q : ℕ) : ℝ) + 1) / 2 ^ j) := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hq : (((q : ℕ) : ℝ) + 1) ≤ 2 ^ j := by
    have := q.2
    exact_mod_cast this
  ext s
  constructor
  · rintro ⟨h, hs⟩
    exact (pref_eq_iff hs q).1 h
  · rintro ⟨h1, h3⟩
    have hs : s ∈ Ico (0 : ℝ) 1 :=
      ⟨le_trans (by positivity) h1, h3.trans_le ((div_le_one h2).2 hq)⟩
    exact ⟨(pref_eq_iff hs q).2 ⟨h1, h3⟩, hs⟩

lemma lam_pref (j : ℕ) (q : Fin (2 ^ j)) : lam {s : ℝ | pref j s = q} = ((2 : ℝ≥0∞) ^ j)⁻¹ := by
  rw [lam, Measure.restrict_apply (measurableSet_pref j q), pref_inter_Ico, Real.volume_Ico]
  have : (((q : ℕ) : ℝ) + 1) / 2 ^ j - ((q : ℕ) : ℝ) / 2 ^ j = ((2 : ℝ) ^ j)⁻¹ := by ring
  rw [this, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

/-- The affine map `s ↦ 2^j s - q` sends Lebesgue measure on `[q/2^j, (q+1)/2^j)` to `2^{-j}`
times Lebesgue measure on `[0, 1)`. -/
lemma map_rescale_volume (j : ℕ) (q : Fin (2 ^ j)) :
    ((volume : Measure ℝ).restrict
        (Ico (((q : ℕ) : ℝ) / 2 ^ j) ((((q : ℕ) : ℝ) + 1) / 2 ^ j))).map
        (fun s : ℝ => (2 : ℝ) ^ j * s - (q : ℕ)) = ((2 : ℝ≥0∞) ^ j)⁻¹ • lam := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hT : Measurable fun s : ℝ => (2 : ℝ) ^ j * s - (q : ℕ) :=
    (measurable_const.mul measurable_id).sub measurable_const
  have hpre : (fun s : ℝ => (2 : ℝ) ^ j * s - (q : ℕ)) ⁻¹' Ico 0 1 =
      Ico (((q : ℕ) : ℝ) / 2 ^ j) ((((q : ℕ) : ℝ) + 1) / 2 ^ j) := by
    ext s
    simp only [mem_preimage, mem_Ico, div_le_iff₀ h2, lt_div_iff₀ h2, sub_nonneg, sub_lt_iff_lt_add,
      mul_comm s]
    rw [add_comm]
  have hmap : (volume : Measure ℝ).map (fun s : ℝ => (2 : ℝ) ^ j * s - (q : ℕ)) =
      ((2 : ℝ≥0∞) ^ j)⁻¹ • volume := by
    have h3 : (fun s : ℝ => (2 : ℝ) ^ j * s - (q : ℕ)) =
        (fun r : ℝ => r - (q : ℕ)) ∘ fun s : ℝ => (2 : ℝ) ^ j * s := rfl
    have m1 : Measurable fun r : ℝ => r - (q : ℕ) := measurable_id.sub measurable_const
    have m2 : Measurable fun s : ℝ => (2 : ℝ) ^ j * s := measurable_const.mul measurable_id
    rw [h3, ← Measure.map_map m1 m2, Real.map_volume_mul_left h2.ne',
      Measure.map_smul, (measurePreserving_sub_right volume ((q : ℕ) : ℝ)).map_eq,
      abs_of_pos (inv_pos.2 h2), ENNReal.ofReal_inv_of_pos h2, ENNReal.ofReal_pow (by norm_num)]
    · simp
    · exact m1.aemeasurable
  rw [← hpre, ← Measure.restrict_map hT measurableSet_Ico, hmap, Measure.restrict_smul, lam]

/-- Splitting a measure on `ℝ × Y` according to the first `j` binary digits of `s`. -/
lemma measure_eq_sum_pref {Y : Type*} [MeasurableSpace Y] (j : ℕ) (m : Measure (ℝ × Y))
    (B : Set (ℝ × Y)) :
    m B = ∑ q : Fin (2 ^ j), m (B ∩ {p | pref j p.1 = q}) := by
  have h := sum_measure_preimage_singleton (μ := m.restrict B)
    (Finset.univ : Finset (Fin (2 ^ j))) (f := fun p : ℝ × Y => pref j p.1)
    (fun q _ => measurableSet_pref_fst j q)
  simp only [Finset.coe_univ, preimage_univ, Measure.restrict_apply_univ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  change (m.restrict B) {p | pref j p.1 = q} = _
  rw [Measure.restrict_apply (measurableSet_pref_fst j q), inter_comm]

namespace InvarianceSetup

variable {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y] [MeasurableSpace Y]
  (S : InvarianceSetup Ω Y)

/-! ### Measurability of `v_j` -/

lemma measurable_vj (j : ℕ) : Measurable fun p : Ω × ℝ × Y => S.vj j p.1 p.2.1 p.2.2 := by
  unfold vj
  have hp : Measurable fun p : Ω × ℝ × Y => pval j p.2.1 :=
    (measurable_pval j).comp measurable_snd.fst
  have h1 : Measurable fun p : Ω × ℝ × Y => S.h (pval j p.2.1) p.1 :=
    S.h_meas.comp (hp.prodMk measurable_fst)
  have h2 : Measurable fun p : Ω × ℝ × Y => S.φh (pval j p.2.1) p.1 p.2.2 :=
    S.φh_meas.comp (hp.prodMk (measurable_fst.prodMk measurable_snd.snd))
  exact (S.φd_meas (tj j)).comp (h1.prodMk h2)

lemma measurable_vj_right (j : ℕ) (x : Ω) (s : ℝ) : Measurable (S.vj j x s) := by
  have h : Measurable fun v : Y => (x, s, v) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have h' := (S.measurable_vj j).comp h
  simp only [Function.comp_def] at h'
  exact h'

/-- The map `(s, v) ↦ (2^j s - q, v_j)` of the rescaling identity is measurable. -/
lemma measurable_rescale_map (j : ℕ) (q : Fin (2 ^ j)) (x : Ω) :
    Measurable fun p : ℝ × Y => ((2 : ℝ) ^ j * p.1 - (q : ℕ), S.vj j x p.1 p.2) := by
  have h : Measurable fun p : ℝ × Y => (x, p) := measurable_const.prodMk measurable_id
  have h' := (S.measurable_vj j).comp h
  simp only [Function.comp_def] at h'
  exact ((measurable_const.mul measurable_fst).sub measurable_const).prodMk h'

/-! ### The kernel `S.kap` -/

lemma kap_apply (x : Ω) {B : Set (ℝ × Y)} (hB : MeasurableSet B) :
    S.kap x B = ∫⁻ s, S.mker (x, s) (Prod.mk s ⁻¹' B) ∂lam := by
  rw [kap, Kernel.compProd_apply hB, Kernel.const_apply]

lemma lintegral_kap (x : Ω) {f : ℝ × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂S.kap x = ∫⁻ s, ∫⁻ v, f (s, v) ∂S.mker (x, s) ∂lam := by
  rw [kap, Kernel.lintegral_compProd _ _ _ hf, Kernel.const_apply]

/-- Under `S.kap x`, the coordinate `s` is uniform on `[0, 1)`. -/
lemma kap_fst (x : Ω) {B : Set ℝ} (hB : MeasurableSet B) :
    S.kap x {p : ℝ × Y | p.1 ∈ B} = lam B := by
  have hB' : MeasurableSet {p : ℝ × Y | p.1 ∈ B} := measurable_fst hB
  rw [S.kap_apply x hB', ← lintegral_indicator_one hB]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ B
  · have : Prod.mk s ⁻¹' {p : ℝ × Y | p.1 ∈ B} = univ := by ext v; simp [hs]
    rw [this, measure_univ, indicator_of_mem hs]
    rfl
  · have : Prod.mk s ⁻¹' {p : ℝ × Y | p.1 ∈ B} = ∅ := by ext v; simp [hs]
    rw [this, measure_empty, indicator_of_notMem hs]

lemma kap_pref (j : ℕ) (q : Fin (2 ^ j)) (x : Ω) :
    S.kap x {p : ℝ × Y | pref j p.1 = q} = ((2 : ℝ≥0∞) ^ j)⁻¹ := by
  rw [← lam_pref j q]
  exact S.kap_fst x (measurableSet_pref j q)

/-! ### The pointwise identities behind the rescaling -/

lemma h_rescale (t p u : ℝ) (x : Ω) :
    S.h (Real.exp (2 * t) * u) (S.d t (S.h p x)) = S.d t (S.h (u + p) x) := by
  rw [S.h_add u p x, S.comm t u (S.h p x)]

lemma φ_rescale (t p u : ℝ) (x : Ω) (y : Y) :
    S.φd t (S.h p x) (S.φh p x (S.ψ (u + p) x y)) =
      S.ψ (Real.exp (2 * t) * u) (S.d t (S.h p x)) (S.φd t (S.h (u + p) x) y) := by
  have h1 : S.h (-u) (S.h (u + p) x) = S.h p x := by
    rw [← S.h_add]
    congr 1
    ring
  have h2 : S.φh p x (S.ψ (u + p) x y) = S.φh (-u) (S.h (u + p) x) y := by
    unfold ψ
    have h := S.φh_add p (-(u + p)) (S.h (u + p) x) y
    rw [S.h_neg] at h
    rw [← h]
    congr 1
    ring
  have h4 := S.φ_comm t (-u) (S.h (u + p) x) y
  rw [h1] at h4
  rw [h2, h4, ψ, S.h_rescale, mul_neg]

/-- The law of `v_j` given `(x, s)` is the law of `v` given `(x', r)`, provided `ν` is
`d`-equivariant at `h_s x`. -/
lemma map_vj_mker (j : ℕ) (q : Fin (2 ^ j)) (x : Ω) {s : ℝ} (hq : pref j s = q)
    (hgood : (S.ν (S.h s x)).map (S.φd (tj j) (S.h s x)) = S.ν (S.d (tj j) (S.h s x))) :
    (S.mker (x, s)).map (S.vj j x s) =
      S.mker (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x), 2 ^ j * s - (q : ℕ)) := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = s - ((q : ℕ) : ℝ) / 2 ^ j := ⟨_, rfl⟩
  have hs : s = u + ((q : ℕ) : ℝ) / 2 ^ j := by rw [hu]; ring
  have he : Real.exp (2 * tj j) * u = 2 ^ j * s - (q : ℕ) := by
    rw [exp_two_mul_tj, hu]
    field_simp
  have hfun : S.vj j x s ∘ S.ψ s x =
      S.ψ (2 ^ j * s - (q : ℕ)) (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x)) ∘
        S.φd (tj j) (S.h s x) := by
    funext y
    simp only [Function.comp_apply, vj, pval_eq_of_pref hq]
    have h := S.φ_rescale (tj j) (((q : ℕ) : ℝ) / 2 ^ j) u x y
    rw [← hs, he] at h
    exact h
  have hbase : S.d (tj j) (S.h s x) =
      S.h (2 ^ j * s - (q : ℕ)) (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x)) := by
    rw [← he, S.h_rescale, ← hs]
  rw [mker_apply, mker_apply, Measure.map_map (S.measurable_vj_right j x s) (S.measurable_ψ s x),
    hfun, ← Measure.map_map (S.measurable_ψ _ _) (S.measurable_φd _ _), hgood, hbase]

/-- For almost every `x`, the measure `ν` is `d_{t_j}`-equivariant at `h_s x` for almost every
`s`. -/
lemma ae_ae_equiv (j : ℕ) : ∀ᵐ x ∂S.μ, ∀ᵐ s ∂lam,
    (S.ν (S.h s x)).map (S.φd (tj j) (S.h s x)) = S.ν (S.d (tj j) (S.h s x)) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (S.ν_equiv j))
  have hm : MeasurableSet {p : Ω × ℝ | S.h p.2 p.1 ∉ N} :=
    (S.h_meas.comp (measurable_snd.prodMk measurable_fst)) hNm.compl
  have h1 : ∀ᵐ s ∂lam, ∀ᵐ x ∂S.μ, S.h s x ∉ N :=
    Eventually.of_forall fun s =>
      (S.h_pres s).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 hN0)
  filter_upwards [(Measure.ae_ae_comm hm).2 h1] with x hx
  filter_upwards [hx] with s hs
  by_contra hne
  exact hs (hN hne)

/-! ### The rescaling identity -/

/-- **The rescaling identity.** Conditionally on the first `j` binary digits `q` of `s`, the
triple `(X_j, r, v_j)` has the law of `(X, s, v)`: for almost every `x`, the image of the part of
`S.kap x` where `pref j s = q` under `(s, v) ↦ (2^j s - q, v_j)` is `2^{-j}` times `S.kap x'`,
where `x' = d_{t_j} h_{q/2^j} x`. -/
theorem rescale (j : ℕ) (q : Fin (2 ^ j)) :
    ∀ᵐ x ∂S.μ, ((S.kap x).restrict {p : ℝ × Y | pref j p.1 = q}).map
        (fun p : ℝ × Y => ((2 : ℝ) ^ j * p.1 - (q : ℕ), S.vj j x p.1 p.2)) =
      ((2 : ENNReal) ^ j)⁻¹ • S.kap (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x)) := by
  filter_upwards [S.ae_ae_equiv j] with x hx
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hTm : Measurable fun s : ℝ => (2 : ℝ) ^ j * s - (q : ℕ) :=
    (measurable_const.mul measurable_id).sub measurable_const
  have hGm : Measurable fun r : ℝ =>
      ∫⁻ v, f (r, v) ∂S.mker (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x), r) :=
    hf.lintegral_kernel_prod_right''
  have hA := measurableSet_pref_fst (Y := Y) j q
  have hF := S.measurable_rescale_map j q x
  have hind : Measurable (indicator {p : ℝ × Y | pref j p.1 = q}
      (fun p => f ((2 : ℝ) ^ j * p.1 - (q : ℕ), S.vj j x p.1 p.2))) :=
    (hf.comp hF).indicator hA
  have key : ∀ᵐ s ∂lam,
      ∫⁻ v, indicator {p : ℝ × Y | pref j p.1 = q}
          (fun p => f ((2 : ℝ) ^ j * p.1 - (q : ℕ), S.vj j x p.1 p.2)) (s, v) ∂S.mker (x, s) =
        indicator {s : ℝ | pref j s = q} (fun s => ∫⁻ v, f ((2 : ℝ) ^ j * s - (q : ℕ), v)
          ∂S.mker (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x), (2 : ℝ) ^ j * s - (q : ℕ))) s := by
    filter_upwards [hx] with s hs
    by_cases hq : pref j s = q
    · have h1 : ∀ v : Y, indicator {p : ℝ × Y | pref j p.1 = q}
          (fun p => f ((2 : ℝ) ^ j * p.1 - (q : ℕ), S.vj j x p.1 p.2)) (s, v) =
          f ((2 : ℝ) ^ j * s - (q : ℕ), S.vj j x s v) := fun v => indicator_of_mem hq _
      have h2 : s ∈ {s : ℝ | pref j s = q} := hq
      simp_rw [h1]
      rw [indicator_of_mem h2, ← S.map_vj_mker j q x hq hs,
        lintegral_map (f := fun v => f ((2 : ℝ) ^ j * s - (q : ℕ), v))
          (hf.comp measurable_prodMk_left) (S.measurable_vj_right j x s)]
    · have h1 : ∀ v : Y, indicator {p : ℝ × Y | pref j p.1 = q}
          (fun p => f ((2 : ℝ) ^ j * p.1 - (q : ℕ), S.vj j x p.1 p.2)) (s, v) = 0 :=
        fun v => indicator_of_notMem hq _
      have h2 : s ∉ {s : ℝ | pref j s = q} := hq
      simp_rw [h1]
      rw [indicator_of_notMem h2, lintegral_zero]
  calc ∫⁻ p, f p ∂((S.kap x).restrict {p : ℝ × Y | pref j p.1 = q}).map
          (fun p : ℝ × Y => ((2 : ℝ) ^ j * p.1 - (q : ℕ), S.vj j x p.1 p.2))
      = ∫⁻ s, ∫⁻ v, indicator {p : ℝ × Y | pref j p.1 = q}
          (fun p => f ((2 : ℝ) ^ j * p.1 - (q : ℕ), S.vj j x p.1 p.2)) (s, v)
            ∂S.mker (x, s) ∂lam := by
        rw [lintegral_map hf hF, ← lintegral_indicator hA,
          S.lintegral_kap x hind]
    _ = ∫⁻ s, indicator {s : ℝ | pref j s = q} (fun s => ∫⁻ v, f ((2 : ℝ) ^ j * s - (q : ℕ), v)
          ∂S.mker (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x), (2 : ℝ) ^ j * s - (q : ℕ))) s ∂lam :=
        lintegral_congr_ae key
    _ = ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ r, ∫⁻ v, f (r, v)
          ∂S.mker (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x), r) ∂lam := by
        rw [lintegral_indicator (measurableSet_pref j q), lam,
          Measure.restrict_restrict (measurableSet_pref j q), pref_inter_Ico,
          ← lintegral_map hGm hTm, map_rescale_volume, lintegral_smul_measure, lam, smul_eq_mul]
    _ = ∫⁻ p, f p ∂(((2 : ENNReal) ^ j)⁻¹ • S.kap (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x))) := by
        rw [lintegral_smul_measure, S.lintegral_kap _ hf, smul_eq_mul]

/-! ### Consequences -/

/-- `S.mbar` as an integral. -/
theorem mbar_apply {A : Set Y} (hA : MeasurableSet A) :
    S.mbar A = ∫⁻ x, S.kap x {p : ℝ × Y | p.2 ∈ A} ∂S.μ := by
  rw [mbar, Measure.map_apply measurable_snd.snd hA,
    Measure.compProd_apply (measurable_snd.snd hA)]
  rfl

private lemma sum_inv_two_pow (j : ℕ) (c : ℝ≥0∞) :
    ∑ _q : Fin (2 ^ j), ((2 : ℝ≥0∞) ^ j)⁻¹ * c = c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- The transported point `v_j` has the same law `S.mbar` as `v`. -/
theorem law_vj (j : ℕ) {A : Set Y} (hA : MeasurableSet A) :
    ∫⁻ x, S.kap x {p : ℝ × Y | S.vj j x p.1 p.2 ∈ A} ∂S.μ = S.mbar A := by
  have hgm : Measurable fun x => S.kap x {p : ℝ × Y | p.2 ∈ A} :=
    S.kap.measurable_coe (measurable_snd hA)
  have hae : ∀ᵐ x ∂S.μ, S.kap x {p : ℝ × Y | S.vj j x p.1 p.2 ∈ A} =
      ∑ q : Fin (2 ^ j), ((2 : ℝ≥0∞) ^ j)⁻¹ *
        S.kap (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x)) {p : ℝ × Y | p.2 ∈ A} := by
    have hA' : MeasurableSet {p : ℝ × Y | p.2 ∈ A} := measurable_snd hA
    filter_upwards [ae_all_iff.2 (S.rescale j)] with x hx
    rw [measure_eq_sum_pref j]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h : ((S.kap x).restrict {p : ℝ × Y | pref j p.1 = q}).map
        (fun p : ℝ × Y => ((2 : ℝ) ^ j * p.1 - (q : ℕ), S.vj j x p.1 p.2)) {p | p.2 ∈ A} =
        (((2 : ENNReal) ^ j)⁻¹ • S.kap (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x)))
          {p | p.2 ∈ A} := by rw [hx q]
    rw [Measure.map_apply (S.measurable_rescale_map j q x) hA',
      Measure.restrict_apply' (measurableSet_pref_fst j q), smul_apply, smul_eq_mul] at h
    exact h
  have hm' : Measurable fun z => S.kap (S.d (tj j) z) {p : ℝ × Y | p.2 ∈ A} :=
    hgm.comp (S.d_pres _).measurable
  have hm : ∀ q : Fin (2 ^ j), Measurable fun x =>
      S.kap (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x)) {p : ℝ × Y | p.2 ∈ A} :=
    fun q => hm'.comp (S.measurable_h _)
  have hq : ∀ q : Fin (2 ^ j), ∫⁻ x, ((2 : ℝ≥0∞) ^ j)⁻¹ *
      S.kap (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x)) {p : ℝ × Y | p.2 ∈ A} ∂S.μ =
      ((2 : ℝ≥0∞) ^ j)⁻¹ * S.mbar A := by
    intro q
    rw [lintegral_const_mul _ (hm q),
      (S.h_pres _).lintegral_comp
        (f := fun z => S.kap (S.d (tj j) z) {p : ℝ × Y | p.2 ∈ A}) (hm' ),
      (S.d_pres _).lintegral_comp hgm, S.mbar_apply hA]
  rw [lintegral_congr_ae hae, lintegral_finsetSum _ (fun q _ => (hm q).const_mul _)]
  simp_rw [hq]
  exact sum_inv_two_pow j _

/-- The base point `h_p x`, `p = pval j s`, has the law `μ`. -/
theorem law_base (j : ℕ) {E : Set Ω} (hE : MeasurableSet E) :
    ∫⁻ x, S.kap x {p : ℝ × Y | S.h (pval j p.1) x ∈ E} ∂S.μ = S.μ E := by
  have hpt : ∀ x, S.kap x {p : ℝ × Y | S.h (pval j p.1) x ∈ E} =
      ∑ q : Fin (2 ^ j), E.indicator (fun _ => ((2 : ℝ≥0∞) ^ j)⁻¹) (S.h ((q : ℕ) / 2 ^ j) x) := by
    intro x
    rw [measure_eq_sum_pref j]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hx : S.h ((q : ℕ) / 2 ^ j) x ∈ E
    · rw [indicator_of_mem hx, ← S.kap_pref j q x]
      congr 1
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [pval_eq_of_pref h]
      exact hx
    · rw [indicator_of_notMem hx]
      have : {p : ℝ × Y | S.h (pval j p.1) x ∈ E} ∩ {p | pref j p.1 = q} = ∅ := by
        ext p
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h hq
        rw [pval_eq_of_pref hq] at h
        exact hx h
      rw [this, measure_empty]
  have hmE : ∀ q : Fin (2 ^ j), Measurable fun x =>
      E.indicator (fun _ => ((2 : ℝ≥0∞) ^ j)⁻¹) (S.h ((q : ℕ) / 2 ^ j) x) :=
    fun q => (measurable_const.indicator hE).comp (S.measurable_h _)
  have hq : ∀ q : Fin (2 ^ j), ∫⁻ x, E.indicator (fun _ => ((2 : ℝ≥0∞) ^ j)⁻¹)
      (S.h ((q : ℕ) / 2 ^ j) x) ∂S.μ = ((2 : ℝ≥0∞) ^ j)⁻¹ * S.μ E := by
    intro q
    rw [(S.h_pres _).lintegral_comp (measurable_const.indicator hE), lintegral_indicator_const hE]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ (fun q _ => hmE q)]
  simp_rw [hq]
  exact sum_inv_two_pow j _

end InvarianceSetup

end RationalBilliards
