/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.GeneratingFunction

/-!
# The limit (15.9) and Proposition 15.9 (arithmetic part)

From Lemma 15.7 (`Lambert.excess_root_limit`) at the `120`-th roots of unity we deduce the limit
(15.9) of the paper,

`(120 t²/ζ(2)) ∑_{n ≡ 1 (120)} (F_n/n) e^{-nt} → (16/25) K + ∑_{k ∣ 120} B_k`   (`statement159`),

by filtering the progression `n ≡ 1 (mod 120)` with the characters `n ↦ ω^{jn}`,
`ω = e^{2πi/120}`.  The constant `16/25 = ∏_{p ∣ 120} (1 - p^{-2})` comes from
`∑_j ω^{-j} gcd(j, 120)² = J₂(120) = 9216`, and the sum of the `B_k` from regrouping the `j` by
`j/120 = h/k` in lowest terms.

Consequently `F*_d > 0` for arbitrarily large odd `d` (`exists_odd_Fstar_pos'`), with no
hypothesis: this is the arithmetic core of Proposition 15.9.
-/

open Finset Real Filter Topology

namespace RationalBilliards.LShapeArith

open RationalBilliards.Lambert

/-! ### Finite checks -/

/-- Jordan's totient `J₂` on the divisors of `120`. -/
def J2 (d : ℕ) : ℚ :=
  (d : ℚ) ^ 2 * (if 2 ∣ d then 3 / 4 else 1) * (if 3 ∣ d then 8 / 9 else 1) *
    (if 5 ∣ d then 24 / 25 else 1)

lemma sum_J2 : ∀ g ∈ Nat.divisors 120, ∑ d ∈ Nat.divisors g, J2 d = (g : ℚ) ^ 2 := by
  decide +kernel

lemma J2_120 : J2 120 = 9216 := by decide +kernel

lemma image_mul : ∀ d ∈ Nat.divisors 120,
    (range (120 / d)).image (fun m => d * m) = (range 120).filter (fun j => d ∣ j) := by
  decide +kernel

lemma dvd_119 : ∀ d ∈ Nat.divisors 120, (120 / d ∣ 119 ↔ d = 120) := by decide +kernel

/-- The denominator of `j/120` in lowest terms. -/
def kj (j : ℕ) : ℕ := 120 / Nat.gcd j 120

/-- The numerator of `j/120` in lowest terms. -/
def hj (j : ℕ) : ℕ := j / Nat.gcd j 120

lemma pairs_eq : (range 120).image (fun j => (120 / Nat.gcd j 120, j / Nat.gcd j 120)) =
    ((Nat.divisors 120) ×ˢ (range 121)).filter (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1) := by
  decide +kernel

lemma pairs_card :
    ((range 120).image (fun j => (120 / Nat.gcd j 120, j / Nat.gcd j 120))).card = 120 := by
  decide +kernel

/-- Regrouping the residues `j` modulo `120` by `j/120 = h/k` in lowest terms. -/
lemma regroup (F : ℕ → ℕ → ℝ) :
    ∑ j ∈ range 120, F (kj j) (hj j) =
      ∑ k ∈ Nat.divisors 120, ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k), F k h := by
  have hinj : Set.InjOn (fun j => (120 / Nat.gcd j 120, j / Nat.gcd j 120)) ↑(range 120) :=
    Finset.card_image_iff.1 (by rw [pairs_card]; simp)
  have h1 := Finset.sum_image (s := range 120)
    (g := fun j => (120 / Nat.gcd j 120, j / Nat.gcd j 120)) (f := fun p : ℕ × ℕ => F p.1 p.2)
    (fun x hx y hy h => hinj (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) h)
  have h2 : ∑ j ∈ range 120, F (kj j) (hj j) = ∑ x ∈ range 120, (fun p : ℕ × ℕ => F p.1 p.2)
      ((fun j => (120 / Nat.gcd j 120, j / Nat.gcd j 120)) x) :=
    Finset.sum_congr rfl fun j _ => rfl
  rw [h2, ← h1, pairs_eq, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk120 : k ≤ 120 := Nat.divisor_le hk
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext h
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h1, h2⟩

/-! ### The `120`-th roots of unity -/

/-- `ω = e^{2πi/120}`. -/
noncomputable def om : ℂ := Complex.exp (2 * π * Complex.I / (120 : ℕ))

lemma om_prim : IsPrimitiveRoot om 120 := Complex.isPrimitiveRoot_exp 120 (by norm_num)

lemma gcd_pos (j : ℕ) : 0 < Nat.gcd j 120 := Nat.gcd_pos_of_pos_right _ (by norm_num)

lemma kj_pos (j : ℕ) : 0 < kj j :=
  Nat.div_pos (Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right j 120)) (gcd_pos j)

lemma coprime_hj_kj (j : ℕ) : Nat.Coprime (hj j) (kj j) := Nat.coprime_div_gcd_div_gcd (gcd_pos j)

lemma kj_cast (j : ℕ) : (kj j : ℝ) = 120 / (Nat.gcd j 120 : ℝ) := by
  have hg : ((Nat.gcd j 120 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (gcd_pos j).ne'
  unfold kj
  rw [Nat.cast_div (Nat.gcd_dvd_right j 120) hg]
  norm_num

lemma hj_cast (j : ℕ) : (hj j : ℝ) = j / (Nat.gcd j 120 : ℝ) := by
  have hg : ((Nat.gcd j 120 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (gcd_pos j).ne'
  unfold hj
  rw [Nat.cast_div (Nat.gcd_dvd_left j 120) hg]

lemma root_eq (j : ℕ) :
    Complex.exp (2 * π * Complex.I * ((hj j : ℂ) / (kj j : ℂ))) = om ^ j := by
  have hg : ((Nat.gcd j 120 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (gcd_pos j).ne'
  have h1 : (kj j : ℂ) = 120 / (Nat.gcd j 120 : ℂ) := by
    unfold kj
    rw [Nat.cast_div (Nat.gcd_dvd_right j 120) hg]
    norm_num
  have h2 : (hj j : ℂ) = j / (Nat.gcd j 120 : ℂ) := by
    unfold hj
    rw [Nat.cast_div (Nat.gcd_dvd_left j 120) hg]
  unfold om
  rw [← Complex.exp_natCast_mul, h1, h2]
  congr 1
  push_cast
  field_simp

lemma om_pow_eq (j : ℕ) : om ^ j = Complex.exp (((2 * π * j / 120 : ℝ) : ℂ) * Complex.I) := by
  unfold om
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

lemma om_pow_119 (j : ℕ) :
    om ^ (119 * j) = Complex.exp (((-(2 * π * j / 120) : ℝ) : ℂ) * Complex.I) := by
  have h1 : om ^ (119 * j) * om ^ j = 1 := by
    rw [← pow_add, show 119 * j + j = 120 * j by ring, pow_mul, om_prim.pow_eq_one, one_pow]
  rw [eq_inv_of_mul_eq_one_left h1, om_pow_eq, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- The characters of `ℤ/120` filter the progression `n ≡ 1 (mod 120)`. -/
lemma filter_sum (n : ℕ) :
    ∑ j ∈ range 120, om ^ (119 * j) * (om ^ j) ^ n = if n % 120 = 1 then 120 else 0 := by
  have h := geom_sum_root om_prim (n + 119)
  have e : ∀ j : ℕ, om ^ (119 * j) * (om ^ j) ^ n = (om ^ (n + 119)) ^ j := fun j => by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  simp only [e]
  rw [h]
  by_cases h1 : n % 120 = 1
  · rw [if_pos h1, if_pos (by omega)]
    norm_num
  · rw [if_neg h1, if_neg (by omega)]

/-- `∑_j ω^{-j} gcd(j, 120)² = J₂(120) = 9216`. -/
lemma sum_om_gcd : ∑ j ∈ range 120, om ^ (119 * j) * ((Nat.gcd j 120 : ℕ) : ℂ) ^ 2 = 9216 := by
  have hgsq : ∀ j : ℕ, ((Nat.gcd j 120 : ℕ) : ℂ) ^ 2 =
      ∑ d ∈ Nat.divisors 120, if d ∣ j then ((J2 d : ℚ) : ℂ) else 0 := by
    intro j
    have hmem : Nat.gcd j 120 ∈ Nat.divisors 120 :=
      Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right j 120, by norm_num⟩
    have h1 := sum_J2 _ hmem
    have h3 : ((Nat.gcd j 120 : ℕ) : ℂ) ^ 2 =
        ∑ d ∈ Nat.divisors (Nat.gcd j 120), ((J2 d : ℚ) : ℂ) := by
      rw [← Rat.cast_sum, h1]
      push_cast
      rfl
    rw [h3, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨(Nat.dvd_gcd_iff.1 hd).2, by norm_num⟩, (Nat.dvd_gcd_iff.1 hd).1⟩
    · rintro ⟨⟨hd, _⟩, hdj⟩
      exact ⟨Nat.dvd_gcd hdj hd, (gcd_pos j).ne'⟩
  simp only [hgsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ d ∈ Nat.divisors 120,
      ∑ j ∈ range 120, om ^ (119 * j) * (if d ∣ j then ((J2 d : ℚ) : ℂ) else 0) =
        if d = 120 then ((J2 d : ℚ) : ℂ) else 0 := by
    intro d hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hdd : d ∣ 120 := Nat.dvd_of_mem_divisors hd
    have e1 : ∀ j : ℕ, om ^ (119 * j) * (if d ∣ j then ((J2 d : ℚ) : ℂ) else 0) =
        if d ∣ j then om ^ (119 * j) * ((J2 d : ℚ) : ℂ) else 0 := fun j => by
      split_ifs <;> simp
    simp only [e1]
    rw [← Finset.sum_filter, ← image_mul d hd,
      Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd0 h]
    have hη : IsPrimitiveRoot (om ^ d) (120 / d) :=
      IsPrimitiveRoot.pow (by norm_num) om_prim (Nat.mul_div_cancel' hdd).symm
    have hgeo := geom_sum_root hη 119
    have e2 : ∀ m : ℕ, om ^ (119 * (d * m)) * ((J2 d : ℚ) : ℂ) =
        ((om ^ d) ^ 119) ^ m * ((J2 d : ℚ) : ℂ) := fun m => by
      rw [← pow_mul, ← pow_mul]
      congr 2
      ring
    simp only [e2]
    rw [← Finset.sum_mul, hgeo]
    have hiff := dvd_119 d hd
    by_cases h120 : d = 120
    · rw [if_pos (hiff.2 h120), if_pos h120, h120]
      norm_num
    · rw [if_neg (fun h => h120 (hiff.1 h)), if_neg h120, zero_mul]
  rw [Finset.sum_congr rfl hinner,
    Finset.sum_ite_eq' (Nat.divisors 120) 120 (fun d => ((J2 d : ℚ) : ℂ)),
    if_pos (by decide), J2_120]
  norm_num

/-! ### The progression sum -/

lemma progressionSum_eq {t : ℝ} (ht : 0 < t) :
    ((progressionSum t : ℝ) : ℂ) = 1 / 120 * ∑ j ∈ range 120,
      om ^ (119 * j) * ∑' n : ℕ, ((Fn n / n : ℝ) : ℂ) * vv (om ^ j) t ^ n := by
  have hom : ∀ j : ℕ, ‖om ^ j‖ = 1 := fun j => norm_root_pow om_prim (by norm_num) j
  have hs : ∀ j ∈ range 120, Summable fun n : ℕ =>
      om ^ (119 * j) * (((Fn n / n : ℝ) : ℂ) * vv (om ^ j) t ^ n) := fun j _ =>
    (gf_Fn (hom j) ht).summable.mul_left _
  have h1 : ∀ j ∈ range 120, om ^ (119 * j) * ∑' n : ℕ, ((Fn n / n : ℝ) : ℂ) * vv (om ^ j) t ^ n =
      ∑' n : ℕ, om ^ (119 * j) * (((Fn n / n : ℝ) : ℂ) * vv (om ^ j) t ^ n) := fun j _ =>
    tsum_mul_left.symm
  rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum hs, ← tsum_mul_left]
  unfold progressionSum
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  have hexp : ((Real.exp (-(n * t)) : ℝ) : ℂ) = Complex.exp (-(n : ℂ) * t) := by
    push_cast
    ring_nf
  have e : ∀ j : ℕ, om ^ (119 * j) * (((Fn n / n : ℝ) : ℂ) * vv (om ^ j) t ^ n) =
      ((Fn n / n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * t) * (om ^ (119 * j) * (om ^ j) ^ n) :=
    fun j => by
      rw [vv_pow]
      ring
  simp only [e]
  rw [← Finset.mul_sum, filter_sum]
  split_ifs with h
  · rw [Complex.ofReal_mul, hexp]
    ring
  · simp

/-! ### The limit (15.9) -/

/-- **The limit (15.9).**
`(120 t²/ζ(2)) ∑_{n ≡ 1 (120)} (F_n/n) e^{-nt} → (16/25) K + ∑_{k ∣ 120} B_k` as `t ↓ 0`. -/
theorem statement159 : Statement159 := by
  unfold Statement159
  have hπ : 0 < π := Real.pi_pos
  have hz : zeta2 ≠ 0 := by
    have := zeta2_bounds.1
    linarith
  have hlim : ∀ j : ℕ, Tendsto (fun t : ℝ => (t : ℂ) ^ 2 * ∑' n : ℕ, ((Fn n / n : ℝ) : ℂ) *
        vv (om ^ j) t ^ n) (𝓝[>] 0)
      (𝓝 (((π ^ 2 / (6 * (kj j : ℝ) ^ 2) : ℝ) : ℂ) * (((Kconst : ℝ) : ℂ) +
        π * Complex.I * ((dedekind (hj j) (kj j) : ℝ) : ℂ)))) := by
    intro j
    have h := excess_root_limit (kj_pos j) (coprime_hj_kj j)
    rw [root_eq j] at h
    exact h
  obtain ⟨L, hL⟩ : ∃ L : ℂ, L = ∑ j ∈ range 120, om ^ (119 * j) * (((1 / zeta2 : ℝ) : ℂ) *
      (((π ^ 2 / (6 * (kj j : ℝ) ^ 2) : ℝ) : ℂ) * (((Kconst : ℝ) : ℂ) +
        π * Complex.I * ((dedekind (hj j) (kj j) : ℝ) : ℂ)))) := ⟨_, rfl⟩
  have hT : Tendsto (fun t : ℝ => ∑ j ∈ range 120, om ^ (119 * j) * (((1 / zeta2 : ℝ) : ℂ) *
      ((t : ℂ) ^ 2 * ∑' n : ℕ, ((Fn n / n : ℝ) : ℂ) * vv (om ^ j) t ^ n))) (𝓝[>] 0) (𝓝 L) := by
    rw [hL]
    refine tendsto_finsetSum (range 120) fun j _ => ?_
    exact ((hlim j).const_mul ((1 / zeta2 : ℝ) : ℂ)).const_mul (om ^ (119 * j))
  have hcongr : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (∑ j ∈ range 120, om ^ (119 * j) *
      (((1 / zeta2 : ℝ) : ℂ) * ((t : ℂ) ^ 2 * ∑' n : ℕ, ((Fn n / n : ℝ) : ℂ) *
        vv (om ^ j) t ^ n))) = ((120 * t ^ 2 / zeta2 * progressionSum t : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hzc : (zeta2 : ℂ) ≠ 0 := by exact_mod_cast hz
    rw [Complex.ofReal_mul, progressionSum_eq ht0, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have hre := (Complex.continuous_re.tendsto L).comp (hT.congr' hcongr)
  -- the real part of the limit
  have hterm : ∀ j ∈ range 120, (om ^ (119 * j) * (((1 / zeta2 : ℝ) : ℂ) *
      (((π ^ 2 / (6 * (kj j : ℝ) ^ 2) : ℝ) : ℂ) * (((Kconst : ℝ) : ℂ) +
        π * Complex.I * ((dedekind (hj j) (kj j) : ℝ) : ℂ))))).re =
      Kconst / 14400 * (Real.cos (2 * π * j / 120) * ((Nat.gcd j 120 : ℕ) : ℝ) ^ 2) +
        π / (kj j : ℝ) ^ 2 * (dedekind (hj j) (kj j) * Real.sin (2 * π * (hj j) / (kj j))) := by
    intro j _
    have hk0 : (kj j : ℝ) ≠ 0 := by exact_mod_cast (kj_pos j).ne'
    have hg0 : ((Nat.gcd j 120 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (gcd_pos j).ne'
    have hzz : (((1 / zeta2 : ℝ) : ℂ) * (((π ^ 2 / (6 * (kj j : ℝ) ^ 2) : ℝ) : ℂ) *
        (((Kconst : ℝ) : ℂ) + π * Complex.I * ((dedekind (hj j) (kj j) : ℝ) : ℂ)))) =
        ((1 / (kj j : ℝ) ^ 2 * Kconst : ℝ) : ℂ) +
          ((1 / (kj j : ℝ) ^ 2 * (π * dedekind (hj j) (kj j)) : ℝ) : ℂ) * Complex.I := by
      have hkc : (kj j : ℂ) ≠ 0 := by exact_mod_cast (kj_pos j).ne'
      have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
      rw [zeta2_eq]
      push_cast
      field_simp
    rw [hzz, om_pow_119, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add]
    rw [Real.cos_neg, Real.sin_neg]
    have hang : 2 * π * (hj j) / (kj j) = 2 * π * j / 120 := by
      rw [kj_cast, hj_cast]
      field_simp
    rw [hang, kj_cast]
    field_simp
    ring
  have hcos : ∑ j ∈ range 120, Real.cos (2 * π * j / 120) * ((Nat.gcd j 120 : ℕ) : ℝ) ^ 2 =
      9216 := by
    have h := congrArg Complex.re sum_om_gcd
    rw [Complex.re_sum] at h
    have e : ∀ j ∈ range 120, (om ^ (119 * j) * ((Nat.gcd j 120 : ℕ) : ℂ) ^ 2).re =
        Real.cos (2 * π * j / 120) * ((Nat.gcd j 120 : ℕ) : ℝ) ^ 2 := by
      intro j _
      have e1 : ((Nat.gcd j 120 : ℕ) : ℂ) ^ 2 = (((Nat.gcd j 120 : ℕ) : ℝ) ^ 2 : ℝ) := by
        push_cast
        rfl
      rw [e1, Complex.re_mul_ofReal, om_pow_119, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [Finset.sum_congr rfl e] at h
    rw [h]
    norm_num
  have hB : ∑ j ∈ range 120, π / (kj j : ℝ) ^ 2 *
      (dedekind (hj j) (kj j) * Real.sin (2 * π * (hj j) / (kj j))) = sumB := by
    rw [regroup fun k h => π / (k : ℝ) ^ 2 * (dedekind h k * Real.sin (2 * π * h / k))]
    unfold sumB Bconst
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  have hfinal : L.re = 16 / 25 * Kconst + sumB := by
    rw [hL, Complex.re_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      hcos, hB]
    ring
  rw [hfinal] at hre
  refine hre.congr fun t => ?_
  exact Complex.ofReal_re _

/-- **The arithmetic core of Proposition 15.9**, with no hypothesis: `F*_d > 0` for arbitrarily
large odd `d`. -/
theorem exists_odd_Fstar_pos' : ∀ N : ℕ, ∃ d, N < d ∧ Odd d ∧ 0 < Fstar d :=
  exists_odd_Fstar_pos statement159

end RationalBilliards.LShapeArith
