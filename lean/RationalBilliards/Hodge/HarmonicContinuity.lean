/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.SmallPeriods

/-!
# Continuity of the harmonic representatives in a family of structures

Paper, tex 812, 1647–1649.  `B v` is the structure with the form `a + Σ v_k θ_k`.  `cont_fam`:
if
`ϑ` is a holomorphic form on the surface of `B v` and the real parts of `ϑ` and of `ϑ₀` (on the
surface of `a`) have the same absolute class, then the relative periods of `ϑ` are near those of
`ϑ₀` for small `v`.  Proof: `Re ϑ = Re ϑ₀ + dG`; by Pythagoras on the two surfaces and the
comparison of the energies the energy of `dG` tends to `0`; then `per_small`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix ComplexConjugate

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

/-- `∫ ‖f‖²` in the two forms -/
lemma lint_sq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℂ} (hf : MemLp f 2 ν) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    (Eventually.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Pythagoras** -/
lemma pyth {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {h k : Y → ℂ} (hh : MemLp h 2 ν)
    (hk : MemLp k 2 ν) (h0 : ∫ x, h x * conj (k x) ∂ν = 0) {s : ℝ} (hs : s ^ 2 = 1) :
    ∫⁻ x, ‖h x + s * k x‖ₑ ^ 2 ∂ν = ∫⁻ x, ‖h x‖ₑ ^ 2 ∂ν + ∫⁻ x, ‖k x‖ₑ ^ 2 ∂ν := by
  have hsum : MemLp (fun x => h x + s * k x) 2 ν := hh.add (hk.const_mul (s : ℂ))
  have i1 := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  have i2 := (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).1 hk
  have i3 : Integrable (fun x => 2 * s * (h x * conj (k x)).re) ν :=
    (Complex.reCLM.integrable_comp (int_conj hh hk)).const_mul _
  rw [lint_sq hsum, lint_sq hh, lint_sq hk, ← ENNReal.ofReal_add
    (integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)]
  congr 1
  have h1 : ∀ x, ‖h x + s * k x‖ ^ 2 = ‖h x‖ ^ 2 + ‖k x‖ ^ 2 + 2 * s * (h x * conj (k x)).re :=
    fun x => by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
        Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      linear_combination ((k x).re * (k x).re + (k x).im * (k x).im) * hs
  simp only [h1]
  have h2 : ∫ x, 2 * s * (h x * conj (k x)).re ∂ν = 0 := by
    have h3 := integral_re (int_conj hh hk)
    rw [h0] at h3
    have h4 : ∫ x, (h x * conj (k x)).re ∂ν = 0 := h3
    rw [integral_const_mul, h4, mul_zero]
  refine (integral_add (i1.add i2) i3).trans ?_
  rw [h2, add_zero]
  exact integral_add i1 i2

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b : TranslationStructure S₀ p₀ κ}

/-- the functions of one real form for two structures -/
lemma q_le {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ x v, ‖cv b x v‖ ≤ ρ * ‖cv a x v‖) {x : S₀}
    (hx : x ∉ range p₀) {s t : ℂ} (hst : ∀ v, (s * cv a x v).re = (t * cv b x v).re) :
    ‖s‖ ≤ ρ * ‖t‖ := by
  obtain ⟨v, hv⟩ := cv_surj a hx (conj s)
  have h1 := hst v
  have h2 : (s * cv a x v).re = ‖s‖ * ‖s‖ := by
    rw [hv, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq]
  have h3 : ‖t * cv b x v‖ ≤ ρ * ‖t‖ * ‖s‖ := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (h x v) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [hv, Complex.norm_conj]; ring
  have h4 : ‖s‖ * ‖s‖ ≤ ρ * ‖t‖ * ‖s‖ := by
    rw [← h2, h1]; exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans h3
  rcases eq_or_lt_of_le (norm_nonneg s) with h5 | h5
  · rw [← h5]; positivity
  · exact le_of_mul_le_mul_right h4 h5

lemma q_sub {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ x v, ‖cv b x v - cv a x v‖ ≤ ρ * ‖cv a x v‖) {x : S₀}
    (hx : x ∉ range p₀) {s t : ℂ} (hst : ∀ v, (s * cv a x v).re = (t * cv b x v).re) :
    ‖s - t‖ ≤ ρ * ‖t‖ := by
  obtain ⟨v, hv⟩ := cv_surj a hx (conj (s - t))
  have h1 := hst v
  have h2 : ((s - t) * cv a x v).re = ‖s - t‖ * ‖s - t‖ := by
    rw [hv, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq]
  have h6 : ((s - t) * cv a x v).re = (t * (cv b x v - cv a x v)).re := by
    rw [sub_mul, mul_sub, Complex.sub_re, Complex.sub_re, h1]
  have h3 : ‖t * (cv b x v - cv a x v)‖ ≤ ρ * ‖t‖ * ‖s - t‖ := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (h x v) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [hv, Complex.norm_conj]; ring
  have h4 : ‖s - t‖ * ‖s - t‖ ≤ ρ * ‖t‖ * ‖s - t‖ := by
    rw [← h2, h6]; exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans h3
  rcases eq_or_lt_of_le (norm_nonneg (s - t)) with h5 | h5
  · rw [← h5]; positivity
  · exact le_of_mul_le_mul_right h4 h5

/-- (D) the area measure on the surface of `a` -/
noncomputable def ar (a : TranslationStructure S₀ p₀ κ) : Measure (Cx a) :=
  energyMeas (S₀ := S₀) a a.ω

lemma ar_spec (a : TranslationStructure S₀ p₀ κ) : IsEnergy (om a) (ar a) := energyMeas_spec a a.ω

/-- the comparison of the integrals -/
lemma lint_le {K : ℝ} (hK : 0 ≤ K) (h : ∀ x v, ‖cv b x v‖ ≤ K * ‖cv a x v‖) (f : S₀ → ℝ≥0∞) :
    ∫⁻ x : Cx b, f x ∂(ar b) ≤ ENNReal.ofReal (K ^ 2) * ∫⁻ x : Cx a, f x ∂(ar a) := by
  let _ : MeasurableSpace S₀ := borel S₀
  let μa : Measure S₀ := energyMeas a a.ω
  let μb : Measure S₀ := energyMeas b b.ω
  have h1 : μb ≤ ENNReal.ofReal (K ^ 2) • μa := Measure.le_iff.2 fun V hV =>
    meas_le hK hV fun x _ v => h x v
  have h2 := lintegral_mono' h1 (le_refl f)
  rw [lintegral_smul_measure, smul_eq_mul] at h2
  exact h2

/-- **Stokes and Pythagoras** for a holomorphic form and an exact form -/
lemma pyth_dm {ϑ : OneForm (Cx a)} (hϑ : ∀ x, ϑ.HolomorphicAt x) {G : S₀ → ℂ}
    (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G) (hr : ∀ x, (G x).im = 0) {p : S₀ → ℂ}
    (hp : AEStronglyMeasurable (fun x : Cx a => p x) (ar a))
    (hpf : ∫⁻ x : Cx a, ‖p x‖ₑ ^ 2 ∂(ar a) ≠ ⊤) {s : ℝ} (hs : s ^ 2 = 1)
    (hpG : ∀ x ∉ range p₀, p x = Sat17.rat ϑ (om a) (toC a x) +
      s * Sat17.gr (om a) (fun y : Cx a => (G y).re) (toC a x)) :
    ∫⁻ x : Cx a, ‖p x‖ₑ ^ 2 ∂(ar a) = ∫⁻ x : Cx a, ‖Sat17.rat ϑ (om a) x‖ₑ ^ 2 ∂(ar a) +
      En (ar a) (fun y : Cx a => (G y).re) := by
  have hν := ar_spec a
  have hae : ∀ᵐ x : Cx a ∂(ar a), p x = Sat17.rat ϑ (om a) x +
      s * Sat17.gr (om a) (fun y : Cx a => (G y).re) x := by
    filter_upwards [Sat17.ae_notMem hν (finite_range p₀)] with x hx using hpG x hx
  have lh := memLp_rat hν hϑ
  have lp : MemLp (fun x : Cx a => p x) 2 (ar a) := memLp_of_lint hp hpf
  have lg : MemLp (fun x : Cx a => Sat17.gr (om a) (fun y : Cx a => (G y).re) x) 2 (ar a) := by
    refine ((lp.sub lh).const_mul (s : ℂ)).ae_eq ?_
    filter_upwards [hae] with x hx
    show (s : ℂ) * (p x - Sat17.rat ϑ (om a) x) = _
    rw [hx, add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul, ← sq, hs, Complex.ofReal_one,
      one_mul]
  rw [En, ← pyth lh lg (stokes_dm hν hϑ hG hr lg) hs]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx
  exact congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hx

/-- the real part of a holomorphic form is closed -/
lemma isCl_reF {ϑ : OneForm (Cx a)} (hϑ : ∀ x, ϑ.HolomorphicAt x) : IsCl (reF (foF a ϑ)) :=
  fun x => by
    obtain ⟨f, hf, hfd⟩ := isCl_foF hϑ x
    let R : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
    refine ⟨fun x => R (f x), R.contDiff.contMDiff.contMDiffAt.comp x hf, ?_⟩
    filter_upwards [hfd] with y hy using hy.outer R.hasFDerivAt

lemma reF_real (η : FF S₀) (x : S₀) (v : ℂ) : (reF η x v).im = 0 := Complex.ofReal_im _

/-- (D) the difference of the real parts of two forms -/
noncomputable def dif (a b : TranslationStructure S₀ p₀ κ) (ϑ₀ : OneForm (Cx a))
    (ϑ : OneForm (Cx b)) : FF S₀ := reF (foF b ϑ) + (-1 : ℂ) • reF (foF a ϑ₀)

lemma dif_apply (ϑ₀ : OneForm (Cx a)) (ϑ : OneForm (Cx b)) (x : S₀) (v : ℂ) :
    dif a b ϑ₀ ϑ x v = (((foF b ϑ x v).re - (foF a ϑ₀ x v).re : ℝ) : ℂ) := by
  show (((foF b ϑ x v).re : ℝ) : ℂ) + (-1) * (((foF a ϑ₀ x v).re : ℝ) : ℂ) = _
  push_cast; ring

lemma isCl_dif {ϑ₀ : OneForm (Cx a)} {ϑ : OneForm (Cx b)} (h₀ : ∀ x, ϑ₀.HolomorphicAt x)
    (h : ∀ x, ϑ.HolomorphicAt x) : IsCl (dif a b ϑ₀ ϑ) :=
  (isCl_reF h).add ((isCl_reF h₀).smul _)

lemma fP_dif {ϑ₀ : OneForm (Cx a)} {ϑ : OneForm (Cx b)} (h₀ : ∀ x, ϑ₀.HolomorphicAt x)
    (h : ∀ x, ϑ.HolomorphicAt x) {δ : ℝ → S₀} (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) :
    (fP (dif a b ϑ₀ ϑ) δ).re = (formPeriod b ϑ δ).re - (formPeriod a ϑ₀ δ).re := by
  have e : ∀ {c : TranslationStructure S₀ p₀ κ} {θ : OneForm (Cx c)}, (∀ x, θ.HolomorphicAt x) →
      fP (reF (foF c θ)) δ = ((formPeriod c θ δ).re : ℂ) := fun {c θ} hθ =>
    (Complex.ofRealCLM.comp Complex.reCLM).intervalIntegral_comp_comm
      (((isCl_foF hθ).continuous_fv hδ).intervalIntegrable _ _)
  rw [dif, fP_add (isCl_reF h) ((isCl_reF h₀).smul _) hδ, fP_smul, e h, e h₀]
  simp [sub_eq_add_neg]

/-- **the energy of the difference**: with `|b - a| ≤ ρ |a|`, `ρ ≤ 1/2`, and `Re ϑ - Re ϑ₀` exact -/
theorem energy_dif {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ2 : ρ ≤ 1 / 2)
    (h : ∀ x v, ‖cv b x v - cv a x v‖ ≤ ρ * ‖cv a x v‖) {ϑ₀ : OneForm (Cx a)} {ϑ : OneForm (Cx b)}
    (h₀ : ∀ x, ϑ₀.HolomorphicAt x) (h₁ : ∀ x, ϑ.HolomorphicAt x) {G : S₀ → ℂ}
    (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G) (hr : ∀ x, (G x).im = 0) (hGd : dif a b ϑ₀ ϑ = dm G) :
    ∃ q₁ q₂ : S₀ → ℂ, IsQ a (dif a b ϑ₀ ϑ) q₁ ∧
      IsQ a (dif a b ((-Complex.I) • ϑ₀) ((-Complex.I) • ϑ)) q₂ ∧
      ∫⁻ x : Cx a, ‖q₁ x‖ₑ ^ 2 ∂(ar a) ≤ (2 * ENNReal.ofReal ((1 + 2 * ρ) ^ 8 - 1) +
        2 * ENNReal.ofReal ((2 * ρ) ^ 2 * (1 + 2 * ρ) ^ 6)) *
          ∫⁻ x : Cx a, ‖Sat17.rat ϑ₀ (om a) x‖ₑ ^ 2 ∂(ar a) ∧
      ∫⁻ x : Cx a, ‖q₂ x‖ₑ ^ 2 ∂(ar a) ≤ (2 * ENNReal.ofReal ((1 + 2 * ρ) ^ 8 - 1) +
        2 * ENNReal.ofReal ((2 * ρ) ^ 2 * (1 + 2 * ρ) ^ 6)) *
          ∫⁻ x : Cx a, ‖Sat17.rat ϑ₀ (om a) x‖ₑ ^ 2 ∂(ar a) := by
  set K : ℝ := 1 + 2 * ρ with hK
  have hK0 : 0 ≤ K := by positivity
  have hK1 : 1 ≤ K := by linarith
  have k1 : ∀ x v, ‖cv b x v‖ ≤ K * ‖cv a x v‖ := fun x v => by
    have h1 := norm_le_norm_add_norm_sub' (cv b x v) (cv a x v)
    have h2 := h x v
    have h3 := norm_nonneg (cv a x v)
    nlinarith
  have k2 : ∀ x v, ‖cv a x v‖ ≤ K * ‖cv b x v‖ := fun x v => by
    have h1 : ‖cv a x v‖ ≤ ‖cv b x v‖ + ρ * ‖cv a x v‖ := by
      have := norm_le_norm_add_norm_sub' (cv a x v) (cv b x v)
      rw [norm_sub_rev] at this
      exact this.trans (add_le_add le_rfl (h x v))
    have h3 := norm_nonneg (cv a x v)
    have h4 := norm_nonneg (cv b x v)
    have h5 : (1 - ρ) * ‖cv a x v‖ ≤ ‖cv b x v‖ := by linarith
    have h6 : 1 ≤ K * (1 - ρ) := by rw [hK]; nlinarith
    calc ‖cv a x v‖ ≤ K * (1 - ρ) * ‖cv a x v‖ := le_mul_of_one_le_left h3 h6
      _ = K * ((1 - ρ) * ‖cv a x v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hK0
  have hI : ∀ {c : TranslationStructure S₀ p₀ κ} {θ : OneForm (Cx c)}, (∀ x, θ.HolomorphicAt x) →
      ∀ x, ((-Complex.I) • θ : OneForm (Cx c)).HolomorphicAt x := fun hθ x => (hθ x).const_smul _
  have hratI : ∀ {c : TranslationStructure S₀ p₀ κ} (θ : OneForm (Cx c)) (x : Cx c),
      Sat17.rat ((-Complex.I) • θ) (om c) x = -Complex.I * Sat17.rat θ (om c) x := fun θ x => by
    unfold Sat17.rat; rw [OneForm.coeff_const_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  -- the functions
  obtain ⟨p, hp⟩ := exists_q a (reF_real (foF b ϑ))
  obtain ⟨p₂, hp₂⟩ := exists_q a (reF_real (foF b ((-Complex.I) • ϑ)))
  obtain ⟨p', hp'⟩ := exists_q b (reF_real (foF a ϑ₀))
  let h0 : S₀ → ℂ := fun x => Sat17.rat ϑ₀ (om a) (toC a x)
  let h1 : S₀ → ℂ := fun x => Sat17.rat ϑ (om b) (toC b x)
  let ga : S₀ → ℂ := fun x => Sat17.gr (om a) (fun y : Cx a => (G y).re) (toC a x)
  let gb : S₀ → ℂ := fun x => Sat17.gr (om b) (fun y : Cx b => (G y).re) (toC b x)
  have rel1 : ∀ x ∉ range p₀, ∀ v, (p x * cv a x v).re = (h1 x * cv b x v).re := fun x hx v => by
    have := (hp x hx v).symm.trans (isQ_re ϑ x hx v)
    exact_mod_cast this
  have rel2 : ∀ x ∉ range p₀, ∀ v, (p₂ x * cv a x v).re = (-Complex.I * h1 x * cv b x v).re :=
    fun x hx v => by
      have h2 : (((p₂ x * cv a x v).re : ℝ) : ℂ) =
          (((Sat17.rat ((-Complex.I) • ϑ) (om b) (toC b x) * cv b x v).re : ℝ) : ℂ) :=
        (hp₂ x hx v).symm.trans (isQ_re ((-Complex.I) • ϑ) x hx v)
      rw [hratI] at h2
      exact_mod_cast h2
  have rel3 : ∀ x ∉ range p₀, ∀ v, (p' x * cv b x v).re = (h0 x * cv a x v).re := fun x hx v => by
    have := (hp' x hx v).symm.trans (isQ_re ϑ₀ x hx v)
    exact_mod_cast this
  have hqa : IsQ a (dif a b ϑ₀ ϑ) ga := by rw [hGd]; exact isQ_dm hG hr
  have hqb : IsQ b (dif a b ϑ₀ ϑ) gb := by rw [hGd]; exact isQ_dm hG hr
  have epa : ∀ x ∉ range p₀, p x = h0 x + ((1 : ℝ) : ℂ) * ga x := fun x hx => by
    refine hp.unique_at hx fun v => ?_
    have e1 := hqa x hx v
    have e2 := isQ_re ϑ₀ x hx v
    rw [Complex.ofReal_one, one_mul, add_mul, Complex.add_re, Complex.ofReal_add, ← e1, ← e2]
    show _ = _ + (reF (foF b ϑ) x v + (-1) * reF (foF a ϑ₀) x v)
    ring
  have epb : ∀ x ∉ range p₀, p' x = h1 x + ((-1 : ℝ) : ℂ) * gb x := fun x hx => by
    refine hp'.unique_at hx fun v => ?_
    have e1 := hqb x hx v
    have e2 := isQ_re ϑ x hx v
    have e3 : ((-1 : ℝ) : ℂ) = -1 := by simp
    rw [e3, neg_one_mul, add_mul, neg_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_add,
      Complex.ofReal_neg, ← e1, ← e2]
    show _ = _ + -(reF (foF b ϑ) x v + (-1) * reF (foF a ϑ₀) x v)
    ring
  -- the energies
  set E0 := ∫⁻ x : Cx a, ‖h0 x‖ₑ ^ 2 ∂(ar a) with hE0
  set E1 := ∫⁻ x : Cx b, ‖h1 x‖ₑ ^ 2 ∂(ar b) with hE1
  have hE0f : E0 ≠ ⊤ := by
    rw [hE0, show (∫⁻ x : Cx a, ‖h0 x‖ₑ ^ 2 ∂(ar a)) = _ from lint_sq (memLp_rat (ar_spec a) h₀)]
    exact ENNReal.ofReal_ne_top
  have hE1f : E1 ≠ ⊤ := by
    rw [hE1, show (∫⁻ x : Cx b, ‖h1 x‖ₑ ^ 2 ∂(ar b)) = _ from lint_sq (memLp_rat (ar_spec b) h₁)]
    exact ENNReal.ofReal_ne_top
  have hofK : ∀ n : ℕ, ENNReal.ofReal (K ^ n) = ENNReal.ofReal K ^ n := fun n =>
    ENNReal.ofReal_pow hK0 n
  have cmp : ∀ {c d : TranslationStructure S₀ p₀ κ} (_ : ∀ x v, ‖cv c x v‖ ≤ K * ‖cv d x v‖)
      (_ : ∀ x v, ‖cv d x v‖ ≤ K * ‖cv c x v‖) {s t : S₀ → ℂ}
      (_ : ∀ x ∉ range p₀, ∀ v, (s x * cv c x v).re = (t x * cv d x v).re),
      ∫⁻ x : Cx c, ‖s x‖ₑ ^ 2 ∂(ar c) ≤ ENNReal.ofReal K ^ 4 * ∫⁻ x : Cx d, ‖t x‖ₑ ^ 2 ∂(ar d) := by
    intro c d hcd hdc s t hst
    have e1 : ∫⁻ x : Cx c, ‖s x‖ₑ ^ 2 ∂(ar c) ≤
        ∫⁻ x : Cx c, ENNReal.ofReal K ^ 2 * ‖t x‖ₑ ^ 2 ∂(ar c) := by
      refine lintegral_mono_ae ?_
      filter_upwards [Sat17.ae_notMem (ar_spec c) (finite_range p₀)] with x hx
      rw [← mul_pow]
      refine pow_le_pow_left₀ zero_le ?_ 2
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hK0]
      exact ENNReal.ofReal_le_ofReal (q_le hK0 hdc hx (hst x hx))
    refine e1.trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    have e2 := lint_le (a := d) (b := c) hK0 hcd fun x => ‖t x‖ₑ ^ 2
    rw [hofK] at e2
    refine (mul_le_mul_right e2 _).trans (le_of_eq ?_)
    ring
  have c1 : ∫⁻ x : Cx a, ‖p x‖ₑ ^ 2 ∂(ar a) ≤ ENNReal.ofReal K ^ 4 * E1 := cmp k2 k1 rel1
  have c2 : ∫⁻ x : Cx b, ‖p' x‖ₑ ^ 2 ∂(ar b) ≤ ENNReal.ofReal K ^ 4 * E0 := cmp k1 k2 rel3
  have hKt : ∀ n : ℕ, ENNReal.ofReal K ^ n ≠ ⊤ := fun n => ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have y1 := pyth_dm h₀ hG hr
    (meas_off (ar_spec a) (hp.continuousOn (isCl_reF h₁) (reF_real _)))
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (hKt 4) hE1f) c1) (s := 1) (by norm_num) epa
  have y2 := pyth_dm h₁ hG hr
    (meas_off (ar_spec b) (hp'.continuousOn (isCl_reF h₀) (reF_real _)))
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (hKt 4) hE0f) c2) (s := -1) (by norm_num) epb
  set Ga := En (ar a) (fun y : Cx a => (G y).re) with hGa
  have c3 : E1 ≤ ENNReal.ofReal K ^ 4 * E0 := by
    refine le_trans ?_ c2
    rw [y2]; exact le_self_add
  have c4 : Ga ≤ ENNReal.ofReal (K ^ 8 - 1) * E0 := by
    have e1 : E0 + Ga ≤ E0 + ENNReal.ofReal (K ^ 8 - 1) * E0 := by
      have e2 : E0 + Ga ≤ ENNReal.ofReal K ^ 4 * (ENNReal.ofReal K ^ 4 * E0) :=
        (y1.symm.le.trans c1).trans (mul_le_mul_right c3 _)
      refine e2.trans (le_of_eq ?_)
      have e3 : ENNReal.ofReal K ^ 8 = 1 + ENNReal.ofReal (K ^ 8 - 1) := by
        rw [← hofK, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
          (sub_nonneg.2 (one_le_pow₀ hK1))]
        congr 1; ring
      calc _ = ENNReal.ofReal K ^ 8 * E0 := by ring
        _ = _ := by rw [e3]; ring
    exact (ENNReal.add_le_add_iff_left hE0f).1 e1
  refine ⟨ga, fun x => p₂ x + Complex.I * h0 x, hqa, fun x hx v => ?_, ?_, ?_⟩
  · have e2 : reF (foF a ((-Complex.I) • ϑ₀)) x v =
        (((Sat17.rat ((-Complex.I) • ϑ₀) (om a) (toC a x) * cv a x v).re : ℝ) : ℂ) :=
      isQ_re ((-Complex.I) • ϑ₀) x hx v
    rw [hratI] at e2
    have e3 := hp₂ x hx v
    show reF (foF b ((-Complex.I) • ϑ)) x v + (-1) * reF (foF a ((-Complex.I) • ϑ₀)) x v = _
    rw [e2, e3, add_mul, Complex.add_re, Complex.ofReal_add]
    have e4 : (-Complex.I * Sat17.rat ϑ₀ (om a) (toC a x) * cv a x v).re =
        -(Complex.I * h0 x * cv a x v).re := by
      rw [← Complex.neg_re]; congr 1; simp only [h0]; ring
    rw [e4]; push_cast; ring
  · show Ga ≤ _
    refine c4.trans ?_
    rw [add_mul]
    refine le_trans ?_ le_self_add
    rw [mul_assoc, two_mul]
    exact le_self_add
  · have e1 : ∫⁻ x : Cx a, ‖p₂ x + Complex.I * h0 x‖ₑ ^ 2 ∂(ar a) ≤ ∫⁻ x : Cx a,
        (2 * ENNReal.ofReal ((2 * ρ) ^ 2) * ‖h1 x‖ₑ ^ 2 + 2 * ‖ga x‖ₑ ^ 2) ∂(ar a) := by
      refine lintegral_mono_ae ?_
      filter_upwards [Sat17.ae_notMem (ar_spec a) (finite_range p₀)] with x hx
      have d1 := q_sub hρ h hx (rel1 x hx)
      have d2 := q_sub hρ h hx (rel2 x hx)
      have d3 : p₂ x + Complex.I * h0 x = ((p₂ x - -Complex.I * h1 x) +
          Complex.I * (p x - h1 x)) + -Complex.I * ga x := by
        have := epa x hx
        rw [Complex.ofReal_one, one_mul] at this
        rw [this]; ring
      have d4 : ‖(p₂ x - -Complex.I * h1 x) + Complex.I * (p x - h1 x)‖ ≤ 2 * ρ * ‖h1 x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at d2
        rw [norm_mul, Complex.norm_I, one_mul]
        linarith
      have d5 : ‖p₂ x + Complex.I * h0 x‖ₑ ≤ ENNReal.ofReal (2 * ρ) * ‖h1 x‖ₑ + ‖ga x‖ₑ := by
        rw [d3]
        refine (eNorm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
        · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal d4
        · rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_neg, Complex.norm_I, one_mul]
      refine ((pow_le_pow_left₀ zero_le d5 2).trans (sq_add_le _ _)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_pow (by positivity)]; ring
    refine e1.trans ?_
    have hm : AEMeasurable (fun x : Cx a => 2 * ‖ga x‖ₑ ^ 2) (ar a) :=
      ((meas_off (ar_spec a) (hqa.continuousOn (isCl_dif h₀ h₁) (fun x v => by
        rw [dif_apply]; exact Complex.ofReal_im _))).eNorm.pow_const 2).const_mul 2
    rw [lintegral_add_right' _ hm, lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp)
      ENNReal.ofReal_ne_top), lintegral_const_mul' _ _ (by simp)]
    have e2 := lint_le (a := b) (b := a) hK0 k2 fun x => ‖h1 x‖ₑ ^ 2
    rw [hofK] at e2
    have e3 : ∫⁻ x : Cx a, ‖h1 x‖ₑ ^ 2 ∂(ar a) ≤ ENNReal.ofReal K ^ 6 * E0 :=
      (e2.trans (mul_le_mul_right c3 _)).trans (le_of_eq (by ring))
    calc 2 * ENNReal.ofReal ((2 * ρ) ^ 2) * ∫⁻ x : Cx a, ‖h1 x‖ₑ ^ 2 ∂(ar a) +
          2 * ∫⁻ x : Cx a, ‖ga x‖ₑ ^ 2 ∂(ar a)
        ≤ 2 * ENNReal.ofReal ((2 * ρ) ^ 2) * (ENNReal.ofReal K ^ 6 * E0) +
          2 * (ENNReal.ofReal (K ^ 8 - 1) * E0) :=
          add_le_add (mul_le_mul_right e3 _) (mul_le_mul_right c4 _)
      _ = _ := by
        change _ = _ * E0
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * ρ) ^ 2), hofK]
        generalize ENNReal.ofReal ((2 * ρ) ^ 2) = t₁
        generalize ENNReal.ofReal (K ^ 8 - 1) = t₂
        ring

end Surface

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- **continuity of the harmonic representatives** in the family `B v` (tex 812, 1647–1649) -/
theorem cont_fam {y : X} (C : PCh 𝔐 y) {θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀} (hθ : Dual C θ)
    {Ω : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ᶠ z in 𝓝 y, A z = Ω (C.e z).1 (C.e z).2)
    (hrad : ∀ v, (∀ u, Ω u v = 0) → ∃ f, kpV C f = v) {a : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (hf : IsAffineHomeo (C.β y) a 1 (Homeomorph.refl 𝔐.S₀)) {ϑ₀ : OneForm (Cx a)}
    (h₀ : ∀ x, ϑ₀.HolomorphicAt x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : Fin (abelianPeriodDim g m) → ℂ, ‖v‖ < δ →
      ∀ b : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ, cv b = cv a + lin θ v →
      ∀ ϑ : OneForm (Cx b), (∀ x, ϑ.HolomorphicAt x) →
      (∃ f, ∀ k, (formPeriod b ϑ (C.γ k)).re - (formPeriod a ϑ₀ (C.γ k)).re = kpV C f k) →
      ∀ k, |(formPeriod b ϑ (C.γ k)).re - (formPeriod a ϑ₀ (C.γ k)).re| ≤ ε ∧
        |(formPeriod b ϑ (C.γ k)).im - (formPeriod a ϑ₀ (C.γ k)).im| ≤ ε := by
  -- the disks about the zeros
  have hdisk : ∀ i, ∃ R > 0, ball (chartAt ℂ (toC a (𝔐.p₀ i)) (toC a (𝔐.p₀ i))) R ⊆
      (chartAt ℂ (toC a (𝔐.p₀ i))).target ∧
      ∀ u ∈ ball (chartAt ℂ (toC a (𝔐.p₀ i)) (toC a (𝔐.p₀ i))) R,
        ∀ᶠ y in 𝓝 (Zs a (chartAt ℂ (toC a (𝔐.p₀ i))) u), ∀ k, θ k y = 0 := fun i => by
    set z : OpenPartialHomeomorph (Cx a) ℂ := chartAt ℂ (toC a (𝔐.p₀ i))
    have hz : z ∈ atlas ℂ (Cx a) := chart_mem_atlas ℂ _
    have hs : toC a (𝔐.p₀ i) ∈ z.source := mem_chart_source ℂ _
    have ht := z.map_source hs
    have h1 : ∀ᶠ y in 𝓝 (𝔐.p₀ i), ∀ k, θ k y = 0 :=
      Filter.eventually_all.2 fun k => (hθ.mem k).2 i
    have h2 : Tendsto (Zs a z) (𝓝 (z (toC a (𝔐.p₀ i)))) (𝓝 (𝔐.p₀ i)) := by
      have h3 := (contMDiffAt_Zs hz ht).continuousAt.tendsto
      rwa [show Zs a z (z (toC a (𝔐.p₀ i))) = 𝔐.p₀ i from Zs_Z hs] at h3
    obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((z.open_target.eventually_mem ht).and (h2.eventually h1.eventually_nhds))
    exact ⟨R, hR, fun u hu => (hb u hu).1, fun u hu => (hb u hu).2⟩
  choose R hR hRt hRθ using hdisk
  obtain ⟨δ₁, hδ₁, hps⟩ := per_small C hf hθ hA hrad (ar_spec a) hR hRt
    (fun i u hu => (hRθ i u hu).self_of_nhds) hε
  -- the bound of the change
  choose Kk hKk bKk using fun k => exists_bound a (hθ.mem k)
  set Kθ : ℝ := ∑ k, Kk k with hKθ
  have hKθ0 : 0 ≤ Kθ := Finset.sum_nonneg fun k _ => hKk k
  have hlin : ∀ (v : Fin (abelianPeriodDim g m) → ℂ) x w,
      ‖lin θ v x w‖ ≤ ‖v‖ * Kθ * ‖cv a x w‖ := fun v x w => by
    rw [Sec13.lin_apply, hKθ, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (norm_le_pi_norm v k) (bKk k x w) (norm_nonneg _) (norm_nonneg _)
  -- the energy bound tends to zero
  set E0 := ∫⁻ x : Cx a, ‖Sat17.rat ϑ₀ (om a) x‖ₑ ^ 2 ∂(ar a) with hE0
  have hE0f : E0 ≠ ⊤ := by
    rw [hE0, lint_sq (memLp_rat (ar_spec a) h₀)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨ρ₀, hρ₀, hρ₀2, hρE⟩ : ∃ ρ₀ > 0, ρ₀ ≤ 1 / 2 ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ < ρ₀ →
      (2 * ENNReal.ofReal ((1 + 2 * ρ) ^ 8 - 1) +
        2 * ENNReal.ofReal ((2 * ρ) ^ 2 * (1 + 2 * ρ) ^ 6)) * E0 ≤ δ₁ := by
    have h1 : Tendsto (fun ρ : ℝ => (2 * ENNReal.ofReal ((1 + 2 * ρ) ^ 8 - 1) +
        2 * ENNReal.ofReal ((2 * ρ) ^ 2 * (1 + 2 * ρ) ^ 6)) * E0) (𝓝 0) (𝓝 0) := by
      have c1 : Continuous fun ρ : ℝ => (1 + 2 * ρ) ^ 8 - 1 := by fun_prop
      have c2 : Continuous fun ρ : ℝ => (2 * ρ) ^ 2 * (1 + 2 * ρ) ^ 6 := by fun_prop
      have h2 := ENNReal.Tendsto.mul_const (b := E0) ((ENNReal.Tendsto.const_mul (a := 2)
        (ENNReal.tendsto_ofReal (c1.tendsto 0)) (Or.inr (by simp))).add
        (ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_ofReal (c2.tendsto 0))
          (Or.inr (by simp)))) (Or.inr hE0f)
      simpa using h2
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
      (h1.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hδ₁)))
    refine ⟨min r (1 / 2), by positivity, min_le_right _ _, fun ρ h2 h3 => hr' ρ ?_⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg h2]
    exact h3.trans_le (min_le_left _ _)
  refine ⟨ρ₀ / (Kθ + 1), by positivity, fun v hv b hb ϑ hϑ hfk k => ?_⟩
  obtain ⟨f, hfk⟩ := hfk
  set ρ := ‖v‖ * Kθ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < ρ₀ := by
    rw [lt_div_iff₀ (by positivity)] at hv
    have := norm_nonneg v
    calc ρ ≤ ‖v‖ * (Kθ + 1) := mul_le_mul_of_nonneg_left (by linarith) this
      _ < _ := hv
  have hcl := isCl_dif (a := a) (b := b) h₀ hϑ
  have rl : ∀ (θ₀ : OneForm (Cx a)) (θ₁ : OneForm (Cx b)) x v, (dif a b θ₀ θ₁ x v).im = 0 :=
    fun _ _ x v => by rw [dif_apply]; exact Complex.ofReal_im _
  obtain ⟨G, hG, rG, -, hGd⟩ := exact_of_per C hcl (rl _ _) (f := f) fun k => by
    rw [fP_dif h₀ hϑ (C.adm k).1, hfk]
  have h₀' : ∀ x, ((-Complex.I) • ϑ₀ : OneForm (Cx a)).HolomorphicAt x := fun x =>
    (h₀ x).const_smul _
  have hϑ' : ∀ x, ((-Complex.I) • ϑ : OneForm (Cx b)).HolomorphicAt x := fun x =>
    (hϑ x).const_smul _
  obtain ⟨q₁, q₂, hq₁, hq₂, e₁, e₂⟩ := energy_dif hρ0 (hρ1.le.trans hρ₀2) (fun x w => by
    rw [hb]
    show ‖cv a x w + lin θ v x w - cv a x w‖ ≤ _
    rw [add_sub_cancel_left]; exact hlin v x w) h₀ hϑ hG rG hGd
  -- near the zeros
  have hnear : ∀ {θ₀ : OneForm (Cx a)} {θ₁ : OneForm (Cx b)}, (∀ x, θ₀.HolomorphicAt x) →
      (∀ x, θ₁.HolomorphicAt x) → ∀ i, ∃ k : ℂ → ℂ, DifferentiableOn ℂ k
          (ball (chartAt ℂ (toC a (𝔐.p₀ i)) (toC a (𝔐.p₀ i))) (R i)) ∧
        ∀ u ∈ ball (chartAt ℂ (toC a (𝔐.p₀ i)) (toC a (𝔐.p₀ i))) (R i), ∀ w,
          (dif a b θ₀ θ₁ (Zs a (chartAt ℂ (toC a (𝔐.p₀ i))) u) w).re =
            (k u * dm (Z a (chartAt ℂ (toC a (𝔐.p₀ i))))
              (Zs a (chartAt ℂ (toC a (𝔐.p₀ i))) u) w).re := fun {θ₀ θ₁} g₀ g₁ i => by
    obtain ⟨k₁, hk₁, hk₁'⟩ := holo_near (a := a) (b := b) g₁ (chart_mem_atlas ℂ (toC a (𝔐.p₀ i)))
      (hRt i) fun u hu => by
        filter_upwards [hRθ i u hu] with y hy
        rw [hb]
        refine ContinuousLinearMap.ext fun w => ?_
        show cv a y w + lin θ v y w = cv a y w
        rw [Sec13.lin_apply, Finset.sum_eq_zero fun k _ => by rw [hy k]; simp, add_zero]
    obtain ⟨k₀, hk₀, hk₀'⟩ := holo_near (a := a) (b := a) g₀ (chart_mem_atlas ℂ (toC a (𝔐.p₀ i)))
      (hRt i) fun u hu => Eventually.of_forall fun y => rfl
    refine ⟨fun u => k₁ u - k₀ u, hk₁.sub hk₀, fun u hu w => ?_⟩
    rw [dif_apply, Complex.ofReal_re, hk₁' u hu, hk₀' u hu, sub_mul, Complex.sub_re]
  have r1 := hps _ hcl (rl _ _) (hnear h₀ hϑ) q₁ hq₁ (e₁.trans (hρE ρ hρ0 hρ1)) k
  have r2 := hps _ (isCl_dif h₀' hϑ') (rl _ _) (hnear h₀' hϑ') q₂ hq₂
    (e₂.trans (hρE ρ hρ0 hρ1)) k
  rw [fP_dif h₀ hϑ (C.adm k).1] at r1
  rw [fP_dif h₀' hϑ' (C.adm k).1] at r2
  have hI : ∀ {c : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} (η : OneForm (Cx c)) δ,
      (formPeriod c ((-Complex.I) • η) δ).re = (formPeriod c η δ).im := fun {c} η δ => by
    have : formPeriod c ((-Complex.I) • η) δ = (-Complex.I) * formPeriod c η δ :=
      fP_smul (-Complex.I) (foF c η) δ
    rw [this]; simp
  rw [hI, hI] at r2
  exact ⟨r1, r2⟩

end Sat19Com
end RationalBilliards
