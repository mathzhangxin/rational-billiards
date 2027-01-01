/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# The chart at a cone point

* `exists_chart_of_injOn`: a continuous injective map of a closed disc to a Hausdorff space, with
  the image of the open disc open, is the inverse of a chart;
* `exists_chart_of_fan`: if a neighbourhood of a point is swept once by the polar coordinates
  `(r, θ)`, `0 ≤ r < ρ`, `a ≤ θ ≤ a + 2 π n` (a cone of angle `2 π n`), then it has a chart `z` with
  `z ^ n = r e ^ {i θ}`.
-/

open Set Filter Topology Metric

namespace RationalBilliards
namespace Sat18

/-- the inverse of a continuous injective map of a closed disc is a chart, if the image of the open
disc is open -/
theorem exists_chart_of_injOn {S : Type*} [TopologicalSpace S] [T2Space S] {G : ℂ → S} {R : ℝ}
    (hG : ContinuousOn G (closedBall 0 R)) (hinj : InjOn G (closedBall 0 R))
    (ho : IsOpen (G '' ball 0 R)) : ∃ e : OpenPartialHomeomorph S ℂ, e.source = G '' ball 0 R ∧
      e.target = ball 0 R ∧ ∀ z ∈ ball (0 : ℂ) R, e (G z) = z ∧ e.symm z = G z := by
  have hsub : ball (0 : ℂ) R ⊆ closedBall 0 R := ball_subset_closedBall
  have hi : InjOn G (ball 0 R) := hinj.mono hsub
  have key : ∀ U ⊆ ball (0 : ℂ) R, IsOpen U → IsOpen (G '' U) := by
    intro U hU hUo
    have h1 : G '' U = G '' ball 0 R ∩ (G '' (closedBall 0 R \ U))ᶜ := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨z, hU hz, rfl⟩, ?_⟩
        rintro ⟨w, ⟨hw, hwU⟩, h⟩
        exact hwU (hinj hw (hsub (hU hz)) h ▸ hz)
      · rintro ⟨⟨z, hz, rfl⟩, h⟩
        refine ⟨z, ?_, rfl⟩
        by_contra hzU
        exact h ⟨z, ⟨hsub hz, hzU⟩, rfl⟩
    rw [h1]
    refine ho.inter (IsCompact.isClosed ?_).isOpen_compl
    exact ((isCompact_closedBall 0 R).diff hUo).image_of_continuousOn (hG.mono sdiff_subset)
  let E : PartialEquiv ℂ S := hi.toPartialEquiv G (ball 0 R)
  have hopen : IsOpenMap (E.source.domRestrict E) := by
    intro V hV
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    have : (E.source.domRestrict E) '' (Subtype.val ⁻¹' W) = G '' (ball 0 R ∩ W) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz⟩, hzW, rfl⟩; exact ⟨z, ⟨hz, hzW⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hzW⟩, rfl⟩; exact ⟨⟨z, hz⟩, hzW, rfl⟩
    rw [this]
    exact key _ inter_subset_left (isOpen_ball.inter hW)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict E (hG.mono hsub) hopen isOpen_ball
  refine ⟨e.symm, rfl, rfl, fun z hz => ⟨e.left_inv hz, rfl⟩⟩

/-- **the chart at a cone point** -/
theorem exists_chart_of_fan {S : Type*} [TopologicalSpace S] [T2Space S] {T : ℝ × ℝ → S}
    {ρ a : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : n ≠ 0)
    (hT : ContinuousOn T (Icc 0 ρ ×ˢ Icc a (a + 2 * Real.pi * n)))
    (h0 : ∀ θ ∈ Icc a (a + 2 * Real.pi * n), T (0, θ) = T (0, a))
    (hper : ∀ r ∈ Icc 0 ρ, T (r, a + 2 * Real.pi * n) = T (r, a))
    (hinj : ∀ r ∈ Icc 0 ρ, ∀ r' ∈ Icc 0 ρ, ∀ θ ∈ Ico a (a + 2 * Real.pi * n),
      ∀ θ' ∈ Ico a (a + 2 * Real.pi * n), T (r, θ) = T (r', θ') → r = r' ∧ (r = 0 ∨ θ = θ'))
    (ho : IsOpen (T '' (Ico 0 ρ ×ˢ Icc a (a + 2 * Real.pi * n)))) :
    ∃ e : OpenPartialHomeomorph S ℂ, e.source = T '' (Ico 0 ρ ×ˢ Icc a (a + 2 * Real.pi * n)) ∧
      e (T (0, a)) = 0 ∧ ∀ r ∈ Ico 0 ρ, ∀ θ ∈ Icc a (a + 2 * Real.pi * n),
        e (T (r, θ)) ^ n = r * Complex.exp (θ * Complex.I) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hπ := Real.pi_pos
  have hL : 0 < 2 * Real.pi * n := by positivity
  set b := a + 2 * Real.pi * n with hb
  have hab : a < b := by linarith
  -- the polar coordinates of the disc
  let q : ℝ × ℝ → ℂ := fun p => ((p.1 ^ (n : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp
      ((p.2 / n : ℝ) * Complex.I)
  let R := ρ ^ (n : ℝ)⁻¹
  have hR : 0 < R := Real.rpow_pos_of_pos hρ _
  have hinv : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 hn0
  have hqn : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ‖q p‖ = p.1 ^ (n : ℝ)⁻¹ := fun p hp => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hp _)]
  have hqc : Continuous q := by
    refine (Complex.continuous_ofReal.comp ?_).mul (by fun_prop)
    exact continuous_fst.rpow_const fun _ => Or.inr hinv.le
  -- the inverse
  let th : ℂ → ℝ := fun z => n * toIcoMod Real.two_pi_pos (a / n) (Complex.arg z)
  have hth : ∀ z, th z ∈ Ico a b := fun z => by
    have h := toIcoMod_mem_Ico Real.two_pi_pos (a / n) (Complex.arg z)
    have e1 : (n : ℝ) * (a / n) = a := by field_simp
    refine ⟨?_, ?_⟩
    · calc a = n * (a / n) := e1.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h.1 hn0.le
    · calc th z < n * (a / n + 2 * Real.pi) := mul_lt_mul_of_pos_left h.2 hn0
        _ = b := by rw [mul_add, e1, hb]; ring
  have hexp : ∀ z, Complex.exp ((th z / n : ℝ) * Complex.I) = Complex.exp
      (Complex.arg z * Complex.I) :=
    fun z => by
    have e1 : th z / n = Complex.arg z - toIcoDiv Real.two_pi_pos (a / n) (Complex.arg z) *
        (2 * Real.pi) := by
      have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (a / n) (Complex.arg z)
      rw [zsmul_eq_mul] at this
      simp only [th]; field_simp; linarith
    rw [e1, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-toIcoDiv Real.two_pi_pos (a / n) (Complex.arg z), by push_cast; ring⟩
  have hpow : ∀ r : ℝ, 0 ≤ r → (r ^ n) ^ (n : ℝ)⁻¹ = r :=
      fun r hr => Real.pow_rpow_inv_natCast hr hn
  have hq_th : ∀ z, q (‖z‖ ^ n, th z) = z := fun z => by
    simp only [q]
    rw [hpow _ (norm_nonneg z), hexp, Complex.norm_mul_exp_arg_mul_I]
  let G : ℂ → S := fun z => T (‖z‖ ^ n, th z)
  have hle : ∀ z ∈ closedBall (0 : ℂ) R, ‖z‖ ^ n ∈ Icc 0 ρ := fun z hz => by
    refine ⟨by positivity, ?_⟩
    rw [mem_closedBall_zero_iff] at hz
    calc ‖z‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg z) hz n
      _ = ρ := Real.rpow_inv_natCast_pow hρ.le hn
  have hlt : ∀ z ∈ ball (0 : ℂ) R, ‖z‖ ^ n ∈ Ico 0 ρ := fun z hz => by
    refine ⟨by positivity, ?_⟩
    rw [mem_ball_zero_iff] at hz
    calc ‖z‖ ^ n < R ^ n := pow_lt_pow_left₀ hz (norm_nonneg z) hn
      _ = ρ := Real.rpow_inv_natCast_pow hρ.le hn
  -- `G` is `T` in polar coordinates
  have hGq : ∀ r ∈ Icc 0 ρ, ∀ θ ∈ Icc a b, G (q (r, θ)) = T (r, θ) := by
    intro r hr θ hθ
    have e1 : ‖q (r, θ)‖ ^ n = r := by
      rw [hqn _ hr.1]; exact Real.rpow_inv_natCast_pow hr.1 hn
    simp only [G, e1]
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, h0 _ (Ico_subset_Icc_self (hth _)), h0 _ hθ]
    have e2 := hq_th (q (r, θ))
    rw [e1] at e2
    simp only [q] at e2
    have h2 : ((r ^ (n : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos h _).ne'
    have e3 := mul_left_cancel₀ h2 e2
    rw [Complex.exp_eq_exp_iff_exists_int] at e3
    obtain ⟨k, hk⟩ := e3
    set t := th (q (r, θ)) with ht
    have hk' : t = θ + k * (2 * Real.pi * n) := by
      have h3 : ((t / n : ℝ) : ℂ) = ((θ / n + k * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [hk]; push_cast; ring
      have h4 := Complex.ofReal_injective h3
      field_simp at h4; linarith
    have ht1 : t ∈ Ico a b := hth _
    rcases hθ.2.eq_or_lt with h5 | h5
    · have : t = a := by
        have h6 : (k : ℝ) = -1 := by
          have a1 : (k : ℝ) < 0 := by
            by_contra hc
            have := mul_nonneg (not_lt.1 hc) hL.le
            linarith [ht1.2]
          have a2 : (-2 : ℝ) < k := by
            by_contra hc
            have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hL.le
            linarith [ht1.1]
          have a3 : k < 0 := by exact_mod_cast a1
          have a4 : -2 < k := by exact_mod_cast a2
          have : k = -1 := by omega
          rw [this]; norm_num
        rw [hk', h6, h5, hb]; ring
      rw [this, h5]; exact (hper r hr).symm
    · have h6 : k = 0 := by
        have a1 : (k : ℝ) < 1 := by
          by_contra hc
          have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hL.le
          linarith [ht1.2, hθ.1]
        have a2 : (-1 : ℝ) < k := by
          by_contra hc
          have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hL.le
          linarith [ht1.1]
        have a3 : k < 1 := by exact_mod_cast a1
        have a4 : -1 < k := by exact_mod_cast a2
        omega
      rw [hk', h6]; simp
  have hqmem : ∀ r ∈ Icc 0 ρ, ∀ θ, q (r, θ) ∈ closedBall (0 : ℂ) R := fun r hr θ => by
    rw [mem_closedBall_zero_iff, hqn _ hr.1]
    exact Real.rpow_le_rpow hr.1 hr.2 hinv.le
  have hqmem' : ∀ r ∈ Ico 0 ρ, ∀ θ, q (r, θ) ∈ ball (0 : ℂ) R := fun r hr θ => by
    rw [mem_ball_zero_iff, hqn _ hr.1]
    exact Real.rpow_lt_rpow hr.1 hr.2 hinv
  have hGc : ContinuousOn G (closedBall 0 R) := by
    let K := Icc 0 ρ ×ˢ Icc a b
    let q' : K → closedBall (0 : ℂ) R := fun p => ⟨q p.1, hqmem _ p.2.1 _⟩
    have hq'c : Continuous q' := (hqc.comp continuous_subtypeVal).subtype_mk _
    have hK : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    have hq's : Function.Surjective q' := fun z =>
      ⟨⟨(‖(z : ℂ)‖ ^ n, th z), hle _ z.2, Ico_subset_Icc_self (hth _)⟩, Subtype.ext (hq_th _)⟩
    have hquot : IsQuotientMap q' := hq'c.isClosedMap.isQuotientMap hq'c hq's
    rw [continuousOn_iff_continuous_domRestrict, hquot.continuous_iff]
    have : (closedBall (0 : ℂ) R).domRestrict G ∘ q' = K.domRestrict T := by
      funext p; exact hGq _ p.2.1 _ p.2.2
    rw [this]; exact continuousOn_iff_continuous_domRestrict.1 hT
  have hGinj : InjOn G (closedBall 0 R) := by
    intro z hz w hw h
    obtain ⟨h1, h2⟩ := hinj _ (hle z hz) _ (hle w hw) _ (hth z) _ (hth w) h
    rcases h2 with h2 | h2
    · have h3 : ‖z‖ = 0 := (pow_eq_zero_iff hn).1 h2
      have h4 : ‖w‖ = 0 := (pow_eq_zero_iff hn).1 (h1 ▸ h2)
      rw [norm_eq_zero.1 h3, norm_eq_zero.1 h4]
    · rw [← hq_th z, ← hq_th w, h1, h2]
  have himg : G '' ball 0 R = T '' (Ico 0 ρ ×ˢ Icc a b) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨hlt z hz, Ico_subset_Icc_self (hth z)⟩, rfl⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      exact ⟨q (r, θ), hqmem' r hr θ, hGq r (Ico_subset_Icc_self hr) θ hθ⟩
  obtain ⟨e, he1, he2, he3⟩ := exists_chart_of_injOn hGc hGinj (by rw [himg]; exact ho)
  refine ⟨e, he1.trans himg, ?_, fun r hr θ hθ => ?_⟩
  · have h1 := hGq 0 ⟨le_rfl, hρ.le⟩ a ⟨le_rfl, hab.le⟩
    have h2 : q (0, a) = 0 := by simp [q, Real.zero_rpow hinv.ne']
    rw [← h1, h2]; exact (he3 0 (mem_ball_self hR)).1
  · rw [← hGq r (Ico_subset_Icc_self hr) θ hθ, (he3 _ (hqmem' r hr θ)).1]
    simp only [q]
    rw [mul_pow, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow hr.1 hn, ← Complex.exp_natCast_mul]
    congr 2
    push_cast
    field_simp

end Sat18
end RationalBilliards
