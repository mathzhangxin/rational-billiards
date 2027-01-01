/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.Developing

/-!
# The developed disks are embedded, up to the systole

Paper, proof of Lemma 5.2 (tex 1661–1668).

* `cone_exp`, `cone_inj`: the cone disk at a zero exists up to the radius `σ`; two cone disks of
  half that radius are embedded and disjoint ("the distance between distinct lifted zeros is bounded
  below by the systole");
* `exists_bad`: the largest flat disk at a point has a zero on its boundary;
* `flat_disk`: at a point at distance at least `2 r` from the zeros the flat disk of radius `r` is
  embedded.  The paper argues with a closed geodesic and the boundary of its cylinder (tex
  1664–1666); here the period of the largest flat disk is seen in the cone disk of the zero on its
  boundary, which is embedded.
-/

open Set Filter Topology Metric

namespace RationalBilliards
namespace Sat13

variable {S : Type*} [TopologicalSpace S] [T2Space S] {Z : Set S} {𝓛 : FlatLoc S Z}

/-- a cone disk exists up to the radius `σ` -/
theorem cone_exp [CompactSpace S] {σ : ℝ} (hσ : ∀ p ∈ Z, ∀ R e ζ, 0 < R → Exp 𝓛 p e R → ‖ζ‖ = R →
    Bad 𝓛 p e ζ → σ ≤ ‖ζ‖ ^ (𝓛.k p + 1)) {p : S} (hp : p ∈ Z) {R : ℝ} (hR : 0 < R)
    (hRσ : R ^ (𝓛.k p + 1) ≤ σ) : ∃ e, Exp 𝓛 p e R := by
  rcases exp_or_bad 𝓛 p hR with h | ⟨R', e, ζ, h1, h2, h3, h4, h5⟩
  · exact h
  · have h6 := hσ p hp R' e ζ h1 h3 h4 h5
    rw [h4] at h6
    exact absurd (h6.trans_lt (pow_lt_pow_left₀ h2 h1.le (Nat.succ_ne_zero _))) (not_lt.2 hRσ)

lemma norm_lt_of_pow {n : ℕ} {w : ℂ} {R s : ℝ} (hR : 0 ≤ R) (h1 : ‖w‖ ^ (n + 1) < s)
    (h2 : s ≤ R ^ (n + 1)) : ‖w‖ < R := lt_of_pow_lt_pow_left₀ _ hR (h1.trans_le h2)

lemma norm_ray_le (n : ℕ) (ζ : ℂ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : ‖ray n ζ τ‖ ≤ ‖ζ‖ := by
  rw [ray, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one h0 h1 (by positivity))

lemma ray_zero (n : ℕ) (ζ : ℂ) : ray n ζ 0 = 0 := by
  rw [ray, Real.zero_rpow (by positivity)]; simp

omit [T2Space S] in
lemma tendsto_comp_at {g : ℝ → ℂ} {f : ℂ → S} {t : ℝ} {z : ℂ} {y : S} (hg : ContinuousAt g t)
    (hz : g t = z) (hf : ContinuousAt f z) (hy : f z = y) (s : Set ℝ) :
    Tendsto (fun s => f (g s)) (𝓝[s] t) (𝓝 y) := by
  subst hz hy
  exact (hf.tendsto.comp hg.tendsto).mono_left nhdsWithin_le_nhds

/-- **the cone disks are embedded and disjoint** (tex 1666–1668) -/
theorem cone_inj {p p' : S} (hp : p ∈ Z) (hp' : p' ∈ Z) {e e' : ℂ → S} {R R' s : ℝ} (hR : 0 < R)
    (hR' : 0 < R') (h : Exp 𝓛 p e R) (h' : Exp 𝓛 p' e' R') (hs : 2 * s ≤ R ^ (𝓛.k p + 1))
    (hs' : 2 * s ≤ R' ^ (𝓛.k p' + 1)) {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ ^ (𝓛.k p + 1) < s)
    (h₂ : ‖w₂‖ ^ (𝓛.k p' + 1) < s) (heq : e w₁ = e' w₂) : p = p' ∧ w₁ = w₂ := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) h₁
  have b1 : ‖w₁‖ < R := norm_lt_of_pow hR.le h₁ (by linarith)
  have b2 : ‖w₂‖ < R' := norm_lt_of_pow hR'.le h₂ (by linarith)
  by_cases hw1 : w₁ = 0
  · subst hw1
    rw [h.zero] at heq
    by_cases hw2 : w₂ = 0
    · subst hw2; rw [h'.zero] at heq; exact ⟨heq, rfl⟩
    · exact absurd (heq ▸ hp) (h'.sol w₂ (mem_ball_zero_iff.2 b2) hw2).notMem
  by_cases hw2 : w₂ = 0
  · subst hw2
    rw [h'.zero] at heq
    exact absurd (heq ▸ hp') (h.sol w₁ (mem_ball_zero_iff.2 b1) hw1).notMem
  set A := w₁ ^ (𝓛.k p + 1) with hA
  set B := w₂ ^ (𝓛.k p' + 1) with hB
  have hA0 : A ≠ 0 := pow_ne_zero _ hw1
  have hB0 : B ≠ 0 := pow_ne_zero _ hw2
  -- the radial path from `w₂` to the zero `p'`
  have key : ∀ (q : S) (f : ℂ → S) (Q : ℝ) (w : ℂ), Exp 𝓛 q f Q → w ≠ 0 → ‖w‖ < Q →
      ∀ t ∈ Ico (0 : ℝ) 1, Sol 𝓛 (fun t : ℝ => f (ray (𝓛.k q) w (1 - t)))
        (fun t => ((1 - t : ℝ) : ℂ) * w ^ (𝓛.k q + 1)) t := fun q f Q w hf hw hwQ t ht =>
    (hf.sol_ray' hw (τ := 1 - t) (by linarith [ht.2])
      ((norm_ray_le _ _ (by linarith [ht.2]) (by linarith [ht.1])).trans_lt hwQ)).comp
        (g := fun t : ℝ => 1 - t) (by fun_prop)
  have hq := key p' e' R' w₂ h' hw2 b2
  have hlim : ∀ (q : S) (f : ℂ → S) (Q : ℝ) (w : ℂ), Exp 𝓛 q f Q → 0 < Q →
      Tendsto (fun t : ℝ => f (ray (𝓛.k q) w (1 - t))) (𝓝[<] 1) (𝓝 q) := fun q f Q w hf hQ => by
    have h1 : ContinuousAt (fun t : ℝ => ray (𝓛.k q) w (1 - t)) 1 :=
      ((continuous_ray _ w).comp (by fun_prop : Continuous fun t : ℝ => 1 - t)).continuousAt
    exact tendsto_comp_at h1 (by rw [sub_self, ray_zero]) (hf.continuousAt (mem_ball_self hQ))
      hf.zero _
  have hlast : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  by_cases hAB : A = B
  · -- both radial paths have the same flat coordinate
    have hE := Sol.eqOn isPreconnected_Ico (key p e R w₁ h hw1 b1)
      (fun t ht => (hq t ht).congr_coord 0 (Eventually.of_forall fun s => by
        rw [← hA, hAB, add_zero])) (left_mem_Ico.2 zero_lt_one) (by
          simp only [sub_zero, ray_one]; exact heq)
    have hpp : p = p' := by
      refine tendsto_nhds_unique (hlim p e R w₁ h hR) ((hlim p' e' R' w₂ h' hR').congr' ?_)
      filter_upwards [hlast] with t ht using (hE ht).symm
    subst hpp
    refine ⟨rfl, ?_⟩
    have hz : ∀ w : ℂ, Tendsto (fun t : ℝ => ray (𝓛.k p) w (1 - t)) (𝓝[<] 1) (𝓝 0) := fun w => by
      have h1 : ContinuousAt (fun t : ℝ => ray (𝓛.k p) w (1 - t)) 1 :=
        ((continuous_ray _ w).comp (by fun_prop : Continuous fun t : ℝ => 1 - t)).continuousAt
      have h3 := h1.tendsto
      simp only [sub_self, ray_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have hbz : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) (𝓛.δ p) :=
      isOpen_ball.mem_nhds (mem_ball_self (𝓛.δ_pos p))
    obtain ⟨t, ht, a1, a2, a3, a4⟩ := (hlast.and (((hz w₁).eventually h.germ).and
      (((hz w₂).eventually h'.germ).and (((hz w₁).eventually hbz).and
        ((hz w₂).eventually hbz))))).exists
    have h4 := hE ht
    simp only at h4
    rw [a1, a2] at h4
    have h5 := (𝓛.c p).symm.injOn (𝓛.ball_sub p a3) (𝓛.ball_sub p a4) h4
    have h6 : ((((1 - t : ℝ) ^ (((𝓛.k p + 1 : ℕ) : ℝ)⁻¹) : ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (by linarith [ht.2]) _).ne'
    exact mul_left_cancel₀ h6 h5
  -- otherwise the lift of the second path in the first disk ends off the centre
  exfalso
  obtain ⟨b, hb0, hbN, hbc⟩ := exists_root_path (a := w₁) (v := -B) hw1 (𝓛.k p) 0
  simp only [sub_zero] at hbN hbc
  rw [← hA] at hbN hbc
  have hbR : ∀ t ∈ Icc (0 : ℝ) 1, ‖b t‖ < R := fun t ht => by
    refine norm_lt_of_pow (n := 𝓛.k p) hR.le ?_ hs
    rw [← norm_pow, hbN t]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, hA, hB,
      norm_pow, norm_pow]
    have := mul_le_of_le_one_left (by positivity : 0 ≤ ‖w₂‖ ^ (𝓛.k p' + 1)) ht.2
    linarith
  have hsolb : ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc 0 t, A + (s : ℂ) * -B ≠ 0) →
      Sol 𝓛 (fun t => e (b t)) (fun t => ((1 - t : ℝ) : ℂ) * B) t := fun t ht hne => by
    have h0 : b t ≠ 0 := fun h0 => hne t ⟨ht.1, le_rfl⟩ (by rw [← hbN t, h0]; simp)
    refine ((h.sol (b t) (mem_ball_zero_iff.2 (hbR t ht)) h0).comp (hbc t ht.1 hne)).congr_coord
      (B - A) (Eventually.of_forall fun s => ?_)
    rw [Function.comp_apply, hbN s]; push_cast; ring
  by_cases hex : ∃ t₀ ∈ Ico (0 : ℝ) 1, A = t₀ * B
  · obtain ⟨t₀, ht₀, hAt⟩ := hex
    have ht0 : 0 < t₀ := ht₀.1.lt_of_ne fun h0 => hA0 (by rw [hAt, ← h0]; simp)
    have hne : ∀ s < t₀, A + (s : ℂ) * -B ≠ 0 := fun s hs h0 => by
      have h1 : ((t₀ - s : ℝ) : ℂ) * B = 0 := by rw [hAt] at h0; push_cast; linear_combination h0
      exact (mul_ne_zero (by exact_mod_cast (sub_pos.2 hs).ne') hB0) h1
    have hE := Sol.eqOn (isPreconnected_Ico (a := 0) (b := t₀))
      (fun t ht => hsolb t ⟨ht.1, (ht.2.trans ht₀.2).le⟩ fun s hs => hne s (hs.2.trans_lt ht.2))
      (fun t ht => hq t ⟨ht.1, ht.2.trans ht₀.2⟩) (left_mem_Ico.2 ht0) (by
        simp only [sub_zero, ray_one, hb0]; exact heq)
    have h1 : Tendsto (fun t => e (b t)) (𝓝[<] t₀) (𝓝 p) := by
      have h2 : Tendsto (fun t => b t ^ (𝓛.k p + 1)) (𝓝[<] t₀) (𝓝 0) := by
        have h3 : ContinuousAt (fun t : ℝ => A + (t : ℂ) * -B) t₀ := by fun_prop
        have h4 := h3.tendsto
        rw [show A + (t₀ : ℂ) * -B = 0 by rw [hAt]; ring] at h4
        exact (h4.mono_left nhdsWithin_le_nhds).congr fun t => (hbN t).symm
      have h5 := (h.continuousAt (mem_ball_self hR)).tendsto.comp (tendsto_zero_of_pow h2)
      rwa [h.zero] at h5
    have h2 := (hq t₀ ht₀).cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₀))
    have h3 := tendsto_nhds_unique h1 (h2.congr' (by
      filter_upwards [Ico_mem_nhdsLT ht0] with t ht using (hE ht).symm))
    exact (hq t₀ ht₀).notMem (h3 ▸ hp)
  · push Not at hex
    have hne : ∀ s ∈ Icc (0 : ℝ) 1, A + (s : ℂ) * -B ≠ 0 := fun s hs h0 => by
      have h1 : A = s * B := by linear_combination h0
      rcases hs.2.eq_or_lt with h2 | h2
      · rw [h2] at h1; exact hAB (by simpa using h1)
      · exact hex s ⟨hs.1, h2⟩ h1
    have hsol1 := fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
      hsolb t ht fun s hs => hne s ⟨hs.1, hs.2.trans ht.2⟩
    have hE := Sol.eqOn isPreconnected_Ico (fun t ht => hsol1 t (Ico_subset_Icc_self ht)) hq
      (left_mem_Ico.2 zero_lt_one) (by simp only [sub_zero, ray_one, hb0]; exact heq)
    have h1 := hsol1 1 (right_mem_Icc.2 zero_le_one)
    have h2 := tendsto_nhds_unique (h1.cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
      ((hlim p' e' R' w₂ h' hR').congr' (by
        filter_upwards [hlast] with t ht using (hE ht).symm))
    exact h1.notMem (h2 ▸ hp')

/-! ## Flat disks -/

omit [T2Space S] in
/-- **the end of a radial path, seen from the zero** -/
theorem bad_reverse {y : S} (hy : y ∉ Z) {e : ℂ → S} {ζ : ℂ} (hb : Bad 𝓛 y e ζ) :
    ∃ p ∈ Z, ∀ (f : ℂ → S) (R : ℝ), 0 < R → Exp 𝓛 p f R → ∀ η > 0, ∃ τ ∈ Ioo (0 : ℝ) 1, 1 - τ < η ∧
      ∃ a, ‖a‖ < R ∧ a ^ (𝓛.k p + 1) = ((τ - 1 : ℝ) : ℂ) * ζ ∧ e ((τ : ℂ) * ζ) = f a := by
  obtain ⟨p, hp, hev⟩ := hb
  refine ⟨p, hp, fun f R hR hf η hη => ?_⟩
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.germ.and (isOpen_ball.mem_nhds (mem_ball_self hR : (0 : ℂ) ∈ ball 0 R)))
  have h1 : ∀ᶠ τ : ℝ in 𝓝[<] 1, τ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have h2 : ∀ᶠ τ : ℝ in 𝓝[<] 1, 1 - τ < η ∧ (1 - τ) * ‖ζ‖ < ε ^ (𝓛.k p + 1) := by
    have c1 : Tendsto (fun τ : ℝ => 1 - τ) (𝓝 1) (𝓝 0) := by
      have : ContinuousAt (fun τ : ℝ => 1 - τ) 1 := by fun_prop
      simpa using this.tendsto
    have c2 : Tendsto (fun τ : ℝ => (1 - τ) * ‖ζ‖) (𝓝 1) (𝓝 0) := by simpa using c1.mul_const ‖ζ‖
    exact ((c1.eventually_lt_const hη).and
      (c2.eventually_lt_const (by positivity))).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ, ⟨a, ha, hea, haN⟩, hτ, hτ1, hτ2⟩ := (hev.and (h1.and h2)).exists
  have hk := 𝓛.k_zero y hy
  have hray : ray (𝓛.k y) ζ τ = (τ : ℂ) * ζ := by rw [hk, ray]; simp
  rw [hray] at hea
  rw [hk, zero_add, pow_one] at haN
  have haε : a ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ (𝓛.k p + 1) hε.le ?_
    rw [← norm_pow, haN, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_pos (by linarith [hτ.2])]
    exact hτ2
  obtain ⟨g1, g2⟩ := hεb a haε
  exact ⟨τ, hτ, hτ1, a, mem_ball_zero_iff.1 g2, haN, hea.trans g1.symm⟩

/-- a point whose radial path ends in a zero lies in the cone disk of this zero -/
theorem mem_cone_of_bad {y : S} (hy : y ∉ Z) {e : ℂ → S} {ζ : ℂ} (hζ : ζ ≠ 0)
    (he : Exp 𝓛 y e ‖ζ‖) (hb : Bad 𝓛 y e ζ) : ∃ p ∈ Z, ∀ (f : ℂ → S) (R : ℝ), 0 < R →
      Exp 𝓛 p f R → ‖ζ‖ < R ^ (𝓛.k p + 1) →
        ∃ w, ‖w‖ < R ∧ ‖w‖ ^ (𝓛.k p + 1) = ‖ζ‖ ∧ f w = y := by
  obtain ⟨p, hp, h⟩ := bad_reverse hy hb
  refine ⟨p, hp, fun f R hR hf hζR => ?_⟩
  obtain ⟨τ₁, hτ, -, a, haR, haN, hea⟩ := h f R hR hf 1 one_pos
  have h1τ : 0 < 1 - τ₁ := by linarith [hτ.2]
  set c : ℝ := (1 - τ₁) ^ (((𝓛.k p + 1 : ℕ) : ℝ)⁻¹) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos h1τ _
  have hcN : c ^ (𝓛.k p + 1) = 1 - τ₁ := Real.rpow_inv_natCast_pow h1τ.le (Nat.succ_ne_zero _)
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  set w : ℂ := a / c with hw
  have hwN : w ^ (𝓛.k p + 1) = -ζ := by
    rw [hw, div_pow, haN, ← Complex.ofReal_pow, hcN, div_eq_iff (by exact_mod_cast h1τ.ne')]
    push_cast; ring
  have hwn : ‖w‖ ^ (𝓛.k p + 1) = ‖ζ‖ := by rw [← norm_pow, hwN, norm_neg]
  have hwR : ‖w‖ < R := lt_of_pow_lt_pow_left₀ _ hR.le (hwn.trans_lt hζR)
  have hw0 : w ≠ 0 := fun h0 => hζ (by
    rw [h0, zero_pow (Nat.succ_ne_zero _)] at hwN; exact neg_eq_zero.1 hwN.symm)
  have hrw : ray (𝓛.k p) w (1 - τ₁) = a := by
    rw [ray, ← hc, hw]; field_simp
  refine ⟨w, hwR, hwn, ?_⟩
  have hk := 𝓛.k_zero y hy
  have hray : ray (𝓛.k y) ζ = fun τ : ℝ => (τ : ℂ) * ζ := by
    funext τ; rw [hk, ray]; simp
  have s1 : ∀ τ ∈ Ioo (0 : ℝ) 1, Sol 𝓛 (fun τ : ℝ => e ((τ : ℂ) * ζ)) (fun τ => (τ : ℂ) * ζ) τ :=
    fun τ hτ => by
      have := he.sol_ray hζ le_rfl hτ
      rw [hray] at this
      refine this.congr_coord 0 (Eventually.of_forall fun s => ?_)
      rw [hk]; simp
  have s2 : ∀ τ ∈ Ioo (0 : ℝ) 1, Sol 𝓛 (fun τ : ℝ => f (ray (𝓛.k p) w (1 - τ)))
      (fun τ => (τ : ℂ) * ζ) τ := fun τ hτ => by
    refine ((hf.sol_ray' hw0 (τ := 1 - τ) (by linarith [hτ.2])
      ((norm_ray_le _ _ (by linarith [hτ.2]) (by linarith [hτ.1])).trans_lt hwR)).comp
        (g := fun t : ℝ => 1 - t) (by fun_prop)).congr_coord ζ (Eventually.of_forall fun s => ?_)
    rw [Function.comp_apply, hwN]; push_cast; ring
  have hE := Sol.eqOn isPreconnected_Ioo s1 s2 hτ (by simp only [hrw]; exact hea)
  have l1 : Tendsto (fun τ : ℝ => e ((τ : ℂ) * ζ)) (𝓝[>] 0) (𝓝 y) := by
    have h1 : ContinuousAt (fun τ : ℝ => (τ : ℂ) * ζ) 0 := by fun_prop
    exact tendsto_comp_at h1 (by simp) (he.continuousAt (mem_ball_self (norm_pos_iff.2 hζ)))
      he.zero _
  have l2 : Tendsto (fun τ : ℝ => f (ray (𝓛.k p) w (1 - τ))) (𝓝[>] 0) (𝓝 (f w)) := by
    have h1 : ContinuousAt (fun t : ℝ => ray (𝓛.k p) w (1 - t)) 0 :=
      ((continuous_ray _ w).comp (by fun_prop : Continuous fun t : ℝ => 1 - t)).continuousAt
    exact tendsto_comp_at h1 (by rw [sub_zero, ray_one])
      (hf.continuousAt (mem_ball_zero_iff.2 hwR)) rfl _
  refine tendsto_nhds_unique l2 (l1.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using hE ht

/-- **the largest flat disk has a zero on its boundary** -/
theorem exists_bad [CompactSpace S] [PreconnectedSpace S] (hZ : Z.Nonempty) {y : S} (hy : y ∉ Z) :
    ∃ e ζ, ζ ≠ 0 ∧ Exp 𝓛 y e ‖ζ‖ ∧ Bad 𝓛 y e ζ := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ ρ : ℝ, 0 < ρ → ∃ e, Exp 𝓛 y e ρ := fun ρ hρ => by
    rcases exp_or_bad 𝓛 y hρ with h | ⟨R, e, ζ, h1, h2, h3, h4, h5⟩
    · exact h
    · exact absurd h5 (hcon e ζ (norm_pos_iff.1 (h4 ▸ h1)) (h4 ▸ h3))
  have : Nonempty (ℂ → S) := ⟨fun _ => y⟩
  choose! f hf using hall
  have hpos : ∀ w : ℂ, 0 < ‖w‖ + 1 := fun w => by positivity
  let E : ℂ → S := fun w => f (‖w‖ + 1) w
  have hk := 𝓛.k_zero y hy
  have hE : ∀ w, Sol 𝓛 E (fun w => w) w := fun w₀ => by
    have h1 : E =ᶠ[𝓝 w₀] f (‖w₀‖ + 1) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (lt_add_one ‖w₀‖))] with w hw
      exact ((hf _ (hpos w)).mono (min_le_left _ _)).eqOn
        ((hf _ (hpos w₀)).mono (min_le_right _ _))
        (mem_ball_zero_iff.2 (lt_min (lt_add_one _) (mem_ball_zero_iff.1 hw)))
    have h2 : Sol 𝓛 (f (‖w₀‖ + 1)) (fun w => w ^ (𝓛.k y + 1)) w₀ := by
      by_cases h0 : w₀ = 0
      · subst h0; exact (hf _ (hpos 0)).sol_zero hy
      · exact (hf _ (hpos w₀)).sol w₀ (mem_ball_zero_iff.2 (lt_add_one _)) h0
    exact (h2.congr h1).congr_coord 0 (Eventually.of_forall fun s => by rw [hk]; simp)
  have hop : IsOpen (range E) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, rfl⟩
    set c := 𝓛.c (E w) with hc
    have h1 : Tendsto (fun s => w + c s) (𝓝 (E w)) (𝓝 w) := by
      have h2 : ContinuousAt (fun s => w + c s) (E w) :=
        continuousAt_const.add (c.continuousAt (𝓛.mem _))
      have := h2.tendsto
      rwa [𝓛.c_self, add_zero] at this
    have h3 : ∀ᶠ z in 𝓝 w, E z ∈ c.source :=
      (hE w).cont.eventually (c.open_source.mem_nhds (𝓛.mem _))
    filter_upwards [h1.eventually ((hE w).dev.and h3), c.open_source.mem_nhds (𝓛.mem _)]
      with s h4 h5
    refine ⟨w + c s, c.injOn h4.2 h5 ?_⟩
    rw [h4.1]; ring
  have hcl : IsClosed (range E) := by
    refine isClosed_of_closure_subset fun q hq => ?_
    set c := 𝓛.c q with hc
    set N := 𝓛.k q with hN
    have h1 : ∀ᶠ s in 𝓝 q, s ∈ c.source ∧ ‖c s‖ < 𝓛.δ q := by
      have h2 := (c.continuousAt (𝓛.mem q)).norm.tendsto
      rw [𝓛.c_self, norm_zero] at h2
      exact Eventually.and (c.open_source.mem_nhds (𝓛.mem q))
        (h2.eventually_lt_const (𝓛.δ_pos q))
    obtain ⟨_, ⟨h2, h3⟩, ⟨w, rfl⟩⟩ := mem_closure_iff_nhds.1 hq _ h1
    set a := c (E w) with ha
    let Q : ℝ → S := fun t => E (w + (t : ℂ) * -a ^ (N + 1))
    have hQ : ∀ t ∈ Ico (0 : ℝ) 2, Sol 𝓛 Q (fun t => ((t - 0 : ℝ) : ℂ) * -a ^ (N + 1)) t :=
      fun t _ => ((hE _).comp (g := fun t : ℝ => w + (t : ℂ) * -a ^ (N + 1))
        (by fun_prop)).congr_coord (-w) (Eventually.of_forall fun s => by
          simp only [Function.comp_apply, sub_zero]; ring)
    have hQa : Q 0 = c.symm a := by
      simp only [Q, Complex.ofReal_zero, zero_mul, add_zero]
      exact (c.left_inv h2).symm
    have hsm : ∀ t ∈ Ico (0 : ℝ) 2,
        ‖a ^ (N + 1) + ((t - 0 : ℝ) : ℂ) * -a ^ (N + 1)‖ < 𝓛.δ q ^ (N + 1) := fun t ht => by
      rw [show a ^ (N + 1) + ((t - 0 : ℝ) : ℂ) * -a ^ (N + 1) =
        ((1 - t : ℝ) : ℂ) * a ^ (N + 1) by push_cast; ring, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (by positivity) ?_).trans_lt
        (pow_lt_pow_left₀ h3 (norm_nonneg _) (Nat.succ_ne_zero _))
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1mem : (1 : ℝ) ∈ Ico (0 : ℝ) 2 := by constructor <;> norm_num
    by_cases hqZ : q ∈ Z
    · exact absurd (by rw [← hN]; simp) (ne_zero_of_path hqZ hQ hQa hsm 1 h1mem)
    · obtain ⟨b, hb⟩ := path_in_chart q (by norm_num) hQ hQa hsm (Or.inl hqZ)
      obtain ⟨-, h5, h6⟩ := hb 1 h1mem
      have h7 : b 1 = 0 := pow_eq_zero_iff (Nat.succ_ne_zero N) |>.1 (h5.trans (by rw [← hN]; simp))
      rw [h7, 𝓛.symm_zero] at h6
      exact ⟨_, h6⟩
  obtain ⟨z, hz⟩ := hZ
  have huniv := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨E 0, 0, rfl⟩
  obtain ⟨w, hw⟩ : z ∈ range E := huniv ▸ mem_univ z
  exact (hE w).notMem (hw ▸ hz)

/-- **embedded flat disks** (tex 1663–1666): `y` is not in the cone disks of flat radius `2 r` of
the zeros, and the cone disks of flat radius `25 r` are embedded (`cone_inj`) -/
theorem flat_disk [CompactSpace S] [PreconnectedSpace S] (hZ : Z.Nonempty) {r : ℝ} (hr : 0 < r)
    (hcone : ∀ p ∈ Z, ∃ (f : ℂ → S) (R : ℝ), 0 < R ∧ Exp 𝓛 p f R ∧ 50 * r ≤ R ^ (𝓛.k p + 1))
    {y : S} (hy : y ∉ Z) (hfar : ∀ p ∈ Z, ∀ (f : ℂ → S) (R : ℝ), Exp 𝓛 p f R →
      50 * r ≤ R ^ (𝓛.k p + 1) → ∀ w, ‖w‖ < R → f w = y → 2 * r ≤ ‖w‖ ^ (𝓛.k p + 1)) :
    ∃ e, Exp 𝓛 y e (2 * r) ∧ InjOn e (ball 0 r) := by
  obtain ⟨e, ζ, hζ, he, hb⟩ := exists_bad (𝓛 := 𝓛) hZ hy
  set ρ := ‖ζ‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hζ
  have h2r : 2 * r ≤ ρ := by
    by_contra hlt
    obtain ⟨p, hp, h1⟩ := mem_cone_of_bad hy hζ he hb
    obtain ⟨f, R, hR, hf, hRr⟩ := hcone p hp
    obtain ⟨w, w1, w2, w3⟩ := h1 f R hR hf (by linarith [not_le.1 hlt])
    exact hlt ((hfar p hp f R hf hRr w w1 w3).trans w2.le)
  refine ⟨e, he.mono h2r, fun u hu v hv huv => ?_⟩
  by_contra hne
  have hk := 𝓛.k_zero y hy
  have hsol : ∀ z ∈ ball (0 : ℂ) ρ, Sol 𝓛 e (fun z => z) z := fun z hz => by
    have h2 : Sol 𝓛 e (fun w => w ^ (𝓛.k y + 1)) z := by
      by_cases h0 : z = 0
      · subst h0; exact he.sol_zero hy
      · exact he.sol z hz h0
    exact h2.congr_coord 0 (Eventually.of_forall fun s => by rw [hk]; simp)
  set c := v - u with hc
  have hc0 : c ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hu' := mem_ball_zero_iff.1 hu
  have hv' := mem_ball_zero_iff.1 hv
  have hcr : ‖c‖ < 2 * r := (norm_sub_le _ _).trans_lt (by linarith)
  -- the period
  have hper : ∀ z : ℂ, ‖z‖ < ρ → ‖z + c‖ < ρ → e z = e (z + c) := by
    have hΩ : Convex ℝ (ball (0 : ℂ) ρ ∩ (fun z => z + c) ⁻¹' ball (0 : ℂ) ρ) :=
      (convex_ball 0 ρ).inter ((convex_ball (0 : ℂ) ρ).translate_preimage_left c)
    intro z h1 h2
    refine Sol.eqOn' (e₂ := fun z => e (z + c)) hΩ.isPreconnected (-c) (fun z hz => hsol z hz.1)
      (fun z hz => (hsol (z + c) hz.2).comp (g := fun z => z + c) (by fun_prop))
      (fun s => by simp) (s₀ := u) ⟨?_, ?_⟩ ?_ ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩
    · exact mem_ball_zero_iff.2 (by linarith)
    · show u + c ∈ ball (0 : ℂ) ρ
      rw [show u + c = v by rw [hc]; ring]; exact mem_ball_zero_iff.2 (by linarith)
    · simp only [show u + c = v by rw [hc]; ring]; exact huv
  -- the zero on the boundary
  obtain ⟨p, hp, h1⟩ := bad_reverse hy hb
  obtain ⟨f, R, hR, hf, hRr⟩ := hcone p hp
  obtain ⟨τ, hτ, hτ1, a, haR, haN, hea⟩ := h1 f R hR hf (25 * r / ρ) (by positivity)
  have hτρ : (1 - τ) * ρ < 25 * r := (lt_div_iff₀ hρ0).1 hτ1
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  have hd0 : ((τ - 1 : ℝ) : ℂ) * ζ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (sub_neg.2 hτ.2).ne) hζ
  let g : ℂ → ℂ := fun z => a * ((z - ζ) / (((τ - 1 : ℝ) : ℂ) * ζ)) ^ (((𝓛.k p + 1 : ℕ) : ℂ)⁻¹)
  have hgN : ∀ z, g z ^ (𝓛.k p + 1) = z - ζ := fun z => by
    simp only [g]
    rw [mul_pow, Complex.cpow_nat_inv_pow _ (Nat.succ_ne_zero _), haN, mul_div_cancel₀ _ hd0]
  set K : Set ℂ := ball (0 : ℂ) ρ ∩ ball ζ (25 * r) with hK
  have hKζ : ∀ z ∈ K, z ≠ ζ := fun z hz h => by
    have := mem_ball_zero_iff.1 hz.1
    rw [h] at this; exact lt_irrefl _ this
  have hgc : ∀ z ∈ K, ContinuousAt g z := fun z hz => by
    refine continuousAt_const.mul (ContinuousAt.cpow (by fun_prop) continuousAt_const ?_)
    have h2 : (z - ζ) / (((τ - 1 : ℝ) : ℂ) * ζ) = (((1 - τ)⁻¹ : ℝ) : ℂ) * (1 - z / ζ) := by
      have h3 : ((1 : ℂ) - τ) ≠ 0 := by exact_mod_cast h1τ.ne'
      have h4 : ((τ : ℂ) - 1) ≠ 0 := by exact_mod_cast (sub_neg.2 hτ.2).ne
      push_cast
      field_simp
      ring
    rw [h2, Complex.mem_slitPlane_iff]
    refine Or.inl ?_
    rw [Complex.re_ofReal_mul]
    refine mul_pos (inv_pos.2 h1τ) ?_
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    refine (Complex.re_le_norm _).trans_lt ?_
    rw [norm_div, div_lt_one hρ0]
    exact mem_ball_zero_iff.1 hz.1
  have hgs : ∀ z ∈ K, ‖g z‖ ^ (𝓛.k p + 1) < 25 * r := fun z hz => by
    rw [← norm_pow, hgN, ← dist_eq_norm]; exact hz.2
  have hEK : EqOn e (fun z => f (g z)) K := by
    refine Sol.eqOn' ((convex_ball 0 ρ).inter (convex_ball ζ (25 * r))).isPreconnected ζ
      (fun z hz => hsol z hz.1) (Φ₂ := fun z => z - ζ) (fun z hz => ?_) (fun s => by ring)
      (s₀ := (τ : ℂ) * ζ) ⟨?_, ?_⟩ ?_
    · refine ((hf.sol (g z) (mem_ball_zero_iff.2 (norm_lt_of_pow hR.le (hgs z hz)
        (by linarith))) fun h0 => ?_).comp (hgc z hz)).congr_coord 0
          (Eventually.of_forall fun s => by rw [Function.comp_apply, hgN, add_zero])
      have := hgN z
      rw [h0, zero_pow (Nat.succ_ne_zero _)] at this
      exact hKζ z hz (sub_eq_zero.1 this.symm)
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ.1]
      exact mul_lt_of_lt_one_left hρ0 hτ.2
    · rw [mem_ball, dist_eq_norm, show (τ : ℂ) * ζ - ζ = ((τ - 1 : ℝ) : ℂ) * ζ by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos h1τ]
      exact hτρ
    · have h2 : g ((τ : ℂ) * ζ) = a := by
        simp only [g]
        rw [show (τ : ℂ) * ζ - ζ = ((τ - 1 : ℝ) : ℂ) * ζ by push_cast; ring, div_self hd0]
        simp
      simp only [h2]; exact hea
  -- two points of the disk near `ζ` that differ by the period
  set s : ℝ := ‖c‖ / ρ with hs
  have hs0 : 0 < s := div_pos (norm_pos_iff.2 hc0) hρ0
  have hs1 : s < 1 := (div_lt_one hρ0).2 (hcr.trans_le h2r)
  have hsρ : s * ρ = ‖c‖ := div_mul_cancel₀ _ hρ0.ne'
  set M : ℂ := ((1 - s : ℝ) : ℂ) * ζ with hM
  have hMn : ‖M‖ = ρ - ‖c‖ := by
    rw [hM, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), ← hρ, ← hsρ]
    ring
  have hMζ : ‖M - ζ‖ = ‖c‖ := by
    rw [hM, show ((1 - s : ℝ) : ℂ) * ζ - ζ = ((-s : ℝ) : ℂ) * ζ by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hs0, ← hρ, hsρ]
  have hc2 : ‖c / 2‖ = ‖c‖ / 2 := by simp
  have hcpos := norm_pos_iff.2 hc0
  have m1 : M - c / 2 ∈ K := by
    refine ⟨mem_ball_zero_iff.2 ((norm_sub_le _ _).trans_lt (by rw [hMn, hc2]; linarith)), ?_⟩
    rw [mem_ball, dist_eq_norm, show M - c / 2 - ζ = (M - ζ) - c / 2 by ring]
    exact (norm_sub_le _ _).trans_lt (by rw [hMζ, hc2]; linarith)
  have m2 : M - c / 2 + c ∈ K := by
    rw [show M - c / 2 + c = M + c / 2 by ring]
    refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt (by rw [hMn, hc2]; linarith)), ?_⟩
    rw [mem_ball, dist_eq_norm, show M + c / 2 - ζ = (M - ζ) + c / 2 by ring]
    exact (norm_add_le _ _).trans_lt (by rw [hMζ, hc2]; linarith)
  have h3 := hper _ (mem_ball_zero_iff.1 m1.1) (mem_ball_zero_iff.1 m2.1)
  rw [hEK m1, hEK m2] at h3
  have h4 := (cone_inj hp hp hR hR hf hf (s := 25 * r) (by linarith) (by linarith) (hgs _ m1)
    (hgs _ m2) h3).2
  have h5 := hgN (M - c / 2)
  rw [h4, hgN] at h5
  exact hc0 (by linear_combination h5)

end Sat13
end RationalBilliards
