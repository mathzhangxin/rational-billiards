/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.Strips

/-!
# The boundary of a cylinder contains a saddle connection

"The boundary circles in the metric completion of a cylinder map to chains of saddle connections
relative to `Σ`" (Proposition 14.1, step "Local finiteness", tex 5330–5337): every strip of closed
geodesics is part of one that meets a zero on its upper boundary line (`exists_top`), and from this
zero to the next one runs a saddle connection (`exists_boundary_saddle`).
-/

open Set Filter Topology Metric

namespace RationalBilliards
namespace Sat18Cnt

open Sat13

variable {S : Type*} [TopologicalSpace S] {Z : Set S} {𝓛 : FlatLoc S Z}

/-- the branch of the root on the closed lower half plane, `0` excluded -/
noncomputable def hr (k : ℕ) (A w : ℂ) : ℂ := A * (w * Complex.I) ^ (((k + 1 : ℕ) : ℂ)⁻¹)

lemma hr_pow {k : ℕ} {A v : ℂ} (hA : A ^ (k + 1) = -Complex.I * v) (w : ℂ) :
    hr k A w ^ (k + 1) = w * v := by
  rw [hr, mul_pow, hA, Complex.cpow_nat_inv_pow _ (Nat.succ_ne_zero k)]
  linear_combination -(w * v) * Complex.I_mul_I

lemma hr_norm_lt {k : ℕ} {A v w : ℂ} (hA : A ^ (k + 1) = -Complex.I * v) {δ ρ : ℝ} (hδ : 0 < δ)
    (hρ : ρ * ‖v‖ ≤ δ ^ (k + 1)) (hw : ‖w‖ < ρ) (hv : v ≠ 0) : ‖hr k A w‖ < δ := by
  have hvn := norm_pos_iff.2 hv
  refine lt_of_pow_lt_pow_left₀ (k + 1) hδ.le ?_
  rw [← norm_pow, hr_pow hA, norm_mul]
  exact (mul_lt_mul_of_pos_right hw hvn).trans_le hρ

lemma hr_ne_zero {k : ℕ} {A v w : ℂ} (hA : A ^ (k + 1) = -Complex.I * v) (hw : w ≠ 0) (hv : v ≠ 0) :
    hr k A w ≠ 0 := fun h => by
  have h1 := hr_pow hA w
  rw [h, zero_pow (Nat.succ_ne_zero k)] at h1
  exact mul_ne_zero hw hv h1.symm

lemma hr_continuousAt (k : ℕ) (A : ℂ) {w : ℂ} (hw : w * Complex.I ∈ Complex.slitPlane) :
    ContinuousAt (hr k A) w :=
  continuousAt_const.mul (ContinuousAt.cpow (by fun_prop) continuousAt_const hw)

lemma slit_of_im {w : ℂ} (hw : w.im < 0 ∨ w.im = 0 ∧ w.re ≠ 0) :
    w * Complex.I ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hw with h | ⟨-, h⟩
  · left; simp [h]
  · right; simpa using h

/-- the half disk is a solution, also at the points of its diameter -/
lemma sol_hr {v A : ℂ} {y : S} (hv : v ≠ 0) (hA : A ^ (𝓛.k y + 1) = -Complex.I * v) {ρ : ℝ}
    (hρ : ρ * ‖v‖ ≤ 𝓛.δ y ^ (𝓛.k y + 1)) (z₀ : ℂ) {z : ℂ}
    (hz : (z - z₀) * Complex.I ∈ Complex.slitPlane) (hzρ : ‖z - z₀‖ < ρ) :
    Sol 𝓛 (fun z => (𝓛.c y).symm (hr (𝓛.k y) A (z - z₀))) (fun w => w * v) z := by
  have h0 : z - z₀ ≠ 0 := fun h => Complex.slitPlane_ne_zero hz (by rw [h, zero_mul])
  refine Sol.chart (b := fun z => hr (𝓛.k y) A (z - z₀)) y ?_
    (mem_ball_zero_iff.2 (hr_norm_lt hA (𝓛.δ_pos y) hρ hzρ hv)) (Or.inl (hr_ne_zero hA h0 hv))
    (-(z₀ * v)) (Eventually.of_forall fun s => by rw [hr_pow hA]; ring)
  exact ContinuousAt.comp (g := hr (𝓛.k y) A) (f := fun z => z - z₀) (hr_continuousAt _ _ hz)
    (by fun_prop)

lemma pt_add_im (t b : ℝ) (w : ℂ) : (pt t b + w).im = b + w.im := by simp [pt]

lemma convex_half (ρ : ℝ) : Convex ℝ ({w : ℂ | w.im < 0} ∩ ball 0 ρ) := by
  have : {w : ℂ | w.im < 0} = Complex.imLm ⁻¹' Iio 0 := rfl
  rw [this]
  exact ((convex_Iio 0).linear_preimage _).inter (convex_ball _ _)

/-- **a strip continues across a point of its boundary line, or it is a half disk at a zero** -/
theorem Str.good_or_bad [T2Space S] [CompactSpace S] {v : ℂ} (hv : v ≠ 0) {E : ℂ → S} {a b : ℝ}
    (h : Str 𝓛 v E a b) (hab : a < b) (t : ℝ) :
    GoodTop 𝓛 v E b t ∨ ∃ y A ρ, BadTop 𝓛 v E b t y A ρ := by
  have hvn := norm_pos_iff.2 hv
  set r := (b - a) / 2 with hr0
  have hrp : 0 < r := by rw [hr0]; linarith
  set z₁ := pt t (b - r) with hz₁
  have him : z₁.im = b - r := rfl
  have hexp := h.exp hv (z := z₁) hrp (by rw [him, hr0]; linarith) (by rw [him]; linarith)
  have hz₁s := h.sol z₁ (by rw [him, hr0]; linarith) (by rw [him]; linarith)
  have hk := 𝓛.k_zero _ hz₁s.notMem
  set ζ : ℂ := (r : ℂ) * Complex.I * v with hζ
  have hζn : ‖ζ‖ = r * ‖v‖ := by
    rw [hζ, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hrp]
  have hz₁b : z₁ + (r : ℂ) * Complex.I = pt t b := by
    apply Complex.ext <;> simp [hz₁, pt]
  by_cases hb : Bad 𝓛 (E z₁) (fun w => E (z₁ + w / v)) ζ
  · -- a zero
    right
    obtain ⟨y, hy, hev⟩ := hb
    have hδ := 𝓛.δ_pos y
    set k := 𝓛.k y with hky
    have h1 : ∀ᶠ τ : ℝ in 𝓝[<] 1, 0 < τ ∧ τ < 1 ∧ r * (1 - τ) * ‖v‖ < 𝓛.δ y ^ (k + 1) := by
      have h2 : ContinuousAt (fun τ : ℝ => r * (1 - τ) * ‖v‖) 1 := by fun_prop
      have h3 := h2.tendsto
      simp only [sub_self, mul_zero, zero_mul] at h3
      have h4 := (h3.mono_left (nhdsWithin_le_nhds (s := Iio 1))).eventually_lt_const
        (show (0 : ℝ) < 𝓛.δ y ^ (k + 1) by positivity)
      filter_upwards [h4, Ioo_mem_nhdsLT one_pos] with τ h5 h6 using ⟨h6.1, h6.2, h5⟩
    obtain ⟨τ, ⟨a₁, -, ha2, ha3⟩, hτ0, hτ1, hτ2⟩ := (hev.and h1).exists
    set σ := r * (1 - τ) with hσ
    have hσ0 : 0 < σ := mul_pos hrp (by linarith)
    have hray : ray (𝓛.k (E z₁)) ζ τ = τ * ζ := by rw [hk, ray]; simp
    have hE1 : E (pt t b + -(σ * Complex.I)) = (𝓛.c y).symm a₁ := by
      rw [← ha2]
      show _ = E (z₁ + ray (𝓛.k (E z₁)) ζ τ / v)
      rw [hray, ← hz₁b, hζ, hσ]
      congr 1
      push_cast; field_simp; ring
    have ha3' : a₁ ^ (k + 1) = -Complex.I * v * σ := by
      rw [ha3, hk, hζ, hσ]; push_cast; ring
    set s : ℂ := (σ : ℂ) ^ (((k + 1 : ℕ) : ℂ)⁻¹) with hs
    have hsp : s ^ (k + 1) = σ := Complex.cpow_nat_inv_pow _ (Nat.succ_ne_zero k)
    have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
    have hs0 : s ≠ 0 := fun h => by
      rw [h, zero_pow (Nat.succ_ne_zero k)] at hsp; exact hσC hsp.symm
    have hA : (a₁ / s) ^ (k + 1) = -Complex.I * v := by
      rw [div_pow, ha3', hsp]; field_simp
    set ρ := min (𝓛.δ y ^ (k + 1) / ‖v‖) (b - a) with hρd
    have hρ : ρ * ‖v‖ ≤ 𝓛.δ y ^ (k + 1) := by
      rw [← le_div_iff₀ hvn]; exact min_le_left _ _
    have hσρ : σ < ρ := by
      refine lt_min ((lt_div_iff₀ hvn).2 hτ2) ?_
      have : σ < r := by rw [hσ]; nlinarith
      linarith
    refine ⟨y, a₁ / s, ρ, hy, hA, lt_min (by positivity) (by linarith), hρ, fun w hw hwρ => ?_⟩
    have h5 := Sol.eqOn (𝓛 := 𝓛) (Φ := fun w => w * v) (convex_half ρ).isPreconnected
      (e₁ := fun w => E (w + pt t b)) (e₂ := fun w => (𝓛.c y).symm (hr k (a₁ / s) (w - 0)))
      (fun w hw => Sol.shift (h.sol _ (by
        have h6 := (Complex.abs_im_le_norm w).trans_lt (mem_ball_zero_iff.1 hw.2)
        have h7 : ρ ≤ b - a := min_le_right _ _
        rw [abs_lt] at h6
        rw [add_comm, pt_add_im]; linarith) (by
        have := hw.1
        rw [add_comm, pt_add_im]; simp only [mem_ofPred_eq] at this; linarith)))
      (fun w hw => sol_hr hv hA hρ 0 (by rw [sub_zero]; exact slit_of_im (Or.inl hw.1))
        (by rw [sub_zero]; exact mem_ball_zero_iff.1 hw.2))
      (s₀ := -(σ * Complex.I)) ⟨by simp [hσ0], by
        rw [mem_ball_zero_iff, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hσ0]; exact hσρ⟩ (by
        simp only [sub_zero]
        rw [add_comm, hE1, hr]
        have : -(σ * Complex.I) * Complex.I = (σ : ℂ) := by
          linear_combination -(σ : ℂ) * Complex.I_mul_I
        rw [this, ← hs, div_mul_cancel₀ _ hs0]) (x := w) ⟨hw, mem_ball_zero_iff.2 hwρ⟩
    simp only [sub_zero] at h5
    rw [add_comm]; exact h5
  · -- the strip continues
    left
    obtain ⟨ε, hε, F, hF, hFe⟩ := hexp.local_ext (ζ := ζ) (by positivity) hζn hb
    set ε' := min (ε / ‖v‖) r with hε'
    have hε'0 : 0 < ε' := lt_min (by positivity) hrp
    have hin : ∀ z ∈ ball (pt t b) ε', (z - z₁) * v ∈ ball ζ ε := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have : (z - z₁) * v - ζ = (z - pt t b) * v := by rw [← hz₁b, hζ]; ring
      rw [this, norm_mul, ← lt_div_iff₀ hvn]
      exact hz.trans_le (min_le_left _ _)
    have hsol : ∀ z ∈ ball (pt t b) ε', Sol 𝓛 (fun z => F ((z - z₁) * v)) (fun w => w * v) z := by
      intro z hz
      have h1 := Sol.comp (g := fun z : ℂ => (z - z₁) * v) (t' := z) (hF _ (hin z hz)) (by fun_prop)
      refine h1.congr_coord (z₁ * v) (Eventually.of_forall fun s => ?_)
      simp only [Function.comp_apply, hk, zero_add, pow_one]; ring
    refine ⟨ε', hε'0, _, hsol, fun z hz hzb => ?_⟩
    have hconv : Convex ℝ (ball (pt t b) ε' ∩ {z : ℂ | z.im < b}) := by
      have : {z : ℂ | z.im < b} = Complex.imLm ⁻¹' Iio b := rfl
      rw [this]
      exact (convex_ball _ _).inter ((convex_Iio b).linear_preimage _)
    set η := ε' / 2 with hη
    have hη0 : 0 < η := by positivity
    have hηr : η < r := by
      have : ε' ≤ r := min_le_right _ _
      linarith
    refine Sol.eqOn hconv.isPreconnected (fun z hz => hsol z hz.1) (fun z hz => h.sol z ?_ hz.2)
      (s₀ := pt t (b - η)) ⟨?_, ?_⟩ ?_ ⟨hz, hzb⟩
    · have h3 := (im_lt_of_mem_ball hz.1).1
      have : ε' ≤ r := min_le_right _ _
      rw [abs_lt] at h3
      linarith
    · have := dist_pt (pt t (b - η)) b
      rw [mem_ball]
      simp only [pt] at this ⊢
      rw [this, show b - η - b = -η by ring, abs_neg, abs_of_pos hη0]
      linarith
    · show b - η < b; linarith
    · have h4 : (pt t (b - η) - z₁) * v = ((r - η : ℝ) : ℂ) * Complex.I * v := by
        congr 1
        apply Complex.ext <;> simp [pt, hz₁]
      have h5 : (pt t (b - η) - z₁) * v ∈ ball ζ ε := hin _ (by
        have := dist_pt (pt t (b - η)) b
        rw [mem_ball]
        simp only [pt] at this ⊢
        rw [this, show b - η - b = -η by ring, abs_neg, abs_of_pos hη0]
        linarith)
      rw [hFe _ h5 (by
        rw [h4, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        gcongr; linarith)]
      congr 1
      field_simp
      ring

/-- (D) the value of the strip at a point of its upper boundary line -/
def Lim (E : ℂ → S) (b t : ℝ) (p : S) : Prop :=
  Tendsto (fun σ : ℝ => E (pt t (b - σ))) (𝓝[>] 0) (𝓝 p)

lemma lim_of_good {v : ℂ} {E e : ℂ → S} {b t ε : ℝ} (h1 : ∀ z ∈ ball (pt t b) ε,
    Sol 𝓛 e (fun w => w * v) z) (h2 : ∀ z ∈ ball (pt t b) ε, z.im < b → e z = E z) {t' : ℝ}
    (ht' : |t' - t| < ε) : Lim E b t' (e (pt t' b)) := by
  have hin : pt t' b ∈ ball (pt t b) ε := by rw [mem_ball, dist_pt_pt]; exact ht'
  have hc : Tendsto (fun σ : ℝ => pt t' (b - σ)) (𝓝[>] 0) (𝓝 (pt t' b)) := by
    have h3 : Continuous fun σ : ℝ => pt t' (b - σ) := by
      have : (fun σ : ℝ => pt t' (b - σ)) = fun σ : ℝ => (t' : ℂ) + ((b - σ : ℝ) : ℂ)
          * Complex.I := by
        ext σ; apply Complex.ext <;> simp [pt]
      rw [this]; fun_prop
    have := h3.tendsto 0
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ((h1 _ hin).cont.tendsto.comp hc).congr' ?_
  filter_upwards [hc.eventually (isOpen_ball.mem_nhds hin), self_mem_nhdsWithin] with σ h3 h4
  exact h2 _ h3 (by show b - σ < b; linarith [show (0 : ℝ) < σ from h4])

lemma tendsto_hr {k : ℕ} {A v : ℂ} (hA : A ^ (k + 1) = -Complex.I * v) {T : Type*} {l : Filter T}
    {w : T → ℂ} (hw : Tendsto w l (𝓝 0)) : Tendsto (fun s => hr k A (w s) ^ (k + 1)) l (𝓝 0) := by
  simp_rw [hr_pow hA]
  simpa using hw.mul_const v

lemma BadTop.lim {v : ℂ} {E : ℂ → S} {b t : ℝ} {y : S} {A : ℂ} {ρ : ℝ}
    (h : BadTop 𝓛 v E b t y A ρ) : Lim E b t y := by
  obtain ⟨-, hA, hρ, -, hE⟩ := h
  have hw : Tendsto (fun σ : ℝ => -((σ : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun σ : ℝ => -((σ : ℂ) * Complex.I) := by fun_prop
    have := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, neg_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine (tendsto_center (𝓛 := 𝓛) y (tendsto_hr hA hw)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with σ hσ
  have h1 := hE (-((σ : ℂ) * Complex.I)) (by simpa using hσ.1) (by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hσ.1]; exact hσ.2)
  rw [hr, ← h1]
  congr 1
  apply Complex.ext <;> simp [pt]; ring

/-- the other points near a bad one are good, with an explicit continuation -/
lemma BadTop.good_near {v : ℂ} (hv : v ≠ 0) {E : ℂ → S} {b t : ℝ} {y : S} {A : ℂ} {ρ : ℝ}
    (h : BadTop 𝓛 v E b t y A ρ) {t' : ℝ} (hne : t' ≠ t) (ht' : |t' - t| < ρ) :
    ∃ ε > 0, (∀ z ∈ ball (pt t' b) ε, Sol 𝓛 (fun z => (𝓛.c y).symm (hr (𝓛.k y) A (z - pt t b)))
      (fun w => w * v) z) ∧ ∀ z ∈ ball (pt t' b) ε, z.im < b →
        (𝓛.c y).symm (hr (𝓛.k y) A (z - pt t b)) = E z := by
  obtain ⟨-, hA, hρ, hρv, hE⟩ := h
  have hd : pt t' b - pt t b = ((t' - t : ℝ) : ℂ) := by apply Complex.ext <;> simp [pt]
  have h1 : (pt t' b - pt t b) * Complex.I ∈ Complex.slitPlane := by
    rw [hd]; exact slit_of_im (Or.inr ⟨by simp, by simpa using sub_ne_zero.2 hne⟩)
  have h2 : ‖pt t' b - pt t b‖ < ρ := by
    rw [hd, Complex.norm_real, Real.norm_eq_abs]; exact ht'
  have h3 : ∀ᶠ z in 𝓝 (pt t' b), (z - pt t b) * Complex.I ∈ Complex.slitPlane ∧
      ‖z - pt t b‖ < ρ := by
    have c1 : ContinuousAt (fun z : ℂ => (z - pt t b) * Complex.I) (pt t' b) := by fun_prop
    have c2 : ContinuousAt (fun z : ℂ => ‖z - pt t b‖) (pt t' b) := by fun_prop
    exact (c1.eventually (Complex.isOpen_slitPlane.mem_nhds h1)).and (c2.eventually_lt_const h2)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h3
  refine ⟨ε, hε, fun z hz => sol_hr hv hA hρv _ (hb z hz).1 (hb z hz).2, fun z hz hzb => ?_⟩
  have := hE (z - pt t b) (by simpa [pt] using hzb) (hb z hz).2
  rw [add_sub_cancel] at this
  exact this.symm

/-- **the upper boundary line of a strip**: continuous, a geodesic off the zeros -/
theorem Str.exists_line [T2Space S] [CompactSpace S] {v : ℂ} (hv : v ≠ 0) {E : ℂ → S} {a b : ℝ}
    (h : Str 𝓛 v E a b) (hab : a < b) : ∃ G : ℝ → S, Continuous G ∧ (∀ t, Lim E b t (G t)) ∧
      ∀ t, GoodTop 𝓛 v E b t → Sol 𝓛 G (fun t => (t : ℂ) * v) t := by
  have hex : ∀ t, ∃ p, Lim E b t p := fun t => by
    rcases h.good_or_bad hv hab t with ⟨ε, hε, e, h1, h2⟩ | ⟨y, A, ρ, hb⟩
    · exact ⟨_, lim_of_good h1 h2 (by simpa using hε)⟩
    · exact ⟨y, hb.lim⟩
  choose G hG using hex
  have hgood : ∀ t, GoodTop 𝓛 v E b t → Sol 𝓛 G (fun t => (t : ℂ) * v) t := by
    rintro t ⟨ε, hε, e, h1, h2⟩
    have h3 : (fun s => e (pt s b)) =ᶠ[𝓝 t] G := by
      filter_upwards [ball_mem_nhds t hε] with s hs
      rw [mem_ball, Real.dist_eq] at hs
      exact tendsto_nhds_unique (lim_of_good h1 h2 hs) (hG s)
    have hpc : ContinuousAt (fun s : ℝ => pt s b) t := by
      have : (fun s : ℝ => pt s b) = fun s : ℝ => (s : ℂ) + (b : ℂ) * Complex.I := by
        ext s; apply Complex.ext <;> simp [pt]
      rw [this]; fun_prop
    have h4 := Sol.comp (g := fun s : ℝ => pt s b) (t' := t) (h1 (pt t b) (mem_ball_self hε)) hpc
    refine (h4.congr_coord (-(b * Complex.I * v)) (Eventually.of_forall fun s => ?_)).congr h3.symm
    have : pt s b = (s : ℂ) + (b : ℂ) * Complex.I := by apply Complex.ext <;> simp [pt]
    simp only [Function.comp_apply, this]; ring
  refine ⟨G, continuous_iff_continuousAt.2 fun t => ?_, hG, hgood⟩
  rcases h.good_or_bad hv hab t with hg | ⟨y, A, ρ, hb⟩
  · exact (hgood t hg).cont
  · have hy : G t = y := tendsto_nhds_unique (hG t) hb.lim
    have hw : Tendsto (fun s : ℝ => ((s - t : ℝ) : ℂ)) (𝓝 t) (𝓝 0) := by
      have : Continuous fun s : ℝ => ((s - t : ℝ) : ℂ) := by fun_prop
      simpa using this.tendsto t
    have h1 := tendsto_center (𝓛 := 𝓛) y (tendsto_hr hb.2.1 hw)
    show Tendsto G (𝓝 t) (𝓝 (G t))
    rw [hy]
    refine h1.congr' ?_
    filter_upwards [ball_mem_nhds t hb.2.2.1] with s hs
    rw [mem_ball, Real.dist_eq] at hs
    by_cases hst : s = t
    · subst hst
      have h0 : hr (𝓛.k y) A ((s - s : ℝ) : ℂ) = 0 := by
        have h2 := hr_pow hb.2.1 ((s - s : ℝ) : ℂ)
        simp only [sub_self, Complex.ofReal_zero, zero_mul] at h2 ⊢
        exact pow_eq_zero_iff (Nat.succ_ne_zero _) |>.1 h2
      rw [h0, 𝓛.symm_zero, hy]
    · obtain ⟨ε, hε, h2, h3⟩ := hb.good_near hv hst hs
      have h4 := tendsto_nhds_unique (lim_of_good h2 h3 (t' := s) (by simpa using hε)) (hG s)
      rw [← h4]
      congr 2
      apply Complex.ext <;> simp [pt]

lemma GoodTop.not_bad [T2Space S] {v : ℂ} {E : ℂ → S} {b t : ℝ} (h : GoodTop 𝓛 v E b t) {y : S}
    {A : ℂ} {ρ : ℝ} : ¬ BadTop 𝓛 v E b t y A ρ := fun hb => by
  obtain ⟨ε, hε, e, h1, h2⟩ := h
  have h3 := tendsto_nhds_unique (lim_of_good h1 h2 (t' := t) (by simpa using hε)) hb.lim
  exact (h1 _ (mem_ball_self hε)).notMem (h3 ▸ hb.1)

lemma isOpen_goodTop (v : ℂ) (E : ℂ → S) (b : ℝ) : IsOpen {t | GoodTop 𝓛 v E b t} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro t ⟨ε, hε, e, h1, h2⟩
  filter_upwards [ball_mem_nhds t (half_pos hε)] with s hs
  rw [mem_ball, Real.dist_eq] at hs
  have hsub : ball (pt s b) (ε / 2) ⊆ ball (pt t b) ε := ball_subset_ball' (by
    rw [dist_pt_pt]; linarith)
  exact ⟨ε / 2, by positivity, e, fun z hz => h1 z (hsub hz), fun z hz => h2 z (hsub hz)⟩

lemma BadTop.add_one {v : ℂ} {E : ℂ → S} {a b t : ℝ} (hE : Str 𝓛 v E a b) (hab : a < b) {y : S}
    {A : ℂ} {ρ : ℝ} (h : BadTop 𝓛 v E b t y A ρ) :
    BadTop 𝓛 v E b (t + 1) y A (min ρ (b - a)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, lt_min h3 (by linarith), (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (norm_nonneg _)).trans h4, fun w hw hwρ => ?_⟩
  rw [← h5 w hw (hwρ.trans_le (min_le_left _ _))]
  have e : pt (t + 1) b + w = pt t b + w + 1 := by
    apply Complex.ext <;> simp [pt]; ring
  have h6 := (Complex.abs_im_le_norm w).trans_lt (hwρ.trans_le (min_le_right _ _))
  rw [abs_lt] at h6
  rw [e]
  exact hE.per _ (by rw [pt_add_im]; linarith) (by rw [pt_add_im]; linarith)

/-- **From a zero on the boundary line to the next one runs a saddle connection** with holonomy
`s v`, `0 < s ≤ 1` (tex 5330–5337) -/
theorem exists_boundary_saddle [T2Space S] [CompactSpace S] {v : ℂ} (hv : v ≠ 0) {E : ℂ → S}
    {a b : ℝ} (h : Str 𝓛 v E a b) (hab : a < b) {t₀ : ℝ} {y : S} {A : ℂ} {ρ : ℝ}
    (hb : BadTop 𝓛 v E b t₀ y A ρ) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ∃ γ : ℝ → S, Continuous γ ∧ γ 0 = y ∧ γ 1 ∈ Z ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, Sol 𝓛 γ (fun τ => (τ : ℂ) * (s * v)) τ := by
  obtain ⟨G, hGc, hGl, hGs⟩ := h.exists_line hv hab
  set ρ' := min (ρ / 2) 1 with hρ'
  have hρ'0 : 0 < ρ' := lt_min (half_pos hb.2.2.1) one_pos
  have hρ'1 : ρ' < ρ := (min_le_left _ _).trans_lt (by linarith [hb.2.2.1])
  set T : Set ℝ := Icc (t₀ + ρ') (t₀ + 1) ∩ {t | GoodTop 𝓛 v E b t}ᶜ with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right (isOpen_goodTop v E b).isClosed_compl
  have h1T : t₀ + 1 ∈ T := ⟨⟨by linarith [min_le_right (ρ / 2) 1], le_rfl⟩, fun hg =>
    hg.not_bad (hb.add_one h hab)⟩
  obtain ⟨t₁, ht₁, hmin⟩ := hTc.exists_isLeast ⟨_, h1T⟩
  have hlt : t₀ < t₁ := by linarith [ht₁.1.1]
  have hgood : ∀ s ∈ Ioo t₀ t₁, GoodTop 𝓛 v E b s := by
    intro s hs
    by_cases h1 : s < t₀ + ρ'
    · obtain ⟨ε, hε, h2, h3⟩ := hb.good_near hv (t' := s) hs.1.ne' (by
        rw [abs_lt]; constructor <;> linarith [hs.1])
      exact ⟨ε, hε, _, h2, h3⟩
    · by_contra hng
      exact absurd (hmin ⟨⟨not_lt.1 h1, hs.2.le.trans ht₁.1.2⟩, hng⟩) (not_le.2 hs.2)
  obtain ⟨y₁, A₁, ρ₁, hb₁⟩ := (h.good_or_bad hv hab t₁).resolve_left ht₁.2
  refine ⟨t₁ - t₀, ⟨by linarith, by linarith [ht₁.1.2]⟩, fun τ => G (t₀ + τ * (t₁ - t₀)),
    hGc.comp (by fun_prop), ?_, ?_, fun τ hτ => ?_⟩
  · simp only [zero_mul, add_zero]; exact tendsto_nhds_unique (hGl t₀) hb.lim
  · simp only [one_mul, add_sub_cancel]
    rw [tendsto_nhds_unique (hGl t₁) hb₁.lim]; exact hb₁.1
  · have h1 := hGs _ (hgood (t₀ + τ * (t₁ - t₀)) ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩)
    have h2 := Sol.comp (g := fun τ : ℝ => t₀ + τ * (t₁ - t₀)) (t' := τ) h1 (by fun_prop)
    refine h2.congr_coord (-(t₀ * v)) (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply]; push_cast; ring

/-- **Every strip is part of one that meets a zero on its upper boundary line** (tex 5330–5334) -/
theorem exists_top [T2Space S] [CompactSpace S] [PreconnectedSpace S] (hZ : Z.Nonempty) {v : ℂ}
    (hv : v ≠ 0) {E₀ : ℂ → S} {a b₀ : ℝ} (h₀ : Str 𝓛 v E₀ a b₀) (hab : a < b₀) :
    ∃ b ≥ b₀, ∃ E, Str 𝓛 v E a b ∧ (∀ z : ℂ, a < z.im → z.im < b₀ → E z = E₀ z) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ y A ρ, BadTop 𝓛 v E b t y A ρ := by
  obtain ⟨D, hD0, hD⟩ := exists_radius 𝓛 hZ
  have hvn := norm_pos_iff.2 hv
  set B : Set ℝ := {b | b₀ ≤ b ∧ ∃ E, Str 𝓛 v E a b ∧
    ∀ z : ℂ, a < z.im → z.im < b₀ → E z = E₀ z} with hB
  have hB0 : b₀ ∈ B := ⟨le_rfl, E₀, h₀, fun z _ _ => rfl⟩
  have hBb : BddAbove B := by
    refine ⟨a + 2 * D / ‖v‖, ?_⟩
    rintro b ⟨h1, E, h2, -⟩
    have := h2.height_le hD hv (hab.trans_le h1)
    rw [← sub_le_iff_le_add', le_div_iff₀ hvn]
    exact this.le
  set b := sSup B with hb
  have hbb₀ : b₀ ≤ b := le_csSup hBb hB0
  -- the union of the strips
  have hbelow : ∀ β, β < b → ∃ E, Str 𝓛 v E a β ∧
      ∀ z : ℂ, a < z.im → z.im < min β b₀ → E z = E₀ z := by
    intro β hβ
    obtain ⟨b', ⟨-, E, h2, h3⟩, h4⟩ := exists_lt_of_lt_csSup ⟨_, hB0⟩ hβ
    exact ⟨E, h2.mono le_rfl h4.le, fun z h5 h6 => h3 z h5 (h6.trans_le (min_le_right _ _))⟩
  have : Nonempty (ℂ → S) := ⟨E₀⟩
  choose! f hf hf0 using hbelow
  let β : ℂ → ℝ := fun z => (z.im + b) / 2
  have hβ : ∀ z : ℂ, z.im < b → z.im < β z ∧ β z < b := fun z hz => by
    simp only [β]; constructor <;> linarith
  have hagree : ∀ β₁ β₂, β₁ < b → β₂ < b → ∀ z : ℂ, a < z.im → z.im < min β₁ β₂ →
      f β₁ z = f β₂ z := by
    intro β₁ β₂ h1 h2 z h3 h4
    set w := pt 0 ((a + min (min β₁ β₂) b₀) / 2) with hw
    have h5 : a < min (min β₁ β₂) b₀ := lt_min (h3.trans h4) hab
    have hw1 : a < w.im := by simp only [hw, pt]; linarith
    have hw2 : w.im < min (min β₁ β₂) b₀ := by simp only [hw, pt]; linarith
    have hw3 := hw2.trans_le (min_le_left _ _)
    have hw4 := hw2.trans_le (min_le_right _ _)
    exact Str.eqOn ((hf _ h1).mono le_rfl (min_le_left _ _))
        ((hf _ h2).mono le_rfl (min_le_right _ _))
      hw1 hw3 ((hf0 _ h1 w hw1 (lt_min (hw3.trans_le (min_le_left _ _)) hw4)).trans
        (hf0 _ h2 w hw1 (lt_min (hw3.trans_le (min_le_right _ _)) hw4)).symm) h3 h4
  have hgerm : ∀ z : ℂ, a < z.im → z.im < b → (fun w => f (β w) w) =ᶠ[𝓝 z] f (β z) := by
    intro z h1 h2
    obtain ⟨h3, h4⟩ := hβ z h2
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1,
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds h3] with w h5 h6
    have h7 : w.im < b := h6.trans h4
    exact hagree _ _ (hβ w h7).2 h4 w h5 (lt_min (hβ w h7).1 h6)
  have hE : Str 𝓛 v (fun w => f (β w) w) a b := by
    refine ⟨fun z h1 h2 => ((hf _ (hβ z h2).2).sol z h1 (hβ z h2).1).congr (hgerm z h1 h2),
      fun z h1 h2 => ?_⟩
    have : β (z + 1) = β z := by simp [β]
    simp only [this]
    exact (hf _ (hβ z h2).2).per z h1 (hβ z h2).1
  have hE0 : ∀ z : ℂ, a < z.im → z.im < b₀ → f (β z) z = E₀ z := fun z h1 h2 =>
    hf0 _ (hβ z (h2.trans_le hbb₀)).2 z h1 (lt_min (hβ z (h2.trans_le hbb₀)).1 h2)
  refine ⟨b, hbb₀, _, hE, hE0, ?_⟩
  by_contra hcon
  push Not at hcon
  have hgood : ∀ t ∈ Icc (0 : ℝ) 1, GoodTop 𝓛 v (fun w => f (β w) w) b t := fun t ht =>
    (hE.good_or_bad hv (hab.trans_le hbb₀) t).resolve_right fun ⟨y, A, ρ, h⟩ => hcon t ht y A ρ h
  obtain ⟨b', hb', F, hF, hFE⟩ := hE.extend (hab.trans_le hbb₀) hgood
  have : b' ∈ B := ⟨hbb₀.trans hb'.le, F, hF, fun z h1 h2 =>
    (hFE z h1 (h2.trans_le hbb₀)).trans (hE0 z h1 h2)⟩
  exact absurd (le_csSup hBb this) (not_le.2 hb')

end Sat18Cnt
end RationalBilliards
