/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.EmbeddedDisks

/-!
# Strips of closed geodesics on a flat surface with cone points

A strip is a map `E` of `{a < im z < b}` into the surface, periodic under `z ↦ z + 1`, whose flat
coordinate is `z v`: a band of parallel closed geodesics. Local solutions are glued along a line
(`glue`); on a compact surface with a zero the regular disks have bounded radius (`exists_radius`);
a maximal strip meets a zero on its boundary (`BadTop`). Used for Proposition 14.1. Paper: tex
5330–5342.
-/

open Set Filter Topology Metric

namespace RationalBilliards
namespace Sat18Cnt

open Sat13

variable {S : Type*} [TopologicalSpace S] {Z : Set S} {𝓛 : FlatLoc S Z}

/-- (D) a strip of closed geodesics with period vector `v` -/
structure Str (𝓛 : FlatLoc S Z) (v : ℂ) (E : ℂ → S) (a b : ℝ) : Prop where
  sol : ∀ z : ℂ, a < z.im → z.im < b → Sol 𝓛 E (fun w => w * v) z
  per : ∀ z : ℂ, a < z.im → z.im < b → E (z + 1) = E z

lemma Str.mono {v : ℂ} {E : ℂ → S} {a b a' b' : ℝ} (h : Str 𝓛 v E a b) (ha : a ≤ a')
    (hb : b' ≤ b) : Str 𝓛 v E a' b' :=
  ⟨fun z h1 h2 => h.sol z (ha.trans_lt h1) (h2.trans_le hb),
    fun z h1 h2 => h.per z (ha.trans_lt h1) (h2.trans_le hb)⟩

/-- translation of the parameter -/
lemma Sol.shift {v : ℂ} {E : ℂ → S} {z c : ℂ} (h : Sol 𝓛 E (fun w => w * v) (z + c)) :
    Sol 𝓛 (fun w => E (w + c)) (fun w => w * v) z := by
  have h1 := Sol.comp (g := fun w : ℂ => w + c) (t' := z) h (by fun_prop)
  exact h1.congr_coord (-(c * v)) (Eventually.of_forall fun s => by
    simp only [Function.comp_apply]; ring)

/-- the line `im z = b` -/
def pt (t b : ℝ) : ℂ := ⟨t, b⟩

lemma dist_pt (z : ℂ) (b : ℝ) : dist z (pt z.re b) = |z.im - b| := by
  rw [dist_eq_norm]
  have : z - pt z.re b = ((z.im - b : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [pt]
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma im_lt_of_mem_ball {z : ℂ} {t b d : ℝ} (h : z ∈ ball (pt t b) d) :
    |z.im - b| < d ∧ |z.re - t| < d := by
  rw [mem_ball, dist_eq_norm] at h
  exact ⟨(Complex.abs_im_le_norm (z - pt t b)).trans_lt h,
    (Complex.abs_re_le_norm (z - pt t b)).trans_lt h⟩

lemma dist_pt_pt (t t' b : ℝ) : dist (pt t b) (pt t' b) = |t - t'| := by
  rw [dist_eq_norm]
  have : pt t b - pt t' b = ((t - t' : ℝ) : ℂ) := by apply Complex.ext <;> simp [pt]
  rw [this, Complex.norm_real, Real.norm_eq_abs]

/-- **gluing local solutions along a line**: solutions near the points of the line `im z = b` that
continue one periodic map `f` on a set `R` give a strip around the line -/
theorem glue [T2Space S] {v : ℂ} (b : ℝ) (f : ℂ → S) (R : Set ℂ) (hR1 : ∀ z, z + 1 ∈ R ↔ z ∈ R)
    (hf : ∀ z ∈ R, f (z + 1) = f z)
    (hRd : ∀ t t' d : ℝ, |t - t'| < d → ∃ w ∈ R, w ∈ ball (pt t b) d ∧ w ∈ ball (pt t' b) d)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∃ e : ℂ → S,
      (∀ z ∈ ball (pt t b) ε, Sol 𝓛 e (fun w => w * v) z) ∧ ∀ z ∈ ball (pt t b) ε, z ∈ R →
        e z = f z) :
    ∃ d > 0, ∃ F, Str 𝓛 v F (b - d) (b + d) ∧ ∀ z ∈ R, |z.im - b| < d → F z = f z := by
  classical
  -- integer translations
  have hRn : ∀ (n : ℤ), ∀ z ∈ R, z + n ∈ R ∧ f (z + n) = f z := by
    intro n
    induction n using Int.induction_on with
    | zero => intro z hz; simp [hz]
    | succ n ih =>
      intro z hz
      obtain ⟨h1, h2⟩ := ih z hz
      have e : z + ((n + 1 : ℤ) : ℂ) = z + (n : ℤ) + 1 := by push_cast; ring
      rw [e]
      exact ⟨(hR1 _).2 h1, (hf _ h1).trans h2⟩
    | pred n ih =>
      intro z hz
      obtain ⟨h1, h2⟩ := ih z hz
      have e : z + ((-n : ℤ) : ℂ) = z + ((-n - 1 : ℤ) : ℂ) + 1 := by push_cast; ring
      rw [e] at h1 h2
      have h3 := (hR1 _).1 h1
      exact ⟨h3, (hf _ h3).symm.trans h2⟩
  have : Nonempty (ℂ → S) := ⟨f⟩
  choose! ε hε e he hef using hloc
  have hK : IsCompact ((fun t => pt t b) '' Icc (0 : ℝ) 1) := by
    refine isCompact_Icc.image ?_
    have : (fun t => pt t b) = fun t : ℝ => (t : ℂ) + b * Complex.I := by
      ext t; apply Complex.ext <;> simp [pt]
    rw [this]; fun_prop
  obtain ⟨d, hd, hball⟩ := lebesgue_number_lemma_of_metric
    (c := fun t : Icc (0 : ℝ) 1 => ball (pt t b) (ε t)) hK (fun _ => isOpen_ball) (by
      rintro _ ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨⟨t, ht⟩, mem_ball_self (hε t ht)⟩)
  have hball' : ∀ t : ℝ, ∃ i : Icc (0 : ℝ) 1, ball (pt (Int.fract t) b) d ⊆ ball (pt i b) (ε i) :=
    fun t => hball _ ⟨_, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩
  choose i hi using hball'
  let G : ℝ → ℂ → S := fun t z => e (i t) (z + ((-⌊t⌋ : ℤ) : ℂ))
  have hsh : ∀ t : ℝ, ∀ z ∈ ball (pt t b) d, z + ((-⌊t⌋ : ℤ) : ℂ) ∈ ball (pt (Int.fract t) b) d :=
      by
    intro t z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have : z + ((-⌊t⌋ : ℤ) : ℂ) - pt (Int.fract t) b = z - pt t b := by
      apply Complex.ext
      · have := Int.self_sub_floor t
        simp only [pt, Complex.sub_re, Complex.add_re, Complex.intCast_re]
        push_cast; linarith
      · simp [pt]
    rwa [this]
  have hG1 : ∀ t : ℝ, ∀ z ∈ ball (pt t b) d, Sol 𝓛 (G t) (fun w => w * v) z := fun t z hz =>
    Sol.shift (he _ (i t).2 _ (hi t (hsh t z hz)))
  have hG2 : ∀ t : ℝ, ∀ z ∈ ball (pt t b) d, z ∈ R → G t z = f z := fun t z hz hzR => by
    obtain ⟨h1, h2⟩ := hRn (-⌊t⌋) z hzR
    exact (hef _ (i t).2 _ (hi t (hsh t z hz)) h1).trans h2
  -- agreement
  have hag : ∀ t t' : ℝ, |t - t'| < d → ∀ z ∈ ball (pt t b) d ∩ ball (pt t' b) d,
      G t z = G t' z := by
    intro t t' htt z hz
    obtain ⟨w, hwR, h1, h2⟩ := hRd t t' d htt
    exact Sol.eqOn ((convex_ball _ d).inter (convex_ball _ d)).isPreconnected
      (fun z hz => hG1 t z hz.1) (fun z hz => hG1 t' z hz.2) ⟨h1, h2⟩
      ((hG2 t w h1 hwR).trans (hG2 t' w h2 hwR).symm) hz
  have hself : ∀ z : ℂ, |z.im - b| < d → z ∈ ball (pt z.re b) d := fun z hz => by
    rw [mem_ball, dist_pt]; exact hz
  refine ⟨d, hd, fun z => G z.re z, ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩,
    fun z hz hzb => hG2 _ _ (hself z hzb) hz⟩
  · have hz : |z.im - b| < d := by rw [abs_lt]; constructor <;> linarith
    refine (hG1 z.re z (hself z hz)).congr ?_
    filter_upwards [isOpen_ball.mem_nhds (hself z hz),
      (isOpen_lt (f := fun w : ℂ => |w.im - b|) (g := fun _ => d) (by fun_prop)
        continuous_const).mem_nhds hz] with w hw hw'
    exact hag _ _ (im_lt_of_mem_ball hw).2 w ⟨hself w hw', hw⟩
  · have hz : |z.im - b| < d := by rw [abs_lt]; constructor <;> linarith
    show G (z + 1).re (z + 1) = G z.re z
    have hz1 : ∀ w ∈ ball (pt z.re b) d, w + 1 ∈ ball (pt (z + 1).re b) d := fun w hw => by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have : w + 1 - pt (z + 1).re b = w - pt z.re b := by
        apply Complex.ext <;> simp [pt]
      rwa [this]
    obtain ⟨w, hwR, h1, -⟩ := hRd z.re z.re d (by simpa using hd)
    exact Sol.eqOn (e₁ := fun w => G (z + 1).re (w + 1)) (e₂ := G z.re)
        (convex_ball _ d).isPreconnected
      (fun w hw => Sol.shift (hG1 _ _ (hz1 w hw))) (fun w hw => hG1 _ _ hw) h1
      (((hG2 _ _ (hz1 w h1) ((hR1 w).2 hwR)).trans (hf w hwR)).trans (hG2 _ _ h1 hwR).symm)
      (hself z hz)

/-- **a closed geodesic is the middle line of a strip** -/
theorem tube [T2Space S] {v : ℂ} (hv : v ≠ 0) {q : ℝ → S}
    (hq : ∀ t, Sol 𝓛 q (fun t => (t : ℂ) * v) t) (hper : ∀ t, q (t + 1) = q t) :
    ∃ d > 0, ∃ E, Str 𝓛 v E (-d) d ∧ ∀ t : ℝ, E t = q t := by
  have hvn := norm_pos_iff.2 hv
  obtain ⟨d, hd, F, hF, hFq⟩ := glue (𝓛 := 𝓛) (v := v) 0 (fun z => q z.re) {z | z.im = 0}
    (fun z => by simp) (fun z _ => by simpa using hper z.re) (fun t t' d h => by
      refine ⟨pt ((t + t') / 2) 0, rfl, ?_, ?_⟩ <;> rw [mem_ball, dist_pt_pt] <;>
        refine lt_of_le_of_lt ?_ h
      · rw [show (t + t') / 2 - t = -((t - t') / 2) by ring, abs_neg, abs_div, abs_two]
        linarith [abs_nonneg (t - t')]
      · rw [show (t + t') / 2 - t' = (t - t') / 2 by ring, abs_div, abs_two]
        linarith [abs_nonneg (t - t')]) (fun t _ => by
      have hδ := 𝓛.δ_pos (q t)
      refine ⟨𝓛.δ (q t) / ‖v‖, by positivity, fun z => (𝓛.c (q t)).symm ((z - t) * v), ?_, ?_⟩
      · intro z hz
        have hz' : (z - t) * v ∈ ball (0 : ℂ) (𝓛.δ (q t)) := by
          rw [mem_ball_zero_iff, norm_mul, ← lt_div_iff₀ hvn]
          rw [mem_ball, dist_eq_norm] at hz
          exact hz
        exact Sol.chart (b := fun z : ℂ => (z - t) * v) (q t) (by fun_prop) hz'
          (Or.inr (hq t).notMem) (-(t * v)) (Eventually.of_forall fun s => by
            rw [𝓛.k_zero _ (hq t).notMem]; ring)
      · intro z hz hz0
        have hz0' : z.im = 0 := hz0
        have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz0')
        have hI : ∀ s ∈ Ioo (t - 𝓛.δ (q t) / ‖v‖) (t + 𝓛.δ (q t) / ‖v‖),
            Sol 𝓛 (fun s : ℝ => (𝓛.c (q t)).symm (((s : ℂ) - t) * v)) (fun s => (s : ℂ) * v) s := by
          intro s hs
          refine Sol.chart (b := fun s : ℝ => ((s : ℂ) - t) * v) (q t) (by fun_prop) ?_
            (Or.inr (hq t).notMem) (-(t * v)) (Eventually.of_forall fun s => by
              rw [𝓛.k_zero _ (hq t).notMem]; ring)
          rw [mem_ball_zero_iff, norm_mul, ← lt_div_iff₀ hvn, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, abs_lt]
          constructor <;> linarith [hs.1, hs.2]
        have h1 := Sol.eqOn isPreconnected_Ioo hI (fun s _ => hq s) (s₀ := t)
          ⟨by linarith [div_pos hδ hvn], by linarith [div_pos hδ hvn]⟩
          (by simp [𝓛.symm_zero]) (x := z.re) (by
            have := (im_lt_of_mem_ball hz).2
            rw [abs_lt] at this
            constructor <;> linarith)
        show (𝓛.c (q t)).symm ((z - t) * v) = q z.re
        rw [← h1]; simp only; rw [← hzr])
  refine ⟨d, hd, F, by simpa using hF, fun t => ?_⟩
  have := hFq (t : ℂ) (by simp) (by simpa using hd)
  simpa using this

/-! ### Regular disks have bounded radius -/

lemma Str.exp {v : ℂ} (hv : v ≠ 0) {E : ℂ → S} {a b r : ℝ} (h : Str 𝓛 v E a b) {z : ℂ} (hr : 0 < r)
    (h1 : a ≤ z.im - r) (h2 : z.im + r ≤ b) : Exp 𝓛 (E z) (fun w => E (z + w / v)) (r * ‖v‖) := by
  have hvn := norm_pos_iff.2 hv
  have hz : Sol 𝓛 E (fun w => w * v) z := h.sol z (by linarith) (by linarith)
  have hk := 𝓛.k_zero _ hz.notMem
  have hin : ∀ w ∈ ball (0 : ℂ) (r * ‖v‖), Sol 𝓛 (fun w => E (z + w / v))
      (fun w => w ^ (𝓛.k (E z) + 1)) w := fun w hw => by
    have h3 : ‖w / v‖ < r := by rw [norm_div, div_lt_iff₀ hvn]; exact mem_ball_zero_iff.1 hw
    have h4 := (Complex.abs_im_le_norm (w / v)).trans_lt h3
    rw [abs_lt] at h4
    have h5 := h.sol (z + w / v) (by rw [Complex.add_im]; linarith)
      (by rw [Complex.add_im]; linarith)
    have h6 := Sol.comp (g := fun w : ℂ => z + w / v) (t' := w) h5 (by fun_prop)
    refine h6.congr_coord (-(z * v)) (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, hk, zero_add, pow_one]
    field_simp; ring
  refine ⟨?_, fun w hw _ => hin w hw⟩
  have hc : ContinuousAt (fun w => E (z + w / v)) 0 := (hin 0 (mem_ball_self (by positivity))).cont
  have hs : ∀ᶠ w in 𝓝 (0 : ℂ), E (z + w / v) ∈ (𝓛.c (E z)).source := by
    refine hc.eventually ((𝓛.c (E z)).open_source.mem_nhds ?_)
    simp only [zero_div, add_zero]; exact 𝓛.mem _
  have hd : ∀ᶠ w in 𝓝 (0 : ℂ), 𝓛.c (E z) (E (z + w / v)) = w := by
    have hg : Tendsto (fun w : ℂ => z + w / v) (𝓝 0) (𝓝 z) := by
      have : ContinuousAt (fun w : ℂ => z + w / v) 0 := by fun_prop
      simpa [ContinuousAt] using this
    filter_upwards [hg.eventually hz.dev] with w hw
    rw [hw]; field_simp; ring
  filter_upwards [hs, hd] with w h1 h2
  rw [← (𝓛.c (E z)).left_inv h1, h2]

/-- along a bad direction the path tends to a zero -/
lemma tendsto_of_bad {x : S} {e : ℂ → S} {ζ : ℂ} (hb : Bad 𝓛 x e ζ) :
    ∃ y ∈ Z, Tendsto (fun τ => e (ray (𝓛.k x) ζ τ)) (𝓝[<] 1) (𝓝 y) := by
  obtain ⟨y, hy, hev⟩ := hb
  obtain ⟨a, ha⟩ := hev.choice
  refine ⟨y, hy, ?_⟩
  have h2 : Tendsto (fun τ => a τ ^ (𝓛.k y + 1)) (𝓝[<] 1) (𝓝 0) := by
    have h3 : ContinuousAt (fun τ : ℝ => ((τ - 1 : ℝ) : ℂ) * ζ ^ (𝓛.k x + 1)) 1 := by fun_prop
    have h4 := h3.tendsto
    simp only [sub_self, Complex.ofReal_zero, zero_mul] at h4
    exact (h4.mono_left nhdsWithin_le_nhds).congr' (ha.mono fun τ h => h.2.2.symm)
  exact (tendsto_center (𝓛 := 𝓛) y h2).congr' (ha.mono fun τ h => h.2.1.symm)

/-- **regular disks have bounded radius** on a compact surface with a zero -/
theorem exists_radius [T2Space S] [CompactSpace S] [PreconnectedSpace S] (𝓛 : FlatLoc S Z)
    (hZ : Z.Nonempty) : ∃ D > 0, ∀ y ∉ Z, ∀ e, ¬ Exp 𝓛 y e D := by
  have key : ∀ y : S, ∃ O ∈ 𝓝 y, ∃ D > 0, ∀ y' ∈ O, y' ∉ Z → ∀ e, ¬ Exp 𝓛 y' e D := by
    intro y
    have hmap : ∀ r > 0, r ≤ 𝓛.δ y → (𝓛.c y).source ∩ 𝓛.c y ⁻¹' ball 0 r ∈ 𝓝 y := fun r hr _ =>
      ((𝓛.c y).isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨𝓛.mem y, by rw [mem_preimage, 𝓛.c_self]; exact mem_ball_self hr⟩
    by_cases hy : y ∈ Z
    · refine ⟨_, hmap _ (𝓛.δ_pos y) le_rfl, 𝓛.δ y ^ (𝓛.k y + 1) + 1,
        by have := 𝓛.δ_pos y; positivity, ?_⟩
      rintro y' ⟨hs, hb⟩ hy' e he
      set a := 𝓛.c y y' with ha
      have hb' : ‖a‖ < 𝓛.δ y := mem_ball_zero_iff.1 hb
      have hya : y' = (𝓛.c y).symm a := ((𝓛.c y).left_inv hs).symm
      have hk := 𝓛.k_zero y' hy'
      have ha0 : a ≠ 0 := fun h => hy' (by rw [hya, h, 𝓛.symm_zero]; exact hy)
      set N := 𝓛.k y with hN
      -- the path towards the zero
      have hq : ∀ t ∈ Icc (0 : ℝ) 1, Sol 𝓛 (fun t : ℝ => e (-((t : ℂ) * a ^ (N + 1))))
          (fun t => ((t - 0 : ℝ) : ℂ) * (-a ^ (N + 1))) t := by
        intro t ht
        have hin : -((t : ℂ) * a ^ (N + 1)) ∈ ball (0 : ℂ) (𝓛.δ y ^ (N + 1) + 1) := by
          rw [mem_ball_zero_iff, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ht.1, norm_pow]
          have : t * ‖a‖ ^ (N + 1) ≤ 1 * 𝓛.δ y ^ (N + 1) := by gcongr; exact ht.2
          linarith
        have h1 : Sol 𝓛 e (fun w => w ^ (𝓛.k y' + 1)) (-((t : ℂ) * a ^ (N + 1))) := by
          by_cases h0 : -((t : ℂ) * a ^ (N + 1)) = 0
          · rw [h0]; exact he.sol_zero hy'
          · exact he.sol _ hin h0
        have h2 := Sol.comp (g := fun t : ℝ => -((t : ℂ) * a ^ (N + 1))) (t' := t) h1 (by fun_prop)
        refine h2.congr_coord 0 (Eventually.of_forall fun s => ?_)
        simp only [Function.comp_apply, hk]; push_cast; ring
      have h0 : e (-(((0 : ℝ) : ℂ) * a ^ (N + 1))) = (𝓛.c y).symm a := by
        simp [he.zero, hya.symm]
      have h3 := path_in_chart (𝓛 := 𝓛) y (q := fun t : ℝ => e (-((t : ℂ) * a ^ (N + 1))))
        (a := a) (v := -a ^ (N + 1)) (t₁ := 0) (t₂ := 1) one_pos
        (fun t ht => hq t ⟨ht.1, ht.2.le⟩) h0 (fun t ht => by
          rw [show a ^ (N + 1) + ((t - 0 : ℝ) : ℂ) * -a ^ (N + 1) = ((1 - t : ℝ) : ℂ) * a ^ (N + 1)
              by
            push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [ht.2]), norm_pow]
          calc (1 - t) * ‖a‖ ^ (N + 1) ≤ 1 * ‖a‖ ^ (N + 1) := by gcongr; linarith [ht.1]
            _ < _ := by rw [one_mul]; gcongr) (Or.inr fun t ht => by
          rw [show a ^ (N + 1) + ((t - 0 : ℝ) : ℂ) * -a ^ (N + 1) = ((1 - t : ℝ) : ℂ) * a ^ (N + 1)
              by
            push_cast; ring]
          exact mul_ne_zero (by exact_mod_cast (sub_pos.2 ht.2).ne') (pow_ne_zero _ ha0))
      obtain ⟨β, hβ⟩ := h3
      have h4 : Tendsto (fun t : ℝ => e (-((t : ℂ) * a ^ (N + 1)))) (𝓝[<] 1) (𝓝 y) := by
        have h5 : Tendsto (fun t => β t ^ (N + 1)) (𝓝[<] 1) (𝓝 0) := by
          have h6 : ContinuousAt (fun t : ℝ => a ^ (N + 1) + ((t - 0 : ℝ) : ℂ) * -a ^ (N + 1)) 1 :=
              by
            fun_prop
          have h7 := h6.tendsto
          simp only [sub_zero, Complex.ofReal_one, one_mul, add_neg_cancel] at h7
          refine (h7.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [Ico_mem_nhdsLT one_pos] with t ht
          rw [hN, (hβ t ht).2.1]; simp [hN]
        refine (tendsto_center (𝓛 := 𝓛) y h5).congr' ?_
        filter_upwards [Ico_mem_nhdsLT one_pos] with t ht
        exact (hβ t ht).2.2.symm
      have h8 := (hq 1 ⟨zero_le_one, le_rfl⟩)
      exact h8.notMem (tendsto_nhds_unique (h8.cont.tendsto.mono_left nhdsWithin_le_nhds) h4 ▸ hy)
    · obtain ⟨e₀, ζ, hζ, he₀, hbad⟩ := exists_bad (𝓛 := 𝓛) hZ hy
      have hζn := norm_pos_iff.2 hζ
      have hk := 𝓛.k_zero y hy
      have hg := he₀.germ
      obtain ⟨r, hr, hrg⟩ := Metric.eventually_nhds_iff_ball.1 hg
      set r' := min r (min (𝓛.δ y) ‖ζ‖) with hr'
      have hr'0 : 0 < r' := lt_min hr (lt_min (𝓛.δ_pos y) hζn)
      refine ⟨_, hmap r' hr'0 ((min_le_right _ _).trans (min_le_left _ _)), 2 * ‖ζ‖ + 1,
        by positivity, ?_⟩
      rintro y' ⟨hs, hb⟩ hy' e he
      set a := 𝓛.c y y' with ha
      have hb' : ‖a‖ < r' := mem_ball_zero_iff.1 hb
      have har : ‖a‖ < r := hb'.trans_le (min_le_left _ _)
      have haζ : ‖a‖ < ‖ζ‖ := hb'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hya : e₀ a = y' := by
        rw [hrg a (mem_ball_zero_iff.2 har)]; exact (𝓛.c y).left_inv hs
      have hk' := 𝓛.k_zero y' hy'
      have hsol : ∀ w ∈ ball (0 : ℂ) (2 * ‖ζ‖ + 1), Sol 𝓛 e (fun w => w ^ (𝓛.k y' + 1)) w :=
        fun w hw => by
          by_cases h0 : w = 0
          · rw [h0]; exact he.sol_zero hy'
          · exact he.sol _ hw h0
      have hsh : ∀ w, ‖w‖ ≤ ‖ζ‖ → Sol 𝓛 (fun w => e (w - a)) (fun w => w ^ (𝓛.k y + 1)) w := by
        intro w hw
        have h1 := Sol.comp (g := fun w : ℂ => w - a) (t' := w) (hsol (w - a) (by
          rw [mem_ball_zero_iff]
          linarith [norm_sub_le w a])) (by fun_prop)
        refine h1.congr_coord a (Eventually.of_forall fun s => ?_)
        simp only [Function.comp_apply, hk, hk']; ring
      have heq : EqOn e₀ (fun w => e (w - a)) (ball 0 ‖ζ‖) := by
        refine Sol.eqOn (convex_ball _ _).isPreconnected (fun w hw => ?_)
          (fun w hw => hsh w (mem_ball_zero_iff.1 hw).le) (mem_ball_zero_iff.2 haζ) ?_
        · by_cases h0 : w = 0
          · rw [h0]; exact he₀.sol_zero hy
          · exact he₀.sol _ hw h0
        · simp [hya, he.zero]
      obtain ⟨p, hp, hlim⟩ := tendsto_of_bad hbad
      have hζs := hsh ζ le_rfl
      have h2 : Tendsto (fun τ => e₀ (ray (𝓛.k y) ζ τ)) (𝓝[<] 1) (𝓝 (e (ζ - a))) := by
        have h3 : Tendsto (fun τ => ray (𝓛.k y) ζ τ) (𝓝[<] 1) (𝓝 ζ) := by
          have := (continuous_ray (𝓛.k y) ζ).continuousAt (x := 1)
          have := this.tendsto
          rw [ray_one] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine (hζs.cont.tendsto.comp h3).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT one_pos] with τ hτ
        exact (heq (mem_ball_zero_iff.2 (norm_ray_lt _ hζ hτ.1.le hτ.2))).symm
      exact hζs.notMem (tendsto_nhds_unique h2 hlim ▸ hp)
  choose O hO D hD h using key
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover O fun y _ => hO y
  have htn : t.Nonempty := by
    obtain ⟨z, -⟩ := hZ
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (ht (mem_univ z))
    exact ⟨y, hy⟩
  refine ⟨t.sup' htn D, ?_, fun y hy e he => ?_⟩
  · obtain ⟨y, hy⟩ := htn
    exact (hD y).trans_le (Finset.le_sup' D hy)
  · obtain ⟨y₁, hy₁, hyO⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact h y₁ y hyO hy e (he.mono (Finset.le_sup' D hy₁))

/-- **strips have bounded height** -/
lemma Str.height_le {D : ℝ} (hD : ∀ y ∉ Z, ∀ e, ¬ Exp 𝓛 y e D) {v : ℂ} (hv : v ≠ 0) {E : ℂ → S}
    {a b : ℝ} (h : Str 𝓛 v E a b) (hab : a < b) : (b - a) * ‖v‖ < 2 * D := by
  have hvn := norm_pos_iff.2 hv
  by_contra hcon
  have h1 := h.exp hv (z := pt 0 ((a + b) / 2)) (r := (b - a) / 2) (by linarith)
    (by simp only [pt]; linarith) (by simp only [pt]; linarith)
  refine hD _ (h.sol _ ?_ ?_).notMem _ (h1.mono ?_)
  · simp only [pt]; linarith
  · simp only [pt]; linarith
  · linarith

lemma convex_strip (a b : ℝ) : Convex ℝ {z : ℂ | a < z.im ∧ z.im < b} := by
  have h1 : {z : ℂ | a < z.im ∧ z.im < b} = Complex.imLm ⁻¹' Ioo a b := rfl
  rw [h1]
  exact (convex_Ioo a b).linear_preimage _

/-- strips agree when they agree at one point -/
lemma Str.eqOn [T2Space S] {v : ℂ} {E E' : ℂ → S} {a b : ℝ} (h : Str 𝓛 v E a b)
    (h' : Str 𝓛 v E' a b) {z₀ : ℂ} (h1 : a < z₀.im) (h2 : z₀.im < b) (h0 : E z₀ = E' z₀) {z : ℂ}
    (h3 : a < z.im) (h4 : z.im < b) : E z = E' z :=
  Sol.eqOn (convex_strip a b).isPreconnected (fun z hz => h.sol z hz.1 hz.2)
    (fun z hz => h'.sol z hz.1 hz.2) (s₀ := z₀) ⟨h1, h2⟩ h0 (show z ∈ _ from ⟨h3, h4⟩)

/-- (D) the strip continues across the point `t` of its upper boundary line -/
def GoodTop (𝓛 : FlatLoc S Z) (v : ℂ) (E : ℂ → S) (b t : ℝ) : Prop :=
  ∃ ε > 0, ∃ e : ℂ → S, (∀ z ∈ ball (pt t b) ε, Sol 𝓛 e (fun w => w * v) z) ∧
    ∀ z ∈ ball (pt t b) ε, z.im < b → e z = E z

/-- (D) **the strip meets a zero at the point `t` of its upper boundary line**: near this point it
is a half disk in the natural chart of the zero -/
def BadTop (𝓛 : FlatLoc S Z) (v : ℂ) (E : ℂ → S) (b t : ℝ) (y : S) (A : ℂ) (ρ : ℝ) : Prop :=
  y ∈ Z ∧ A ^ (𝓛.k y + 1) = -Complex.I * v ∧ 0 < ρ ∧ ρ * ‖v‖ ≤ 𝓛.δ y ^ (𝓛.k y + 1) ∧
    ∀ w : ℂ, w.im < 0 → ‖w‖ < ρ →
      E (pt t b + w) = (𝓛.c y).symm (A * (w * Complex.I) ^ (((𝓛.k y + 1 : ℕ) : ℂ)⁻¹))

/-- a strip that continues across all points of its upper boundary line is not maximal -/
theorem Str.extend [T2Space S] {v : ℂ} {E : ℂ → S} {a b : ℝ} (h : Str 𝓛 v E a b) (hab : a < b)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, GoodTop 𝓛 v E b t) :
    ∃ b' > b, ∃ F, Str 𝓛 v F a b' ∧ ∀ z : ℂ, a < z.im → z.im < b → F z = E z := by
  obtain ⟨d, hd, F, hF, hFE⟩ := glue (𝓛 := 𝓛) (v := v) b E {z | a < z.im ∧ z.im < b}
    (fun z => by simp) (fun z hz => h.per z hz.1 hz.2) (fun t t' d htt => by
      set η := min ((b - a) / 2) ((d - |t - t'|) / 2) with hη
      have hη0 : 0 < η := lt_min (by linarith) (by linarith)
      have hη1 : η ≤ (b - a) / 2 := min_le_left _ _
      have hη2 : η ≤ (d - |t - t'|) / 2 := min_le_right _ _
      refine ⟨pt ((t + t') / 2) (b - η), ⟨by simp only [pt]; linarith, by simp only [pt]; linarith⟩,
        ?_, ?_⟩
      · rw [mem_ball]
        have h1 := dist_triangle (pt ((t + t') / 2) (b - η)) (pt ((t + t') / 2) b) (pt t b)
        have h2 : dist (pt ((t + t') / 2) (b - η)) (pt ((t + t') / 2) b) = η := by
          have := dist_pt (pt ((t + t') / 2) (b - η)) b
          simp only [pt] at this ⊢
          rw [this, show b - η - b = -η by ring, abs_neg, abs_of_pos hη0]
        rw [h2, dist_pt_pt, show (t + t') / 2 - t = -((t - t') / 2) by ring, abs_neg, abs_div,
          abs_two] at h1
        linarith [abs_nonneg (t - t')]
      · rw [mem_ball]
        have h1 := dist_triangle (pt ((t + t') / 2) (b - η)) (pt ((t + t') / 2) b) (pt t' b)
        have h2 : dist (pt ((t + t') / 2) (b - η)) (pt ((t + t') / 2) b) = η := by
          have := dist_pt (pt ((t + t') / 2) (b - η)) b
          simp only [pt] at this ⊢
          rw [this, show b - η - b = -η by ring, abs_neg, abs_of_pos hη0]
        rw [h2, dist_pt_pt, show (t + t') / 2 - t' = (t - t') / 2 by ring, abs_div,
          abs_two] at h1
        linarith [abs_nonneg (t - t')]) (fun t ht => by
      obtain ⟨ε, hε, e, h1, h2⟩ := hg t ht
      exact ⟨ε, hε, e, h1, fun z hz hzR => h2 z hz hzR.2⟩)
  have hFE' : ∀ z : ℂ, a < z.im → b - d < z.im → z.im < b → F z = E z := fun z h1 h2 h3 =>
    hFE z ⟨h1, h3⟩ (by rw [abs_lt]; constructor <;> linarith)
  let G : ℂ → S := fun z => if z.im < b then E z else F z
  have hG1 : ∀ z : ℂ, z.im < b → G =ᶠ[𝓝 z] E := fun z hz => by
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz] with w hw
    simp only [G, show w.im < b from hw, ↓reduceIte]
  have hG2 : ∀ z : ℂ, b ≤ z.im → G =ᶠ[𝓝 z] F := fun z hz => by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show max a (b - d) < z.im from max_lt (by linarith) (by linarith))] with w hw
    have hw' : max a (b - d) < w.im := hw
    by_cases h1 : w.im < b
    · simp only [G, h1, ↓reduceIte]
      exact (hFE' w ((le_max_left _ _).trans_lt hw') ((le_max_right _ _).trans_lt hw') h1).symm
    · simp only [G, h1, ↓reduceIte]
  refine ⟨b + d, by linarith, G, ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩, fun z h1 h2 =>
    (hG1 z h2).self_of_nhds⟩
  · rcases lt_or_ge z.im b with h3 | h3
    · exact (h.sol z h1 h3).congr (hG1 z h3)
    · exact (hF.sol z (by linarith) h2).congr (hG2 z h3)
  · rcases lt_or_ge z.im b with h3 | h3
    · rw [(hG1 z h3).self_of_nhds, (hG1 (z + 1) (by simpa using h3)).self_of_nhds]
      exact h.per z h1 h3
    · rw [(hG2 z h3).self_of_nhds, (hG2 (z + 1) (by simpa using h3)).self_of_nhds]
      exact hF.per z (by linarith) h2

end Sat18Cnt
end RationalBilliards
