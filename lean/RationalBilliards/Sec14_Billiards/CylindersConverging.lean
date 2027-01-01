/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.GeodesicsAndStrips

/-!
# Cylinders of converging surfaces

Paper, Proposition 14.1, step "Continuity" (tex 5375–5405), for a sequence `a n → a₀` of
translation structures on one marked surface.

* `Persisted`: a cylinder of `a n` whose band contains the continuation of the inner strip of a
  cylinder of `a₀`; `Conv.persist`: it exists for large `n`; `Persisted.unique`: it is unique;
* `Conv.cyl_limit`: "Conversely, take central trajectories of any sequence of
  bounded-circumference cylinders.  … their heights are bounded below … a subsequence tends to a
  regular closed geodesic of positive length, possibly traversed repeatedly.  … The approximating
  trajectories eventually lie inside a persisting inner annulus";
* `Conv.upper`: "Two different approximating cylinders cannot tend to the same maximal cylinder".
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

lemma Close.mono {ψ : ℂ → ℂ} {h' ε ε' : ℝ} (h : Close ψ h' ε) (hε : ε ≤ ε') : Close ψ h' ε' :=
  ⟨fun w h1 h2 => (h.near w h1 h2).trans_le hε, h.add_one, h.inj, fun u h1 h2 => by
    obtain ⟨w, e1, e2, e3, e4⟩ := h.surj u (by linarith) (by linarith)
    exact ⟨w, e1, e2, e3, e4.trans_le hε⟩⟩

lemma Close.add_int {ψ : ℂ → ℂ} {h' ε : ℝ} (h : Close ψ h' ε) (k : ℤ) (w : ℂ) :
    ψ (w + k) = ψ w + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have := h.add_one (w + (i : ℤ))
    push_cast at this ih ⊢
    rw [← add_assoc, this, ih, add_assoc]
  | pred i ih =>
    have := h.add_one (w + ((-i - 1 : ℤ) : ℂ))
    push_cast at this ih ⊢
    rw [show w + (-(i : ℂ) - 1) + 1 = w + -(i : ℂ) by ring, ih] at this
    linear_combination -this

section Surface

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) the cylinder `c` contains the continuation of the inner part of the strip `E`, `|im z| < h₀`
(tex 5376–5383) -/
def Persisted {α : TranslationStructure S₀ p₀ κ} (𝓛 : FlatLoc S₀ (range p₀)) (v : ℂ) (E : ℂ → S₀)
    (h₀ ε : ℝ) (c : Cylinder α) : Prop :=
  ∃ (h' : ℝ) (v' : ℂ) (F : ℂ → S₀) (ψ : ℂ → ℂ), h₀ - ε < h' ∧ 0 < h' ∧ h' < h₀ ∧
    Str 𝓛 v' F (-h') h' ∧ ‖v' - v‖ < ε ∧ (∀ w, F w = E (ψ w)) ∧ Close ψ h' ε ∧
    (∀ z : ℂ, -h' < z.im → z.im < h' → Once F z) ∧
    (∀ z : ℂ, -h' < z.im → z.im < h' → F z ∈ c.band) ∧ (c.vec = v' ∨ c.vec = -v')

lemma Persisted.mono {α : TranslationStructure S₀ p₀ κ} {𝓛 : FlatLoc S₀ (range p₀)} {v : ℂ}
    {E : ℂ → S₀} {h₀ ε ε' : ℝ} {c : Cylinder α} (h : Persisted 𝓛 v E h₀ ε c) (hε : ε ≤ ε') :
    Persisted 𝓛 v E h₀ ε' c := by
  obtain ⟨h', v', F, ψ, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  exact ⟨h', v', F, ψ, by linarith, e2, e3, e4, e5.trans_le hε, e6, e7.mono hε, e8⟩

/-- **the persisted cylinder is unique**, if `ε` is small for the strip -/
theorem Persisted.unique [Nonempty (Fin m)] {α : TranslationStructure S₀ p₀ κ}
    {𝓛 : FlatLoc S₀ (range p₀)} {v : ℂ} (hv : v ≠ 0) {E : ℂ → S₀} {h₀ ε : ℝ} (hε : 0 < ε)
    (h1 : 8 * ε ≤ h₀) (h2 : 8 * ε ≤ ‖v‖) (h3 : 16 * ε ≤ ‖v‖ * h₀) {c c' : Cylinder α}
    (h : Persisted 𝓛 v E h₀ ε c) (h' : Persisted 𝓛 v E h₀ ε c') : c = c' := by
  obtain ⟨r, u, F, ψ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  obtain ⟨r', u', F', ψ', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h'
  have hvn := norm_pos_iff.2 hv
  obtain ⟨w, w1, w2, w3, w4⟩ := a7.surj 0 (by simp; linarith) (by simp; linarith)
  obtain ⟨w', w1', w2', w3', w4'⟩ := b7.surj 0 (by simp; linarith) (by simp; linarith)
  rw [sub_zero] at w4 w4'
  have hun : ‖v‖ / 2 ≤ ‖u‖ := by
    have := norm_sub_norm_le v u
    rw [norm_sub_rev] at this
    linarith
  have hu : u ≠ 0 := norm_pos_iff.1 (by linarith)
  have hq : ‖u' / u - 1‖ ≤ 4 * ε / ‖v‖ := by
    rw [div_sub_one hu, norm_div, div_le_div_iff₀ (by linarith) hvn]
    have : ‖u' - u‖ ≤ 2 * ε := by
      have := norm_sub_le (u' - v) (u - v)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    nlinarith
  have hq1 : 4 * ε / ‖v‖ ≤ 1 / 2 := by rw [div_le_iff₀ hvn]; linarith
  have hq2 : 4 * ε / ‖v‖ ≤ h₀ / 4 := by rw [div_le_iff₀ hvn]; nlinarith
  have hre := (Complex.abs_re_le_norm (u' / u - 1)).trans (hq.trans hq1)
  have him := (Complex.abs_im_le_norm (u' / u - 1)).trans (hq.trans hq2)
  have hwi := (Complex.abs_im_le_norm w).trans w4.le
  rw [Complex.sub_re, Complex.one_re, abs_le] at hre
  rw [Complex.sub_im, Complex.one_im, sub_zero, abs_le] at him
  rw [abs_le] at hwi
  have e0 : F' w' = F w := by rw [a6, b6, w3, w3']
  have huu : u' = u := by
    refine a4.period_eq (range_nonempty p₀) hu a8 (γ := fun t : ℝ => F' (w' + t)) (w := w)
      (fun t => b4.line w1' w2' t) ?_ (fun t ht => ?_) (by simpa using e0) w1 w2 (by linarith)
      (by linarith) (by linarith)
    · simpa using b4.per w' w1' w2'
    · simpa using b8 w' w1' w2' t ht
  rw [huu] at b10
  exact Cylinder.eq_of_mem a10 b10 (a9 w w1 w2) (e0 ▸ b9 w' w1' w2')

variable {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}
  {𝓛 : ℕ → FlatLoc S₀ (range p₀)} {𝓛₀ : FlatLoc S₀ (range p₀)}

/-- **cylinders persist** (tex 5376–5383) -/
theorem _root_.RationalBilliards.Sec13.Conv.persist [Nonempty (Fin m)] (h : Conv a a₀)
    (h𝓛₀ : IsNatural a₀ 𝓛₀) (h𝓛 : ∀ n, IsNatural (a n) (𝓛 n)) {D : Cylinder a₀} {E : ℂ → S₀}
    {h₀ : ℝ} (hP : Param 𝓛₀ D E h₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ c : Cylinder (a n), Persisted (𝓛 n) D.vec E h₀ ε c := by
  have hh := hP.pos
  have hv := D.vec_ne
  have hvn := norm_pos_iff.2 hv
  set δ := min ε h₀ / 2 with hδ
  have hm : 0 < min ε h₀ := lt_min hε hh
  have hδ0 : 0 < δ := half_pos hm
  have hδ1 : δ < ε := by linarith [min_le_left ε h₀]
  have hδ2 : 2 * δ ≤ h₀ := by linarith [min_le_right ε h₀]
  set ε₁ := min δ ‖D.vec‖ with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hδ0 hvn
  have hε₁1 : ε₁ ≤ δ := min_le_left _ _
  filter_upwards [h.persist_strip h𝓛₀ h𝓛 hv hP.str (h' := h₀ - δ) (by linarith) (by linarith) hε₁0]
    with n ⟨v', F, ψ, hF, hv', hFE, hψ⟩
  have hv'0 : v' ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg] at hv'
    exact absurd (hv'.trans_le (min_le_right _ _)) (lt_irrefl _)
  have him : ∀ z : ℂ, -(h₀ - δ) < z.im → z.im < h₀ - δ → -h₀ < (ψ z).im ∧ (ψ z).im < h₀ := by
    intro z h1 h2
    have h3 := (Complex.abs_im_le_norm (ψ z - z)).trans_lt (hψ.near z h1 h2)
    rw [Complex.sub_im, abs_lt] at h3
    constructor <;> linarith
  have hon : ∀ z : ℂ, -(h₀ - δ) < z.im → z.im < h₀ - δ → Once F z := by
    intro z h1 h2 t ht e
    have h1' : -(h₀ - δ) < (z + t).im := by simpa using h1
    have h2' : (z + t).im < h₀ - δ := by simpa using h2
    rw [hFE, hFE] at e
    obtain ⟨k, hk⟩ := hP.str.injective (range_nonempty p₀)
        hv hP.once (him z h1 h2).1 (him z h1 h2).2
      (him _ h1' h2').1 (him _ h1' h2').2 e.symm
    rw [← hψ.add_int] at hk
    have h5 := hψ.inj _ _ h1' h2' (by simpa using h1) (by simpa using h2) hk
    have h6 : (t : ℂ) = ((k : ℝ) : ℂ) := by push_cast; exact add_left_cancel h5
    have h7 : t = k := by exact_mod_cast h6
    rw [h7] at ht
    have h8 : 0 < k := by exact_mod_cast ht.1
    have h9 : k < 1 := by exact_mod_cast ht.2
    omega
  have h00 : -(h₀ - δ) < (0 : ℂ).im ∧ (0 : ℂ).im < h₀ - δ := by simp; linarith
  have hcore : ∀ z : ℂ, -(h₀ - δ) < z.im → z.im < h₀ - δ → F z ∈ core (a n) v' := fun z h1 h2 =>
    hF.subset_core (h𝓛 n) hv'0 h00.1 h00.2 (hon 0 h00.1 h00.2) h1 h2
  have hx := hcore 0 h00.1 h00.2
  refine ⟨mkCyl hv'0 hx, h₀ - δ, v', F, ψ, by linarith, by linarith, by linarith, hF,
    hv'.trans_le (hε₁1.trans hδ1.le), hFE, hψ.mono (hε₁1.trans hδ1.le), hon, fun z h1 h2 => ?_,
    mkCyl_vec hv'0 hx⟩
  refine hF.subset_band' _ (mkCyl_vec hv'0 hx) hcore h00.1 h00.2 ?_ h1 h2
  rw [mkCyl_band]; exact mem_connectedComponentIn hx

/-- (D) the cylinder `c` contains a strip of height `2 h` -/
def Tall {α : TranslationStructure S₀ p₀ κ} (𝓛 : FlatLoc S₀ (range p₀)) (c : Cylinder α) (h : ℝ) :
    Prop := ∃ E, Str 𝓛 c.vec E (-h) h ∧ Once E 0 ∧ E 0 ∈ c.band

/-- the limit of cylinders, when the limit vector is a positive multiple of the core vector -/
lemma _root_.RationalBilliards.Sec13.Conv.cyl_limit_aux [Nonempty (Fin m)] (h : Conv a a₀)
    (h𝓛₀ : IsNatural a₀ 𝓛₀) (h𝓛 : ∀ n, IsNatural (a n) (𝓛 n)) (l : Filter ℕ) (hl : l ≤ atTop)
    {v : ℕ → ℂ} {F : ℕ → ℂ → S₀} {r : ℝ} (hr : 0 < r) (hF : ∀ᶠ n in l,
        Str (𝓛 n) (v n) (F n) (-r) r ∧
      Once (F n) 0) {D : Cylinder a₀} {k : ℕ} (hk : 0 < k) (hv : Tendsto v l (𝓝 (k * D.vec)))
    {x : S₀} (hx : x ∈ D.band) (hlim : Tendsto (fun n => F n 0) l (𝓝 x)) {E : ℂ → S₀} {h₀ : ℝ}
    (hP : Param 𝓛₀ D E h₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ c : Cylinder (a n), (c.vec = v n ∨ c.vec = -v n) → F n 0 ∈ c.band →
      Persisted (𝓛 n) D.vec E h₀ ε c := by
  obtain ⟨z₀, hz1, hz2, hzx⟩ := hP.surj x hx
  have hD := D.vec_ne
  have hDn := norm_pos_iff.2 hD
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set η := (h₀ - |z₀.im|) / 4 with hη
  have hz3 : |z₀.im| < h₀ := abs_lt.2 ⟨hz1, hz2⟩
  have hη0 : 0 < η := by rw [hη]; linarith
  set ρ := min η (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hη0 (by norm_num)
  set ε₁ := min (min ε η) (min (‖D.vec‖ / 2) (‖D.vec‖ * ρ / (4 * k))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (lt_min hε hη0) (lt_min (by linarith) (by positivity))
  have q1 : ε₁ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : ε₁ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have q3 : ε₁ ≤ ‖D.vec‖ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have q4 : ε₁ * (4 * k) ≤ ‖D.vec‖ * ρ := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hnear : E '' ball z₀ η ∈ 𝓝 x := by
    rw [← hzx]
    exact nhds_le_map hD (hP.str.sol z₀ hz1 hz2) (mem_map.2
      (mem_of_superset (ball_mem_nhds z₀ hη0) (subset_preimage_image E _)))
  have hvn : ∀ᶠ n in l, ‖v n - k * D.vec‖ < ‖D.vec‖ * ρ / 4 := by
    have := hv.eventually (ball_mem_nhds _ (show 0 < ‖D.vec‖ * ρ / 4 by positivity))
    simpa only [mem_ball, dist_eq_norm] using this
  filter_upwards [hF, hl (h.persist h𝓛₀ h𝓛 hP hε₁0), hlim hnear, hvn] with n ⟨hFn, honn⟩ ⟨c',
      hc'⟩ hn4 hn5
    c hc hcF
  have hc'' := hc'
  obtain ⟨h', u, G, ψ, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hc'
  obtain ⟨ζ, hζ, hζe⟩ := hn4
  rw [mem_ball, dist_eq_norm] at hζ
  have hζi := (Complex.abs_im_le_norm (ζ - z₀)).trans_lt hζ
  rw [Complex.sub_im, abs_lt] at hζi
  have hz4 := neg_abs_le z₀.im
  have hz5 := le_abs_self z₀.im
  have hη4 : 4 * η = h₀ - |z₀.im| := by rw [hη]; ring
  obtain ⟨w, w1, w2, w3, w4⟩ := b7.surj ζ (by linarith) (by linarith)
  have hwi := (Complex.abs_im_le_norm (w - ζ)).trans_lt w4
  rw [Complex.sub_im, abs_lt] at hwi
  have e0 : F n 0 = G w := by rw [b6, w3]; exact hζe.symm
  have hun : ‖D.vec‖ / 2 ≤ ‖u‖ := by
    have := norm_sub_norm_le D.vec u
    rw [norm_sub_rev] at this
    linarith
  have hu : u ≠ 0 := norm_pos_iff.1 (by linarith)
  have hq : ‖v n / u - k‖ ≤ ρ := by
    have e1 : v n / u - k = (v n - k * u) / u := by field_simp
    rw [e1, norm_div, div_le_iff₀ (by linarith)]
    have e2 : v n - k * u = (v n - k * D.vec) - k * (u - D.vec) := by ring
    have e3 := norm_sub_le (v n - k * D.vec) (k * (u - D.vec))
    rw [← e2, norm_mul, Complex.norm_natCast] at e3
    have e4 : (k : ℝ) * ‖u - D.vec‖ ≤ k * ε₁ := mul_le_mul_of_nonneg_left b5.le hkR.le
    nlinarith
  have hre := (Complex.abs_re_le_norm (v n / u - k)).trans (hq.trans (min_le_right _ _))
  have him := (Complex.abs_im_le_norm (v n / u - k)).trans (hq.trans (min_le_left _ _))
  rw [Complex.sub_re, Complex.natCast_re, abs_le] at hre
  rw [Complex.sub_im, Complex.natCast_im, sub_zero, abs_le] at him
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0r : -r < (0 : ℂ).im ∧ (0 : ℂ).im < r := by simpa using hr
  have huu : v n = u := by
    refine b4.period_eq (range_nonempty p₀) hu b8 (γ := fun t : ℝ => F n (0 + t)) (w := w)
      (fun t => hFn.line h0r.1 h0r.2 t) ?_ (fun t ht => ?_) (by simpa using e0) w1 w2 (by linarith)
      (by linarith) (by linarith)
    · simpa using hFn.per 0 h0r.1 h0r.2
    · simpa using honn t ht
  rw [huu] at hc
  have : c = c' := Cylinder.eq_of_mem hc b10 hcF (e0 ▸ b9 w w1 w2)
  rw [this]
  exact hc''.mono q1

/-- **limits of cylinders whose heights are bounded below** (tex 5394–5402) -/
theorem _root_.RationalBilliards.Sec13.Conv.cyl_limit [Nonempty (Fin m)] (h : Conv a a₀)
    (h𝓛₀ : IsNatural a₀ 𝓛₀) (h𝓛 : ∀ n, IsNatural (a n) (𝓛 n)) (l : Ultrafilter ℕ)
    (hl : (l : Filter ℕ) ≤ atTop) {η : ℝ} (hη : 0 < η) (hth : ∀ᶠ n in atTop, Thick (a n) η) {B : ℝ}
    {v : ℕ → ℂ} {F : ℕ → ℂ → S₀} {r : ℝ} (hr : 0 < r)
    (hC : ∀ᶠ n in l, ∃ c : Cylinder (a n), c.vec = v n ∧ ‖v n‖ ≤ B ∧
      Str (𝓛 n) (v n) (F n) (-r) r ∧ Once (F n) 0) :
    ∃ D : Cylinder a₀, ∀ E h₀, Param 𝓛₀ D E h₀ → ∀ ε > 0,
      ∀ᶠ n in l, ∀ c : Cylinder (a n), c.vec = v n → F n 0 ∈ c.band →
        Persisted (𝓛 n) D.vec E h₀ ε c := by
  -- the limit vector
  have hbd : ∀ᶠ n in l, v n ∈ closedBall (0 : ℂ) B := by
    filter_upwards [hC] with n ⟨c, _, h2, _⟩
    exact mem_closedBall_zero_iff.2 h2
  obtain ⟨v₀, -, hv₀⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (l.map v)
    (le_principal_iff.2 hbd)
  have hv : Tendsto v l (𝓝 v₀) := hv₀
  have hlb : ∀ᶠ n in l, η ≤ ‖v n‖ := by
    filter_upwards [hC, hl hth] with n ⟨c, h1, _⟩ hn
    obtain ⟨s, hs, ⟨γ, hγ⟩, -⟩ := c.exists_charge (h𝓛 n)
    have h2 := hn _ ⟨γ, _, hγ, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1, h1] at h2
    nlinarith [norm_nonneg (v n), hs.2]
  have hv00 : v₀ ≠ 0 := norm_pos_iff.1 (hη.trans_le (ge_of_tendsto hv.norm hlb))
  -- the limit geodesic
  obtain ⟨F₀, hF₀, hlim⟩ := h.strip_limit h𝓛₀ h𝓛 l hl hv hv00 (F := F) (A := -r) (B := r)
    (hC.mono fun n ⟨c, _, _, h3, _⟩ => h3)
  have h0r : -r < (0 : ℂ).im ∧ (0 : ℂ).im < r := by simpa using hr
  obtain ⟨k, hk, hx⟩ := hF₀.exists_primitive h𝓛₀ hv00 h0r.1 h0r.2
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hvk : v₀ / k ≠ 0 := div_ne_zero hv00 hkC
  have hl0 : Tendsto (fun n => F n 0) l (𝓝 (F₀ 0)) := hlim 0 h0r.1 h0r.2 _ tendsto_const_nhds
  have hxD : F₀ 0 ∈ (mkCyl hvk hx).band := by rw [mkCyl_band]; exact mem_connectedComponentIn hx
  refine ⟨mkCyl hvk hx, fun E h₀ hP ε hε => ?_⟩
  rcases mkCyl_vec hvk hx with hs | hs
  · have hv' : Tendsto v l (𝓝 (k * (mkCyl hvk hx).vec)) := by
      rw [hs, mul_div_cancel₀ _ hkC]; exact hv
    filter_upwards [h.cyl_limit_aux h𝓛₀ h𝓛 l hl hr (hC.mono fun n ⟨c, _, _, h3, h4⟩ => ⟨h3, h4⟩) hk
      hv' hxD hl0 hP hε] with n hn c hc hcF
    exact hn c (Or.inl hc) hcF
  · have hv' : Tendsto (fun n => -v n) l (𝓝 (k * (mkCyl hvk hx).vec)) := by
      rw [hs, mul_neg, mul_div_cancel₀ _ hkC]; exact hv.neg
    have hC' : ∀ᶠ n in l, Str (𝓛 n) (-v n) (fun z => F n (-z)) (-r) r ∧
        Once (fun z => F n (-z)) 0 := by
      filter_upwards [hC] with n ⟨c, _, _, h3, h4⟩
      refine ⟨by simpa using h3.reverse, fun t ht e => ?_⟩
      have h5 := h3.per (-(0 + (t : ℂ))) (by simpa using hr) (by simpa using hr)
      rw [show -(0 + (t : ℂ)) + 1 = 0 + ((1 - t : ℝ) : ℂ) by push_cast; ring] at h5
      refine h4 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_
      rw [h5]; simpa using e
    filter_upwards [h.cyl_limit_aux h𝓛₀ h𝓛 l hl hr hC' hk hv' hxD (by simpa using hl0) hP hε]
      with n hn c hc hcF
    exact hn c (Or.inr (by rw [neg_neg]; exact hc)) (by simpa using hcF)

/-- **upper semicontinuity with multiplicity when no height tends to zero** (tex 5394–5405) -/
theorem _root_.RationalBilliards.Sec13.Conv.upper [Nonempty (Fin m)] [Nonempty (Cylinder a₀)]
    (h : Conv a a₀) (h𝓛₀ : IsNatural a₀ 𝓛₀) (h𝓛 : ∀ n, IsNatural (a n) (𝓛 n)) (l : Ultrafilter ℕ)
    (hl : (l : Filter ℕ) ≤ atTop) {η : ℝ} (hη : 0 < η) (hth : ∀ᶠ n in atTop,
        Thick (a n) η) {B r : ℝ}
    (hr : 0 < r) (hT : ∀ᶠ n in l, ∀ c : Cylinder (a n), ‖c.vec‖ ≤ B → Tall (𝓛 n) c r) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in l, ∃ j : Cylinder (a n) → Cylinder a₀, InjOn j {c | ‖c.vec‖ ≤ B} ∧
      ∀ c, ‖c.vec‖ ≤ B → ‖c.vec - (j c).vec‖ < ε ∨ ‖-c.vec - (j c).vec‖ < ε := by
  classical
  choose E h₀ hP using fun D : Cylinder a₀ => D.exists_center h𝓛₀
  have hex : ∀ D : Cylinder a₀, ∃ e > 0, e ≤ ε ∧ 8 * e ≤ h₀ D ∧ 8 * e ≤ ‖D.vec‖ ∧
      16 * e ≤ ‖D.vec‖ * h₀ D := fun D => by
    have h1 := (hP D).pos
    have h2 := norm_pos_iff.2 D.vec_ne
    have h3 := mul_pos h2 h1
    refine ⟨min (min ε (h₀ D / 8)) (min (‖D.vec‖ / 8) (‖D.vec‖ * h₀ D / 16)),
      lt_min (lt_min hε (by linarith)) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
    · linarith [(min_le_left (min ε (h₀ D / 8)) (min (‖D.vec‖ / 8) (‖D.vec‖ * h₀ D / 16))).trans
        (min_le_right _ _)]
    · linarith [(min_le_right (min ε (h₀ D / 8)) (min (‖D.vec‖ / 8) (‖D.vec‖ * h₀ D / 16))).trans
        (min_le_left _ _)]
    · linarith [(min_le_right (min ε (h₀ D / 8)) (min (‖D.vec‖ / 8) (‖D.vec‖ * h₀ D / 16))).trans
        (min_le_right _ _)]
  choose e he0 heε he1 he2 he3 using hex
  have key : ∀ᶠ n in l, ∀ c : Cylinder (a n), ‖c.vec‖ ≤ B →
      ∃ D, Persisted (𝓛 n) D.vec (E D) (h₀ D) (e D) c := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    have hch : ∀ n, ∃ q : ℂ × (ℂ → S₀), (¬ ∀ c : Cylinder (a n), ‖c.vec‖ ≤ B →
        ∃ D, Persisted (𝓛 n) D.vec (E D) (h₀ D) (e D) c) →
        (∀ c : Cylinder (a n), ‖c.vec‖ ≤ B → Tall (𝓛 n) c r) →
        ∃ c : Cylinder (a n), (¬ ∃ D, Persisted (𝓛 n) D.vec (E D) (h₀ D) (e D) c) ∧ c.vec = q.1 ∧
          ‖q.1‖ ≤ B ∧ Str (𝓛 n) q.1 q.2 (-r) r ∧ Once q.2 0 ∧ q.2 0 ∈ c.band := by
      intro n
      by_cases h1 : (¬ ∀ c : Cylinder (a n), ‖c.vec‖ ≤ B →
        ∃ D, Persisted (𝓛 n) D.vec (E D) (h₀ D) (e D) c) ∧
        (∀ c : Cylinder (a n), ‖c.vec‖ ≤ B → Tall (𝓛 n) c r)
      · obtain ⟨h1, h2⟩ := h1
        push Not at h1
        obtain ⟨c, hc, hcD⟩ := h1
        obtain ⟨F, f1, f2, f3⟩ := h2 c hc
        exact ⟨(c.vec, F), fun _ _ => ⟨c, fun ⟨D, hD⟩ => hcD D hD, rfl, hc, f1, f2, f3⟩⟩
      · exact ⟨(0, fun _ => p₀ (Classical.arbitrary _)), fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
    choose q hq using hch
    have hq' := (hcon.and hT).mono fun n hn => hq n hn.1 hn.2
    obtain ⟨D, hD⟩ := h.cyl_limit h𝓛₀ h𝓛 l hl hη hth (v := fun n => (q n).1) (F := fun n => (q n).2)
      hr (hq'.mono fun n ⟨c, _, h2, h3, h4, h5, _⟩ => ⟨c, h2, h3, h4, h5⟩)
    obtain ⟨n, hn1, c, c1, c2, -, -, -, c6⟩ :=
      ((hD _ _ (hP D) _ (he0 D)).and hq').exists
    exact c1 ⟨D, hn1 c c2 c6⟩
  filter_upwards [key] with n hn
  choose! j hj using hn
  refine ⟨j, fun c hc c' hc' hcc => ?_, fun c hc => ?_⟩
  · have h1 := hj c' hc'
    rw [← hcc] at h1
    exact (hj c hc).unique (j c).vec_ne (he0 _) (he1 _) (he2 _) (he3 _) h1
  · obtain ⟨h', v', F, ψ, -, -, -, -, b5, -, -, -, -, b10⟩ := hj c hc
    rcases b10 with b | b <;> rw [b]
    · exact Or.inl (b5.trans_le (heε _))
    · right; rw [neg_neg]; exact b5.trans_le (heε _)

end Surface

end Sat18Cnt
end RationalBilliards
