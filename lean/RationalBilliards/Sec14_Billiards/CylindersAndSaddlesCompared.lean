/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.MaximalStrip
import RationalBilliards.Sec14_Billiards.SaddlesFinite

/-!
# There are at least as many saddle connections as cylinders

Let `X` be a marked translation surface.  The boundary of a cylinder on one side is a chain of
saddle connections parallel to the core curve, whose lengths add up to the circumference.  Choose
one of them, `σ(C)`.  It is not longer than the circumference, and it determines `C`: the cylinder
contains the points close to an interior point of `σ(C)` on the given side.  So `σ` is injective
and `N_X(L) ≤ N^sc_X(L)`.

* `StripOf 𝓛 c u E a b`: (D) `E` parametrizes the band `c` by the strip `a < im z < b`, with period
  `1` and velocity `u = ± c.vec`, and meets a marked point on both boundary lines;
* `TopSaddle α 𝓛 u E b t₀ s γ`: (D) `γ` is the part of the upper boundary line from the marked point
  over `t₀` to the next one, over `t₀ + s`; a saddle connection with holonomy `s u`, `0 < s ≤ 1`;
* `Below 𝓛 u B x`: (D) the points near `x` to the right of the direction `u` are in `B`;
  `eq_of_below`: two cylinders on the same side of one point of a saddle connection agree;
* **`exists_side_injection`**: the map `σ`, for either side;
* **`cylCount_le_sadCount`**: `N_X(L) ≤ N^sc_X(L)`, for every marked translation surface.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Moduli Sat11Top Sat12Com Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- (D) **a parametrization of the band of `c`** by a strip with velocity `u = ± c.vec`; there are
marked points on both boundary lines -/
structure StripOf (𝓛 : FlatLoc S₀ (range p₀)) (c : Cylinder α) (u : ℂ) (E : ℂ → S₀) (a b : ℝ) :
    Prop where
  vec : u = c.vec ∨ u = -c.vec
  lt : a < b
  str : Str 𝓛 u E a b
  mem : ∀ z : ℂ, a < z.im → z.im < b → E z ∈ c.band
  cover : ∀ x ∈ c.band, ∃ z : ℂ, a < z.im ∧ z.im < b ∧ E z = x
  top : ∃ t y A ρ, BadTop 𝓛 u E b t y A ρ
  bot : ∃ t y A ρ, BadTop 𝓛 (-u) (fun z => E (-z)) (-a) t y A ρ

lemma StripOf.ne_zero {c : Cylinder α} {u : ℂ} {E : ℂ → S₀} {a b : ℝ} (h : StripOf 𝓛 c u E a b) :
    u ≠ 0 := by
  rcases h.vec with h | h <;> rw [h]
  · exact c.vec_ne
  · exact neg_ne_zero.2 c.vec_ne

/-- the strip turned by the angle `π` -/
lemma StripOf.reverse {c : Cylinder α} {u : ℂ} {E : ℂ → S₀} {a b : ℝ} (h : StripOf 𝓛 c u E a b) :
    StripOf 𝓛 c (-u) (fun z => E (-z)) (-b) (-a) where
  vec := by
    rcases h.vec with h | h <;> rw [h]
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  lt := neg_lt_neg h.lt
  str := h.str.reverse
  mem z h1 h2 := h.mem _ (by rw [Complex.neg_im]; linarith) (by rw [Complex.neg_im]; linarith)
  cover x hx := by
    obtain ⟨z, h1, h2, h3⟩ := h.cover x hx
    exact ⟨-z, by rw [Complex.neg_im]; linarith, by rw [Complex.neg_im]; linarith,
      by simpa using h3⟩
  top := h.bot
  bot := by simpa using h.top

/-- every band has such a parametrization -/
lemma Cylinder.exists_stripOf [Nonempty (Fin m)] (h𝓛 : IsNatural α 𝓛) (c : Cylinder α) :
    ∃ E a b, StripOf 𝓛 c c.vec E a b := by
  obtain ⟨E, a, b, h1, h2, -, h3, h4, h5, h6⟩ := c.exists_param h𝓛
  exact ⟨E, a, b, Or.inl rfl, h1, h2, h3, h4, h5, h6⟩

/-! ### The boundary line -/

variable (α 𝓛) in
/-- (D) **the first saddle connection on the upper boundary line** after the marked point over
`t₀` -/
structure TopSaddle (u : ℂ) (E : ℂ → S₀) (b t₀ s : ℝ) (γ : ℝ → S₀) : Prop where
  pos : 0 < s
  le_one : s ≤ 1
  start : ∃ A ρ, BadTop 𝓛 u E b t₀ (γ 0) A ρ
  good : ∀ t ∈ Ioo t₀ (t₀ + s), GoodTop 𝓛 u E b t
  cont : Continuous γ
  lim : ∀ τ : ℝ, Lim E b (t₀ + τ * s) (γ τ)
  sad : IsSaddleConnection α γ (s * u)

/-- **from every marked point on the upper boundary line starts a saddle connection on this line**,
not longer than the circumference -/
theorem Str.exists_topSaddle (h𝓛 : IsNatural α 𝓛) {u : ℂ} (hu : u ≠ 0) {E : ℂ → S₀} {a b : ℝ}
    (h : Str 𝓛 u E a b) (hab : a < b) {t₀ : ℝ} {y : S₀} {A : ℂ} {ρ : ℝ}
    (hb : BadTop 𝓛 u E b t₀ y A ρ) :
    ∃ s γ, TopSaddle α 𝓛 u E b t₀ s γ ∧ γ 0 = y := by
  obtain ⟨G, hGc, hGl, hGs⟩ := h.exists_line hu hab
  set ρ' := min (ρ / 2) 1 with hρ'
  have hρ'0 : 0 < ρ' := lt_min (half_pos hb.2.2.1) one_pos
  have hρ'1 : ρ' < ρ := (min_le_left _ _).trans_lt (by linarith [hb.2.2.1])
  set T : Set ℝ := Icc (t₀ + ρ') (t₀ + 1) ∩ {t | GoodTop 𝓛 u E b t}ᶜ with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right (isOpen_goodTop u E b).isClosed_compl
  have h1T : t₀ + 1 ∈ T := ⟨⟨by linarith [min_le_right (ρ / 2) 1], le_rfl⟩, fun hg =>
    hg.not_bad (hb.add_one h hab)⟩
  obtain ⟨t₁, ht₁, hmin⟩ := hTc.exists_isLeast ⟨_, h1T⟩
  have hlt : t₀ < t₁ := by linarith [ht₁.1.1]
  have hgood : ∀ s ∈ Ioo t₀ t₁, GoodTop 𝓛 u E b s := by
    intro s hs
    by_cases h1 : s < t₀ + ρ'
    · obtain ⟨ε, hε, h2, h3⟩ := hb.good_near hu (t' := s) hs.1.ne' (by
        rw [abs_lt]; constructor <;> linarith [hs.1])
      exact ⟨ε, hε, _, h2, h3⟩
    · by_contra hng
      exact absurd (hmin ⟨⟨not_lt.1 h1, hs.2.le.trans ht₁.1.2⟩, hng⟩) (not_le.2 hs.2)
  obtain ⟨y₁, A₁, ρ₁, hb₁⟩ := (h.good_or_bad hu hab t₁).resolve_left ht₁.2
  have e0 : G t₀ = y := tendsto_nhds_unique (hGl t₀) hb.lim
  have hs0 : 0 < t₁ - t₀ := by linarith
  refine ⟨t₁ - t₀, fun τ => G (t₀ + τ * (t₁ - t₀)), ⟨hs0, by linarith [ht₁.1.2],
    ⟨A, ρ, by simpa [e0] using hb⟩, fun t ht => hgood t (by simpa using ht),
    hGc.comp (by fun_prop), fun τ => hGl _, ?_⟩, by simpa using e0⟩
  refine isSaddleConnection_of_sol h𝓛 (mul_ne_zero (by exact_mod_cast hs0.ne') hu) ?_ ?_
    (hGc.comp (by fun_prop)).continuousOn fun τ hτ => ?_
  · simpa [e0] using hb.1
  · simp only [one_mul, add_sub_cancel]
    rw [tendsto_nhds_unique (hGl t₁) hb₁.lim]; exact hb₁.1
  · have h1 := hGs _ (hgood (t₀ + τ * (t₁ - t₀)) ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩)
    have h2 := Sol.comp (g := fun τ : ℝ => t₀ + τ * (t₁ - t₀)) (t' := τ) h1 (by fun_prop)
    refine h2.congr_coord (-(t₀ * u)) (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply]; push_cast; ring

/-! ### The side of a saddle connection -/

/-- (D) **the points near `x` to the right of the direction `u` are in `B`** -/
def Below (𝓛 : FlatLoc S₀ (range p₀)) (u : ℂ) (B : Set S₀) (x : S₀) : Prop :=
  ∃ ε > 0, ∃ e : ℂ → S₀, e 0 = x ∧ (∀ w ∈ ball (0 : ℂ) ε, Sol 𝓛 e (fun w => w * u) w) ∧
    ∀ w ∈ ball (0 : ℂ) ε, w.im < 0 → e w ∈ B

/-- a continuation of the strip across an interior point of the boundary saddle connection -/
lemma TopSaddle.exists_ext {u : ℂ} {E : ℂ → S₀} {b t₀ s : ℝ} {γ : ℝ → S₀}
    (h : TopSaddle α 𝓛 u E b t₀ s γ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ ε > 0, ∃ e : ℂ → S₀, e 0 = γ τ ∧ (∀ w ∈ ball (0 : ℂ) ε, Sol 𝓛 e (fun w => w * u) w) ∧
      (∀ w ∈ ball (0 : ℂ) ε, w.im < 0 → e w = E (pt (t₀ + τ * s) b + w)) ∧
      ∀ r : ℝ, |r| < ε → e r = γ (τ + r / s) := by
  have hs := h.pos
  obtain ⟨ε, hε, e, h1, h2⟩ := h.good (t₀ + τ * s) ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  set t := t₀ + τ * s with ht
  have hin : ∀ w ∈ ball (0 : ℂ) ε, w + pt t b ∈ ball (pt t b) ε := fun w hw => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.1 hw
  have hreal : ∀ r : ℝ, |r| < ε → e (r + pt t b) = γ (τ + r / s) := fun r hr => by
    have h3 := lim_of_good h1 h2 (t' := t + r) (by simpa using hr)
    have h4 := h.lim (τ + r / s)
    rw [show t₀ + (τ + r / s) * s = t + r by rw [ht]; field_simp; ring] at h4
    rw [← tendsto_nhds_unique h3 h4]
    congr 1
    apply Complex.ext <;> simp [pt]; ring
  refine ⟨ε, hε, fun w => e (w + pt t b), ?_, fun w hw => Sol.shift (h1 _ (hin w hw)),
    fun w hw hi => ?_, hreal⟩
  · have := hreal 0 (by simpa using hε)
    simpa using this
  · show e (w + pt t b) = _
    rw [add_comm (pt t b)]
    exact h2 _ (hin w hw) (by rw [add_comm, pt_add_im]; linarith)

/-- the cylinder is on the right of its upper boundary -/
lemma TopSaddle.below {c : Cylinder α} {u : ℂ} {E : ℂ → S₀} {a b t₀ s : ℝ} {γ : ℝ → S₀}
    (h : TopSaddle α 𝓛 u E b t₀ s γ) (hc : StripOf 𝓛 c u E a b) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) : Below 𝓛 u c.band (γ τ) := by
  obtain ⟨ε, hε, e, h1, h2, h3, -⟩ := h.exists_ext hτ
  refine ⟨min ε (b - a), lt_min hε (sub_pos.2 hc.lt), e, h1,
    fun w hw => h2 w (ball_subset_ball (min_le_left _ _) hw), fun w hw hi => ?_⟩
  rw [h3 w (ball_subset_ball (min_le_left _ _) hw) hi]
  have h4 := (Complex.abs_im_le_norm w).trans_lt
    ((mem_ball_zero_iff.1 hw).trans_le (min_le_right _ _))
  rw [abs_lt] at h4
  exact hc.mem _ (by rw [pt_add_im]; linarith) (by rw [pt_add_im]; linarith)

/-- **a point of a saddle connection has at most one parallel cylinder on each side** (tex
5334–5337) -/
theorem eq_of_below (h𝓛 : IsNatural α 𝓛) {c c' : Cylinder α} {u u' : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : u' = r * u) (hc : u = c.vec ∨ u = -c.vec) (hc' : u' = c'.vec ∨ u' = -c'.vec) {x : S₀}
    (h : Below 𝓛 u c.band x) (h' : Below 𝓛 u' c'.band x) : c = c' := by
  obtain ⟨ε, hε, e, h1, h2, h3⟩ := h
  obtain ⟨ε', hε', e', h1', h2', h3'⟩ := h'
  set η := min ε' (ε / r) with hη
  have hη0 : 0 < η := lt_min hε' (by positivity)
  have hin : ∀ w ∈ ball (0 : ℂ) η, (r : ℂ) * w ∈ ball (0 : ℂ) ε := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm, ← lt_div_iff₀ hr]
    exact hw.trans_le (min_le_right _ _)
  have heq : EqOn e' (fun w => e (r * w)) (ball (0 : ℂ) η) := by
    refine Sol.eqOn (𝓛 := 𝓛) (convex_ball _ _).isPreconnected
      (fun w hw => h2' w (ball_subset_ball (min_le_left _ _) hw)) (fun w hw => ?_)
      (mem_ball_self hη0) (by simp [h1, h1'])
    have h4 := Sol.comp (g := fun w : ℂ => (r : ℂ) * w) (t' := w) (h2 _ (hin w hw)) (by fun_prop)
    exact h4.congr_coord 0 (Eventually.of_forall fun s => by
      simp only [Function.comp_apply, hu]; ring)
  set w : ℂ := -((η / 2 : ℝ) : ℂ) * Complex.I with hw
  have hwn : w ∈ ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff, hw, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hwi : w.im = -(η / 2) := by simp [hw]
  have p1 := h3 _ (hin w hwn) (by rw [Complex.im_ofReal_mul, hwi]; nlinarith)
  have p2 := h3' w (ball_subset_ball (min_le_left _ _) hwn) (by rw [hwi]; linarith)
  rw [heq hwn] at p2
  obtain ⟨q1, q1'⟩ := c.band_eq p1
  obtain ⟨q2, q2'⟩ := c'.band_eq p2
  have k1 : e (r * w) ∈ core α u := by
    rcases hc with h | h <;> rw [h]
    · exact q1
    · rw [core_neg]; exact q1
  have k2 : e (r * w) ∈ core α u' := by
    rcases hc' with h | h <;> rw [h]
    · exact q2
    · rw [core_neg]; exact q2
  have huu : u = u' := vec_unique h𝓛 hr hu k1 k2
  have hvec : c.vec = c'.vec := by
    refine c.pos.eq_of_pm c'.pos ?_
    rcases hc with h | h <;> rcases hc' with h' | h' <;> rw [← huu, h] at h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact Or.inr (by rw [← h', neg_neg])
    · exact Or.inl (neg_injective h')
  exact Cylinder.ext hvec (by rw [q1', q2', hvec])

/-! ### The map from cylinders to saddle connections -/

/-- **a choice of one boundary saddle connection for each cylinder, on a fixed side, is
injective**.  `ς` is `c.vec` for all `c` or `-c.vec` for all `c`: the side. -/
theorem exists_side_injection (h𝓛 : IsNatural α 𝓛) {ς : Cylinder α → ℂ}
    (hς : (∀ c, ς c = c.vec) ∨ ∀ c, ς c = -c.vec) {F : Cylinder α → ℂ → S₀} {a b : Cylinder α → ℝ}
    (hF : ∀ c, StripOf 𝓛 c (ς c) (F c) (a c) (b c)) :
    ∃ (σ : Cylinder α → Saddle α) (t s : Cylinder α → ℝ) (γ : Cylinder α → ℝ → S₀),
      Function.Injective σ ∧ (∀ c, TopSaddle α 𝓛 (ς c) (F c) (b c) (t c) (s c) (γ c)) ∧
      ∀ c, (σ c).vec = s c * c.vec ∧ (σ c).seg = γ c '' Ioo (0 : ℝ) 1 := by
  have key : ∀ c, ∃ t s γ, TopSaddle α 𝓛 (ς c) (F c) (b c) t s γ := fun c => by
    obtain ⟨t, y, A, ρ, h⟩ := (hF c).top
    obtain ⟨s, γ, h1, -⟩ := (hF c).str.exists_topSaddle h𝓛 (hF c).ne_zero (hF c).lt h
    exact ⟨t, s, γ, h1⟩
  choose t s γ hγ using key
  have hpos : ∀ c, Pos ((s c : ℂ) * c.vec) := fun c => by
    have h1 := c.pos
    have h2 := (hγ c).pos
    simp only [Pos, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, sub_zero] at h1 ⊢
    rcases h1 with h | ⟨h, h'⟩
    · exact Or.inl (mul_pos h2 h)
    · exact Or.inr ⟨by rw [h, mul_zero], mul_pos h2 h'⟩
  have hvec : ∀ c, (mkSaddle (hγ c).sad).vec = s c * c.vec := fun c => by
    refine (mkSaddle (hγ c).sad).pos.eq_of_pm (hpos c) ?_
    rcases mkSaddle_vec (hγ c).sad with h | h <;> rcases (hF c).vec with h' | h' <;> rw [h, h']
    · exact Or.inl rfl
    · exact Or.inr (by ring)
    · exact Or.inr rfl
    · exact Or.inl (by ring)
  refine ⟨fun c => mkSaddle (hγ c).sad, t, s, γ, fun c c' h => ?_, hγ,
    fun c => ⟨hvec c, mkSaddle_seg _⟩⟩
  have h1 : (s c : ℂ) * c.vec = s c' * c'.vec := by rw [← hvec c, ← hvec c']; exact congrArg _ h
  have h2 : γ c '' Ioo (0 : ℝ) 1 = γ c' '' Ioo (0 : ℝ) 1 := by
    rw [← mkSaddle_seg (hγ c).sad, ← mkSaddle_seg (hγ c').sad]; exact congrArg _ h
  have h3 : γ c (1 / 2) ∈ γ c' '' Ioo (0 : ℝ) 1 := by
    rw [← h2]; exact mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
  obtain ⟨τ, hτ, e⟩ := h3
  have h4 := (hγ c).below (hF c) (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have h5 := (hγ c').below (hF c') hτ
  rw [e] at h5
  have hsC : ((s c' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hγ c').pos.ne'
  refine eq_of_below h𝓛 (r := s c / s c') (div_pos (hγ c).pos (hγ c').pos) ?_ (hF c).vec
    (hF c').vec h4 h5
  rcases hς with h | h <;> rw [h c, h c'] <;> push_cast <;> field_simp
  · linear_combination -h1
  · linear_combination h1

/-- **`N_X(L) ≤ N^sc_X(L)`**: a marked translation surface has at least as many saddle connections
of length at most `L` as cylinders of circumference at most `L` -/
theorem cylCount_le_sadCount [Nonempty (Fin m)] (α : TranslationStructure S₀ p₀ κ) (L : ℝ) :
    cylCount α L ≤ sadCount α L := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  choose E a b hE using fun c : Cylinder α => c.exists_stripOf h𝓛
  obtain ⟨σ, t, s, γ, h1, h2, h3⟩ := exists_side_injection h𝓛 (ς := Cylinder.vec)
    (Or.inl fun _ => rfl) hE
  refine encard_le_encard_of_injOn (f := σ) (fun c hc => ?_) h1.injOn
  show ‖(σ c).vec‖ ≤ L
  rw [(h3 c).1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h2 c).pos.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h2 c).le_one).trans hc

end Sat18Cnt
end RationalBilliards
