/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.StripPersistence

/-!
# A cylinder is the image of one maximal strip

Paper, Proposition 14.1 (tex 5385–5390).  "Two different maximal cylinders cannot represent that
same class … Its flat metric with geodesic boundary makes it a Euclidean cylinder."

* `Str.injective`: on a strip whose lines are run once, `E z = E z'` only for `z' - z ∈ ℤ`;
* `Cylinder.exists_param`: a band is the image of a strip (the maximal one).
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

section Flat

variable {S : Type*} [TopologicalSpace S] {Z : Set S} {𝓛 : FlatLoc S Z}

/-- (D) the line of `E` through `z` is run once in time one -/
def Once (E : ℂ → S) (z : ℂ) : Prop := ∀ t ∈ Ioo (0 : ℝ) 1, E (z + t) ≠ E z

/-- translations of a strip into itself -/
lemma Str.eq_add [T2Space S] {v : ℂ} {E : ℂ → S} {a b : ℝ} (h : Str 𝓛 v E a b) {c z₀ z : ℂ}
    (hz₀ : a < z₀.im ∧ z₀.im < b ∧ a < z₀.im + c.im ∧ z₀.im + c.im < b) (h0 : E (z₀ + c) = E z₀)
    (hz : a < z.im ∧ z.im < b ∧ a < z.im + c.im ∧ z.im + c.im < b) : E (z + c) = E z := by
  have hconv : Convex ℝ {z : ℂ | max a (a - c.im) < z.im ∧ z.im < min b (b - c.im)} :=
    convex_strip _ _
  have hmem : ∀ z : ℂ, (a < z.im ∧ z.im < b ∧ a < z.im + c.im ∧ z.im + c.im < b) →
      z ∈ {z : ℂ | max a (a - c.im) < z.im ∧ z.im < min b (b - c.im)} := fun z hz =>
    ⟨max_lt hz.1 (by linarith), lt_min hz.2.1 (by linarith)⟩
  refine Sol.eqOn' (𝓛 := 𝓛) hconv.isPreconnected (c * v)
    (e₁ := fun z => E (z + c)) (e₂ := E) (Φ := fun w => w * v + c * v) (Φ₂ := fun w => w * v)
    (fun z hz => ?_) (fun z hz => ?_) (fun s => rfl) (hmem z₀ hz₀) h0 (hmem z hz)
  · have h1 := (le_max_right _ _).trans_lt hz.1
    have h2 := hz.2.trans_le (min_le_right _ _)
    have := Sol.comp (g := fun z : ℂ => z + c) (t' := z)
      (h.sol (z + c) (by rw [Complex.add_im]; linarith) (by rw [Complex.add_im]; linarith))
      (by fun_prop)
    exact this.congr_coord 0 (Eventually.of_forall fun s => by
      simp only [Function.comp_apply]; ring)
  · exact h.sol z ((le_max_left _ _).trans_lt hz.1) (hz.2.trans_le (min_le_left _ _))

lemma Str.once [T2Space S] {v : ℂ} {E : ℂ → S} {a b : ℝ} (h : Str 𝓛 v E a b) {z₀ z : ℂ}
    (h1 : a < z₀.im) (h2 : z₀.im < b) (hprim : Once E z₀) (h3 : a < z.im) (h4 : z.im < b) :
    Once E z := fun t ht e => hprim t ht
  (h.eq_add (c := t) (z₀ := z) (z := z₀) ⟨h3, h4, by simpa using h3, by simpa using h4⟩ e
    ⟨h1, h2, by simpa using h1, by simpa using h2⟩)

/-- **a strip of closed geodesics run once is injective modulo `ℤ`** -/
theorem Str.injective [T2Space S] [CompactSpace S] [PreconnectedSpace S] (hZ : Z.Nonempty) {v : ℂ}
    (hv : v ≠ 0) {E : ℂ → S} {a b : ℝ} (h : Str 𝓛 v E a b) (hprim : ∀ z : ℂ, a < z.im → z.im < b →
      Once E z) {z z' : ℂ} (h1 : a < z.im) (h2 : z.im < b) (h1' : a < z'.im) (h2' : z'.im < b)
    (he : E z = E z') : ∃ k : ℤ, z' = z + k := by
  -- by symmetry `im z ≤ im z'`
  have key : ∀ z z' : ℂ, a < z.im → z.im < b → a < z'.im → z'.im < b → E z = E z' →
      z.im ≤ z'.im → ∃ k : ℤ, z' = z + k := by
    intro z z' h1 h2 h1' h2' he hle
    have hzz : z + (z' - z) = z' := by ring
    rcases hle.eq_or_lt with h0 | hlt
    · -- the same line
      set r := z'.re - z.re with hr
      have hc : z' - z = (r : ℂ) := by apply Complex.ext <;> simp [hr, h0]
      set f := Int.fract r with hf
      have hrf : (r : ℂ) = ((f : ℝ) : ℂ) + ((⌊r⌋ : ℤ) : ℂ) := by
        rw [hf]; exact_mod_cast (Int.fract_add_floor r).symm
      have e1 : E (z + (f : ℝ)) = E z := by
        have h3 := h.per_int ⌊r⌋ (z + (f : ℝ)) (by simpa using h1) (by simpa using h2)
        rw [← h3, add_assoc, ← hrf, ← hc, hzz, he]
      have hf0 : f = 0 := by
        by_contra hne
        exact hprim z h1 h2 f ⟨(Int.fract_nonneg r).lt_of_ne (Ne.symm hne), Int.fract_lt_one r⟩ e1
      refine ⟨⌊r⌋, ?_⟩
      rw [← hzz, hc, hrf, hf0]; simp
    · -- different lines: the strip would continue for ever
      exfalso
      obtain ⟨b', hb', E', hE', hEE, t, -, y, A, ρ, hbad⟩ := exists_top hZ hv h (h1.trans h2)
      set c := z' - z with hc
      have hcim : c.im = z'.im - z.im := by rw [hc, Complex.sub_im]
      have hc0 : 0 < c.im := by rw [hcim]; linarith
      have hper : ∀ w : ℂ, a < w.im → w.im + c.im < b' → E' (w + c) = E' w := fun w h3 h4 =>
        hE'.eq_add (z₀ := z) ⟨h1, by linarith, by linarith, by rw [hcim]; linarith⟩
          (by rw [hzz, hEE z h1 h2, hEE z' h1' h2', he]) ⟨h3, by linarith, by linarith, h4⟩
      have hd : a < b' - c.im := by rw [hcim]; linarith
      refine GoodTop.not_bad (𝓛 := 𝓛) (v := v) (E := E') (b := b') (t := t) ?_ hbad
      refine ⟨min c.im (b' - c.im - a), lt_min hc0 (by linarith), fun w => E' (w + -c),
        fun w hw => ?_, fun w hw hwb => ?_⟩
      · have h3 := (im_lt_of_mem_ball hw).1
        have h4 : min c.im (b' - c.im - a) ≤ c.im := min_le_left _ _
        have h5 : min c.im (b' - c.im - a) ≤ b' - c.im - a := min_le_right _ _
        rw [abs_lt] at h3
        exact Sol.shift (hE'.sol _ (by rw [Complex.add_im, Complex.neg_im]; linarith)
          (by rw [Complex.add_im, Complex.neg_im]; linarith))
      · have h3 := (im_lt_of_mem_ball hw).1
        have h5 : min c.im (b' - c.im - a) ≤ b' - c.im - a := min_le_right _ _
        rw [abs_lt] at h3
        have := hper (w + -c) (by rw [Complex.add_im, Complex.neg_im]; linarith)
          (by rw [Complex.add_im, Complex.neg_im]; linarith)
        rw [neg_add_cancel_right] at this
        exact this.symm
  rcases le_total z.im z'.im with hle | hle
  · exact key z z' h1 h2 h1' h2' he hle
  · obtain ⟨k, hk⟩ := key z' z h1' h2' h1 h2 he.symm hle
    exact ⟨-k, by rw [hk]; push_cast; ring⟩

/-- **a developing map is open** -/
lemma nhds_le_map {v : ℂ} (hv : v ≠ 0) {E : ℂ → S} {z : ℂ} (h : Sol 𝓛 E (fun w => w * v) z) :
    𝓝 (E z) ≤ map E (𝓝 z) := by
  intro O hO
  set c := 𝓛.c (E z) with hc
  have hO' : E ⁻¹' O ∈ 𝓝 z := hO
  have hsrc : ∀ᶠ w in 𝓝 z, E w ∈ c.source := h.cont.eventually (c.open_source.mem_nhds (𝓛.mem _))
  -- the inverse map
  have hθ : Tendsto (fun y => z + c y / v) (𝓝 (E z)) (𝓝 z) := by
    have h1 : ContinuousAt (fun y => z + c y / v) (E z) :=
      continuousAt_const.add ((c.continuousAt (𝓛.mem _)).div_const v)
    have := h1.tendsto
    rwa [𝓛.c_self, zero_div, add_zero] at this
  filter_upwards [hθ.eventually ((h.dev.and hsrc).and hO'), c.open_source.mem_nhds (𝓛.mem _)]
    with y ⟨⟨h1, h2⟩, h3⟩ h4
  have h5 : c (E (z + c y / v)) = c y := by rw [h1]; field_simp; ring
  have h6 : E (z + c y / v) = y := c.injOn h2 h4 h5
  rw [← h6]; exact h3

end Flat

section Surface

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- the closed geodesic through a point of the core, as the middle line of a strip -/
lemma exists_strip_of_core (h𝓛 : IsNatural α 𝓛) {v : ℂ} (hv : v ≠ 0) {x : S₀} (hx : x ∈ core α v) :
    ∃ d > 0, ∃ E, Str 𝓛 v E (-d) d ∧ E 0 = x ∧ ∀ z : ℂ, -d < z.im → z.im < d → Once E z := by
  obtain ⟨q, hq, hq0⟩ := hx
  obtain ⟨d, hd, E, hE, hEq⟩ := tube (𝓛 := 𝓛) hv (sol_of_geo h𝓛 hq.toIsGeo) hq.periodic
  have h0 : E 0 = q 0 := by simpa using hEq 0
  refine ⟨d, hd, E, hE, h0.trans hq0, fun z h1 h2 => ?_⟩
  refine hE.once (z₀ := 0) (by simpa using hd) (by simpa using hd) (fun t ht => ?_) h1 h2
  rw [zero_add, hEq, h0]
  exact hq.primitive t ht

/-- **a band is the image of one strip** (tex 5389–5390): the maximal strip through one of its
geodesics -/
theorem Cylinder.exists_param [Nonempty (Fin m)] (h𝓛 : IsNatural α 𝓛) (c : Cylinder α) :
    ∃ (E : ℂ → S₀) (a b : ℝ), a < b ∧ Str 𝓛 c.vec E a b ∧
      (∀ z : ℂ, a < z.im → z.im < b → Once E z) ∧ (∀ z : ℂ, a < z.im → z.im < b → E z ∈ c.band) ∧
      (∀ x ∈ c.band, ∃ z : ℂ, a < z.im ∧ z.im < b ∧ E z = x) ∧
      (∃ t y A ρ, BadTop 𝓛 c.vec E b t y A ρ) ∧
      ∃ t y A ρ, BadTop 𝓛 (-c.vec) (fun z => E (-z)) (-a) t y A ρ := by
  have hZ : (range p₀).Nonempty := range_nonempty p₀
  have hv := c.vec_ne
  obtain ⟨x, hx⟩ := c.nonempty
  obtain ⟨d, hd, E₀, hE₀, hE0, hon⟩ := exists_strip_of_core h𝓛 hv (c.band_eq hx).1
  -- up
  obtain ⟨b, hb, E₁, hE₁, hE₁₀, t₁, -, y₁, A₁, ρ₁, hbad₁⟩ := exists_top hZ hv hE₀ (by linarith)
  -- down
  obtain ⟨a', ha', E₂, hE₂, hE₂₁, t₂, -, y₂, A₂, ρ₂, hbad₂⟩ := exists_top hZ (neg_ne_zero.2 hv)
    hE₁.reverse (by linarith)
  rw [neg_neg] at ha' hE₂₁
  -- the full strip
  set E : ℂ → S₀ := fun z => E₂ (-z) with hEdef
  have hE : Str 𝓛 c.vec E (-a') b := by
    have := hE₂.reverse
    rwa [neg_neg, neg_neg] at this
  have hEE₁ : ∀ z : ℂ, -d < z.im → z.im < b → E z = E₁ z := fun z h1 h2 => by
    have := hE₂₁ (-z) (by rw [Complex.neg_im]; linarith) (by rw [Complex.neg_im]; linarith)
    simp only [neg_neg] at this
    exact this
  have hab : -a' < b := by linarith
  have hE0' : E 0 = x := by
    rw [hEE₁ 0 (by simpa using hd) (by simp; linarith), hE₁₀ 0 (by simpa using hd)
        (by simpa using hd),
      hE0]
  have hz₀ : -a' < (0 : ℂ).im ∧ (0 : ℂ).im < b := by
    simp only [Complex.zero_im]; constructor <;> linarith
  have honce0 : Once E 0 := fun t ht e => by
    refine hon 0 (by simpa using hd) (by simpa using hd) t ht ?_
    rw [hEE₁ _ (by simpa using hd) (by simp; linarith),
      hEE₁ 0 (by simpa using hd) (by simp; linarith),
      hE₁₀ _ (by simpa using hd) (by simpa using hd),
      hE₁₀ 0 (by simpa using hd) (by simpa using hd)] at e
    exact e
  have honce : ∀ z : ℂ, -a' < z.im → z.im < b → Once E z := fun z h1 h2 =>
    hE.once hz₀.1 hz₀.2 honce0 h1 h2
  have hcore : ∀ z : ℂ, -a' < z.im → z.im < b → E z ∈ core α c.vec := fun z h1 h2 =>
    hE.subset_core h𝓛 hv hz₀.1 hz₀.2 honce0 h1 h2
  have hbad : BadTop 𝓛 c.vec E b t₁ y₁ A₁ (min ρ₁ (b + d)) := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hbad₁
    refine ⟨q1, q2, lt_min q3 (by linarith), (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (norm_nonneg _)).trans q4, fun u hu1 hu2 => ?_⟩
    have q6 := (Complex.abs_im_le_norm u).trans_lt (hu2.trans_le (min_le_right _ _))
    rw [abs_lt] at q6
    rw [hEE₁ _ (by rw [pt_add_im]; linarith) (by rw [pt_add_im]; linarith)]
    exact q5 u hu1 (hu2.trans_le (min_le_left _ _))
  have hEE₂ : (fun z => E (-z)) = E₂ := by ext z; simp only [hEdef, neg_neg]
  refine ⟨E, -a', b, hab, hE, honce, fun z h1 h2 =>
    hE.subset_band c rfl hcore hz₀.1 hz₀.2 (by rw [hE0']; exact hx) h1 h2, ?_,
    ⟨t₁, y₁, A₁, _, hbad⟩, ⟨t₂, y₂, A₂, ρ₂, by rw [hEE₂, neg_neg]; exact hbad₂⟩⟩
  -- the image is open, and closed in the core
  set I := E '' {z : ℂ | -a' < z.im ∧ z.im < b} with hI
  have hso : IsOpen {z : ℂ | -a' < z.im ∧ z.im < b} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hIo : IsOpen I := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    refine nhds_le_map hv (hE.sol z hz.1 hz.2) ?_
    exact mem_map.2 (mem_of_superset (hso.mem_nhds hz) (subset_preimage_image E _))
  have hsub : c.band ⊆ I := by
    rw [(c.band_eq hx).2]
    refine (isPreconnected_connectedComponentIn).subset_of_closure_inter_subset hIo
      ⟨x, mem_connectedComponentIn (c.band_eq hx).1, 0, hz₀, hE0'⟩ ?_
    rintro x' ⟨hx'cl, hx'⟩
    have hx'c := connectedComponentIn_subset _ _ hx'
    obtain ⟨d', hd', E', hE', hE'0, -⟩ := exists_strip_of_core h𝓛 hv hx'c
    have hs0 : -d' < (0 : ℂ).im ∧ (0 : ℂ).im < d' := by simpa using hd'
    have hn : E' '' {z : ℂ | -d' < z.im ∧ z.im < d'} ∈ 𝓝 x' := by
      rw [← hE'0]
      refine nhds_le_map hv (hE'.sol 0 hs0.1 hs0.2) (mem_map.2
        (mem_of_superset ?_ (subset_preimage_image E' _)))
      exact ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds hs0
    obtain ⟨_, ⟨w, hw, rfl⟩, ⟨z, hz, hzw⟩⟩ := mem_closure_iff_nhds.1 hx'cl _ hn
    set e := z - w with he
    have heim : e.im = z.im - w.im := by rw [he, Complex.sub_im]
    -- `E' ` is `E` translated, on the common strip
    have hcom : ∀ ζ : ℂ, -d' < ζ.im → ζ.im < d' → -a' < ζ.im + e.im → ζ.im + e.im < b →
        E' ζ = E (ζ + e) := by
      intro ζ h1 h2 h3 h4
      have hT := hE.translate e
      have h5 : max (-d') (-a' - e.im) < w.im := max_lt hw.1 (by rw [heim]; linarith [hz.1])
      have h6 : w.im < min d' (b - e.im) := lt_min hw.2 (by rw [heim]; linarith [hz.2])
      refine Str.eqOn (𝓛 := 𝓛) (v := c.vec) (hE'.mono (le_max_left _ _) (min_le_left _ _))
        (hT.mono (le_max_right _ _) (min_le_right _ _)) (z₀ := w) h5 h6 ?_
        (max_lt h1 (by linarith)) (lt_min h2 (by linarith))
      rw [show w + e = z by rw [he]; ring]; exact hzw.symm
    by_cases h1 : -a' < e.im
    · by_cases h2 : e.im < b
      · refine ⟨e, ⟨h1, h2⟩, ?_⟩
        have := hcom 0 hs0.1 hs0.2 (by simpa using h1) (by simpa using h2)
        rw [zero_add] at this
        rw [← this, hE'0]
      · -- the strip would continue across its upper boundary line
        exfalso
        have h2' := not_lt.1 h2
        refine GoodTop.not_bad (𝓛 := 𝓛) ?_ hbad
        have p1 : b - e.im < d' := by linarith [hs0.2]
        have p2 : -d' < b - e.im := by rw [heim]; linarith [hz.2, hw.1]
        refine ⟨min (min (d' - (b - e.im)) (b - e.im + d')) (b + a'),
          lt_min (lt_min (by linarith) (by linarith)) (by linarith),
          fun ζ => E' (ζ + -e), fun ζ hζ => ?_, fun ζ hζ hζb => ?_⟩
        · have h3 := (im_lt_of_mem_ball hζ).1.trans_le (min_le_left _ _)
          have h4 := h3.trans_le (min_le_left _ _)
          have h5 := h3.trans_le (min_le_right _ _)
          rw [abs_lt] at h4 h5
          exact Sol.shift (hE'.sol _ (by rw [Complex.add_im, Complex.neg_im]; linarith)
            (by rw [Complex.add_im, Complex.neg_im]; linarith))
        · have h3 := (im_lt_of_mem_ball hζ).1.trans_le (min_le_left _ _)
          have h4 := h3.trans_le (min_le_left _ _)
          have h5 := h3.trans_le (min_le_right _ _)
          have h6 := (im_lt_of_mem_ball hζ).1.trans_le (min_le_right _ _)
          rw [abs_lt] at h4 h5 h6
          have := hcom (ζ + -e) (by rw [Complex.add_im, Complex.neg_im]; linarith)
            (by rw [Complex.add_im, Complex.neg_im]; linarith)
            (by rw [Complex.add_im, Complex.neg_im]; linarith)
            (by rw [Complex.add_im, Complex.neg_im]; linarith)
          rw [neg_add_cancel_right] at this
          exact this
    · -- the reversed strip would continue across its upper boundary line
      exfalso
      have h1' := not_lt.1 h1
      refine GoodTop.not_bad (𝓛 := 𝓛) ?_ hbad₂
      have p1 : -d' < -a' - e.im := by linarith [hs0.1]
      have p2 : -a' - e.im < d' := by rw [heim]; linarith [hz.1, hw.2]
      refine ⟨min (min (d' - (-a' - e.im)) (-a' - e.im + d')) (b + a'),
        lt_min (lt_min (by linarith) (by linarith)) (by linarith),
        fun ζ => E' (-ζ + -e), fun ζ hζ => ?_, fun ζ hζ hζb => ?_⟩
      · have h3 := (im_lt_of_mem_ball hζ).1.trans_le (min_le_left _ _)
        have h4 := h3.trans_le (min_le_left _ _)
        have h5 := h3.trans_le (min_le_right _ _)
        rw [abs_lt] at h4 h5
        have h6 := Sol.comp (g := fun ζ : ℂ => -ζ + -e) (t' := ζ)
          (hE'.sol _ (by simp only [Complex.add_im, Complex.neg_im]; linarith)
            (by simp only [Complex.add_im, Complex.neg_im]; linarith)) (by fun_prop)
        exact h6.congr_coord (e * c.vec) (Eventually.of_forall fun s => by
          simp only [Function.comp_apply]; ring)
      · have h3 := (im_lt_of_mem_ball hζ).1.trans_le (min_le_left _ _)
        have h4 := h3.trans_le (min_le_left _ _)
        have h5 := h3.trans_le (min_le_right _ _)
        have h6 := (im_lt_of_mem_ball hζ).1.trans_le (min_le_right _ _)
        rw [abs_lt] at h4 h5 h6
        have := hcom (-ζ + -e) (by simp only [Complex.add_im, Complex.neg_im]; linarith)
          (by simp only [Complex.add_im, Complex.neg_im]; linarith)
          (by simp only [Complex.add_im, Complex.neg_im]; linarith)
          (by simp only [Complex.add_im, Complex.neg_im]; linarith)
        rw [neg_add_cancel_right] at this
        show E' (-ζ + -e) = E₂ ζ
        rw [this]
        show E₂ (- -ζ) = E₂ ζ
        rw [neg_neg]
  intro x' hx'
  obtain ⟨z, hz, hzx⟩ := hsub hx'
  exact ⟨z, hz.1, hz.2, hzx⟩

end Surface

end Sat18Cnt
end RationalBilliards
