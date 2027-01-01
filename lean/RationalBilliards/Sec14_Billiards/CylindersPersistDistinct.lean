/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CylindersConverging

/-!
# Distinct cylinders persist distinctly

Paper, Proposition 14.1, step "Continuity" (tex 5385–5391): "Two different maximal cylinders
cannot represent that same class.  Their core periods would agree up to sign, so their disjoint
parallel core curves would bound an annulus avoiding the punctures … Its flat metric with geodesic
boundary makes it a Euclidean cylinder …  Thus distinct limiting cylinders persist distinctly."

Here the annulus on the nearby surface is the part between the two core curves of the common
cylinder of `a n`; its height is bounded (a strip of `a₀` has bounded height), so it converges to a
strip of `a₀` that contains both core curves, and the two cylinders of `a₀` are equal.

* `Conv.separate`: two different cylinders of `a₀` do not persist to one cylinder of `a n`;
* `Conv.lower`: finitely many cylinders of `a₀` persist to different cylinders of `a n`.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

section Flat

variable {S : Type*} [TopologicalSpace S] {Z : Set S} {𝓛 : FlatLoc S Z}

/-- a strip with the same period does not leave a maximal strip across its upper boundary line -/
lemma Str.top_le [T2Space S] {v : ℂ} {E F : ℂ → S} {a b h t : ℝ} {y : S} {A : ℂ} {ρ : ℝ}
    (hE : Str 𝓛 v E a b) (hbad : BadTop 𝓛 v E b t y A ρ) (_ : 0 < h) (hF : Str 𝓛 v F (-h) h)
    {ζ : ℂ} (h1 : a < ζ.im) (h2 : ζ.im < b) (h0 : F 0 = E ζ) : ζ.im + h ≤ b := by
  by_contra hcon
  push Not at hcon
  have hT := hF.translate (-ζ)
  rw [Complex.neg_im] at hT
  refine GoodTop.not_bad (𝓛 := 𝓛) ?_ hbad
  refine ⟨min (min (ζ.im + h - b) (b - ζ.im + h)) (b - a),
    lt_min (lt_min (by linarith) (by linarith)) (by linarith), fun z => F (z + -ζ),
    fun z hz => ?_, fun z hz hzb => ?_⟩
  · have h3 := (im_lt_of_mem_ball hz).1.trans_le (min_le_left _ _)
    have h4 := h3.trans_le (min_le_left _ _)
    have h5 := h3.trans_le (min_le_right _ _)
    rw [abs_lt] at h4 h5
    exact hT.sol z (by linarith) (by linarith)
  · have h3 := (im_lt_of_mem_ball hz).1.trans_le (min_le_left _ _)
    have h4 := h3.trans_le (min_le_left _ _)
    have h5 := h3.trans_le (min_le_right _ _)
    have h6 := (im_lt_of_mem_ball hz).1.trans_le (min_le_right _ _)
    rw [abs_lt] at h4 h5 h6
    refine Str.eqOn (𝓛 := 𝓛) (v := v) (a := max (ζ.im - h) a) (b := b) (z₀ := ζ)
      (hT.mono (by linarith [le_max_left (ζ.im - h) a]) (by linarith))
      (hE.mono (le_max_right _ _) le_rfl) (max_lt (by linarith) h1) h2 ?_
      (max_lt (by linarith) (by linarith)) hzb
    simpa using h0

end Flat

section Surface

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- the maximal strip of a cylinder, for either core vector -/
lemma Cylinder.exists_param' [Nonempty (Fin m)] {α : TranslationStructure S₀ p₀ κ}
    {𝓛 : FlatLoc S₀ (range p₀)} (h𝓛 : IsNatural α 𝓛) (c : Cylinder α) {v : ℂ}
    (hv : c.vec = v ∨ c.vec = -v) :
    ∃ (E : ℂ → S₀) (a b : ℝ), a < b ∧ Str 𝓛 v E a b ∧
      (∀ z : ℂ, a < z.im → z.im < b → E z ∈ c.band) ∧
      (∀ x ∈ c.band, ∃ z : ℂ, a < z.im ∧ z.im < b ∧ E z = x) ∧
      (∃ t y A ρ, BadTop 𝓛 v E b t y A ρ) ∧
      ∃ t y A ρ, BadTop 𝓛 (-v) (fun z => E (-z)) (-a) t y A ρ := by
  obtain ⟨E, a, b, hab, hE, -, hmem, hsur, h1, h2⟩ := c.exists_param h𝓛
  rcases hv with h | h <;> rw [h] at hE h1 h2
  · exact ⟨E, a, b, hab, hE, hmem, hsur, h1, h2⟩
  · refine ⟨fun z => E (-z), -b, -a, by linarith, by simpa using hE.reverse, fun z e1 e2 =>
      hmem _ (by rw [Complex.neg_im]; linarith) (by rw [Complex.neg_im]; linarith), fun x hx => ?_,
      by simpa using h2, by simpa using h1⟩
    obtain ⟨z, z1, z2, z3⟩ := hsur x hx
    exact ⟨-z, by rw [Complex.neg_im]; linarith, by rw [Complex.neg_im]; linarith,
      by simpa using z3⟩

/-- the lines of a strip through the core are run once -/
lemma Str.once_of_core {α : TranslationStructure S₀ p₀ κ} {𝓛 : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural α 𝓛) {v : ℂ} {E : ℂ → S₀} {a b : ℝ} (h : Str 𝓛 v E a b) {z : ℂ}
    (h1 : a < z.im) (h2 : z.im < b) (hc : E z ∈ core α v) : Once E z := by
  obtain ⟨γ, hγ, h0⟩ := hc
  have key : ∀ t : ℝ, γ t = E (z + t) := fun t =>
    Sol.eqOn (𝓛 := 𝓛) isPreconnected_univ (fun t _ => sol_of_geo h𝓛 hγ.toIsGeo t)
      (fun t _ => h.line h1 h2 t) (mem_univ 0) (by simpa using h0) (mem_univ t)
  intro t ht e
  refine hγ.primitive t ht ?_
  rw [key, h0, e]

/-- a cylinder that continues two strips with the same period, seen in its maximal strip -/
lemma Persisted.pack [Nonempty (Fin m)] {α : TranslationStructure S₀ p₀ κ}
    {𝓛 : FlatLoc S₀ (range p₀)} (h𝓛 : IsNatural α 𝓛) {v : ℂ} {E E' : ℂ → S₀} {h₀ h₀' ε r : ℝ}
    (_ : 0 < ε) (hr : 0 < r) (h1 : r + 2 * ε ≤ h₀) (h1' : r + 2 * ε ≤ h₀') (h2 : ε ≤ ‖v‖)
    {c : Cylinder α} (h : Persisted 𝓛 v E h₀ ε c) (h' : Persisted 𝓛 v E' h₀' ε c) :
    ∃ (u : ℂ) (G : ℂ → S₀) (A B : ℝ) (ζ ζ' : ℂ), (c.vec = u ∨ c.vec = -u) ∧ ‖u - v‖ < ε ∧
      Str 𝓛 u G A B ∧ (A + r ≤ ζ.im ∧ ζ.im + r ≤ B ∧ G ζ = E 0) ∧
        A + r ≤ ζ'.im ∧ ζ'.im + r ≤ B ∧ G ζ' = E' 0 := by
  obtain ⟨s, u, F, ψ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  obtain ⟨s', u', F', ψ', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h'
  have huu : u' = u := by
    have h3 : u' = u ∨ u' = -u := by
      rcases a10 with a | a <;> rcases b10 with b | b <;> rw [a] at b
      · exact Or.inl b.symm
      · exact Or.inr (neg_eq_iff_eq_neg.1 b.symm)
      · exact Or.inr b.symm
      · exact Or.inl (neg_injective b).symm
    refine h3.resolve_right fun h3 => ?_
    rw [h3] at b5
    have h4 := norm_sub_le (u - v) (-(-u - v))
    rw [norm_neg, show u - v - -(-u - v) = -((2 : ℝ) * v) by push_cast; ring, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_two] at h4
    linarith
  rw [huu] at b4 b10
  obtain ⟨G, A, B, -, hG, hmem, hsur, ⟨_, _, _, _, ht⟩, ⟨_, _, _, _, ht'⟩⟩ := c.exists_param' h𝓛 a10
  -- one strip
  have key : ∀ (F : ℂ → S₀) (s : ℝ), r + ε ≤ s → Str 𝓛 u F (-s) s →
      (∀ z : ℂ, -s < z.im → z.im < s → F z ∈ c.band) → ∀ w : ℂ, ‖w‖ < ε →
        ∃ ζ : ℂ, A + r ≤ ζ.im ∧ ζ.im + r ≤ B ∧ G ζ = F w := by
    intro F s hs hF hFm w hw
    have hwi := (Complex.abs_im_le_norm w).trans_lt hw
    rw [abs_lt] at hwi
    obtain ⟨ζ, z1, z2, z3⟩ := hsur _ (hFm w (by linarith) (by linarith))
    have hT : Str 𝓛 u (fun z => F (z + w)) (-r) r :=
      (hF.translate w).mono (by linarith) (by linarith)
    refine ⟨ζ, ?_, ?_, z3⟩
    · have := hG.reverse.top_le ht' hr (F := fun z => F (-z + w)) (by simpa using hT.reverse)
        (ζ := -ζ) (by rw [Complex.neg_im]; linarith) (by rw [Complex.neg_im]; linarith)
        (by simpa using z3.symm)
      rw [Complex.neg_im] at this
      linarith
    · exact hG.top_le ht hr hT z1 z2 (by simpa using z3.symm)
  obtain ⟨w, w1, w2, w3, w4⟩ := a7.surj 0 (by simp; linarith) (by simp; linarith)
  obtain ⟨w', w1', w2', w3', w4'⟩ := b7.surj 0 (by simp; linarith) (by simp; linarith)
  rw [sub_zero] at w4 w4'
  obtain ⟨ζ, z1, z2, z3⟩ := key F s (by linarith) a4 a9 w w4
  obtain ⟨ζ', z1', z2', z3'⟩ := key F' s' (by linarith) b4 b9 w' w4'
  exact ⟨u, G, A, B, ζ, ζ', a10, a5, hG, ⟨z1, z2, by rw [z3, a6, w3]⟩, z1', z2',
    by rw [z3', b6, w3']⟩

variable {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}
  {𝓛 : ℕ → FlatLoc S₀ (range p₀)} {𝓛₀ : FlatLoc S₀ (range p₀)}

/-- the annulus between two core curves of one cylinder of `a n` converges -/
lemma _root_.RationalBilliards.Sec13.Conv.sep_aux [Nonempty (Fin m)] (h : Conv a a₀)
    (h𝓛₀ : IsNatural a₀ 𝓛₀) (h𝓛 : ∀ n, IsNatural (a n) (𝓛 n)) (l : Ultrafilter ℕ)
    (hl : (l : Filter ℕ) ≤ atTop) {D D' : Cylinder a₀} (hDD : D.vec = D'.vec) {u : ℕ → ℂ}
    (hu : Tendsto u l (𝓝 D.vec)) {x x' : S₀} (hx : x ∈ D.band) (hx' : x' ∈ D'.band) {r : ℝ}
    (hr : 0 < r) {G : ℕ → ℂ → S₀} {A B : ℕ → ℝ} {ζ ζ' : ℕ → ℂ}
    (hG : ∀ᶠ n in l, Str (𝓛 n) (u n) (G n) (A n) (B n) ∧ A n + r ≤ (ζ n).im ∧
      (ζ n).im ≤ (ζ' n).im ∧ (ζ' n).im + r ≤ B n ∧ G n (ζ n) = x ∧ G n (ζ' n) = x') : D = D' := by
  have hD := D.vec_ne
  have hDn := norm_pos_iff.2 hD
  set p : ℕ → ℂ := fun n => ζ' n - ζ n - (⌊(ζ' n - ζ n).re⌋ : ℂ) with hp
  have hpi : ∀ n, (p n).im = (ζ' n).im - (ζ n).im := fun n => by simp [hp]
  have hpr : ∀ n, (p n).re ∈ Icc (0 : ℝ) 1 := fun n => by
    have : (p n).re = Int.fract (ζ' n - ζ n).re := by simp only [hp, Complex.sub_re,
      Complex.intCast_re, Int.fract]
    rw [this]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  -- the strips, translated
  have hH : ∀ᶠ n in l, Str (𝓛 n) (u n) (fun z => G n (z + ζ n)) (-r) ((p n).im + r) ∧
      0 ≤ (p n).im ∧ G n (0 + ζ n) = x ∧ G n (p n + ζ n) = x' := by
    filter_upwards [hG] with n ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨(h1.translate (ζ n)).mono (by linarith) (by rw [hpi]; linarith), by rw [hpi]; linarith,
      by rw [zero_add]; exact h5, ?_⟩
    have := h1.per_int (-⌊(ζ' n - ζ n).re⌋) (ζ' n) (by linarith) (by linarith)
    rw [← h6, ← this]
    congr 1
    simp only [hp]; push_cast; ring
  -- the heights are bounded
  obtain ⟨R₀, hR₀, hrad⟩ := exists_radius 𝓛₀ (range_nonempty p₀)
  set R := 2 * R₀ / ‖D.vec‖ with hR
  have hR0 : 0 < R := by positivity
  have hle : ∀ᶠ n in l, (p n).im ≤ R := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    obtain ⟨F₀, hF₀, -⟩ := h.strip_limit h𝓛₀ h𝓛 l hl hu hD (F := fun n z => G n (z + ζ n)) (A := -r)
      (B := R) (by
        filter_upwards [hH, hcon] with n ⟨h1, _⟩ h2
        exact h1.mono le_rfl (by push Not at h2; linarith))
    have h3 := hF₀.height_le hrad hD (by linarith)
    have h4 : R * ‖D.vec‖ = 2 * R₀ := by rw [hR]; field_simp
    nlinarith
  -- the limit of the second point
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) R) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨q, hqK, hq⟩ := hK.ultrafilter_le_nhds (l.map p) (le_principal_iff.2 (by
    show ∀ᶠ n in l, p n ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) R
    filter_upwards [hH, hle] with n ⟨_, h2, _⟩ h3
    exact ⟨hpr n, h2, h3⟩))
  have hq' : Tendsto p l (𝓝 q) := hq
  have hq0 : 0 ≤ q.im := hqK.2.1
  have hqi : ∀ᶠ n in l, q.im - r / 2 < (p n).im :=
    (Complex.continuous_im.continuousAt.tendsto.comp hq').eventually (lt_mem_nhds (by linarith))
  obtain ⟨F₀, hF₀, hlim⟩ := h.strip_limit h𝓛₀ h𝓛 l hl hu hD (F := fun n z => G n (z + ζ n)) (A :=
      -r)
    (B := q.im + r / 2) (by
      filter_upwards [hH, hqi] with n ⟨h1, _⟩ h2
      exact h1.mono le_rfl (by linarith))
  have h01 : -r < (0 : ℂ).im := by simpa using hr
  have h02 : (0 : ℂ).im < q.im + r / 2 := by simp; linarith
  have e0 : F₀ 0 = x := by
    refine tendsto_nhds_unique (hlim 0 h01 h02 _ tendsto_const_nhds) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hH] with n ⟨_, _, h3, _⟩ using h3.symm
  have e1 : F₀ q = x' := by
    refine tendsto_nhds_unique (hlim q (by linarith) (by linarith) p hq')
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hH] with n ⟨_, _, _, h4⟩ using h4.symm
  have hcx : F₀ 0 ∈ core a₀ D.vec := by rw [e0]; exact (D.band_eq hx).1
  have hon := hF₀.once_of_core h𝓛₀ h01 h02 hcx
  have hx'D : x' ∈ D.band := by
    rw [← e1]
    exact hF₀.subset_band D rfl (fun z h1 h2 => hF₀.subset_core h𝓛₀ hD h01 h02 hon h1 h2) h01 h02
      (by rw [e0]; exact hx) (by linarith) (by linarith)
  exact Cylinder.eq_of_mem (v := D.vec) (Or.inl rfl) (Or.inl hDD.symm) hx'D hx'

/-- **distinct cylinders persist distinctly** (tex 5385–5391) -/
theorem _root_.RationalBilliards.Sec13.Conv.separate [Nonempty (Fin m)] (h : Conv a a₀)
    (h𝓛₀ : IsNatural a₀ 𝓛₀) (h𝓛 : ∀ n, IsNatural (a n) (𝓛 n)) {D D' : Cylinder a₀} (hne : D ≠ D')
    {E E' : ℂ → S₀} {h₀ h₀' : ℝ} (hP : Param 𝓛₀ D E h₀) (hP' : Param 𝓛₀ D' E' h₀') {ε ε' : ℝ}
    (hε : 0 < ε) (h1 : 8 * ε ≤ h₀) (h2 : 8 * ε ≤ ‖D.vec‖) (h3 : 16 * ε ≤ ‖D.vec‖ * h₀)
    (hε' : 0 < ε') (h1' : 8 * ε' ≤ h₀') (h2' : 8 * ε' ≤ ‖D'.vec‖)
    (h3' : 16 * ε' ≤ ‖D'.vec‖ * h₀') :
    ∀ᶠ n in atTop, ¬ ∃ c : Cylinder (a n), Persisted (𝓛 n) D.vec E h₀ ε c ∧
      Persisted (𝓛 n) D'.vec E' h₀' ε' c := by
  by_contra hcon
  have hfr : ∃ᶠ n in atTop, ∃ c : Cylinder (a n), Persisted (𝓛 n) D.vec E h₀ ε c ∧
      Persisted (𝓛 n) D'.vec E' h₀' ε' c := hcon
  have hNB := Filter.frequently_iff_neBot.1 hfr
  let l : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {n | ∃ c : Cylinder (a n),
    Persisted (𝓛 n) D.vec E h₀ ε c ∧ Persisted (𝓛 n) D'.vec E' h₀' ε' c})
  have hl' := Ultrafilter.of_le (atTop ⊓ 𝓟 {n | ∃ c : Cylinder (a n),
    Persisted (𝓛 n) D.vec E h₀ ε c ∧ Persisted (𝓛 n) D'.vec E' h₀' ε' c})
  have hl : (l : Filter ℕ) ≤ atTop := hl'.trans inf_le_left
  have hbad : ∀ᶠ n in l, ∃ c : Cylinder (a n), Persisted (𝓛 n) D.vec E h₀ ε c ∧
      Persisted (𝓛 n) D'.vec E' h₀' ε' c := (hl'.trans inf_le_right) (mem_principal_self _)
  -- finer closeness
  have hfine : ∀ δ > 0, ∀ᶠ n in l, ∀ c : Cylinder (a n), Persisted (𝓛 n) D.vec E h₀ ε c →
      Persisted (𝓛 n) D'.vec E' h₀' ε' c → Persisted (𝓛 n) D.vec E h₀ δ c ∧
        Persisted (𝓛 n) D'.vec E' h₀' δ c := by
    intro δ hδ
    filter_upwards [hl (h.persist h𝓛₀ h𝓛 hP (lt_min hδ hε)),
      hl (h.persist h𝓛₀ h𝓛 hP' (lt_min hδ hε'))] with n ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ c hc hc'
    have e1 := (hc₁.mono (min_le_right _ _)).unique D.vec_ne hε h1 h2 h3 hc
    have e2 := (hc₂.mono (min_le_right _ _)).unique D'.vec_ne hε' h1' h2' h3' hc'
    rw [e1] at hc₁
    rw [e2] at hc₂
    exact ⟨hc₁.mono (min_le_left _ _), hc₂.mono (min_le_left _ _)⟩
  -- the core vectors agree
  have hvv : D.vec = D'.vec := by
    refine vec_eq_of_pm ?_
    by_contra hc
    push Not at hc
    have g1 := norm_pos_iff.2 (sub_ne_zero.2 hc.1)
    have g2 := norm_pos_iff.2 (sub_ne_zero.2 hc.2)
    set δ := min ‖D.vec - D'.vec‖ ‖D.vec - -D'.vec‖ / 2 with hδ
    have hm : 0 < min ‖D.vec - D'.vec‖ ‖D.vec - -D'.vec‖ := lt_min g1 g2
    obtain ⟨n, ⟨c, hc1, hc2⟩, hn⟩ := (hbad.and (hfine δ (half_pos hm))).exists
    obtain ⟨⟨_, u, _, _, -, -, -, -, a5, -, -, -, -, a10⟩,
      ⟨_, u', _, _, -, -, -, -, b5, -, -, -, -, b10⟩⟩ := hn c hc1 hc2
    have g3 := min_le_left ‖D.vec - D'.vec‖ ‖D.vec - -D'.vec‖
    have g4 := min_le_right ‖D.vec - D'.vec‖ ‖D.vec - -D'.vec‖
    have g5 : u' = u ∨ u' = -u := by
      rcases a10 with a | a <;> rcases b10 with b | b <;> rw [a] at b
      · exact Or.inl b.symm
      · exact Or.inr (neg_eq_iff_eq_neg.1 b.symm)
      · exact Or.inr b.symm
      · exact Or.inl (neg_injective b).symm
    rcases g5 with g5 | g5 <;> rw [g5] at b5
    · have g6 := norm_sub_le (u - D'.vec) (u - D.vec)
      rw [sub_sub_sub_cancel_left] at g6
      linarith
    · have g6 := norm_add_le (u - D.vec) (-u - D'.vec)
      rw [show u - D.vec + (-u - D'.vec) = -(D.vec - -D'.vec) by ring, norm_neg] at g6
      linarith
  -- the common maximal strip
  have hh := hP.pos
  have hh' := hP'.pos
  have hDn := norm_pos_iff.2 D.vec_ne
  set r := min h₀ h₀' / 2 with hr
  have hm : 0 < min h₀ h₀' := lt_min hh hh'
  have hr0 : 0 < r := half_pos hm
  set δ := min (min ε ‖D.vec‖) (r / 2) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hε hDn) (half_pos hr0)
  have d1 : δ ≤ ‖D.vec‖ := (min_le_left _ _).trans (min_le_right _ _)
  have d2 : δ ≤ r / 2 := min_le_right _ _
  have d3 : 2 * r ≤ h₀ := by linarith [min_le_left h₀ h₀']
  have d4 : 2 * r ≤ h₀' := by linarith [min_le_right h₀ h₀']
  have hch : ∀ n, ∃ q : ℂ × (ℂ → S₀) × ℝ × ℝ × ℂ × ℂ, (∃ c : Cylinder (a n),
      Persisted (𝓛 n) D.vec E h₀ ε c ∧ Persisted (𝓛 n) D'.vec E' h₀' ε' c ∧
        Persisted (𝓛 n) D.vec E h₀ δ c ∧ Persisted (𝓛 n) D'.vec E' h₀' δ c) →
      (∃ c : Cylinder (a n), Persisted (𝓛 n) D.vec E h₀ ε c ∧ Persisted (𝓛 n) D'.vec E' h₀' ε' c ∧
        (c.vec = q.1 ∨ c.vec = -q.1)) ∧ ‖q.1 - D.vec‖ < δ ∧
      Str (𝓛 n) q.1 q.2.1 q.2.2.1 q.2.2.2.1 ∧
        (q.2.2.1 + r ≤ q.2.2.2.2.1.im ∧ q.2.2.2.2.1.im + r ≤ q.2.2.2.1 ∧
          q.2.1 q.2.2.2.2.1 = E 0) ∧
        q.2.2.1 + r ≤ q.2.2.2.2.2.im ∧ q.2.2.2.2.2.im + r ≤ q.2.2.2.1 ∧
          q.2.1 q.2.2.2.2.2 = E' 0 := by
    intro n
    by_cases hn : ∃ c : Cylinder (a n), Persisted (𝓛 n) D.vec E h₀ ε c ∧
      Persisted (𝓛 n) D'.vec E' h₀' ε' c ∧
        Persisted (𝓛 n) D.vec E h₀ δ c ∧ Persisted (𝓛 n) D'.vec E' h₀' δ c
    · obtain ⟨c, c1, c2, c3, c4⟩ := hn
      rw [← hvv] at c4
      obtain ⟨u, G, A, B, ζ, ζ', e1, e2, e3, e4, e5⟩ := c3.pack (h𝓛 n) hδ0 hr0 (by linarith)
        (by linarith) d1 c4
      exact ⟨(u, G, A, B, ζ, ζ'), fun _ => ⟨⟨c, c1, c2, e1⟩, e2, e3, e4, e5⟩⟩
    · exact ⟨(0, E, 0, 0, 0, 0), fun h => absurd h hn⟩
  choose q hq using hch
  have hq' := ((hbad.and (hfine δ hδ0)).mono fun n ⟨⟨c, c1, c2⟩, hf⟩ => hq n ⟨c, c1, c2,
      hf c c1 c2⟩)
  have hu : Tendsto (fun n => (q n).1) l (𝓝 D.vec) := by
    rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [hq', hfine (min e δ) (lt_min he hδ0)] with n ⟨⟨c, c1, c2, c3⟩, c4, _⟩ hn
    obtain ⟨⟨_, u, _, _, -, -, -, -, a5, -, -, -, -, a10⟩, -⟩ := hn c c1 c2
    have g5 : (q n).1 = u ∨ (q n).1 = -u := by
      rcases a10 with a | a <;> rcases c3 with b | b <;> rw [a] at b
      · exact Or.inl b.symm
      · exact Or.inr (neg_eq_iff_eq_neg.1 b.symm)
      · exact Or.inr b.symm
      · exact Or.inl (neg_injective b).symm
    rw [dist_eq_norm]
    rcases g5 with g5 | g5
    · rw [g5]; exact a5.trans_le (min_le_left _ _)
    · exfalso
      rw [g5] at c4
      have h4 := norm_sub_le (u - D.vec) (-(-u - D.vec))
      rw [norm_neg, show u - D.vec - -(-u - D.vec) = -((2 : ℝ) * D.vec) by push_cast; ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_two] at h4
      linarith [min_le_right e δ]
  have hE0 : E 0 ∈ D.band := hP.mem 0 (by simpa using hh) (by simpa using hh)
  have hE0' : E' 0 ∈ D'.band := hP'.mem 0 (by simpa using hh') (by simpa using hh')
  have hor : (∀ᶠ n in l, (q n).2.2.2.2.1.im ≤ (q n).2.2.2.2.2.im) ∨
      ∀ᶠ n in l, (q n).2.2.2.2.2.im ≤ (q n).2.2.2.2.1.im :=
    Ultrafilter.eventually_or.1 (Eventually.of_forall fun n => le_total _ _)
  rcases hor with ho | ho
  · refine hne (h.sep_aux h𝓛₀ h𝓛 l hl hvv hu hE0 hE0' hr0 (G := fun n => (q n).2.1)
      (A := fun n => (q n).2.2.1) (B := fun n => (q n).2.2.2.1) (ζ := fun n => (q n).2.2.2.2.1)
      (ζ' := fun n => (q n).2.2.2.2.2) ?_)
    filter_upwards [hq', ho] with n ⟨_, _, e3, ⟨e4, e5, e6⟩, e7, e8, e9⟩ h5
    exact ⟨e3, e4, h5, e8, e6, e9⟩
  · refine hne (h.sep_aux h𝓛₀ h𝓛 l hl hvv.symm (hvv ▸ hu) hE0' hE0 hr0 (G := fun n => (q n).2.1)
      (A := fun n => (q n).2.2.1) (B := fun n => (q n).2.2.2.1) (ζ := fun n => (q n).2.2.2.2.2)
      (ζ' := fun n => (q n).2.2.2.2.1) ?_).symm
    filter_upwards [hq', ho] with n ⟨_, _, e3, ⟨e4, e5, e6⟩, e7, e8, e9⟩ h5
    exact ⟨e3, e7, h5, e5, e9, e6⟩

/-- **finitely many cylinders persist, distinctly** (tex 5375–5391) -/
theorem _root_.RationalBilliards.Sec13.Conv.lower [Nonempty (Fin m)] (h : Conv a a₀)
    (hne : ∀ᶠ n in atTop, Nonempty (Cylinder (a n))) (Fs : Finset (Cylinder a₀)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ j : Cylinder a₀ → Cylinder (a n), InjOn j Fs ∧
      ∀ i ∈ Fs, ‖(j i).vec - i.vec‖ < ε ∨ ‖-(j i).vec - i.vec‖ < ε := by
  classical
  obtain ⟨𝓛₀, h𝓛₀⟩ := exists_natural a₀
  choose 𝓛 h𝓛 using fun n => exists_natural (a n)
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
  have k1 : ∀ᶠ n in atTop, ∀ D ∈ Fs, ∃ c : Cylinder (a n),
      Persisted (𝓛 n) D.vec (E D) (h₀ D) (e D) c :=
    (Finset.eventually_all Fs).2 fun D _ => h.persist h𝓛₀ h𝓛 (hP D) (he0 D)
  have k2 : ∀ᶠ n in atTop, ∀ D ∈ Fs, ∀ D' ∈ Fs, D ≠ D' → ¬ ∃ c : Cylinder (a n),
      Persisted (𝓛 n) D.vec (E D) (h₀ D) (e D) c ∧
        Persisted (𝓛 n) D'.vec (E D') (h₀ D') (e D') c := by
    refine (Finset.eventually_all Fs).2 fun D _ => (Finset.eventually_all Fs).2 fun D' _ => ?_
    by_cases hDD : D = D'
    · exact Eventually.of_forall fun n hn => absurd hDD hn
    · exact (h.separate h𝓛₀ h𝓛 hDD (hP D) (hP D') (he0 D) (he1 D) (he2 D) (he3 D) (he0 D') (he1 D')
        (he2 D') (he3 D')).mono fun n hn _ => hn
  filter_upwards [k1, k2, hne] with n h1 h2 h3
  choose! j hj using h1
  refine ⟨j, fun D hD D' hD' hDD => ?_, fun D hD => ?_⟩
  · by_contra hn
    exact h2 D hD D' hD' hn ⟨j D, hj D hD, by rw [hDD]; exact hj D' hD'⟩
  · obtain ⟨h', v', F, ψ, -, -, -, -, b5, -, -, -, -, b10⟩ := hj D hD
    rcases b10 with b | b <;> rw [b]
    · exact Or.inl (b5.trans_le (heε _))
    · right; rw [neg_neg]; exact b5.trans_le (heε _)

end Surface

end Sat18Cnt
end RationalBilliards
