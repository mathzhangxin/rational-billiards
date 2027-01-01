/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.TrajectoriesFromSaddles

/-!
# Saddle connections that run along sides

`H : Laid P α s`: the surface of `α` is glued from the pieces of `P`, lengths multiplied by `s`,
slits allowed, and `P` has no marked points in its pieces.

* `bankPts H i e τ`: (D) the points of the surface on the open side `e` of the piece `i`, seen from
  the bank with the sign `τ`;
* `Laid.along_side`: **a saddle connection that does not pass through the interior of a piece is one
  open side, seen from one of its banks**;
* `Laid.finite_along`: so there are finitely many of them.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18 Moduli

/-! ### A line along a side -/

/-- the part in the open side of a line parallel to the side -/
lemma line_in_side {e : ℂ × ℂ} (hne : e.1 ≠ e.2) {p u : ℂ} (hp : p ∈ openSegment ℝ e.1 e.2)
    (hu : u ≠ 0) (hpar : (u / (e.2 - e.1)).im = 0) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (∀ t ∈ Ioo a b, p + t • u ∈ openSegment ℝ e.1 e.2) ∧
      (∀ q ∈ openSegment ℝ e.1 e.2, ∃ t ∈ Ioo a b, q = p + t • u) ∧
      (p + a • u = e.1 ∨ p + a • u = e.2) ∧ (p + b • u = e.1 ∨ p + b • u = e.2) ∧
      ((b - a) • u = e.2 - e.1 ∨ (b - a) • u = -(e.2 - e.1)) := by
  have hd : e.2 - e.1 ≠ 0 := sub_ne_zero.2 hne.symm
  set ρ := (u / (e.2 - e.1)).re with hρ
  have huρ : u = ρ • (e.2 - e.1) := by
    rw [Complex.real_smul]
    have : u / (e.2 - e.1) = ((ρ : ℝ) : ℂ) := by apply Complex.ext <;> simp [hpar, hρ]
    rw [← this, div_mul_cancel₀ _ hd]
  have hρ0 : ρ ≠ 0 := fun h => hu (by rw [huρ, h, zero_smul])
  rw [openSegment_eq_image'] at hp ⊢
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ⟩ := hp
  have hline : ∀ t : ℝ, p + t • u = e.1 + (θ + t * ρ) • (e.2 - e.1) := fun t => by
    have h1 : e.1 + θ • (e.2 - e.1) = p := hθ
    rw [← h1, add_smul, mul_smul, ← huρ, add_assoc]
  have hq : ∀ θ' : ℝ, e.1 + θ' • (e.2 - e.1) = p + ((θ' - θ) / ρ) • u := fun θ' => by
    rw [hline, div_mul_cancel₀ _ hρ0, add_sub_cancel]
  have hend : ∀ a b : ℝ, (b - a) • u = ((b - a) * ρ) • (e.2 - e.1) := fun a b => by
    rw [mul_smul, ← huρ]
  rcases hρ0.lt_or_gt with h | h
  · refine ⟨(1 - θ) / ρ, -θ / ρ, div_neg_of_pos_of_neg (by linarith) h,
      div_pos_of_neg_of_neg (by linarith) h, fun t ht => ⟨θ + t * ρ, ⟨?_, ?_⟩, (hline t).symm⟩,
      ?_, Or.inr ?_, Or.inl ?_, Or.inr ?_⟩
    · have := (lt_div_iff_of_neg h).1 ht.2; linarith
    · have := (div_lt_iff_of_neg h).1 ht.1; linarith
    · rintro _ ⟨θ', ⟨h0, h1⟩, rfl⟩
      exact ⟨(θ' - θ) / ρ, ⟨(div_lt_div_right_of_neg h).2 (by linarith),
        (div_lt_div_right_of_neg h).2 (by linarith)⟩, hq θ'⟩
    · rw [hline, div_mul_cancel₀ _ hρ0, add_sub_cancel, one_smul, add_sub_cancel]
    · rw [hline, div_mul_cancel₀ _ hρ0, add_neg_cancel, zero_smul, add_zero]
    · rw [hend, sub_mul, div_mul_cancel₀ _ hρ0, div_mul_cancel₀ _ hρ0]; module
  · refine ⟨-θ / ρ, (1 - θ) / ρ, div_neg_of_neg_of_pos (by linarith) h,
      div_pos (by linarith) h, fun t ht => ⟨θ + t * ρ, ⟨?_, ?_⟩, (hline t).symm⟩,
      ?_, Or.inl ?_, Or.inr ?_, Or.inl ?_⟩
    · have := (div_lt_iff₀ h).1 ht.1; linarith
    · have := (lt_div_iff₀ h).1 ht.2; linarith
    · rintro _ ⟨θ', ⟨h0, h1⟩, rfl⟩
      exact ⟨(θ' - θ) / ρ, ⟨div_lt_div_of_pos_right (by linarith) h,
        div_lt_div_of_pos_right (by linarith) h⟩, hq θ'⟩
    · rw [hline, div_mul_cancel₀ _ hρ0, add_neg_cancel, zero_smul, add_zero]
    · rw [hline, div_mul_cancel₀ _ hρ0, add_sub_cancel, one_smul, add_sub_cancel]
    · rw [hend, sub_mul, div_mul_cancel₀ _ hρ0, div_mul_cancel₀ _ hρ0]; module

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ} {s : ℝ} {ι : Type*}
  {P : PolySystem ι}

/-- two geodesics that agree at a time and tend to the marked points at the right ends of their
intervals end at the same time -/
lemma right_end_eq {γ γ' : ℝ → S₀} {c : ℂ} {a a' b b' t₀ : ℝ} (h : ∀ t ∈ Ioo a b, GeoAt α γ c t)
    (h' : ∀ t ∈ Ioo a' b', GeoAt α γ' c t) (hb : Tendsto γ (𝓝[<] b) (𝓝ˢ (range p₀)))
    (hb' : Tendsto γ' (𝓝[<] b') (𝓝ˢ (range p₀))) (ht : t₀ ∈ Ioo a b) (ht' : t₀ ∈ Ioo a' b')
    (he : γ t₀ = γ' t₀) : b = b' := by
  have key : ∀ {γ γ' : ℝ → S₀} {a a' b b' : ℝ}, (∀ t ∈ Ioo a b, GeoAt α γ c t) →
      (∀ t ∈ Ioo a' b', GeoAt α γ' c t) → Tendsto γ (𝓝[<] b) (𝓝ˢ (range p₀)) →
      t₀ ∈ Ioo a b → t₀ ∈ Ioo a' b' → γ t₀ = γ' t₀ → ¬ b < b' := by
    intro γ γ' a a' b b' h h' hb ht ht' he hlt
    have h1 : EqOn γ γ' (Ioo (max a a') b) :=
      eqOn_of_geo isOpen_Ioo isPreconnected_Ioo
        (fun t ht => h t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩)
        (fun t ht => h' t ⟨(le_max_right _ _).trans_lt ht.1, ht.2.trans hlt⟩)
        ⟨max_lt ht.1 ht'.1, ht.2⟩ he
    have h2 := h' b ⟨ht'.1.trans ht.2, hlt⟩
    refine h2.avoid (mem_range_of_tendsto (hb.congr' ?_)
      (h2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b))))
    filter_upwards [Ioo_mem_nhdsLT (max_lt (ht.1.trans ht.2) (ht'.1.trans ht.2))] with t ht
      using h1 ht
  exact le_antisymm (not_lt.1 (key h' h hb' ht' ht he.symm)) (not_lt.1 (key h h' hb ht ht' he))

/-- the same at the left ends -/
lemma left_end_eq {γ γ' : ℝ → S₀} {c : ℂ} {a a' b b' t₀ : ℝ} (h : ∀ t ∈ Ioo a b, GeoAt α γ c t)
    (h' : ∀ t ∈ Ioo a' b', GeoAt α γ' c t) (ha : Tendsto γ (𝓝[>] a) (𝓝ˢ (range p₀)))
    (ha' : Tendsto γ' (𝓝[>] a') (𝓝ˢ (range p₀))) (ht : t₀ ∈ Ioo a b) (ht' : t₀ ∈ Ioo a' b')
    (he : γ t₀ = γ' t₀) : a = a' := by
  have key : ∀ {γ : ℝ → S₀} {a b : ℝ}, (∀ t ∈ Ioo a b, GeoAt α γ c t) →
      ∀ t ∈ Ioo (-b) (-a), GeoAt α (fun t => γ (-t)) (-c) t := by
    intro γ a b h t ht
    have h1 : GeoAt α γ c (-1 * t + 0) := h _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 := h1.affine
    push_cast at h2
    rw [neg_one_mul] at h2
    refine h2.congr (Eventually.of_forall fun t => ?_)
    show γ _ = γ _
    congr 1; ring
  have hlim : ∀ a : ℝ, Tendsto (fun t : ℝ => -t) (𝓝[<] (-a)) (𝓝[>] a) := fun a =>
    tendsto_nhdsWithin_iff.2 ⟨by
      have := (continuous_neg.tendsto (-a)).mono_left (nhdsWithin_le_nhds (s := Iio (-a)))
      rwa [neg_neg] at this, by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : t < -a := ht
      show a < -t
      linarith⟩
  have h1 := right_end_eq (key h) (key h') (ha.comp (hlim a)) (ha'.comp (hlim a')) (t₀ := -t₀)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    (by simpa using he)
  linarith

/-! ### The points of a side, seen from one bank -/

/-- the centre of a flat disk around a point of a side is the limit of the points of the piece on
the bank -/
lemma SideDisc.tendsto_center {Φ : ι → ℂ → S₀} {i : ι} {e : ℂ × ℂ} {p u₁ : ℂ} {ε : ℝ} {D : ℂ → S₀}
    (hD : SideDisc P α s Φ i e p u₁ ε D) {w : ℂ}
    (hw : 0 < (w / (e.2 - e.1)).im * (u₁ / (e.2 - e.1)).im) {y : ℂ} (hy : ‖y‖ < ε)
    (hy0 : (y / (e.2 - e.1)).im = 0) :
    (∀ᶠ r : ℝ in 𝓝[>] 0, p + y + r • -w ∈ P.piece i \ P.marked i) ∧
      Tendsto (fun r : ℝ => p + y + r • -w) (𝓝[>] 0) (𝓝 (p + y)) ∧
      Tendsto (fun r : ℝ => Φ i (p + y + r • -w)) (𝓝[>] 0) (𝓝 (D y)) := by
  have h1 : Tendsto (fun r : ℝ => y + r • -w) (𝓝[>] 0) (𝓝 y) := by
    have := ((by fun_prop : Continuous fun r : ℝ => y + r • -w).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hyb : y ∈ ball (0 : ℂ) ε := mem_ball_zero_iff.2 hy
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, (p + y + r • -w ∈ P.piece i \ P.marked i) ∧
      D (y + r • -w) = Φ i (p + y + r • -w) := by
    filter_upwards [h1.eventually (isOpen_ball.mem_nhds hyb), self_mem_nhdsWithin] with r h3 h4
    have h4 : (0 : ℝ) < r := h4
    obtain ⟨a1, a2, a3⟩ := hD.left (y + r • -w) (mem_ball_zero_iff.1 h3) (by
      rw [add_div, Complex.add_im, hy0, zero_add, im_smul_div, neg_div, Complex.neg_im]
      nlinarith)
    rw [← add_assoc] at a1 a2 a3
    exact ⟨⟨a1, a2⟩, a3⟩
  refine ⟨h2.mono fun r h => h.1, ?_, ?_⟩
  · simpa only [add_assoc] using h1.const_add p
  · exact (((hD.flat.continuousOn.continuousAt (isOpen_ball.mem_nhds hyb)).tendsto.comp
      h1).congr' (h2.mono fun r h => h.2))

/-- two flat disks around points of a side, on the same bank, agree on the side -/
lemma SideDisc.center_eq {Φ : ι → ℂ → S₀} {i : ι} {e : ℂ × ℂ} {p p' u₁ u₂ : ℂ} {ε ε' : ℝ}
    {D D' : ℂ → S₀} (hD : SideDisc P α s Φ i e p u₁ ε D) (hD' : SideDisc P α s Φ i e p' u₂ ε' D')
    (hu : 0 < (u₁ / (e.2 - e.1)).im * (u₂ / (e.2 - e.1)).im) {y y' : ℂ} (hy : ‖y‖ < ε)
    (hy0 : (y / (e.2 - e.1)).im = 0) (hy' : ‖y'‖ < ε') (hy0' : (y' / (e.2 - e.1)).im = 0)
    (he : p + y = p' + y') : D y = D' y' := by
  have hne := hD.ne
  have h1 := (hD.tendsto_center (w := u₁) (mul_self_pos.2 hne) hy hy0).2.2
  have h2 := (hD'.tendsto_center (w := u₁) hu hy' hy0').2.2
  rw [he] at h1
  exact tendsto_nhds_unique h1 h2

namespace Laid

variable (H : Laid P α s)

/-- (D) the points of the surface on the open side `e` of the piece `i`, seen from the bank on which
`τ` is the sign of the velocities that run into the side -/
def bankPts (i : ι) (e : ℂ × ℂ) (τ : ℝ) : Set S₀ :=
  {x | ∃ p u₁ ε D, SideDisc P α s H.Φ i e p u₁ ε D ∧ 0 < τ * (u₁ / (e.2 - e.1)).im ∧ D 0 = x}

/-- **a saddle connection that does not pass through the interior of a piece is one open side, seen
from one of its banks** -/
theorem along_side (hM : ∀ i, P.marked i = ∅) {σ : ℝ → S₀} {v : ℂ}
    (hσ : IsSaddleConnection α σ v)
    (hout : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ i, ∀ z ∈ P.piece i, σ r ≠ H.Φ i z) :
    ∃ i, ∃ e ∈ P.sides i, ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      (v = s • (e.2 - e.1) ∨ v = -(s • (e.2 - e.1))) ∧
      σ '' Ioo (0 : ℝ) 1 = H.bankPts i e τ := by
  have hW := H.glued.wellFormed
  have hs := H.pos
  -- unit time, velocity `s u`
  set u : ℂ := (s⁻¹ : ℝ) • v with hudef
  have hu : u ≠ 0 := smul_ne_zero (inv_ne_zero hs.ne') hσ.ne_zero
  have hvu : v = s • u := by rw [hudef, smul_inv_smul₀ hs.ne']
  have hun := norm_pos_iff.2 hu
  have hσ1 : IsSaddleConnection α σ ((1 : ℝ) * (s • u)) := by
    rw [Complex.ofReal_one, one_mul, ← hvu]; exact hσ
  obtain ⟨hG, hG1, hG0⟩ := hσ1.unit_speed one_pos
  simp only [div_one] at hG hG1 hG0
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  rcases H.surj _ (hG _ hhalf).avoid with ⟨i, z, hz, hx⟩ | ⟨i, e, p, u₁, ε, D, hD, hx⟩
  · exact absurd hx.symm (hout _ hhalf i z hz.1)
  have hd : e.2 - e.1 ≠ 0 := sub_ne_zero.2 (hW.side_ne _ e hD.mem).symm
  have hsq : 0 < (u₁ / (e.2 - e.1)).im * (u₁ / (e.2 - e.1)).im := mul_self_pos.2 hD.ne
  -- the direction is parallel to the side
  have hpar : (u / (e.2 - e.1)).im = 0 := by
    by_contra hne
    set η := min (ε / ‖u‖) (1 / 2) with hη
    have hη0 : 0 < η := lt_min (div_pos hD.pos hun) (by norm_num)
    have hη1 : η ≤ ε / ‖u‖ := min_le_left _ _
    have hη2 : η ≤ 1 / 2 := min_le_right _ _
    have hsm : ∀ t : ℝ, |t| < η → ‖t • u‖ < ε := fun t ht => by
      rw [norm_smul, Real.norm_eq_abs]; exact (lt_div_iff₀ hun).1 (ht.trans_le hη1)
    have key := hD.flat.follow_on (T := 1 / 2) (w := 0) (γ := σ) (a := -η) (b := η) (t₀ := 0)
      (fun t ht => hG _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => by rw [zero_add, mem_ball_zero_iff]; exact hsm t (abs_lt.2 ht))
      ⟨by linarith, hη0⟩ (by simpa using hx.symm) (η / 2) ⟨by linarith, by linarith⟩
    rw [zero_add] at key
    have hlt : ‖(η / 2) • u‖ < ε := hsm _ (by rw [abs_of_pos (half_pos hη0)]; linarith)
    have hr : 1 / 2 + η / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rcases (mul_ne_zero hne hD.ne).lt_or_gt with hσ | hσ
    · obtain ⟨a1, -, a3⟩ := hD.left _ hlt (by rw [im_smul_div, mul_assoc]; nlinarith)
      exact hout _ hr _ _ a1 (key.trans a3)
    · obtain ⟨a1, -, a3⟩ := hD.right _ hlt (by rw [im_smul_div, mul_assoc]; positivity)
      exact hout _ hr _ _ a1 (key.trans a3)
  obtain ⟨a, b, ha, hb, hin, hsurj, hea, heb, hlen⟩ :=
    line_in_side (hW.side_ne _ e hD.mem) hD.mem_side hu hpar
  -- the disks along the side, on the bank of `u₁`
  have hu₁ : u₁ ≠ 0 := fun h0 => hD.ne (by rw [h0]; simp)
  have hn1 : 0 < ‖u₁‖ := norm_pos_iff.2 hu₁
  have hbank : 0 < P.hitTime (⟨i, p, -u₁⟩ : State ι) := by
    refine (div_pos (half_pos hD.pos) hn1).trans_le (le_hitTime hW _ (neg_ne_zero.2 hu₁)
      fun t h0 ht => ?_)
    exact (hD.left (t • -u₁) (by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg h0.le]
      have := (le_div_iff₀ hn1).1 ht
      linarith [hD.pos]) (by rw [im_smul_div, neg_div, Complex.neg_im]; nlinarith)).1
  have hdisc : ∀ t ∈ Ioo a b, ∃ ε D, SideDisc P α s H.Φ i e (p + t • u) u₁ ε D := fun t ht => by
    have h1 := hitTime_pos_along hW (⟨i, p, -u₁⟩ : State ι) hbank hD.mem hD.mem_side (hin t ht)
    refine H.side i e hD.mem _ (hin t ht) u₁ ⟨_, h1, fun r h0 hr => ?_⟩
    have := mem_piece_of_lt_hitTime (S := P) (⟨i, p + t • u, -u₁⟩ : State ι) h0 hr
    simpa [sub_eq_add_neg] using this
  choose! ε' D' hD' using hdisc
  have htu : ∀ t : ℝ, ((t • u) / (e.2 - e.1)).im = 0 := fun t => by
    rw [im_smul_div, hpar, mul_zero]
  -- the centres form a geodesic
  have hgeo : ∀ t ∈ Ioo a b, GeoAt α (fun t => D' t 0) (s • u) t := by
    intro t ht
    have h1 := (hD' t ht).flat.at (w := 0) (v := u) (t := t + -t)
      (by rw [add_neg_cancel, zero_smul, add_zero]; exact mem_ball_self (hD' t ht).pos)
    refine (GeoAt.shift h1).congr ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,
        ball_mem_nhds t (div_pos (hD' t ht).pos hun)] with t' h2 h3
    have h4 : ‖(t' - t) • u‖ < ε' t := by
      rw [mem_ball, Real.dist_eq] at h3
      rw [norm_smul, Real.norm_eq_abs]; exact (lt_div_iff₀ hun).1 h3
    rw [zero_add, ← sub_eq_add_neg]
    exact (hD' t' h2).center_eq (hD' t ht) hsq (by rw [norm_zero]; exact (hD' t' h2).pos) (by simp)
      h4 (htu _) (by module)
  -- the ends of the side are marked
  have hends : ∀ {b₀ : ℝ} {l : Filter ℝ}, p + b₀ • u ∈ P.obstacles i → l ≤ 𝓝 b₀ →
      Ioo a b ∈ l → Tendsto (fun t => D' t 0) l (𝓝ˢ (range p₀)) := by
    intro b₀ l hq hl hIoo
    refine (hasBasis_nhdsSet (range p₀)).tendsto_right_iff.2 fun V hV => ?_
    obtain ⟨V', hV', hVr, hVV⟩ := normal_exists_closure_subset (finite_range p₀).isClosed hV.1 hV.2
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1
      ((H.corner i _ hq).eventually (hV'.mem_nhdsSet.2 hVr))
    have h3 : ∀ᶠ t in 𝓝 b₀, p + t • u ∈ ball (p + b₀ • u) r :=
      ((by fun_prop : Continuous fun t : ℝ => p + t • u).tendsto b₀).eventually
        (ball_mem_nhds _ hr)
    filter_upwards [hl h3, hIoo] with t h4 ht
    refine hVV ?_
    obtain ⟨h5, h6, h7⟩ := (hD' t ht).tendsto_center (w := u₁) hsq (y := 0)
      (by rw [norm_zero]; exact (hD' t ht).pos) (by simp)
    rw [add_zero] at h5 h6 h7
    refine mem_closure_of_tendsto h7 ?_
    filter_upwards [h5, h6.eventually (isOpen_ball.mem_nhds h4)] with y a1 a2 using h2 ⟨a2, a1⟩
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha, hb⟩
  have hobs : ∀ {q : ℂ}, q = e.1 ∨ q = e.2 → q ∈ P.obstacles i := fun h =>
    (mem_obstacles_iff hM).2 ⟨e, hD.mem, h⟩
  have hstart : σ (0 + 1 / 2) = D' 0 0 := by
    rw [zero_add, ← hx]
    exact hD.center_eq (hD' 0 h0) hsq (by rw [norm_zero]; exact hD.pos) (by simp)
      (by rw [norm_zero]; exact (hD' 0 h0).pos) (by simp) (by simp)
  have hgeoσ : ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), GeoAt α (fun t => σ (t + 1 / 2)) (s • u) t :=
    fun t ht => GeoAt.shift (hG _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h0' : (0 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by constructor <;> norm_num
  have hc : Continuous fun t : ℝ => t + 1 / 2 := by fun_prop
  have hb2 : (1 / 2 : ℝ) = b := by
    refine right_end_eq hgeoσ hgeo (hG1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
      (hends (hobs heb) nhdsWithin_le_nhds (Ioo_mem_nhdsLT (ha.trans hb))) h0' h0 hstart
    · have := (hc.tendsto (1 / 2)).mono_left (nhdsWithin_le_nhds (s := Iio (1 / 2 : ℝ)))
      rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : t < 1 / 2 := ht
      show t + 1 / 2 < 1
      linarith
  have ha2 : (-(1 / 2) : ℝ) = a := by
    refine left_end_eq hgeoσ hgeo (hG0.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
      (hends (hobs hea) nhdsWithin_le_nhds (Ioo_mem_nhdsGT (ha.trans hb))) h0' h0 hstart
    · have := (hc.tendsto (-(1 / 2))).mono_left (nhdsWithin_le_nhds (s := Ioi (-(1 / 2) : ℝ)))
      rwa [show (-(1 / 2) : ℝ) + 1 / 2 = 0 by norm_num] at this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : -(1 / 2) < t := ht
      show 0 < t + 1 / 2
      linarith
  have hEq : ∀ t ∈ Ioo a b, σ (t + 1 / 2) = D' t 0 :=
    eqOn_of_geo isOpen_Ioo isPreconnected_Ioo (fun t ht => hgeoσ t (by rw [ha2, hb2]; exact ht))
      hgeo h0 hstart
  obtain ⟨τ, hτ, hτu⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < τ * (u₁ / (e.2 - e.1)).im := by
    rcases hD.ne.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  refine ⟨i, e, hD.mem, τ, hτ, ?_, ?_⟩
  · rw [← hb2, ← ha2, show (1 / 2 - -(1 / 2) : ℝ) = 1 by norm_num, one_smul] at hlen
    rcases hlen with h | h
    · exact Or.inl (by rw [hvu, h])
    · exact Or.inr (by rw [hvu, h, smul_neg])
  · ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      have ht : r - 1 / 2 ∈ Ioo a b := by
        rw [← ha2, ← hb2]; constructor <;> linarith [hr.1, hr.2]
      refine ⟨_, u₁, _, _, hD' _ ht, hτu, ?_⟩
      rw [← hEq _ ht, sub_add_cancel]
    · rintro ⟨p', u₂, ε₂, D₂, hD₂, h2, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hsurj p' hD₂.mem_side
      refine ⟨t + 1 / 2, ?_, ?_⟩
      · rw [← ha2, ← hb2] at ht; constructor <;> linarith [ht.1, ht.2]
      · rw [hEq t ht]
        refine (hD' t ht).center_eq hD₂ ?_ (by rw [norm_zero]; exact (hD' t ht).pos) (by simp)
          (by rw [norm_zero]; exact hD₂.pos) (by simp) rfl
        have h3 := mul_pos hτu h2
        have h4 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
        nlinarith

/-- **finitely many saddle connections do not pass through the interior of a piece** -/
theorem finite_along [Finite ι] (hM : ∀ i, P.marked i = ∅) :
    {c : ℂ × Set S₀ | ∃ σ, IsSaddleConnection α σ c.1 ∧ c.2 = σ '' Ioo (0 : ℝ) 1 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, ∀ i, ∀ z ∈ P.piece i, σ r ≠ H.Φ i z}.Finite := by
  have h1 : (⋃ i, (fun e => (i, e)) '' (↑(P.sides i) : Set (ℂ × ℂ))).Finite :=
    finite_iUnion fun i => (P.sides i).finite_toSet.image _
  refine ((h1.prod ((toFinite ({1, -1} : Set ℝ)).prod (toFinite ({1, -1} : Set ℝ)))).image
    fun t : (ι × ℂ × ℂ) × ℝ × ℝ =>
      (t.2.1 • s • (t.1.2.2 - t.1.2.1), H.bankPts t.1.1 t.1.2 t.2.2)).subset ?_
  rintro ⟨v, S⟩ ⟨σ, hσ, hS, hout⟩
  obtain ⟨i, e, he, τ, hτ, hv, himg⟩ := H.along_side hM hσ hout
  have hie : (i, e) ∈ ⋃ i, (fun e => (i, e)) '' (↑(P.sides i) : Set (ℂ × ℂ)) :=
    mem_iUnion.2 ⟨i, e, he, rfl⟩
  rcases hv with hv | hv
  · refine ⟨((i, e), 1, τ), ⟨hie, by simp, hτ⟩, Prod.ext ?_ (himg.symm.trans hS.symm)⟩
    show (1 : ℝ) • s • (e.2 - e.1) = v
    rw [one_smul]; exact hv.symm
  · refine ⟨((i, e), -1, τ), ⟨hie, by simp, hτ⟩, Prod.ext ?_ (himg.symm.trans hS.symm)⟩
    show (-1 : ℝ) • s • (e.2 - e.1) = v
    rw [neg_one_smul]; exact hv.symm

end Laid

end Sat18Cnt
end RationalBilliards
