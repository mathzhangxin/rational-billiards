/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.PolygonalCharts

/-!
# The chart at a boundary point of the pieces

At a point `a` on the boundary of a piece the sectors of the pieces `rot^l a`, `l < k` (`k` the
period), follow each other counterclockwise.  Their angles add up to `2 π n`, and they are glued to
a cone: `exists_chart_frontier`.
-/

open Set Filter Topology Metric Function

namespace RationalBilliards
namespace Sat18

open PolySystem

variable {ι : Type} {S : PolySystem ι} (hS : S.IsTranslationSurface) (hU : S.SimpleCorners)

/-! ### Uniform sectors -/

/-- (D) in the disc of radius `ε` about `a` the closed piece is one sector -/
def Good (a : Fr S) (ε : ℝ) : Prop := ∀ θ, Ang θ ((sOut hS hU a).2 - (sOut hS hU a).1) →
  ∀ r ∈ Ioo 0 ε, (∀ φ ∈ Ioo θ (θ + ang hS hU a), a.1.2 + pol r φ ∈ S.piece a.1.1) ∧
    (∀ φ ∈ Ioo (θ + ang hS hU a) (θ + 2 * Real.pi), a.1.2 + pol r φ ∉ closure (S.piece a.1.1)) ∧
    a.1.2 + pol r θ ∈ openSegment ℝ (sOut hS hU a).1 (sOut hS hU a).2 ∧
    a.1.2 + pol r (θ + ang hS hU a) ∈ openSegment ℝ (sIn hS hU a).1 (sIn hS hU a).2

lemma exists_good (a : Fr S) : ∃ ε > 0, Good hS hU a ε := by
  obtain ⟨h1, -, -, -, h5⟩ := data_spec hS hU a
  obtain ⟨θ₀, hθ₀⟩ := exists_angle (sub_ne_zero.2 (hS.wellFormed.side_ne _ _ h1.1).symm)
  obtain ⟨-, ε, hε, h⟩ := h5 θ₀ hθ₀
  refine ⟨ε, hε, fun θ hθ r hr => ?_⟩
  obtain ⟨k, hk⟩ := hθ.unique hθ₀
  have e2 : ∀ φ, pol r φ = pol r (φ - k * (2 * Real.pi)) := fun φ => by
    rw [← pol_add_int r (φ - k * (2 * Real.pi)) k]; congr 1; ring
  obtain ⟨a1, a2, a3, a4⟩ := h r hr
  refine ⟨fun φ hφ => ?_, fun φ hφ => ?_, ?_, ?_⟩
  · rw [e2]; exact a1 _ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  · rw [e2]; exact a2 _ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  · rw [e2, show θ - k * (2 * Real.pi) = θ₀ by linarith]; exact a3
  · rw [e2, show θ + ang hS hU a - k * (2 * Real.pi) = θ₀ + ang hS hU a by linarith]; exact a4

variable {hS hU} in
lemma Good.mono {a : Fr S} {ε ε' : ℝ} (h : Good hS hU a ε) (hle : ε' ≤ ε) : Good hS hU a ε' :=
  fun θ hθ r hr => h θ hθ r ⟨hr.1, hr.2.trans_le hle⟩

/-! ### Crossing a side near a boundary point -/

/-- crossing the incoming side near `b` leads to the same place near `rot b` -/
lemma gstep_near {b : Fr S} {w : ℂ} (h : b.1.2 + w ∈ segment ℝ (sIn hS hU b).1 (sIn hS hU b).2) :
    GStep S (b.1.1, b.1.2 + w) ((rot hS hU b).1.1, (rot hS hU b).1.2 + w) :=
  ⟨sIn hS hU b, (data_spec hS hU b).2.1.1, h, Prod.ext rfl (by
    change b.1.2 + S.shift b.1.1 (sIn hS hU b) + w = b.1.2 + w + S.shift b.1.1 (sIn hS hU b)
    ring)⟩

lemma side_eq (hS : S.IsTranslationSurface) {i : ι} {e e' : ℂ × ℂ} {z : ℂ} (he : e ∈ S.sides i)
    (he' : e' ∈ S.sides i) (h : z ∈ segment ℝ e.1 e.2) (h' : z ∈ openSegment ℝ e'.1 e'.2) :
    e = e' := by
  by_contra hne
  exact Set.disjoint_left.1 (hS.wellFormed.sides_disjoint i e' he' e he (Ne.symm hne)) h' h

/-- a gluing step from a point of the open incoming side -/
lemma gstep_in {b : Fr S} {w : ℂ} (h : b.1.2 + w ∈ openSegment ℝ (sIn hS hU b).1 (sIn hS hU b).2)
    {q : ι × ℂ} (hq : GStep S (b.1.1, b.1.2 + w) q) :
    q = ((rot hS hU b).1.1, (rot hS hU b).1.2 + w) := by
  obtain ⟨e, he, h1, rfl⟩ := hq
  obtain rfl := side_eq hS he (data_spec hS hU b).2.1.1 h1 h
  refine Prod.ext rfl ?_
  change b.1.2 + w + S.shift b.1.1 _ = b.1.2 + S.shift b.1.1 _ + w
  ring

/-- a gluing step from a point of the open outgoing side -/
lemma gstep_out {b : Fr S} {w : ℂ} (h : (rot hS hU b).1.2 + w ∈
      openSegment ℝ (sOut hS hU (rot hS hU b)).1 (sOut hS hU (rot hS hU b)).2)
    {q : ι × ℂ} (hq : GStep S ((rot hS hU b).1.1, (rot hS hU b).1.2 + w) q) :
    q = (b.1.1, b.1.2 + w) := by
  obtain ⟨e, he, h1, rfl⟩ := hq
  obtain rfl := side_eq hS he (data_spec hS hU (rot hS hU b)).1.1 h1 h
  obtain ⟨-, h3, h4⟩ := glue_glue hS (data_spec hS hU b).2.1.1
  rw [sOut_rot]
  refine Prod.ext h3 ?_
  change b.1.2 + S.shift b.1.1 (sIn hS hU b) + w +
    S.shift (S.next b.1.1 (sIn hS hU b)) (S.glue b.1.1 (sIn hS hU b)) = b.1.2 + w
  rw [h4]; ring

/-- a point inside a side is no corner -/
lemma not_vert_of_openSegment (hS : S.IsTranslationSurface) {p : Fr S} {e : ℂ × ℂ}
    (he : e ∈ S.sides p.1.1) (h : p.1.2 ∈ openSegment ℝ e.1 e.2) : p ∉ Vert S := by
  rintro ⟨e', he', h1⟩
  have h2 := side_eq hS he' he (h1 ▸ left_mem_segment ℝ _ _) h
  subst h2
  rw [h1] at h
  exact not_mem_openSegment_left (hS.wellFormed.side_ne _ _ he) h

variable [Finite ι]

/-! ### The orbit -/

/-- (D) the angle at which the `l`-th sector starts -/
noncomputable def bet (a : Fr S) (θ₀ : ℝ) (l : ℕ) : ℝ :=
  θ₀ + ∑ m ∈ Finset.range l, ang hS hU ((rot hS hU)^[m] a)

omit [Finite ι] in
lemma bet_succ (a : Fr S) (θ₀ : ℝ) (l : ℕ) : bet hS hU a θ₀ (l + 1) =
    bet hS hU a θ₀ l + ang hS hU ((rot hS hU)^[l] a) := by
  unfold bet; rw [Finset.sum_range_succ, add_assoc]

omit [Finite ι] in
lemma bet_strictMono (a : Fr S) (θ₀ : ℝ) : StrictMono (bet hS hU a θ₀) :=
  strictMono_nat_of_lt_succ fun l => by
    rw [bet_succ]; linarith [(data_spec hS hU ((rot hS hU)^[l] a)).2.2.1]

omit [Finite ι] in
lemma ang_bet {a : Fr S} {θ₀ : ℝ} (h : Ang θ₀ ((sOut hS hU a).2 - (sOut hS hU a).1)) (l : ℕ) :
    Ang (bet hS hU a θ₀ l) ((sOut hS hU ((rot hS hU)^[l] a)).2 -
      (sOut hS hU ((rot hS hU)^[l] a)).1) := by
  induction l with
  | zero => simpa [bet] using h
  | succ l ih => rw [bet_succ, iterate_succ_apply']; exact ang_rot hS hU ih

/-- **the angles around a point add up to a multiple of `2 π`** -/
lemma exists_bet_period {a : Fr S} {θ₀ : ℝ} (h : Ang θ₀ ((sOut hS hU a).2 - (sOut hS hU a).1)) :
    ∃ n : ℕ, n ≠ 0 ∧ bet hS hU a θ₀ (minimalPeriod (rot hS hU) a) = θ₀ + 2 * Real.pi * n := by
  have hp := minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts hS hU a)
  have h1 := ang_bet hS hU h (minimalPeriod (rot hS hU) a)
  rw [iterate_minimalPeriod] at h1
  obtain ⟨k, hk⟩ := h1.unique h
  have h2 : θ₀ < bet hS hU a θ₀ (minimalPeriod (rot hS hU) a) := by
    have := bet_strictMono hS hU a θ₀ hp
    simpa [bet] using this
  have h3 : (0 : ℝ) < k := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) Real.two_pi_pos.le
    linarith
  have h4 : 0 < k := by exact_mod_cast h3
  refine ⟨k.toNat, by omega, ?_⟩
  rw [hk]
  have : ((k.toNat : ℕ) : ℝ) = k := by
    have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg h4.le
    exact_mod_cast this
  rw [this]; ring

/-- (D) the points of the cycle of `a` -/
noncomputable def Orb (a : Fr S) : Set (Fr S) := range fun l : ℕ => (rot hS hU)^[l] a

lemma finite_orb (a : Fr S) : (Orb hS hU a).Finite := by
  have hp := minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts hS hU a)
  refine ((finite_Iio (minimalPeriod (rot hS hU) a)).image fun l => (rot hS hU)^[l] a).subset ?_
  rintro _ ⟨l, rfl⟩
  exact ⟨l % minimalPeriod (rot hS hU) a, Nat.mod_lt _ hp, iterate_mod_minimalPeriod_eq⟩

lemma mem_orb_iff {a : Fr S} {p : Pt S} : prj p = prj (ofFr a) ↔ ∃ b ∈ Orb hS hU a, ofFr b = p := by
  constructor
  · intro h
    rcases (mk_eq_iff hS hU).1 h.symm with h | ⟨a', b, h1, h2, k, h3⟩
    · exact ⟨a, ⟨0, rfl⟩, h⟩
    · obtain rfl : a' = a := Subtype.ext (congrArg pv h1)
      exact ⟨b, ⟨k, h3⟩, h2⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact mk_iterate hS hU a k

/-- a radius for all points of the cycle -/
lemma exists_radius (a : Fr S) : ∃ ρ > 0, (∀ b ∈ Orb hS hU a, Good hS hU b (2 * ρ)) ∧
    ∀ b ∈ Orb hS hU a, ∀ b' ∈ Orb hS hU a, b.1.1 = b'.1.1 → b ≠ b' → 2 * ρ < ‖b.1.2 - b'.1.2‖ := by
  have hf := finite_orb hS hU a
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ b ∈ Orb hS hU a, Good hS hU b (2 * ρ) := by
    rw [hf.eventually_all]
    intro b _
    obtain ⟨ε, hε, h⟩ := exists_good hS hU b
    filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with ρ hρ using h.mono (by linarith [hρ.2])
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ b ∈ Orb hS hU a, ∀ b' ∈ Orb hS hU a, b.1.1 = b'.1.1 →
      b ≠ b' → 2 * ρ < ‖b.1.2 - b'.1.2‖ := by
    rw [hf.eventually_all]
    intro b _
    rw [hf.eventually_all]
    intro b' _
    by_cases h : b.1.1 = b'.1.1 ∧ b ≠ b'
    · have h3 : 0 < ‖b.1.2 - b'.1.2‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 fun h4 => h.2 (Subtype.ext (Prod.ext h.1 h4)))
      filter_upwards [Ioo_mem_nhdsGT (half_pos h3)] with ρ hρ _ _ using by linarith [hρ.2]
    · exact Eventually.of_forall fun ρ h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨ρ, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨ρ, h5, h3, h4⟩

/-! ### Points near the cycle -/

omit [Finite ι] in
/-- a point of the closed piece near a boundary point is in the closed sector -/
lemma exists_angle_of_near {b : Fr S} {ε β : ℝ} (hg : Good hS hU b ε)
    (hβ : Ang β ((sOut hS hU b).2 - (sOut hS hU b).1)) {z : ℂ} (hz : z ∈ closure (S.piece b.1.1))
    (hr : ‖z - b.1.2‖ < ε) : ∃ θ ∈ Icc β (β + ang hS hU b), z = b.1.2 + pol ‖z - b.1.2‖ θ := by
  have hα := (data_spec hS hU b).2.2.1
  rcases (norm_nonneg (z - b.1.2)).eq_or_lt with h | h
  · refine ⟨β, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [← h, pol_zero, add_zero]
    exact sub_eq_zero.1 (norm_eq_zero.1 h.symm)
  · obtain ⟨θ, hθ, h1⟩ := exists_pol (z - b.1.2) β
    have h2 : z = b.1.2 + pol ‖z - b.1.2‖ θ := by rw [← h1]; ring
    refine ⟨θ, ⟨hθ.1, ?_⟩, h2⟩
    by_contra hc
    exact (hg β hβ _ ⟨h, hr⟩).2.1 θ ⟨not_le.1 hc, hθ.2⟩ (h2 ▸ hz)

omit [Finite ι] in
/-- the points of the closed sector are in the closed piece -/
lemma mem_closure_of_sector {b : Fr S} {ε β : ℝ} (hg : Good hS hU b ε)
    (hβ : Ang β ((sOut hS hU b).2 - (sOut hS hU b).1)) {r θ : ℝ} (hr : r ∈ Ico 0 ε)
    (hθ : θ ∈ Icc β (β + ang hS hU b)) : b.1.2 + pol r θ ∈ closure (S.piece b.1.1) := by
  obtain ⟨h1, h2, -⟩ := data_spec hS hU b
  have hfr : ∀ {e : ℂ × ℂ}, e ∈ S.sides b.1.1 → openSegment ℝ e.1 e.2 ⊆ closure (S.piece b.1.1) :=
    fun he => (openSegment_subset_segment ℝ _ _).trans
      ((segment_sub_frontier hS.wellFormed he).trans frontier_subset_closure)
  rcases hr.1.eq_or_lt with h | h
  · rw [← h, pol_zero, add_zero]; exact frontier_subset_closure b.2
  · obtain ⟨a1, -, a3, a4⟩ := hg β hβ r ⟨h, hr.2⟩
    rcases hθ.1.eq_or_lt with h3 | h3
    · rw [← h3]; exact hfr h1.1 a3
    · rcases hθ.2.eq_or_lt with h4 | h4
      · rw [h4]; exact hfr h2.1 a4
      · exact subset_closure (a1 θ ⟨h3, h4⟩)

/-- (D) the points near the cycle of `a` -/
def Near (a : Fr S) (ρ : ℝ) : Set (Pt S) :=
  {p | ∃ b ∈ Orb hS hU a, p.1 = b.1.1 ∧ ‖p.2.1 - b.1.2‖ < ρ}

lemma exists_pred {a b : Fr S} (hb : b ∈ Orb hS hU a) : ∃ c ∈ Orb hS hU a, rot hS hU c = b := by
  obtain ⟨l, rfl⟩ := hb
  have hp := minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts hS hU a)
  refine ⟨_, ⟨l + minimalPeriod (rot hS hU) a - 1, rfl⟩, ?_⟩
  dsimp only
  rw [← iterate_succ_apply' (rot hS hU),
    show (l + minimalPeriod (rot hS hU) a - 1).succ = l + minimalPeriod (rot hS hU) a by omega,
    iterate_add_minimalPeriod_eq]

omit [Finite ι] in
lemma rot_mem_orb {a b : Fr S} (hb : b ∈ Orb hS hU a) : rot hS hU b ∈ Orb hS hU a := by
  obtain ⟨l, rfl⟩ := hb
  exact ⟨l + 1, iterate_succ_apply' _ _ _⟩

omit [Finite ι] in
lemma exists_ang (b : Fr S) :
    ∃ β, Ang β ((sOut hS hU b).2 - (sOut hS hU b).1) := by
  obtain ⟨θ, hθ⟩ := exists_angle
    (sub_ne_zero.2 (hS.wellFormed.side_ne _ _ (data_spec hS hU b).1.1).symm)
  exact ⟨θ, hθ⟩

/-- the points near the cycle are a union of fibres of the projection -/
lemma near_saturated {a : Fr S} {ρ : ℝ} (hρ : ∀ b ∈ Orb hS hU a, Good hS hU b ρ) {p q : Pt S}
    (hp : p ∈ Near hS hU a ρ) (h : prj p = prj q) : q ∈ Near hS hU a ρ := by
  by_cases hpq : p = q
  · exact hpq ▸ hp
  obtain ⟨b, hb, h1, h2⟩ := hp
  obtain ⟨i, z, hz⟩ := p
  obtain rfl : i = b.1.1 := h1
  dsimp only at h2
  obtain ⟨β, hβ⟩ := exists_ang hS hU b
  obtain ⟨θ, hθ, h3⟩ := exists_angle_of_near hS hU (hρ b hb) hβ hz h2
  set r := ‖z - b.1.2‖ with hr
  rcases (norm_nonneg (z - b.1.2)).eq_or_lt with h0 | h0
  · -- a point of the cycle
    have h4 : z = b.1.2 := by rw [h3, hr, ← h0, pol_zero, add_zero]
    subst h4
    have h5 : prj q = prj (ofFr a) := h.symm.trans ((mem_orb_iff hS hU).2 ⟨b, hb, rfl⟩)
    obtain ⟨c, hc, rfl⟩ := (mem_orb_iff hS hU).1 h5
    refine ⟨c, hc, rfl, ?_⟩
    change ‖c.1.2 - c.1.2‖ < ρ
    rw [sub_self, norm_zero]; exact (hr.trans h0.symm) ▸ h2
  · obtain ⟨a1, -, a3, a4⟩ := hρ b hb β hβ r ⟨h0, h2⟩
    have hint : z ∉ S.piece b.1.1 := fun hc =>
      hpq (eq_of_mk_eq (p := ⟨b.1.1, z, hz⟩) hS hU hc h)
    have hzf : z ∈ frontier (S.piece b.1.1) := by
      rw [(hS.wellFormed.isOpen _).frontier_eq]; exact ⟨hz, hint⟩
    let p' : Fr S := ⟨(b.1.1, z), hzf⟩
    have hnorm : ∀ c : ℂ, ‖c + pol r θ - c‖ < ρ := fun c => by
      rw [add_sub_cancel_left, norm_pol h0.le]; exact h2
    have hstep : ∀ e ∈ S.sides b.1.1, z ∈ openSegment ℝ e.1 e.2 →
        GStep S (b.1.1, b.1.2 + pol r θ) (pv q) := fun e he hze => by
      have h5 := gstep_of_mk_eq (a := p') hS hU
        (not_vert_of_openSegment (p := p') hS he hze) (q := q) h hpq
      rw [← h3]; exact h5
    rcases hθ.1.eq_or_lt with h4 | h4
    · obtain ⟨c, hc, rfl⟩ := exists_pred hS hU hb
      have h5 : z ∈ openSegment ℝ (sOut hS hU (rot hS hU c)).1 (sOut hS hU (rot hS hU c)).2 := by
        rw [h3, ← h4]; exact a3
      have h6 := gstep_out hS hU (h3 ▸ h5) (hstep _ (data_spec hS hU _).1.1 h5)
      obtain ⟨h7, h8⟩ := Prod.mk.inj h6
      exact ⟨c, hc, h7, by rw [h8]; exact hnorm _⟩
    · rcases hθ.2.eq_or_lt with h5 | h5
      · have h5' : z ∈ openSegment ℝ (sIn hS hU b).1 (sIn hS hU b).2 := by
          rw [h3, h5]; exact a4
        have h6 := gstep_in hS hU (h3 ▸ h5') (hstep _ (data_spec hS hU _).2.1.1 h5')
        obtain ⟨h7, h8⟩ := Prod.mk.inj h6
        exact ⟨_, rot_mem_orb hS hU hb, h7, by rw [h8]; exact hnorm _⟩
      · exact absurd (h3 ▸ a1 θ ⟨h4, h5⟩) hint

omit [Finite ι] in
lemma isOpen_near (a : Fr S) (ρ : ℝ) : IsOpen (Near hS hU a ρ) := by
  have : Near hS hU a ρ = ⋃ b ∈ Orb hS hU a, {p : Pt S | p.1 = b.1.1} ∩
      {p | ‖p.2.1 - b.1.2‖ < ρ} := by
    ext p; simp [Near]
  rw [this]
  exact isOpen_biUnion fun b _ => (isClopen_piece _).isOpen.inter
    (isOpen_lt (continuous_pos.sub continuous_const).norm continuous_const)

lemma isOpen_mk_near {a : Fr S} {ρ : ℝ} (hρ : ∀ b ∈ Orb hS hU a, Good hS hU b ρ) :
    IsOpen (prj '' Near hS hU a ρ) := by
  rw [← isQuotientMap_mk.isOpen_preimage]
  have : prj ⁻¹' (prj '' Near hS hU a ρ) = Near hS hU a ρ := by
    ext p
    constructor
    · rintro ⟨q, hq, h⟩; exact near_saturated hS hU hρ hq h
    · exact fun hp => ⟨p, hp, rfl⟩
  rw [this]; exact isOpen_near hS hU a ρ

/-! ### The chart -/

open Classical in
/-- (D) the point with the coordinates `(r, θ)` in the piece of `b`; for coordinates outside the
closed piece the value is not used -/
noncomputable def sec (b : Fr S) (r θ : ℝ) : Surf S :=
  if h : b.1.2 + pol r θ ∈ closure (S.piece b.1.1) then prj ⟨b.1.1, _, h⟩ else prj (ofFr b)

omit [Finite ι] in
lemma sec_eq {b : Fr S} {r θ : ℝ} (h : b.1.2 + pol r θ ∈ closure (S.piece b.1.1)) :
    sec b r θ = prj ⟨b.1.1, _, h⟩ := dite_eq_left h

omit [Finite ι] in
lemma sec_zero (b : Fr S) (θ : ℝ) : sec b 0 θ = prj (ofFr b) := by
  have h : b.1.2 + pol 0 θ ∈ closure (S.piece b.1.1) := by
    rw [pol_zero, add_zero]; exact frontier_subset_closure b.2
  rw [sec_eq h]
  congr 1
  exact pv_injective (Prod.ext rfl (by change b.1.2 + pol 0 θ = b.1.2; rw [pol_zero, add_zero]))

omit [Finite ι] in
/-- the end of a sector is glued to the start of the next one -/
lemma sec_glue {b : Fr S} {ε β : ℝ} (hg : Good hS hU b ε) (hg' : Good hS hU (rot hS hU b) ε)
    (hβ : Ang β ((sOut hS hU b).2 - (sOut hS hU b).1)) {r : ℝ} (hr : r ∈ Ico 0 ε) :
    sec b r (β + ang hS hU b) = sec (rot hS hU b) r (β + ang hS hU b) := by
  have hα := (data_spec hS hU b).2.2.1
  have hα' := (data_spec hS hU (rot hS hU b)).2.2.1
  have h1 := mem_closure_of_sector hS hU hg hβ hr (θ := β + ang hS hU b) ⟨by linarith, le_rfl⟩
  have h2 := mem_closure_of_sector hS hU hg' (ang_rot hS hU hβ) hr (θ := β + ang hS hU b)
    ⟨le_rfl, by linarith⟩
  rw [sec_eq h1, sec_eq h2]
  refine mk_eq_of_gstep (gstep_near hS hU (b := b) ?_)
  rcases hr.1.eq_or_lt with h | h
  · rw [← h, pol_zero, add_zero]; exact (data_spec hS hU b).2.1.2.1
  · exact openSegment_subset_segment ℝ _ _ (hg β hβ r ⟨h, hr.2⟩).2.2.2

omit [Finite ι] in
lemma continuousOn_sec {b : Fr S} {ε β : ℝ} (hg : Good hS hU b ε)
    (hβ : Ang β ((sOut hS hU b).2 - (sOut hS hU b).1)) {ρ : ℝ} (hρ : ρ < ε) :
    ContinuousOn (fun p : ℝ × ℝ => sec b p.1 p.2) (Icc 0 ρ ×ˢ Icc β (β + ang hS hU b)) := by
  let K := Icc 0 ρ ×ˢ Icc β (β + ang hS hU b)
  have hK : ∀ p : K, b.1.2 + pol p.1.1 p.1.2 ∈ closure (S.piece b.1.1) := fun p =>
    mem_closure_of_sector hS hU hg hβ ⟨p.2.1.1, p.2.1.2.trans_lt hρ⟩ p.2.2
  have h1 : Continuous fun p : K => (⟨b.1.1, _, hK p⟩ : Pt S) := continuous_sigmaMk.comp
    ((continuous_const.add (continuous_pol.comp continuous_subtypeVal)).subtype_mk _)
  rw [continuousOn_iff_continuous_domRestrict]
  have h2 : K.domRestrict (fun p : ℝ × ℝ => sec b p.1 p.2) = prj ∘ fun p : K =>
      (⟨b.1.1, _, hK p⟩ : Pt S) := funext fun p => sec_eq (hK p)
  exact h2 ▸ continuous_mk.comp h1

/-- two sectors of the cycle meet in the glued sides only -/
lemma sec_inj {a b c : Fr S} {ρ β γ : ℝ} (hb : b ∈ Orb hS hU a) (hc : c ∈ Orb hS hU a)
    (hg : ∀ b ∈ Orb hS hU a, Good hS hU b (2 * ρ))
    (hsep : ∀ b ∈ Orb hS hU a, ∀ b' ∈ Orb hS hU a, b.1.1 = b'.1.1 → b ≠ b' →
      2 * ρ < ‖b.1.2 - b'.1.2‖)
    (hβ : Ang β ((sOut hS hU b).2 - (sOut hS hU b).1))
    (hγ : Ang γ ((sOut hS hU c).2 - (sOut hS hU c).1)) (hρ : 0 < ρ) {r r' θ θ' : ℝ}
    (hr : r ∈ Icc 0 ρ) (hr' : r' ∈ Icc 0 ρ) (hθ : θ ∈ Ico β (β + ang hS hU b))
    (hθ' : θ' ∈ Ico γ (γ + ang hS hU c)) (h : sec b r θ = sec c r' θ') :
    r = r' ∧ (r = 0 ∨ b = c ∧ ∃ k : ℤ, θ = θ' + k * (2 * Real.pi)) := by
  have hlt : ∀ {r : ℝ}, r ∈ Icc 0 ρ → r ∈ Ico 0 (2 * ρ) := fun hr => ⟨hr.1, by linarith [hr.2]⟩
  -- two points of the cycle near each other
  have hnear : ∀ b ∈ Orb hS hU a, ∀ c ∈ Orb hS hU a, b.1.1 = c.1.1 → ∀ {r r' θ θ' : ℝ},
      r ∈ Icc 0 ρ → r' ∈ Icc 0 ρ → b.1.2 + pol r θ = c.1.2 + pol r' θ' → b = c := by
    intro b hb c hc h1 r r' θ θ' hr hr' h2
    by_contra hne
    have h3 := hsep b hb c hc h1 hne
    have h4 : b.1.2 - c.1.2 = pol r' θ' - pol r θ := by linear_combination h2
    have h5 := norm_sub_le (pol r' θ') (pol r θ)
    rw [← h4, norm_pol hr.1, norm_pol hr'.1] at h5
    linarith [hr.2, hr'.2]
  -- a centre
  have hzero : ∀ b ∈ Orb hS hU a, ∀ c ∈ Orb hS hU a, ∀ {r' θ θ' γ : ℝ},
      Ang γ ((sOut hS hU c).2 - (sOut hS hU c).1) → r' ∈ Icc 0 ρ →
      θ' ∈ Ico γ (γ + ang hS hU c) → sec b 0 θ = sec c r' θ' → r' = 0 := by
    intro b hb c hc r' θ θ' γ hγ hr' hθ' h
    have h1 := mem_closure_of_sector hS hU (hg c hc) hγ (hlt hr') (Ico_subset_Icc_self hθ')
    rw [sec_zero, sec_eq h1, (mem_orb_iff hS hU).2 ⟨b, hb, rfl⟩] at h
    obtain ⟨d, hd, h2⟩ := (mem_orb_iff hS hU).1 h.symm
    obtain ⟨h3, h4⟩ := Prod.mk.inj (congrArg pv h2)
    have h4 : d.1.2 = c.1.2 + pol r' θ' := h4
    have h5 : d = c := hnear d hd c hc h3 (r := 0) (θ := 0) ⟨le_rfl, hρ.le⟩ hr'
      (by rw [pol_zero, add_zero]; exact h4)
    rw [h5] at h4
    have h6 : pol r' θ' = 0 := by linear_combination -h4
    rw [← norm_pol hr'.1 θ', h6, norm_zero]
  rcases hr.1.eq_or_lt with h0 | h0
  · subst h0
    exact ⟨(hzero b hb c hc hγ hr' hθ' h).symm, Or.inl rfl⟩
  rcases hr'.1.eq_or_lt with h0' | h0'
  · subst h0'
    exact absurd (hzero c hc b hb hβ hr hθ h.symm) h0.ne'
  have h1 := mem_closure_of_sector hS hU (hg b hb) hβ (hlt hr) (Ico_subset_Icc_self hθ)
  have h1' := mem_closure_of_sector hS hU (hg c hc) hγ (hlt hr') (Ico_subset_Icc_self hθ')
  rw [sec_eq h1, sec_eq h1'] at h
  by_cases hpq : (⟨b.1.1, _, h1⟩ : Pt S) = ⟨c.1.1, _, h1'⟩
  · obtain ⟨h3, h4⟩ := Prod.mk.inj (congrArg pv hpq)
    have h4 : b.1.2 + pol r θ = c.1.2 + pol r' θ' := h4
    have h5 := hnear b hb c hc h3 hr hr' h4
    subst h5
    have h6 := add_left_cancel h4
    have h7 : r = r' := by rw [← norm_pol hr.1 θ, h6, norm_pol hr'.1]
    subst h7
    refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
    rw [pol_eq, pol_eq r θ'] at h6
    exact angle_eq one_pos (by rw [one_smul]; exact smul_right_injective ℂ h0.ne' h6)
  · exfalso
    -- both points are at the start of their sectors
    have hstart : ∀ {b : Fr S} {β θ r : ℝ}, b ∈ Orb hS hU a →
        Ang β ((sOut hS hU b).2 - (sOut hS hU b).1) → r ∈ Icc 0 ρ → 0 < r →
        θ ∈ Ico β (β + ang hS hU b) → b.1.2 + pol r θ ∉ S.piece b.1.1 → θ = β := by
      intro b β θ r hb hβ hr h0 hθ hnot
      by_contra hne
      exact hnot ((hg b hb β hβ r ⟨h0, (hlt hr).2⟩).1 θ
        ⟨lt_of_le_of_ne hθ.1 (Ne.symm hne), hθ.2⟩)
    have hn : b.1.2 + pol r θ ∉ S.piece b.1.1 := fun hc' => hpq (eq_of_mk_eq hS hU hc' h)
    have hn' : c.1.2 + pol r' θ' ∉ S.piece c.1.1 := fun hc' =>
      hpq (eq_of_mk_eq hS hU hc' h.symm).symm
    have e1 := hstart hb hβ hr h0 hθ hn
    have e2 := hstart hc hγ hr' h0' hθ' hn'
    subst e1 e2
    have hfr : b.1.2 + pol r θ ∈ frontier (S.piece b.1.1) := by
      rw [(hS.wellFormed.isOpen _).frontier_eq]; exact ⟨h1, hn⟩
    have hopen := (hg b hb θ hβ r ⟨h0, (hlt hr).2⟩).2.2.1
    have hstep := gstep_of_mk_eq (a := ⟨(b.1.1, b.1.2 + pol r θ), hfr⟩) hS hU
      (not_vert_of_openSegment (p := ⟨(b.1.1, b.1.2 + pol r θ), hfr⟩) hS
        (data_spec hS hU b).1.1 hopen) (q := ⟨c.1.1, _, h1'⟩) h hpq
    obtain ⟨d, hd, rfl⟩ := exists_pred hS hU hb
    have h2 := gstep_out hS hU hopen hstep
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    have h4 : c.1.2 + pol r' θ' = d.1.2 + pol r θ := h4
    have h5 := hnear c hc d hd h3 hr' hr h4
    subst h5
    have h6 := add_left_cancel h4
    have h7 : r' = r := by rw [← norm_pol hr'.1 θ', h6, norm_pol hr.1]
    subst h7
    rw [pol_eq, pol_eq r' θ] at h6
    obtain ⟨k, hk⟩ := angle_eq (θ := θ') (θ' := θ) one_pos
      (by rw [one_smul]; exact smul_right_injective ℂ h0.ne' h6)
    obtain ⟨k', hk'⟩ := (ang_rot hS hU hγ).unique hβ
    have h8 : ang hS hU c = (k' - k : ℤ) * (2 * Real.pi) := by push_cast; linarith
    obtain ⟨-, -, h9, h10, -⟩ := data_spec hS hU c
    have h11 : (0 : ℝ) < (k' - k : ℤ) := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) Real.two_pi_pos.le
      linarith
    have h12 : ((k' - k : ℤ) : ℝ) < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) Real.two_pi_pos.le
      linarith
    have h13 : 0 < k' - k := by exact_mod_cast h11
    have h14 : k' - k < 1 := by exact_mod_cast h12
    omega

/-- **the chart at a boundary point**: the sectors of the cycle make a cone of angle `2 π n` -/
theorem exists_chart_frontier (a : Fr S) {θ₀ : ℝ}
    (hθ₀ : Ang θ₀ ((sOut hS hU a).2 - (sOut hS hU a).1)) {n : ℕ} (hn : n ≠ 0)
    (hper : bet hS hU a θ₀ (minimalPeriod (rot hS hU) a) = θ₀ + 2 * Real.pi * n) :
    ∃ ρ e, IsConeChart (prj (ofFr a)) n ρ e := by
  classical
  have := t2Space_surf hS hU
  obtain ⟨ρ, hρ, hg, hsep⟩ := exists_radius hS hU a
  set k := minimalPeriod (rot hS hU) a with hk
  have hk0 : 0 < k := minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts hS hU a)
  let A : ℕ → Fr S := fun l => (rot hS hU)^[l] a
  let β : ℕ → ℝ := bet hS hU a θ₀
  have hA : ∀ l, A l ∈ Orb hS hU a := fun l => ⟨l, rfl⟩
  have hβ : ∀ l, Ang (β l) ((sOut hS hU (A l)).2 - (sOut hS hU (A l)).1) := ang_bet hS hU hθ₀
  have hβs : ∀ l, β (l + 1) = β l + ang hS hU (A l) := bet_succ hS hU a θ₀
  have hβm : StrictMono β := bet_strictMono hS hU a θ₀
  have hβ0 : β 0 = θ₀ := by simp [β, bet]
  have hAs : ∀ l, A (l + 1) = rot hS hU (A l) := fun l => iterate_succ_apply' _ _ _
  have hAk : A k = a := iterate_minimalPeriod
  have hlt : ∀ {r : ℝ}, r ∈ Icc 0 ρ → r ∈ Ico 0 (2 * ρ) := fun hr => ⟨hr.1, by linarith [hr.2]⟩
  -- the sector of an angle
  have hidx : ∀ θ ∈ Ico θ₀ (θ₀ + 2 * Real.pi * n), ∃ l < k, θ ∈ Ico (β l) (β (l + 1)) := by
    intro θ hθ
    have h1 : ∃ m, θ < β m := ⟨k, by rw [show β k = _ from hper]; exact hθ.2⟩
    have h2 := Nat.find_spec h1
    have h3 : Nat.find h1 ≠ 0 := fun h => by
      rw [h, hβ0] at h2; exact absurd hθ.1 (not_le.2 h2)
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero h3
    refine ⟨l, ?_, ?_, ?_⟩
    · have := Nat.find_min' h1 (show θ < β k by rw [show β k = _ from hper]; exact hθ.2)
      omega
    · exact not_lt.1 (Nat.find_min h1 (by omega))
    · rw [hl] at h2; exact h2
  have hidx' : ∀ θ ∈ Icc θ₀ (θ₀ + 2 * Real.pi * n), ∃ l < k, θ ∈ Icc (β l) (β (l + 1)) := by
    intro θ hθ
    rcases hθ.2.eq_or_lt with h | h
    · refine ⟨k - 1, by omega, ?_, ?_⟩
      · rw [h, ← hper]; exact hβm.monotone (by omega)
      · rw [Nat.sub_add_cancel hk0, h]; exact hper.ge
    · obtain ⟨l, hl, h1⟩ := hidx θ ⟨hθ.1, h⟩
      exact ⟨l, hl, Ico_subset_Icc_self h1⟩
  let L : ℝ → ℕ := fun θ => if h : ∃ l < k, θ ∈ Icc (β l) (β (l + 1)) then h.choose else 0
  let T : ℝ × ℝ → Surf S := fun p => sec (A (L p.2)) p.1 p.2
  have hglue : ∀ l, ∀ r ∈ Icc 0 ρ, sec (A l) r (β (l + 1)) = sec (A (l + 1)) r (β (l + 1)) := by
    intro l r hr
    rw [hβs, hAs]
    exact sec_glue hS hU (hg _ (hA l)) (hAs l ▸ hg _ (hA (l + 1))) (hβ l) (hlt hr)
  have hsame : ∀ l m, l ≤ m → ∀ θ, θ ∈ Icc (β l) (β (l + 1)) → θ ∈ Icc (β m) (β (m + 1)) →
      ∀ r ∈ Icc 0 ρ, sec (A l) r θ = sec (A m) r θ := by
    intro l m hlm θ h1 h2 r hr
    rcases hlm.eq_or_lt with h | h
    · rw [h]
    · have h3 : β (l + 1) = β m := le_antisymm (hβm.monotone h) (h2.1.trans h1.2)
      have h4 : l + 1 = m := hβm.injective h3
      have h5 : θ = β (l + 1) := le_antisymm h1.2 (h3.trans_le h2.1)
      rw [h5, ← h4]; exact hglue l r hr
  have hT : ∀ l < k, ∀ θ ∈ Icc (β l) (β (l + 1)), ∀ r ∈ Icc 0 ρ, T (r, θ) = sec (A l) r θ := by
    intro l hl θ hθ r hr
    have hex : ∃ l < k, θ ∈ Icc (β l) (β (l + 1)) := ⟨l, hl, hθ⟩
    have h1 : L θ = hex.choose := dite_eq_left hex
    change sec (A (L θ)) r θ = _
    rw [h1]
    rcases le_total hex.choose l with h | h
    · exact hsame _ _ h θ hex.choose_spec.2 hθ r hr
    · exact (hsame _ _ h θ hθ hex.choose_spec.2 r hr).symm
  have hsub : ∀ l < k, Icc (β l) (β (l + 1)) ⊆ Icc θ₀ (θ₀ + 2 * Real.pi * n) := by
    intro l hl θ hθ
    refine ⟨?_, hθ.2.trans ?_⟩
    · rw [← hβ0]; exact (hβm.monotone (Nat.zero_le l)).trans hθ.1
    · rw [← hper]; exact hβm.monotone hl
  have hTc : ContinuousOn T (Icc 0 ρ ×ˢ Icc θ₀ (θ₀ + 2 * Real.pi * n)) := by
    have h1 : ContinuousOn T (⋃ l : Fin k, Icc 0 ρ ×ˢ Icc (β l) (β (l + 1))) := by
      refine (locallyFinite_of_finite _).continuousOn_iUnion
        (fun l => isClosed_Icc.prod isClosed_Icc) fun l => ?_
      have h2 := continuousOn_sec hS hU (hg _ (hA l)) (hβ l) (show ρ < 2 * ρ by linarith)
      rw [← hβs] at h2
      exact h2.congr fun p hp => hT l l.2 p.2 hp.2 p.1 hp.1
    refine h1.mono ?_
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    obtain ⟨l, hl, h2⟩ := hidx' θ hθ
    exact mem_iUnion.2 ⟨⟨l, hl⟩, hr, h2⟩
  have h00 : (0 : ℝ) ∈ Icc 0 ρ := ⟨le_rfl, hρ.le⟩
  have hT0 : ∀ θ ∈ Icc θ₀ (θ₀ + 2 * Real.pi * n), T (0, θ) = prj (ofFr a) := by
    intro θ hθ
    obtain ⟨l, hl, h1⟩ := hidx' θ hθ
    rw [hT l hl θ h1 0 h00, sec_zero]
    exact mk_iterate hS hU a l
  have hn0 : (0 : ℝ) < 2 * Real.pi * n := by
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have := Real.pi_pos
    positivity
  have hTper : ∀ r ∈ Icc 0 ρ, T (r, θ₀ + 2 * Real.pi * n) = T (r, θ₀) := by
    intro r hr
    have h1 : β (k - 1 + 1) = θ₀ + 2 * Real.pi * n := by rw [Nat.sub_add_cancel hk0]; exact hper
    rw [hT (k - 1) (by omega) _ ⟨h1 ▸ hβm.monotone (by omega), h1.ge⟩ r hr, ← h1, hglue _ r hr,
      Nat.sub_add_cancel hk0, hT 0 hk0 θ₀ ⟨hβ0.le, hβ0 ▸ hβm.monotone (by omega)⟩ r hr, hAk]
    have h2 : pol r (β k) = pol r θ₀ := by
      rw [show β k = _ from hper, ← pol_add_int r θ₀ n]; congr 1; push_cast; ring
    change sec a r (β k) = sec a r θ₀
    unfold sec; simp only [h2]
  have hTinj : ∀ r ∈ Icc 0 ρ, ∀ r' ∈ Icc 0 ρ, ∀ θ ∈ Ico θ₀ (θ₀ + 2 * Real.pi * n),
      ∀ θ' ∈ Ico θ₀ (θ₀ + 2 * Real.pi * n), T (r, θ) = T (r', θ') →
        r = r' ∧ (r = 0 ∨ θ = θ') := by
    intro r hr r' hr' θ hθ θ' hθ' h
    obtain ⟨l, hl, h1⟩ := hidx θ hθ
    obtain ⟨m, hm, h2⟩ := hidx θ' hθ'
    rw [hT l hl θ (Ico_subset_Icc_self h1) r hr, hT m hm θ' (Ico_subset_Icc_self h2) r' hr'] at h
    rw [hβs] at h1 h2
    obtain ⟨h3, h4⟩ := sec_inj hS hU (hA l) (hA m) hg hsep (hβ l) (hβ m) hρ hr hr' h1 h2 h
    refine ⟨h3, h4.imp id ?_⟩
    rintro ⟨h5, j, hj⟩
    have h6 : l = m := iterate_injOn_Iio_minimalPeriod (f := rot hS hU) (x := a) hl hm h5
    subst h6
    have h7 := (data_spec hS hU (A l)).2.2.2.1
    have h8 : j = 0 := by
      have a1 : (j : ℝ) < 1 := by
        by_contra hc
        have := mul_le_mul_of_nonneg_right (not_lt.1 hc) Real.two_pi_pos.le
        linarith [h1.1, h1.2, h2.1, h2.2]
      have a2 : (-1 : ℝ) < j := by
        by_contra hc
        have := mul_le_mul_of_nonneg_right (not_lt.1 hc) Real.two_pi_pos.le
        linarith [h1.1, h1.2, h2.1, h2.2]
      have a3 : j < 1 := by exact_mod_cast a1
      have a4 : -1 < j := by exact_mod_cast a2
      omega
    rw [hj, h8]; simp
  -- every point near the cycle has polar coordinates
  have hpolar : ∀ b ∈ Orb hS hU a, ∀ z (hz : z ∈ closure (S.piece b.1.1)), ‖z - b.1.2‖ < ρ →
      ∃ θ ∈ Icc θ₀ (θ₀ + 2 * Real.pi * n), z = b.1.2 + pol ‖z - b.1.2‖ θ ∧
        prj ⟨b.1.1, z, hz⟩ = T (‖z - b.1.2‖, θ) := by
    rintro b hb z hz hr
    obtain ⟨l, hl, rfl⟩ : ∃ l < k, A l = b := by
      obtain ⟨l, rfl⟩ := hb
      exact ⟨l % k, Nat.mod_lt _ hk0, iterate_mod_minimalPeriod_eq⟩
    obtain ⟨θ, hθ, h1⟩ := exists_angle_of_near hS hU (hg _ (hA l)) (hβ l) hz
      (by linarith)
    rw [← hβs] at hθ
    refine ⟨θ, hsub l hl hθ, h1, ?_⟩
    rw [hT l hl θ hθ _ ⟨norm_nonneg _, hr.le⟩, sec_eq (h1 ▸ hz)]
    congr 1
    exact pv_injective (Prod.ext rfl h1)
  have himg : T '' (Ico 0 ρ ×ˢ Icc θ₀ (θ₀ + 2 * Real.pi * n)) = prj '' Near hS hU a ρ := by
    ext y
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      obtain ⟨l, hl, h1⟩ := hidx' θ hθ
      have h2 := mem_closure_of_sector hS hU (hg _ (hA l)) (hβ l)
        (hlt (Ico_subset_Icc_self hr)) (hβs l ▸ h1)
      rw [hT l hl θ h1 r (Ico_subset_Icc_self hr), sec_eq h2]
      refine ⟨_, ⟨A l, hA l, rfl, ?_⟩, rfl⟩
      change ‖(A l).1.2 + pol r θ - (A l).1.2‖ < ρ
      rw [add_sub_cancel_left, norm_pol hr.1]; exact hr.2
    · rintro ⟨⟨i, z, hz⟩, ⟨b, hb, h1, h2⟩, rfl⟩
      obtain rfl : i = b.1.1 := h1
      obtain ⟨θ, hθ, -, h3⟩ := hpolar b hb z hz h2
      exact ⟨_, ⟨⟨norm_nonneg _, h2⟩, hθ⟩, h3.symm⟩
  have hg1 : ∀ b ∈ Orb hS hU a, Good hS hU b ρ := fun b hb => (hg b hb).mono (by linarith)
  obtain ⟨e, he1, -, he3⟩ := exists_chart_of_fan hρ hn hTc
    (fun θ hθ => (hT0 θ hθ).trans (hT0 θ₀ ⟨le_rfl, by linarith⟩).symm) hTper hTinj
    (by rw [himg]; exact isOpen_mk_near hS hU hg1)
  refine ⟨ρ, e, hρ, hn, fun q q' h1 h2 h3 hne => ?_, fun p => ?_, fun p q h1 h2 h3 => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := (mem_orb_iff hS hU).1 h1
    obtain ⟨c, hc, rfl⟩ := (mem_orb_iff hS hU).1 h2
    exact hsep b hb c hc h3 fun h => hne (h ▸ rfl)
  · rw [he1, himg]
    constructor
    · rintro ⟨p', h1, h2⟩
      obtain ⟨b, hb, h3, h4⟩ := near_saturated hS hU hg1 h1 h2
      exact ⟨ofFr b, (mem_orb_iff hS hU).2 ⟨b, hb, rfl⟩, h3.symm, h4⟩
    · rintro ⟨q, h1, h2, h3⟩
      obtain ⟨b, hb, rfl⟩ := (mem_orb_iff hS hU).1 h1
      exact ⟨p, ⟨b, hb, h2.symm, h3⟩, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := (mem_orb_iff hS hU).1 h1
    obtain ⟨i, z, hz⟩ := p
    obtain rfl : b.1.1 = i := h2
    have h3 : ‖z - b.1.2‖ < ρ := h3
    obtain ⟨θ, hθ, h4, h5⟩ := hpolar b hb z hz h3
    rw [h5, he3 _ ⟨norm_nonneg _, h3⟩ θ hθ]
    change pol ‖z - b.1.2‖ θ = z - b.1.2
    linear_combination -h4

/-- inside a side the chart is flat -/
lemma bet_period_of_not_vert {a : Fr S} (ha : a ∉ Vert S) (θ₀ : ℝ) {n : ℕ}
    (hper : bet hS hU a θ₀ (minimalPeriod (rot hS hU) a) = θ₀ + 2 * Real.pi * n) : n = 1 := by
  have hp : IsPeriodicPt (rot hS hU) 2 a := rot_rot hS hU ha
  have h1 := hp.minimalPeriod_le two_pos
  have h0 := minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts hS hU a)
  have h2 := ang_of_not_mem_vert hS hU ha
  have h3 := ang_of_not_mem_vert hS hU (rot_not_mem_vert hS hU ha)
  have hπ := Real.pi_pos
  have h4 : minimalPeriod (rot hS hU) a = 1 ∨ minimalPeriod (rot hS hU) a = 2 := by omega
  rcases h4 with h4 | h4
  · rw [h4] at hper
    simp only [bet, Finset.sum_range_one, iterate_zero, id_eq, h2] at hper
    have h5 : (2 * n : ℝ) = 1 := by
      have : Real.pi * (2 * n) = Real.pi * 1 := by linarith
      exact mul_left_cancel₀ hπ.ne' this
    have h6 : 2 * n = 1 := by exact_mod_cast h5
    omega
  · rw [h4] at hper
    simp only [bet, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iterate_zero, id_eq,
      h2, iterate_one, h3] at hper
    have h5 : (n : ℝ) = 1 := by
      have : Real.pi * (2 * n) = Real.pi * 2 := by linarith
      have := mul_left_cancel₀ hπ.ne' this
      linarith
    exact_mod_cast h5

end Sat18
end RationalBilliards
