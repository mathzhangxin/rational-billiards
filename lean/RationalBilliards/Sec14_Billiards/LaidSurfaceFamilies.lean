/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.LaidSurfaceGeodesics
import RationalBilliards.Sec14_Billiards.CylinderDescriptions

/-!
# The periodic families of a surface glued from pieces are its cylinders, slits allowed

For `H : Laid P α s`: every closed geodesic of `α` passes through the interior of a piece, because
it cannot run along a side to a corner (`Laid.exists_free`), so it is the trajectory of periodic
states of `P`.  Transverse displacements are the deformations of closed geodesics.

* `Laid.fam : P.Family ≃ Sat18.Cyl α`;
* `Laid.fam_len`: the circumference is `s` times the primitive length;
* **`Laid.count_eq`**: `N_P(R) = N_X(s R)`.
-/

open Set Filter Topology Metric Dynamics Function
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18

/-- a locally constant function on `[0, 1]` has equal values at the ends -/
lemma eq_of_loc_const {β : Type*} {g : ℝ → β}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ᶠ y in 𝓝[Icc 0 1] x, g y = g x) : g 0 = g 1 :=
  (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).induction₂' (fun x y => g x = g y)
    (fun x hx => (h x hx).mono fun _ hy => ⟨hy.symm, hy⟩) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ} {s : ℝ} {ι : Type*}
  {P : PolySystem ι}

/-- in a flat map the displacement on the surface is a translation -/
lemma FlatOn.dsp {O : Set ℂ} {D : ℂ → S₀} (h : FlatOn α s O D) (hs : 0 < s) {w : ℂ} (hw : w ∈ O) :
    ∃ ε > 0, ∀ δ : ℂ, ‖δ‖ < ε → w + s⁻¹ • δ ∈ O ∧ Sat18.dsp α (D w) δ = D (w + s⁻¹ • δ) := by
  obtain ⟨e, he, hwe⟩ := exists_flatChart α (h.geo w hw 0).avoid
  simp only [smul_zero, add_zero] at hwe
  have hE := flatOn_chart (α := α) (s := s) he (D w)
  obtain ⟨ε, hε, hy⟩ := h.eq_near hE hw (w' := 0)
    (by show e (D w) + s • (0 : ℂ) ∈ e.target; simpa using e.map_source hwe)
    (by show D w = e.symm _; rw [smul_zero, add_zero, e.left_inv hwe])
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hwe)
  refine ⟨min ρ (s * ε), lt_min hρ (mul_pos hs hε), fun δ hδ => ?_⟩
  have h1 : ‖s⁻¹ • δ‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_lt_iff₀ hs]
    exact hδ.trans_le (min_le_right _ _)
  obtain ⟨h2, -, h3⟩ := hy _ h1
  refine ⟨h2, ?_⟩
  rw [dsp_chart he hwe hb (hδ.trans_le (min_le_left _ _)), h3]
  show _ = e.symm (e (D w) + s • (0 + s⁻¹ • δ))
  rw [zero_add, smul_inv_smul₀ hs.ne']

/-- **a locally constant function of closed geodesics that does not see the orientation is a
function of cylinders** -/
theorem eq_of_cyl {β : Type*} (f : ClosedGeo α → β) (hrev : ∀ q, f q.rev = f q)
    (hloc : ∀ q : ClosedGeo α, ∃ r > 0, ∀ δ ∈ ball (0 : ℂ) r, ∀ q' : ClosedGeo α, q'.c = q.c →
      q'.γ 0 = Sat18.dsp α (q.γ 0) δ → f q' = f q) {q q' : ClosedGeo α} (h : cyl q = cyl q') :
    f q = f q' := by
  have hstep : ∀ q q' : ClosedGeo α, CylStep q q' → f q = f q' := by
    rintro q q' (⟨hc, F, hF, hg, h0, h1⟩ | rfl)
    · have : Nonempty (ClosedGeo α) := ⟨q⟩
      choose! b hb hbF using hg
      have hq0 : b 0 = q := ClosedGeo.ext' (funext fun t => (hbF 0 (left_mem_Icc.2 zero_le_one)
        t).trans (h0 t).symm) (hb 0 (left_mem_Icc.2 zero_le_one))
      have hq1 : b 1 = q' := ClosedGeo.ext' (funext fun t => (hbF 1 (right_mem_Icc.2 zero_le_one)
        t).trans (h1 t).symm) ((hb 1 (right_mem_Icc.2 zero_le_one)).trans hc.symm)
      rw [← hq0, ← hq1]
      refine eq_of_loc_const (g := fun x => f (b x)) fun x hx => ?_
      obtain ⟨r, hr, hnear⟩ := hloc (b x)
      obtain ⟨e, he, hae⟩ := exists_flatChart α ((b x).geo 0).avoid
      obtain ⟨ρ, hρ, hbρ⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hae)
      have h2 : ∀ᶠ y in 𝓝 ((b x).γ 0), y ∈ e.source ∧ e y ∈ ball (e ((b x).γ 0)) (min r ρ) :=
        Filter.Eventually.and (e.open_source.mem_nhds hae)
          ((e.continuousAt hae).eventually (ball_mem_nhds _ (lt_min hr hρ)))
      have h3 : Tendsto (fun y : ℝ => F (y, 0)) (𝓝[Icc 0 1] x) (𝓝 ((b x).γ 0)) := by
        rw [hbF x hx]
        exact (hF.comp (f := fun y : ℝ => (y, (0 : ℝ))) (by fun_prop)
          (fun y hy => ⟨hy, mem_univ _⟩)) x hx
      filter_upwards [h3.eventually h2, self_mem_nhdsWithin] with y ⟨h4, h5⟩ hy
      rw [mem_ball_iff_norm] at h5
      refine hnear (e (F (y, 0)) - e ((b x).γ 0))
        (by rw [mem_ball_zero_iff]; exact h5.trans_le (min_le_left _ _)) (b y)
        ((hb y hy).trans (hb x hx).symm) ?_
      rw [dsp_chart he hae hbρ (h5.trans_le (min_le_right _ _)), add_sub_cancel, e.left_inv h4,
        hbF y hy]
    · exact (hrev q).symm
  have h1 := Quot.eqvGen_exact h
  clear h
  induction h1 with
  | rel _ _ h => exact hstep _ _ h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

namespace Laid

variable (H : Laid P α s)

/-! ### Closed geodesics pass through the pieces -/

include H in
/-- (D) the closed geodesic with the parameter of the flow -/
lemma unit (q : ClosedGeo α) :
    Sat18.IsGeo α (fun t => q.γ (s / ‖q.c‖ * t)) (s • dir q) ∧
      ∀ L, Periodic (fun t => q.γ (s / ‖q.c‖ * t)) L ↔ Periodic q.γ (s / ‖q.c‖ * L) := by
  have hn : 0 < ‖q.c‖ := norm_pos_iff.2 q.ne
  have hs := H.pos
  constructor
  · have h1 := q.geo.affine (s / ‖q.c‖) 0
    have h2 : ((s / ‖q.c‖ : ℝ) : ℂ) * q.c = s • dir q := by
      rw [dir, Complex.real_smul]; push_cast; ring
    rw [h2] at h1
    simpa using h1
  · refine fun L => ⟨fun h t => ?_, fun h t => ?_⟩
    · have h1 := h (t * ‖q.c‖ / s)
      simp only at h1
      rwa [mul_add, show s / ‖q.c‖ * (t * ‖q.c‖ / s) = t by field_simp] at h1
    · show q.γ (s / ‖q.c‖ * (t + L)) = q.γ (s / ‖q.c‖ * t)
      rw [mul_add]; exact h _

/-- (D) the free state `a` is on the closed geodesic `q`, at the time `t`, with its direction -/
def OnQ (q : ClosedGeo α) (t : ℝ) (a : State ι) : Prop :=
  H.On (fun t => q.γ (s / ‖q.c‖ * t)) (dir q) t a

variable {H}

/-- a free state on a closed geodesic is a periodic state, and its primitive length is the
circumference divided by `s` -/
lemma OnQ.periodic {q : ClosedGeo α} {t : ℝ} {a : State ι} (h : H.OnQ q t a) :
    a ∈ P.periodicStates ∧ P.primLength a = ‖q.c‖ / s := by
  obtain ⟨h1, h2⟩ := H.unit q
  have hs := H.pos
  have hn : 0 < ‖q.c‖ := norm_pos_iff.2 q.ne
  have hu := norm_dir q
  have hu0 : dir q ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have hmul : s / ‖q.c‖ * (‖q.c‖ / s) = 1 := by field_simp
  obtain ⟨k, hk, -⟩ := h.periodic_of_closed h1 hu0 (L := ‖q.c‖ / s) (div_pos hn hs)
    ((h2 _).2 (by rw [hmul]; exact q.per))
  refine ⟨⟨h.mem, h.notMem, by rw [h.vel, hu], k, hk⟩, ?_⟩
  refine (h.isLeast h1 hu ⟨k, hk⟩).unique ⟨⟨div_pos hn hs, (h2 _).2 (by rw [hmul]; exact q.per)⟩,
      ?_⟩
  rintro L ⟨hL, hper⟩
  have h3 := q.least.2 ⟨mul_pos (div_pos hs hn) hL, (h2 L).1 hper⟩
  rw [div_mul_eq_mul_div, one_le_div hn] at h3
  rw [div_le_iff₀ hs]; linarith

/-- the trajectory of a state on a geodesic reaches the later free states -/
lemma On.reach {γ : ℝ → S₀} {u : ℂ} {T d : ℝ} {a a' : State ι} (hγ : Sat18.IsGeo α γ (s • u))
    (hu : u ≠ 0) (h : H.On γ u T a) (h' : H.On γ u (T + d) a') (hd : P.hitTime a ≤ d) :
    P.SameTrajectory a a' := by
  classical
  have hW := H.glued.wellFormed
  have hex : ∃ k, d < tm P a (k + 1) := by
    obtain ⟨k, hk⟩ := h.unbounded hγ hu d
    exact ⟨k, hk.trans (h.strictMono hγ hu k.lt_succ_self)⟩
  have hk1 := Nat.find_spec hex
  have hk2 : ∀ j, j < Nat.find hex → tm P a (j + 1) ≤ d := fun j hj =>
    not_lt.1 (Nat.find_min hex hj)
  cases hj : Nat.find hex with
  | zero =>
    exfalso
    rw [hj] at hk1
    have h1 : tm P a (0 + 1) = P.hitTime a := by simp [tm, PolySystem.orbit]
    rw [h1] at hk1; linarith
  | succ k =>
    rw [hj] at hk1 hk2
    have h1 := hk2 k k.lt_succ_self
    obtain ⟨b, hb, hB⟩ := h.orbit_on hγ hu k
    obtain ⟨hTb, honb, -, -⟩ := hB.leg hγ hu
    have h2 : tm P a (k + 1 + 1) = tm P a (k + 1) + P.hitTime b := by rw [tm, hb]; rfl
    obtain ⟨e, he⟩ := hB.entry
    rcases h1.eq_or_lt with h3 | h3
    · exfalso
      obtain ⟨hTa, hona, -, -⟩ := h'.leg hγ hu
      obtain ⟨t, h4, h5⟩ := exists_between (lt_min hTa hTb)
      have h6 := honb t h4 (h5.trans_le (min_le_right _ _))
      rw [h3] at h6
      have h7 := h6.eq_of (hona t h4.le (h5.trans_le (min_le_left _ _)))
      have h8 := congrArg State.pos h7
      have h9 : b.piece = a'.piece := by
        have := congrArg State.piece h7; exact this
      rw [State.fwd_pos, State.fwd_pos, hB.vel, h'.vel] at h8
      apply he.not_mem hW
      rw [add_right_cancel h8, h9]; exact h'.mem
    · have h4 := honb (d - tm P a (k + 1)) (by linarith) (by linarith)
      rw [show T + tm P a (k + 1) + (d - tm P a (k + 1)) = T + d by ring] at h4
      have h5 := h4.eq_of h'
      exact ⟨k + 1, by omega, b, hb, by rw [← h5]; rfl, by rw [← h5]; rfl,
        d - tm P a (k + 1), by linarith, by linarith, by rw [← h5]; rfl⟩

/-- the states on one closed geodesic are in one family -/
lemma OnQ.family_eq {q : ClosedGeo α} {t t' : ℝ} {a a' : State ι} (h : H.OnQ q t a)
    (h' : H.OnQ q t' a') :
    (Quotient.mk P.familySetoid ⟨a, h.periodic.1⟩ : P.Family) =
      Quotient.mk P.familySetoid ⟨a', h'.periodic.1⟩ := by
  obtain ⟨h1, h2⟩ := H.unit q
  have hs := H.pos
  have hn : 0 < ‖q.c‖ := norm_pos_iff.2 q.ne
  have hu0 : dir q ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_dir q]; exact one_ne_zero)
  have hL : 0 < ‖q.c‖ / s := div_pos hn hs
  have hper : Periodic (fun t => q.γ (s / ‖q.c‖ * t)) (‖q.c‖ / s) := (h2 _).2 (by
    rw [show s / ‖q.c‖ * (‖q.c‖ / s) = 1 by field_simp]; exact q.per)
  obtain ⟨j, hj⟩ := exists_nat_gt ((P.hitTime a + t - t') / (‖q.c‖ / s))
  rw [div_lt_iff₀ hL] at hj
  have h3 : H.On (fun t => q.γ (s / ‖q.c‖ * t)) (dir q)
      (t + (t' + j * (‖q.c‖ / s) - t)) a' := by
    refine ⟨h'.vel, h'.mem, h'.notMem, ?_⟩
    rw [← h'.eq, show t + (t' + j * (‖q.c‖ / s) - t) = t' + j * (‖q.c‖ / s) by ring]
    exact (hper.nat_mul j) t'
  exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (h.reach h1 hu0 h3 (by linarith))))

/-- **a geodesic off the marked points does not run along a side** -/
theorem not_parallel {γ : ℝ → S₀} {u : ℂ} (hγ : Sat18.IsGeo α γ (s • u)) (hu : u ≠ 0)
    {τ : ℝ} {i : ι}
    {e : ℂ × ℂ} {p u₁ : ℂ} {ε : ℝ} {D : ℂ → S₀} (hD : SideDisc P α s H.Φ i e p u₁ ε D)
    (hx : D 0 = γ τ) : (u / (e.2 - e.1)).im ≠ 0 := by
  intro hu0
  have hW := H.glued.wellFormed
  have hs := H.pos
  have hd : e.2 - e.1 ≠ 0 := sub_ne_zero.2 (hW.side_ne _ e hD.mem).symm
  -- the line leaves the side at a corner
  obtain ⟨a, T', ha, hT', hseg, hend⟩ : ∃ a T' : ℝ, a < 0 ∧ 0 < T' ∧
      (∀ t ∈ Ioo a T', p + t • u ∈ openSegment ℝ e.1 e.2) ∧ p + T' • u ∈ P.obstacles i := by
    set ρ := (u / (e.2 - e.1)).re with hρ
    have huρ : u = ρ • (e.2 - e.1) := by
      rw [Complex.real_smul]
      have : u / (e.2 - e.1) = ((ρ : ℝ) : ℂ) := by apply Complex.ext <;> simp [hu0, hρ]
      rw [← this, div_mul_cancel₀ _ hd]
    have hρ0 : ρ ≠ 0 := fun h => hu (by rw [huρ, h, zero_smul])
    have hp := hD.mem_side
    rw [openSegment_eq_image'] at hp
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ⟩ := hp
    have hline : ∀ t : ℝ, p + t • u = e.1 + (θ + t * ρ) • (e.2 - e.1) := fun t => by
      have h1 : e.1 + θ • (e.2 - e.1) = p := hθ
      rw [← h1, add_smul, mul_smul, ← huρ, add_assoc]
    have hs' : ∀ t : ℝ, 0 < θ + t * ρ → θ + t * ρ < 1 → p + t • u ∈ openSegment ℝ e.1 e.2 :=
      fun t h1 h2 => by
        rw [hline, openSegment_eq_image']; exact ⟨_, ⟨h1, h2⟩, rfl⟩
    rcases hρ0.lt_or_gt with h | h
    · refine ⟨(1 - θ) / ρ, -θ / ρ, div_neg_of_pos_of_neg (by linarith) h,
        div_pos_of_neg_of_neg (by linarith) h, fun t ht => hs' t ?_ ?_, ?_⟩
      · have := (lt_div_iff_of_neg h).1 ht.2; linarith
      · have := (div_lt_iff_of_neg h).1 ht.1; linarith
      · rw [hline, div_mul_cancel₀ _ hρ0, add_neg_cancel, zero_smul, add_zero]
        exact Or.inl (Or.inr ⟨e, hD.mem, rfl⟩)
    · refine ⟨-θ / ρ, (1 - θ) / ρ, div_neg_of_neg_of_pos (by linarith) h,
        div_pos (by linarith) h, fun t ht => hs' t ?_ ?_, ?_⟩
      · have := (div_lt_iff₀ h).1 ht.1; linarith
      · have := (lt_div_iff₀ h).1 ht.2; linarith
      · rw [hline, div_mul_cancel₀ _ hρ0, add_sub_cancel, one_smul, add_sub_cancel]
        exact Or.inr ⟨e, hD.mem, rfl⟩
  have hu₁ : u₁ ≠ 0 := fun h0 => hD.ne (by rw [h0]; simp)
  have hn1 : 0 < ‖u₁‖ := norm_pos_iff.2 hu₁
  have hsq : 0 < (u₁ / (e.2 - e.1)).im ^ 2 := by have := hD.ne; positivity
  -- the bank is the same along the side
  have hbank : 0 < P.hitTime (⟨i, p, -u₁⟩ : State ι) := by
    refine (div_pos (half_pos hD.pos) hn1).trans_le (le_hitTime hW _ (neg_ne_zero.2 hu₁)
      fun t h0 ht => ?_)
    have h1 := (hD.left (t • -u₁) (by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg h0.le]
      have := (le_div_iff₀ hn1).1 ht
      linarith [hD.pos]) (by rw [im_smul_div, neg_div, Complex.neg_im]; nlinarith)).1
    exact h1
  have hdisc : ∀ t ∈ Ioo a T', ∃ ε D, SideDisc P α s H.Φ i e (p + t • u) u₁ ε D := fun t ht => by
    have h1 := hitTime_pos_along hW (⟨i, p, -u₁⟩ : State ι) hbank hD.mem hD.mem_side (hseg t ht)
    refine H.side i e hD.mem _ (hseg t ht) u₁ ⟨_, h1, fun r h0 hr => ?_⟩
    have := mem_piece_of_lt_hitTime (S := P) (⟨i, p + t • u, -u₁⟩ : State ι) h0 hr
    simpa [sub_eq_add_neg] using this
  -- the centre of a disk is a limit of interior points
  have hlim : ∀ {p' : ℂ} {ε : ℝ} {D : ℂ → S₀}, SideDisc P α s H.Φ i e p' u₁ ε D →
      ∀ y ∈ ball (0 : ℂ) ε,
      (y / (e.2 - e.1)).im = 0 → Tendsto (fun r : ℝ => p' + y + r • -u₁) (𝓝[>] 0)
        (𝓝[P.piece i \ P.marked i] (p' + y)) ∧
        Tendsto (fun r : ℝ => H.Φ i (p' + y + r • -u₁)) (𝓝[>] 0) (𝓝 (D y)) := by
    intro p' ε D hD y hy hy0
    have h1 : Tendsto (fun r : ℝ => y + r • -u₁) (𝓝[>] 0) (𝓝 y) := by
      have := ((by fun_prop : Continuous fun r : ℝ => y + r • -u₁).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, (p' + y + r • -u₁ ∈ P.piece i \ P.marked i) ∧
        D (y + r • -u₁) = H.Φ i (p' + y + r • -u₁) := by
      filter_upwards [h1.eventually (isOpen_ball.mem_nhds hy), self_mem_nhdsWithin] with r h3 h4
      have h4 : (0 : ℝ) < r := h4
      obtain ⟨a1, a2, a3⟩ := hD.left (y + r • -u₁) (mem_ball_zero_iff.1 h3) (by
        rw [add_div, Complex.add_im, hy0, zero_add, im_smul_div, neg_div, Complex.neg_im]
        nlinarith)
      rw [← add_assoc] at a1 a2 a3
      exact ⟨⟨a1, a2⟩, a3⟩
    refine ⟨tendsto_nhdsWithin_iff.2 ⟨?_, h2.mono fun r h => h.1⟩, ?_⟩
    · simpa only [add_assoc] using h1.const_add p'
    · exact (((hD.flat.continuousOn.continuousAt (isOpen_ball.mem_nhds hy)).tendsto.comp
        h1).congr' (h2.mono fun r h => h.2))
  choose! ε' D' hD' using hdisc
  have hun := norm_pos_iff.2 hu
  -- the centres form a geodesic
  have hgeo : ∀ t ∈ Ioo a T', GeoAt α (fun t => D' t 0) (s • u) t := by
    intro t ht
    have h1 := (hD' t ht).flat.at (w := 0) (v := u) (t := t + -t)
      (by rw [add_neg_cancel, zero_smul, add_zero]; exact mem_ball_self (hD' t ht).pos)
    refine (GeoAt.shift h1).congr ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,
        ball_mem_nhds t (div_pos (hD' t ht).pos hun)] with t' h2 h3
    have h4 : (t' - t) • u ∈ ball (0 : ℂ) (ε' t) := by
      rw [mem_ball, Real.dist_eq] at h3
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]; exact (lt_div_iff₀ hun).1 h3
    have h5 := (hlim (hD' t' h2) 0 (mem_ball_self (hD' t' h2).pos) (by simp)).2
    have h6 := (hlim (hD' t ht) _ h4 (by rw [im_smul_div, hu0, mul_zero])).2
    have h7 : p + t • u + (t' - t) • u = p + t' • u + 0 := by module
    rw [h7] at h6
    rw [zero_add, ← sub_eq_add_neg]
    exact tendsto_nhds_unique h5 h6
  have h0 : (0 : ℝ) ∈ Ioo a T' := ⟨ha, hT'⟩
  have hstart : D' 0 0 = γ (τ + 0) := by
    have h5 := (hlim (hD' 0 h0) 0 (mem_ball_self (hD' 0 h0).pos) (by simp)).2
    have h6 := (hlim hD 0 (mem_ball_self hD.pos) (by simp)).2
    rw [zero_smul, add_zero] at h5
    rw [add_zero, ← hx]; exact tendsto_nhds_unique h5 h6
  have hEq := eqOn_of_geo isOpen_Ioo isPreconnected_Ioo hgeo (γ' := fun t => γ (τ + t)) 
    (fun t _ => by
      have := GeoAt.shift (t := t) (a := τ) (hγ (t + τ)); simpa only [add_comm τ] using this)
    h0 hstart
  -- near the corner
  refine (hγ (τ + T')).avoid ?_
  by_contra hx0
  have hc : IsClosed (range p₀) := (finite_range p₀).isClosed
  obtain ⟨V, U, hV, hU, hVr, hUx, hdis⟩ := normal_separation
    (t := {γ (τ + T')}) hc isClosed_singleton (disjoint_singleton_right.2 hx0)
  have h1 := (H.corner i _ hend).eventually (hV.mem_nhdsSet.2 hVr)
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have h3 : ∀ᶠ t in 𝓝[<] T', p + t • u ∈ ball (p + T' • u) r ∧ γ (τ + t) ∈ U ∧ t ∈ Ioo a T' := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Ioo_mem_nhdsLT (ha.trans hT')))
    · exact (((by fun_prop : Continuous fun t : ℝ => p + t • u).tendsto T').mono_left
        nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)
    · exact (((hγ.continuous.comp (continuous_const.add continuous_id)).tendsto T').mono_left
        nhdsWithin_le_nhds).eventually (hU.mem_nhds (hUx rfl))
  obtain ⟨t, h4, h5, h6⟩ := h3.exists
  obtain ⟨h7, h8⟩ := hlim (hD' t h6) 0 (mem_ball_self (hD' t h6).pos) (by simp)
  rw [add_zero] at h7 h8
  have h9 : D' t 0 = γ (τ + t) := hEq h6
  rw [h9] at h8
  have h10 := (tendsto_nhdsWithin_iff.1 h7).2
  obtain ⟨y, a1, a2, a3⟩ := (((tendsto_nhdsWithin_iff.1 h7).1.eventually
    (isOpen_ball.mem_nhds h4)).and (h10.and (h8.eventually (hU.mem_nhds h5)))).exists
  exact disjoint_left.1 hdis (h2 ⟨a1, a2⟩) a3

variable (H) in
/-- **every closed geodesic passes through the interior of a piece** -/
theorem exists_free (q : ClosedGeo α) : ∃ t a, H.OnQ q t a := by
  obtain ⟨h1, -⟩ := H.unit q
  have hu0 : dir q ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_dir q]; exact one_ne_zero)
  have hun := norm_pos_iff.2 hu0
  rcases H.surj _ (h1 0).avoid with ⟨i, z, hz, hx⟩ | ⟨i, e, p, u₁, ε, D, hD, hx⟩
  · exact ⟨0, ⟨i, z, dir q⟩, rfl, hz.1, hz.2, hx.symm⟩
  · have hne := not_parallel h1 hu0 hD hx
    have hη : 0 < ε / ‖dir q‖ := div_pos hD.pos hun
    have key := hD.flat.follow h1 (T := 0) (w := 0) (a := -(ε / ‖dir q‖)) (b := ε / ‖dir q‖)
      (t₀ := 0) (fun t ht => by
        rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
        exact (lt_div_iff₀ hun).1 (abs_lt.2 ht)) ⟨by linarith, hη⟩ (by
          rw [zero_smul, add_zero, add_zero]; exact hx.symm)
    simp only [zero_add] at key
    have hlt : ‖(ε / ‖dir q‖ / 2) • dir q‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [hD.pos]
    have hk := key (ε / ‖dir q‖ / 2) ⟨by linarith, by linarith⟩
    have hhalf : 0 < ε / ‖dir q‖ / 2 := half_pos hη
    rcases (mul_ne_zero hne hD.ne).lt_or_gt with hσ | hσ
    · obtain ⟨a1, a2, a3⟩ := hD.left _ hlt (by rw [im_smul_div, mul_assoc]; nlinarith)
      exact ⟨_, ⟨i, _, dir q⟩, rfl, a1, a2, hk.trans a3⟩
    · obtain ⟨a1, a2, a3⟩ := hD.right _ hlt (by rw [im_smul_div, mul_assoc]; positivity)
      exact ⟨_, ⟨_, _, dir q⟩, rfl, a1, a2, hk.trans a3⟩

variable (H) in
/-- the closed geodesic of a periodic state -/
theorem exists_closedGeo {a : State ι} (ha : a ∈ P.periodicStates) :
    ∃ q : ClosedGeo α, H.OnQ q 0 a ∧ q.γ 0 = H.Φ a.piece a.pos := by
  obtain ⟨γ, T, L, hγ, hon, hL, hper⟩ := H.exists_geo ha
  have hu : ‖a.vel‖ = 1 := ha.2.2.1
  have hu0 : a.vel ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have hs := H.pos
  have h1 : Sat18.IsGeo α (fun t => γ (t + T)) (s • a.vel) := fun t => GeoAt.shift (hγ _)
  have hon' : H.On (fun t => γ (t + T)) a.vel 0 a :=
    ⟨rfl, hon.mem, hon.notMem, by rw [zero_add]; exact hon.eq⟩
  have h2 := hon'.isLeast h1 hu ha.2.2.2
  have hc : s • a.vel ≠ 0 := smul_ne_zero hs.ne' hu0
  let q := ClosedGeo.ofLeast h1 hc h2
  have hqc : q.c = ((P.primLength a * s : ℝ) : ℂ) * a.vel := by
    show ((P.primLength a : ℝ) : ℂ) * (s • a.vel) = _
    rw [Complex.real_smul]; push_cast; ring
  have hq0 : q.γ 0 = H.Φ a.piece a.pos := by
    show γ (P.primLength a * 0 + T) = _
    rw [mul_zero, zero_add]; exact hon.eq
  refine ⟨q, ⟨(dir_eq (mul_pos h2.1.1 hs) hu hqc).symm, hon.mem, hon.notMem, ?_⟩, hq0⟩
  rw [mul_zero]; exact hq0

/-! ### Families and cylinders -/

/-- (D) the closed geodesic through a periodic state -/
noncomputable def geoOf (H : Laid P α s) (a : P.periodicStates) : ClosedGeo α :=
  (H.exists_closedGeo a.2).choose

variable (H) in
lemma geoOf_on (a : P.periodicStates) : H.OnQ (H.geoOf a) 0 a :=
  (H.exists_closedGeo a.2).choose_spec.1

lemma geoOf_zero (a : P.periodicStates) : (H.geoOf a).γ 0 = H.Φ a.1.piece a.1.pos :=
  (H.exists_closedGeo a.2).choose_spec.2

/-- a state on a closed geodesic determines its cylinder -/
lemma cyl_geoOf {q : ClosedGeo α} {t : ℝ} {a : State ι} (h : H.OnQ q t a) :
    cyl (H.geoOf ⟨a, h.periodic.1⟩) = cyl q := by
  refine cyl_eq_of_point (t := 0) (t' := s / ‖q.c‖ * t) ?_ ?_
  · rw [geoOf_zero]; exact h.eq.symm
  · exact (H.geoOf_on ⟨a, h.periodic.1⟩).vel.symm.trans h.vel

/-- **the generating steps of families stay in one cylinder** -/
theorem cyl_of_step {a b : P.periodicStates} (h : P.FamilyStep a b) :
    cyl (H.geoOf a) = cyl (H.geoOf b) := by
  have hs := H.pos
  rcases h with ⟨k, hk, c, hc, h1, h2, r, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩ | h1
  · -- along the trajectory
    have hon := H.geoOf_on a
    obtain ⟨g1, -⟩ := H.unit (H.geoOf a)
    have hu0 : dir (H.geoOf a) ≠ 0 :=
      norm_ne_zero_iff.1 (by rw [norm_dir (H.geoOf a)]; exact one_ne_zero)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨c', hc', hB⟩ := hon.orbit_on g1 hu0 j
    obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
    have h6 := (hB.leg g1 hu0).2.1 r h3 h4
    have h7 : c'.fwd r = b.1 := State.ext h1.symm h5.symm h2.symm
    rw [h7] at h6
    exact (cyl_geoOf (H := H) (q := H.geoOf a) h6).symm
  · -- transverse displacement
    set y : ℝ → ℂ := fun θ => a.1.pos + θ • (b.1.pos - a.1.pos) with hy
    have hyc : Continuous y := by fun_prop
    have hmem : ∀ θ ∈ Icc (0 : ℝ) 1, (⟨a.1.piece, y θ, a.1.vel⟩ : State ι) ∈ P.periodicStates :=
      fun θ hθ => h4 _ (by rw [segment_eq_image']; exact ⟨θ, hθ, rfl⟩)
    classical
    let g : ℝ → Cyl α := fun θ => if hθ : θ ∈ Icc (0 : ℝ) 1 then cyl (H.geoOf ⟨_, hmem θ hθ⟩)
      else cyl (H.geoOf a)
    have hg : ∀ θ (hθ : θ ∈ Icc (0 : ℝ) 1), g θ = cyl (H.geoOf ⟨_, hmem θ hθ⟩) := fun θ hθ => by
      simp only [g, hθ, ↓reduceDIte]
    have h0 : g 0 = cyl (H.geoOf a) := by
      rw [hg 0 (left_mem_Icc.2 zero_le_one)]
      congr 2; exact Subtype.ext (State.ext rfl (by simp [hy]) rfl)
    have h1' : g 1 = cyl (H.geoOf b) := by
      rw [hg 1 (right_mem_Icc.2 zero_le_one)]
      congr 2; exact Subtype.ext (State.ext h1.symm (by simp [hy]) h2.symm)
    rw [← h0, ← h1']
    refine eq_of_loc_const fun θ hθ => ?_
    set q := H.geoOf ⟨_, hmem θ hθ⟩ with hq
    have hon := H.geoOf_on ⟨_, hmem θ hθ⟩
    obtain ⟨r, hr, hnear⟩ := q.exists_near
    obtain ⟨ε, hε, hds⟩ := (H.flat a.1.piece).dsp hs (w := y θ) ⟨hon.mem, hon.notMem⟩
    have h5 : ∀ᶠ θ' in 𝓝 θ, ‖s • (y θ' - y θ)‖ < min r ε := by
      have : Continuous fun θ' => ‖s • (y θ' - y θ)‖ := by fun_prop
      refine (this.tendsto θ).eventually (gt_mem_nhds ?_)
      rw [sub_self, smul_zero, norm_zero]; exact lt_min hr hε
    filter_upwards [nhdsWithin_le_nhds h5, self_mem_nhdsWithin] with θ' h6 hθ'
    rw [hg θ' hθ', hg θ hθ]
    obtain ⟨q', b1, b2, b3⟩ := hnear _ (mem_ball_zero_iff.2 (h6.trans_le (min_le_left _ _)))
    refine (cyl_eq_of_point (t := 0) (t' := 0) ?_ ?_).trans b3
    · rw [b2, hq, geoOf_zero, geoOf_zero]
      have := (hds _ (h6.trans_le (min_le_right _ _))).2
      rw [inv_smul_smul₀ hs.ne', add_sub_cancel] at this
      exact this.symm
    · have h7 := (H.geoOf_on ⟨_, hmem θ' hθ'⟩).vel
      have h8 := hon.vel
      refine h7.symm.trans (h8.trans ?_)
      show dir q = dir q'
      rw [dir, dir, b1]
  · -- reversal
    rw [← cyl_rev (H.geoOf a)]
    have h2 : b.1 = ⟨a.1.piece, a.1.pos, -a.1.vel⟩ := h1
    refine cyl_eq_of_point (t := 0) (t' := 0) ?_ ?_
    · rw [show (H.geoOf a).rev.γ 0 = (H.geoOf a).γ 0 from congrArg _ neg_zero, geoOf_zero,
        geoOf_zero, h2]
    · rw [dir_rev, ← (H.geoOf_on a).vel, ← (H.geoOf_on b).vel, h2]

/-- (D) the cylinder of a family -/
noncomputable def toCyl (H : Laid P α s) : P.Family → Cyl α :=
  Quotient.lift (fun a => cyl (H.geoOf a)) fun a b h => by
    have h' : Relation.EqvGen P.FamilyStep a b := h
    clear h
    induction h' with
    | rel _ _ h => exact cyl_of_step h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- (D) the family of the states on a closed geodesic -/
noncomputable def famOf (H : Laid P α s) (q : ClosedGeo α) : P.Family :=
  Quotient.mk P.familySetoid ⟨(H.exists_free q).choose_spec.choose,
    (H.exists_free q).choose_spec.choose_spec.periodic.1⟩

lemma famOf_eq {q : ClosedGeo α} {t : ℝ} {a : State ι} (h : H.OnQ q t a) :
    H.famOf q = Quotient.mk P.familySetoid ⟨a, h.periodic.1⟩ :=
  (H.exists_free q).choose_spec.choose_spec.family_eq h

variable (H) in
lemma famOf_rev (q : ClosedGeo α) : H.famOf q.rev = H.famOf q := by
  obtain ⟨t, a, h⟩ := H.exists_free q
  have hc : ‖q.rev.c‖ = ‖q.c‖ := norm_neg _
  have h' : H.OnQ q.rev (-t) ⟨a.piece, a.pos, -a.vel⟩ := by
    refine ⟨by rw [dir_rev, ← h.vel], h.mem, h.notMem, ?_⟩
    show q.γ (-(s / ‖q.rev.c‖ * -t)) = _
    rw [hc, mul_neg, neg_neg]; exact h.eq
  rw [famOf_eq h, famOf_eq h']
  have h0 : Relation.EqvGen P.FamilyStep ⟨a, h.periodic.1⟩ ⟨_, h'.periodic.1⟩ :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
  exact (Quotient.sound h0).symm

variable (H) in
/-- **deformations of closed geodesics are transverse displacements** -/
lemma famOf_near (q : ClosedGeo α) : ∃ r > 0, ∀ δ ∈ ball (0 : ℂ) r, ∀ q' : ClosedGeo α, q'.c = q.c →
    q'.γ 0 = Sat18.dsp α (q.γ 0) δ → H.famOf q' = H.famOf q := by
  have hs := H.pos
  obtain ⟨t, a, h⟩ := H.exists_free q
  obtain ⟨r, hr, hnear⟩ := q.exists_near
  obtain ⟨ε, hε, hds⟩ := (H.flat a.piece).dsp hs (w := a.pos) ⟨h.mem, h.notMem⟩
  have hdir : ∀ {q q' : ClosedGeo α}, q.c = q'.c → dir q = dir q' :=
    fun h => by rw [dir, dir, h]
  -- the displaced states are on the displaced geodesics
  have key : ∀ δ ∈ ball (0 : ℂ) (min r ε), ∃ q'' : ClosedGeo α, q''.c = q.c ∧
      q''.γ 0 = Sat18.dsp α (q.γ 0) δ ∧
      H.OnQ q'' t ⟨a.piece, a.pos + s⁻¹ • δ, a.vel⟩ := by
    intro δ hδ
    rw [mem_ball_zero_iff] at hδ
    obtain ⟨q'', b1, b2, -⟩ := hnear δ (mem_ball_zero_iff.2 (hδ.trans_le (min_le_left _ _)))
    obtain ⟨b3, b4⟩ := hds δ (hδ.trans_le (min_le_right _ _))
    refine ⟨q'', b1, b2 0, ⟨h.vel.trans (hdir b1).symm, b3.1, b3.2, ?_⟩⟩
    show q''.γ (s / ‖q''.c‖ * t) = _
    rw [b1, b2, show q.γ (s / ‖q.c‖ * t) = _ from h.eq]; exact b4
  refine ⟨min r ε, lt_min hr hε, fun δ hδ q' hc h0 => ?_⟩
  obtain ⟨q'', b1, b2, b3⟩ := key δ hδ
  obtain rfl : q' = q'' := eq_of_unit (h0.trans b2.symm) (hdir (hc.trans b1.symm))
  rw [famOf_eq b3, famOf_eq h]
  have hsub : ∀ y ∈ segment ℝ a.pos (a.pos + s⁻¹ • δ),
      (⟨a.piece, y, a.vel⟩ : State ι) ∈ P.periodicStates := by
    intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    have h1 : θ • δ ∈ ball (0 : ℂ) (min r ε) := by
      rw [mem_ball_zero_iff] at hδ ⊢
      rw [norm_smul, Real.norm_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg δ) hθ.2).trans_lt hδ
    obtain ⟨q₁, -, -, b4⟩ := key _ h1
    have h2 : a.pos + θ • (a.pos + s⁻¹ • δ - a.pos) = a.pos + s⁻¹ • θ • δ := by module
    simp only [h2]
    exact b4.periodic.1
  have h0 : Relation.EqvGen P.FamilyStep ⟨a, h.periodic.1⟩ ⟨_, b3.periodic.1⟩ :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨rfl, rfl, fun y hy => (hsub y hy).1, hsub⟩))
  exact (Quotient.sound h0).symm

variable (H) in
lemma toCyl_injective : Injective H.toCyl := by
  intro F F' h
  induction F using Quotient.inductionOn with | _ a
  induction F' using Quotient.inductionOn with | _ b
  have h1 := eq_of_cyl H.famOf H.famOf_rev H.famOf_near (show cyl (H.geoOf a) = cyl (H.geoOf b)
      from h)
  rwa [famOf_eq (H.geoOf_on a), famOf_eq (H.geoOf_on b)] at h1

variable (H) in
lemma toCyl_surjective : Surjective H.toCyl := by
  intro C
  obtain ⟨q, rfl⟩ := cyl_surjective C
  obtain ⟨t, a, h⟩ := H.exists_free q
  exact ⟨Quotient.mk P.familySetoid ⟨a, h.periodic.1⟩, cyl_geoOf h⟩

/-- **the periodic families of `P` are the cylinders of the surface**, slits allowed -/
noncomputable def fam (H : Laid P α s) : P.Family ≃ Cyl α :=
  Equiv.ofBijective H.toCyl ⟨H.toCyl_injective, H.toCyl_surjective⟩

/-- the circumference of the cylinder is `s` times the length of the family -/
theorem fam_len (H : Laid P α s) (F : P.Family) (R : ℝ) :
    F ∈ P.familiesUpTo R ↔ ‖cvec (H.fam F)‖ ≤ s * R := by
  have hs := H.pos
  have key : ∀ a : P.periodicStates, ‖cvec (H.fam (Quotient.mk P.familySetoid a))‖ =
      s * P.primLength a := fun a => by
    show ‖cvec (cyl (H.geoOf a))‖ = _
    rw [norm_cvec_cyl, (H.geoOf_on a).periodic.2, mul_div_cancel₀ _ hs.ne']
  constructor
  · induction F using Quotient.inductionOn with | _ a
    intro h
    rw [key]; exact mul_le_mul_of_nonneg_left (h a rfl) hs.le
  · rintro h a rfl
    rw [key] at h; exact le_of_mul_le_mul_left h hs

/-- **`N_P(R) = N_X(s R)`**: the families of length at most `R` are the cylinders of circumference
at most `s R` -/
theorem count_eq (H : Laid P α s) [Finite ι] (R : ℝ) : (P.count R : ℕ∞) = cylCount α (s * R) := by
  have h1 : {C : Cyl α | ‖cvec C‖ ≤ s * R} = H.fam '' P.familiesUpTo R := by
    ext C
    constructor
    · intro hC
      exact ⟨H.fam.symm C, (H.fam_len _ _).2 (by rwa [Equiv.apply_symm_apply]),
        Equiv.apply_symm_apply _ _⟩
    · rintro ⟨F, hF, rfl⟩; exact (H.fam_len _ _).1 hF
  rw [cylCount_eq, h1, H.fam.injective.encard_image, PolySystem.count,
    (finite_familiesUpToG H.glued R).cast_ncard_eq]

end Laid

end Sat18Cnt
end RationalBilliards
