/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.UnfoldingVertices
import RationalBilliards.Sec14_Billiards.RectangleUnfolding

/-!
# The marked points of `X_Q` for the rectangle and for the L-shaped tables

Paper v14, Remark 1.5 (3), (4) (tex 360–371):

* **`xq_rect`**: "For an `a × b` rectangle … `X_Q` is a torus with four marked points": four marked
  points, all regular;
* **`xq_lshape`**: "For the L-shaped tables `Q(a, b)` … the marked points of `X_Q` are a double zero
  and five regular points".

Both from `xq_profile`: the reflections at every vertex generate `G_Q` (order four), a corner of
angle `π/2` gives a point of angle `4 · π/2 = 2 π`, the corner of angle `3π/2` one of angle `6 π`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Function MeasureTheory
open scoped ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18 GeoSys Table

/-! ### Sectors -/

lemma pol_re (r θ : ℝ) : (pol r θ).re = r * Real.cos θ := by
  rw [pol, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma pol_im (r θ : ℝ) : (pol r θ).im = r * Real.sin θ := by
  rw [pol, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

lemma pol_arg (w : ℂ) : pol ‖w‖ w.arg = w := Complex.norm_mul_exp_arg_mul_I w

lemma continuous_pol2 : Continuous fun p : ℝ × ℝ => pol p.1 p.2 := by unfold pol; fun_prop

/-- the quadrant is a sector of angle `π/2` -/
lemma wedge_quad (ε : ℝ) :
    Wedge ε 0 (0 + Real.pi / 2) = {w | ‖w‖ < ε ∧ 0 < w.re ∧ 0 < w.im} := by
  ext w
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
    dsimp only at h0 h1 h2 h3 ⊢
    have hπ := Real.pi_pos
    refine ⟨by rw [norm_pol h0.le]; exact h1, ?_, ?_⟩
    · rw [pol_re]
      exact mul_pos h0 (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    · rw [pol_im]
      exact mul_pos h0 (Real.sin_pos_of_pos_of_lt_pi h2 (by linarith))
  · rintro ⟨h1, h2, h3⟩
    have h0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by rw [h] at h2; exact lt_irrefl _ h2
    refine ⟨(‖w‖, w.arg), ⟨⟨h0, h1⟩, ?_, ?_⟩, pol_arg w⟩
    · by_contra h
      have h4 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) (Complex.neg_pi_lt_arg w).le
      have h5 := pol_im ‖w‖ w.arg
      rw [pol_arg] at h5
      nlinarith
    · have h4 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h2)
      rw [zero_add]; exact (abs_lt.1 h4).2

/-- the complement of a quadrant is a sector of angle `3π/2` -/
lemma wedge_three (ε : ℝ) :
    Wedge ε (Real.pi / 2) (Real.pi / 2 + 3 * Real.pi / 2) =
      {w | ‖w‖ < ε ∧ (w.re < 0 ∨ w.im < 0)} := by
  have hπ := Real.pi_pos
  ext w
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
    dsimp only at h0 h1 h2 h3 ⊢
    refine ⟨by rw [norm_pol h0.le]; exact h1, ?_⟩
    rw [pol_re, pol_im]
    rcases lt_or_ge θ (Real.pi + Real.pi / 2) with h | h
    · exact Or.inl (mul_neg_of_pos_of_neg h0 (Real.cos_neg_of_pi_div_two_lt_of_lt h2 h))
    · refine Or.inr (mul_neg_of_pos_of_neg h0 ?_)
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  · rintro ⟨h1, h2⟩
    have h0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by rw [h] at h2; simp at h2
    have a1 := Complex.neg_pi_lt_arg w
    have a2 := Complex.arg_le_pi w
    have b1 := pol_re ‖w‖ w.arg
    have b2 := pol_im ‖w‖ w.arg
    rw [pol_arg] at b1 b2
    rcases lt_or_ge (Real.pi / 2) w.arg with h | h
    · exact ⟨(‖w‖, w.arg), ⟨⟨h0, h1⟩, h, by dsimp only; linarith⟩, pol_arg w⟩
    · rcases lt_or_ge w.arg 0 with h' | h'
      · refine ⟨(‖w‖, w.arg + 2 * Real.pi), ⟨⟨h0, h1⟩, by dsimp only; linarith,
          by dsimp only; linarith⟩, ?_⟩
        refine Eq.trans ?_ (pol_arg w)
        apply Complex.ext
        · rw [pol_re, pol_re, Real.cos_add_two_pi]
        · rw [pol_im, pol_im, Real.sin_add_two_pi]
      · exfalso
        have c1 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩
        have c2 := Real.sin_nonneg_of_nonneg_of_le_pi h' a2
        rcases h2 with h2 | h2 <;> nlinarith

variable {Q : Table} {z : ℂ}

/-- a table that is a sector near `z` -/
lemma sector_of_wedge (ρ : ℂ ≃ₗᵢ[ℝ] ℂ) {ε₀ β α : ℝ} {n : ℕ} (hε₀ : 0 < ε₀) (hα : 0 ≤ α)
    (hα' : α < 2 * Real.pi) (hn : Q.groupOrder * α = 2 * Real.pi * n)
    (h : ∀ ε, 0 < ε → ε < ε₀ → Q.carrier ∩ ball z ε =
      (fun w => z + ρ w) '' Wedge ε β (β + α)) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → IsPreconnected (Q.carrier ∩ ball z ε) ∧
      Q.groupOrder * (volume (Q.carrier ∩ ball z ε)).toReal = n * Real.pi * ε ^ 2 := by
  refine ⟨ε₀, hε₀, fun ε h0 h1 => ?_⟩
  rw [h ε h0 h1]
  constructor
  · refine IsPreconnected.image ?_ _ (continuous_const.add ρ.continuous).continuousOn
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ continuous_pol2.continuousOn
  · have h3 := ρ.measurePreserving.measure_preimage_emb ρ.toHomeomorph.measurableEmbedding
      (ρ '' Wedge ε β (β + α))
    rw [preimage_image_eq _ ρ.injective] at h3
    have h2 : (fun w => z + ρ w) '' Wedge ε β (β + α) =
        (fun w => z + w) '' (ρ '' Wedge ε β (β + α)) := (image_image _ _ _).symm
    have h4 : volume (ρ '' Wedge ε β (β + α)) = volume (Wedge ε β (β + α)) := h3.symm
    rw [h2, image_add_left, measure_preimage_add, h4, volume_wedge h0 hα',
      ENNReal.toReal_ofReal (by positivity)]
    linear_combination ε ^ 2 / 2 * hn

/-- the reflections of the coordinate axes -/
lemma exists_signs' (s t : Bool) : ∃ ρ : ℂ ≃ₗᵢ[ℝ] ℂ,
    ∀ w, (ρ w).re = sg s * w.re ∧ (ρ w).im = sg t * w.im := by
  refine ⟨el (!t, !s), fun w => ?_⟩
  rw [el_apply]
  cases s <;> cases t <;> simp [sg]

/-- a corner of angle `π/2` -/
lemma sector_convex (s t : Bool) (hG : Q.groupOrder = 4) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ w, ‖w - z‖ < ε₀ →
      (w ∈ Q.carrier ↔ 0 < sg s * (w - z).re ∧ 0 < sg t * (w - z).im)) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → IsPreconnected (Q.carrier ∩ ball z ε) ∧
      Q.groupOrder * (volume (Q.carrier ∩ ball z ε)).toReal = (1 : ℕ) * Real.pi * ε ^ 2 := by
  obtain ⟨ρ, hρ⟩ := exists_signs' s t
  have hs : ∀ b : Bool, ∀ x : ℝ, sg b * (sg b * x) = x := fun b x => by cases b <;> simp [sg]
  have hπ := Real.pi_pos
  refine sector_of_wedge ρ (β := 0) (α := Real.pi / 2) hε₀ (by positivity) (by linarith)
    (by rw [hG]; push_cast; ring) fun ε h0 h1 => ?_
  rw [wedge_quad]
  ext w
  obtain ⟨u, hu⟩ := ρ.surjective (w - z)
  have hw : w = z + ρ u := by rw [hu]; ring
  constructor
  · rintro ⟨a1, a2⟩
    rw [mem_ball_iff_norm] at a2
    obtain ⟨b1, b2⟩ := (h w (a2.trans h1)).1 a1
    rw [← hu, (hρ u).1, hs] at b1
    rw [← hu, (hρ u).2, hs] at b2
    exact ⟨u, ⟨by rw [← hu, LinearIsometryEquiv.norm_map] at a2; exact a2, b1, b2⟩, hw.symm⟩
  · rintro ⟨u', ⟨a1, a2, a3⟩, h3⟩
    dsimp only at h3
    have h4 : w - z = ρ u' := by rw [← h3]; ring
    have h5 : ‖w - z‖ < ε := by rw [h4, LinearIsometryEquiv.norm_map]; exact a1
    refine ⟨(h w (h5.trans h1)).2 ?_, mem_ball_iff_norm.2 h5⟩
    rw [h4, (hρ u').1, (hρ u').2, hs, hs]
    exact ⟨a2, a3⟩

/-- a corner of angle `3π/2`, the missing quadrant being the first one -/
lemma sector_reflex (hG : Q.groupOrder = 4) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ w, ‖w - z‖ < ε₀ → (w ∈ Q.carrier ↔ (w - z).re < 0 ∨ (w - z).im < 0)) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → IsPreconnected (Q.carrier ∩ ball z ε) ∧
      Q.groupOrder * (volume (Q.carrier ∩ ball z ε)).toReal = (3 : ℕ) * Real.pi * ε ^ 2 := by
  have hπ := Real.pi_pos
  refine sector_of_wedge (LinearIsometryEquiv.refl ℝ ℂ) (β := Real.pi / 2)
    (α := 3 * Real.pi / 2) hε₀ (by positivity) (by linarith)
    (by rw [hG]; push_cast; ring) fun ε h0 h1 => ?_
  rw [wedge_three]
  ext w
  constructor
  · rintro ⟨a1, a2⟩
    rw [mem_ball_iff_norm] at a2
    exact ⟨w - z, ⟨a2, (h w (a2.trans h1)).1 a1⟩, by simp⟩
  · rintro ⟨u, ⟨a1, a2⟩, h3⟩
    have h4 : w - z = u := by rw [← h3]; simp
    have h5 : ‖w - z‖ < ε := by rw [h4]; exact a1
    exact ⟨(h w (h5.trans h1)).2 (by rw [h4]; exact a2), mem_ball_iff_norm.2 h5⟩

/-! ### Tables with horizontal and vertical sides -/

/-- (D) a horizontal side -/
def Hor (e : ℂ × ℂ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ e.2 - e.1 = (r : ℂ)

/-- (D) a vertical side -/
def Ver (e : ℂ × ℂ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ e.2 - e.1 = r * Complex.I

/-- if a horizontal and a vertical side end at `z`, their reflections generate the group -/
lemma gen_axis (h : ∀ e ∈ Q.sides, Hor e ∨ Ver e)
    (h₁ : ∃ m ∈ Q.sides, (z = m.1 ∨ z = m.2) ∧ Hor m)
    (h₂ : ∃ m ∈ Q.sides, (z = m.1 ∨ z = m.2) ∧ Ver m) :
    Q.reflGroup ≤
      Subgroup.closure {ρ | ∃ m ∈ Q.sides, (z = m.1 ∨ z = m.2) ∧ ρ = linRefl (m.2 - m.1)} := by
  obtain ⟨m, hm, hzm, r, hr, e1⟩ := h₁
  obtain ⟨m', hm', hzm', r', hr', e1'⟩ := h₂
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨e, he, rfl⟩
  refine Subgroup.subset_closure ?_
  rcases h e he with ⟨s, hs, e2⟩ | ⟨s, hs, e2⟩
  · refine ⟨m, hm, hzm, ?_⟩
    rw [e1, e2]
    exact LinearIsometryEquiv.ext fun w => by rw [linRefl_real hs, linRefl_real hr]
  · refine ⟨m', hm', hzm', ?_⟩
    rw [e1', e2]
    exact LinearIsometryEquiv.ext fun w => by rw [linRefl_imag hs, linRefl_imag hr']

/-- a finite set given by a list of different points has the length of the list as cardinality -/
lemma card_of_equiv {n k : ℕ} {E : Set ℂ} (e : Fin n ≃ E) (h : E.ncard = k) : n = k := by
  rw [← h, ← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_fin]

/-! ### The rectangle -/

section Rect

variable {a b : ℝ}

lemma ends_rect (a b : ℝ) : ends (Table.rect a b) = {⟨0, 0⟩, ⟨a, 0⟩, ⟨a, b⟩, ⟨0, b⟩} := by
  ext z
  simp only [ends, rect_sides, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨m, rfl | rfl | rfl | rfl, h | h⟩ <;> simp [h]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨_, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), Or.inr rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), Or.inr rfl⟩

lemma rect_corner (ha : 0 < a) (hb : 0 < b) {z : ℂ} (hz : z ∈ ends (Table.rect a b)) :
    OneSector (Table.rect a b) z 1 := by
  have hG := groupOrder_rect ha hb
  have hε : 0 < min a b := lt_min ha hb
  have near : ∀ {z w : ℂ}, ‖w - z‖ < min a b → |w.re - z.re| < a ∧ |w.im - z.im| < b :=
    fun {z w} h => ⟨by
      have := Complex.abs_re_le_norm (w - z); rw [Complex.sub_re] at this
      exact this.trans_lt (h.trans_le (min_le_left _ _)), by
      have := Complex.abs_im_le_norm (w - z); rw [Complex.sub_im] at this
      exact this.trans_lt (h.trans_le (min_le_right _ _))⟩
  have s1 : ((⟨0, 0⟩, ⟨a, 0⟩) : ℂ × ℂ) ∈ (Table.rect a b).sides := rect_sides.2 (Or.inl rfl)
  have s2 : ((⟨a, 0⟩, ⟨a, b⟩) : ℂ × ℂ) ∈ (Table.rect a b).sides :=
    rect_sides.2 (Or.inr (Or.inl rfl))
  have s3 : ((⟨a, b⟩, ⟨0, b⟩) : ℂ × ℂ) ∈ (Table.rect a b).sides :=
    rect_sides.2 (Or.inr (Or.inr (Or.inl rfl)))
  have s4 : ((⟨0, b⟩, ⟨0, 0⟩) : ℂ × ℂ) ∈ (Table.rect a b).sides :=
    rect_sides.2 (Or.inr (Or.inr (Or.inr rfl)))
  have h1 : Hor (⟨0, 0⟩, ⟨a, 0⟩) := ⟨a, ha.ne', by apply Complex.ext <;> simp⟩
  have h2 : Ver (⟨a, 0⟩, ⟨a, b⟩) := ⟨b, hb.ne', by apply Complex.ext <;> simp⟩
  have h3 : Hor (⟨a, b⟩, ⟨0, b⟩) := ⟨-a, neg_ne_zero.2 ha.ne', by apply Complex.ext <;> simp⟩
  have h4 : Ver (⟨0, b⟩, ⟨0, 0⟩) := ⟨-b, neg_ne_zero.2 hb.ne', by apply Complex.ext <;> simp⟩
  have hax : ∀ e ∈ (Table.rect a b).sides, Hor e ∨ Ver e := fun e he => by
    rcases rect_sides.1 he with rfl | rfl | rfl | rfl
    exacts [Or.inl h1, Or.inr h2, Or.inl h3, Or.inr h4]
  rw [ends_rect] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · refine ⟨sector_convex true true hG hε fun w hw => ?_, gen_axis hax ⟨_, s1, Or.inl rfl, h1⟩
      ⟨_, s4, Or.inr rfl, h4⟩⟩
    obtain ⟨n1, n2⟩ := near hw
    simp only [abs_lt] at n1 n2
    simp only [mem_rect, Complex.sub_re, Complex.sub_im, sg, ite_true]
    constructor <;> rintro ⟨_, _⟩ <;> refine ⟨?_, ?_⟩ <;> (try constructor) <;> linarith
  · refine ⟨sector_convex false true hG hε fun w hw => ?_, gen_axis hax ⟨_, s1, Or.inr rfl, h1⟩
      ⟨_, s2, Or.inl rfl, h2⟩⟩
    obtain ⟨n1, n2⟩ := near hw
    simp only [abs_lt] at n1 n2
    simp only [mem_rect, Complex.sub_re, Complex.sub_im, sg, ite_true, Bool.false_eq_true,
      ite_false]
    constructor <;> rintro ⟨_, _⟩ <;> refine ⟨?_, ?_⟩ <;> (try constructor) <;> linarith
  · refine ⟨sector_convex false false hG hε fun w hw => ?_, gen_axis hax ⟨_, s3, Or.inl rfl, h3⟩
      ⟨_, s2, Or.inr rfl, h2⟩⟩
    obtain ⟨n1, n2⟩ := near hw
    simp only [abs_lt] at n1 n2
    simp only [mem_rect, Complex.sub_re, Complex.sub_im, sg, Bool.false_eq_true, ite_false]
    constructor <;> rintro ⟨_, _⟩ <;> refine ⟨?_, ?_⟩ <;> (try constructor) <;> linarith
  · refine ⟨sector_convex true false hG hε fun w hw => ?_, gen_axis hax ⟨_, s3, Or.inr rfl, h3⟩
      ⟨_, s4, Or.inl rfl, h4⟩⟩
    obtain ⟨n1, n2⟩ := near hw
    simp only [abs_lt] at n1 n2
    simp only [mem_rect, Complex.sub_re, Complex.sub_im, sg, ite_true, Bool.false_eq_true,
      ite_false]
    constructor <;> rintro ⟨_, _⟩ <;> refine ⟨?_, ?_⟩ <;> (try constructor) <;> linarith

/-- **"For an `a × b` rectangle, `|G_Q| = 4` and `X_Q` is a torus with four marked points"** (tex
360–361): there are four marked points and all are regular -/
theorem xq_rect (ha : 0 < a) (hb : 0 < b) (hQ : (Table.rect a b).IsPolygonalDomain)
    (hr : (Table.rect a b).IsRational) :
    xqN hQ hr = 4 ∧ ∀ i, xqK hQ hr i = 0 := by
  obtain ⟨e, he⟩ := xq_profile hQ hr (f := fun _ => 1) fun z hz => rect_corner ha hb hz
  refine ⟨card_of_equiv e ?_, fun i => by have := he i; omega⟩
  rw [ends_rect, ncard_eq_toFinset_card']
  simp only [toFinset_insert, toFinset_singleton]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;>
  simp [Complex.ext_iff, ha.ne', ha.ne, hb.ne]

end Rect

/-! ### The L-shaped tables -/

section LShape

variable {a b : ℝ}

/-- the L with its corners at `S, B, A` -/
lemma ends_lshape (a b : ℝ) : ends (Table.LShape a b) =
    {⟨0, 0⟩, ⟨lScale a b, 0⟩, ⟨lScale a b, lScale a b * b⟩, ⟨lScale a b * a, lScale a b * b⟩,
      ⟨lScale a b * a, lScale a b⟩, ⟨0, lScale a b⟩} := by
  ext z
  simp only [ends, Table.LShape, Finset.mem_insert, Finset.mem_singleton, mem_ofPred_eq,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨m, rfl | rfl | rfl | rfl | rfl | rfl, h | h⟩ <;> simp [h]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨_, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), Or.inr rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), Or.inr rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Or.inr rfl⟩

open Classical in
/-- (D) the cone angle over a vertex, divided by `2 π`: three at the reflex vertex -/
noncomputable def lOrd (a b : ℝ) (z : ℂ) : ℕ :=
  if z = ⟨lScale a b * a, lScale a b * b⟩ then 3 else 1

lemma lshape_corner (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1) (hb1 : b < 1)
    (hG : (Table.LShape a b).groupOrder = 4) {z : ℂ} (hz : z ∈ ends (Table.LShape a b)) :
    OneSector (Table.LShape a b) z (lOrd a b z) := by
  have hS : 0 < lScale a b :=
    div_pos one_pos (Real.sqrt_pos.2 (add_pos hb (mul_pos ha (sub_pos.2 hb1))))
  have hA : 0 < lScale a b * a := mul_pos hS ha
  have hB : 0 < lScale a b * b := mul_pos hS hb
  have hA1 : lScale a b * a < lScale a b := by nlinarith
  have hB1 : lScale a b * b < lScale a b := by nlinarith
  have mem : ∀ w : ℂ, w ∈ (Table.LShape a b).carrier ↔
      ((0 < w.re ∧ w.re < lScale a b) ∧ 0 < w.im ∧ w.im < lScale a b * b) ∨
        ((0 < w.re ∧ w.re < lScale a b * a) ∧ 0 < w.im ∧ w.im < lScale a b) := fun w => Iff.rfl
  have s1 : ((⟨0, 0⟩, ⟨lScale a b, 0⟩) : ℂ × ℂ) ∈ (Table.LShape a b).sides := by
    simp [Table.LShape]
  have s2 : ((⟨lScale a b, 0⟩, ⟨lScale a b, lScale a b * b⟩) : ℂ × ℂ) ∈
    (Table.LShape a b).sides := by simp [Table.LShape]
  have s3 : ((⟨lScale a b, lScale a b * b⟩, ⟨lScale a b * a, lScale a b * b⟩) : ℂ × ℂ) ∈
    (Table.LShape a b).sides := by simp [Table.LShape]
  have s4 : ((⟨lScale a b * a, lScale a b * b⟩, ⟨lScale a b * a, lScale a b⟩) : ℂ × ℂ) ∈
    (Table.LShape a b).sides := by simp [Table.LShape]
  have s5 : ((⟨lScale a b * a, lScale a b⟩, ⟨0, lScale a b⟩) : ℂ × ℂ) ∈
    (Table.LShape a b).sides := by simp [Table.LShape]
  have s6 : ((⟨0, lScale a b⟩, ⟨0, 0⟩) : ℂ × ℂ) ∈ (Table.LShape a b).sides := by
    simp [Table.LShape]
  have sides : ∀ e ∈ (Table.LShape a b).sides, e = (⟨0, 0⟩, ⟨lScale a b, 0⟩) ∨
      e = (⟨lScale a b, 0⟩, ⟨lScale a b, lScale a b * b⟩) ∨
      e = (⟨lScale a b, lScale a b * b⟩, ⟨lScale a b * a, lScale a b * b⟩) ∨
      e = (⟨lScale a b * a, lScale a b * b⟩, ⟨lScale a b * a, lScale a b⟩) ∨
      e = (⟨lScale a b * a, lScale a b⟩, ⟨0, lScale a b⟩) ∨
      e = (⟨0, lScale a b⟩, ⟨0, 0⟩) := fun e he => by
    simpa [Table.LShape] using he
  have hneA : lScale a b * b ≠ lScale a b := hB1.ne
  have hO : ∀ z : ℂ, z.re ≠ lScale a b * a ∨ z.im ≠ lScale a b * b → lOrd a b z = 1 :=
    fun z h => ite_eq_right fun h1 => by rw [h1] at h; simp at h
  have hO3 : lOrd a b ⟨lScale a b * a, lScale a b * b⟩ = 3 := ite_eq_left rfl
  rw [ends_lshape] at hz
  generalize lScale a b * a = A at *
  generalize lScale a b * b = B at *
  generalize lScale a b = S at *
  have hε : 0 < min (min A (S - A)) (min B (S - B)) :=
    lt_min (lt_min hA (sub_pos.2 hA1)) (lt_min hB (sub_pos.2 hB1))
  have near : ∀ {z w : ℂ}, ‖w - z‖ < min (min A (S - A)) (min B (S - B)) →
      (|w.re - z.re| < A ∧ |w.re - z.re| < S - A) ∧ |w.im - z.im| < B ∧ |w.im - z.im| < S - B :=
    fun {z w} h => by
      have a1 := Complex.abs_re_le_norm (w - z)
      have a2 := Complex.abs_im_le_norm (w - z)
      rw [Complex.sub_re] at a1
      rw [Complex.sub_im] at a2
      simp only [lt_min_iff] at h
      exact ⟨⟨a1.trans_lt h.1.1, a1.trans_lt h.1.2⟩, a2.trans_lt h.2.1, a2.trans_lt h.2.2⟩
  have h1 : Hor (⟨0, 0⟩, ⟨S, 0⟩) := ⟨S, hS.ne', by apply Complex.ext <;> simp⟩
  have h2 : Ver (⟨S, 0⟩, ⟨S, B⟩) := ⟨B, hB.ne', by apply Complex.ext <;> simp⟩
  have h3 : Hor (⟨S, B⟩, ⟨A, B⟩) :=
    ⟨A - S, (sub_neg.2 hA1).ne, by apply Complex.ext <;> simp⟩
  have h4 : Ver (⟨A, B⟩, ⟨A, S⟩) := ⟨S - B, (sub_pos.2 hB1).ne', by apply Complex.ext <;> simp⟩
  have h5 : Hor (⟨A, S⟩, ⟨0, S⟩) := ⟨-A, neg_ne_zero.2 hA.ne', by apply Complex.ext <;> simp⟩
  have h6 : Ver (⟨0, S⟩, ⟨0, 0⟩) := ⟨-S, neg_ne_zero.2 hS.ne', by apply Complex.ext <;> simp⟩
  have hax : ∀ e ∈ (Table.LShape a b).sides, Hor e ∨ Ver e := fun e he => by
    rcases sides e he with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl h1, Or.inr h2, Or.inl h3, Or.inr h4, Or.inl h5, Or.inr h6]
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hO _ (Or.inl hA.ne)]
    refine ⟨sector_convex true true hG hε fun w hw => ?_, gen_axis hax ⟨_, s1, Or.inl rfl, h1⟩
      ⟨_, s6, Or.inr rfl, h6⟩⟩
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := near hw
    simp only [abs_lt] at n1 n2 n3 n4
    simp only [mem, Complex.sub_re, Complex.sub_im, sg, ite_true]
    constructor
    · rintro (⟨_, _⟩ | ⟨_, _⟩) <;> constructor <;> linarith
    · rintro ⟨_, _⟩; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [hO _ (Or.inl hA1.ne')]
    refine ⟨sector_convex false true hG hε fun w hw => ?_, gen_axis hax ⟨_, s1, Or.inr rfl, h1⟩
      ⟨_, s2, Or.inl rfl, h2⟩⟩
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := near hw
    simp only [abs_lt] at n1 n2 n3 n4
    simp only [mem, Complex.sub_re, Complex.sub_im, sg, ite_true, Bool.false_eq_true, ite_false]
    constructor
    · rintro (⟨_, _⟩ | ⟨_, _⟩) <;> constructor <;> linarith
    · rintro ⟨_, _⟩; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [hO _ (Or.inl hA1.ne')]
    refine ⟨sector_convex false false hG hε fun w hw => ?_, gen_axis hax ⟨_, s3, Or.inl rfl, h3⟩
      ⟨_, s2, Or.inr rfl, h2⟩⟩
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := near hw
    simp only [abs_lt] at n1 n2 n3 n4
    simp only [mem, Complex.sub_re, Complex.sub_im, sg, Bool.false_eq_true, ite_false]
    constructor
    · rintro (⟨_, _⟩ | ⟨_, _⟩) <;> constructor <;> linarith
    · rintro ⟨_, _⟩; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [hO3]
    refine ⟨sector_reflex hG hε fun w hw => ?_, gen_axis hax ⟨_, s3, Or.inr rfl, h3⟩
      ⟨_, s4, Or.inl rfl, h4⟩⟩
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := near hw
    simp only [abs_lt] at n1 n2 n3 n4
    simp only [mem, Complex.sub_re, Complex.sub_im]
    constructor
    · rintro (⟨_, _⟩ | ⟨_, _⟩)
      · right; linarith
      · left; linarith
    · rintro (_ | _)
      · right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [hO _ (Or.inr hB1.ne')]
    refine ⟨sector_convex false false hG hε fun w hw => ?_, gen_axis hax ⟨_, s5, Or.inl rfl, h5⟩
      ⟨_, s4, Or.inr rfl, h4⟩⟩
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := near hw
    simp only [abs_lt] at n1 n2 n3 n4
    simp only [mem, Complex.sub_re, Complex.sub_im, sg, Bool.false_eq_true, ite_false]
    constructor
    · rintro (⟨_, _⟩ | ⟨_, _⟩) <;> constructor <;> linarith
    · rintro ⟨_, _⟩; right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [hO _ (Or.inl hA.ne)]
    refine ⟨sector_convex true false hG hε fun w hw => ?_, gen_axis hax ⟨_, s5, Or.inr rfl, h5⟩
      ⟨_, s6, Or.inl rfl, h6⟩⟩
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := near hw
    simp only [abs_lt] at n1 n2 n3 n4
    simp only [mem, Complex.sub_re, Complex.sub_im, sg, ite_true, Bool.false_eq_true, ite_false]
    constructor
    · rintro (⟨_, _⟩ | ⟨_, _⟩) <;> constructor <;> linarith
    · rintro ⟨_, _⟩; right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **"the marked points of `X_Q` are a double zero and five regular points"** (tex 365–367), for
every L-shaped table `Q(a, b)`, `0 < a, b < 1` -/
theorem xq_lshape (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1) (hb1 : b < 1)
    (hG : (Table.LShape a b).groupOrder = 4) (hQ : (Table.LShape a b).IsPolygonalDomain)
    (hr : (Table.LShape a b).IsRational) :
    xqN hQ hr = 6 ∧ ∃ i₀, xqK hQ hr i₀ = 2 ∧ ∀ i, i ≠ i₀ → xqK hQ hr i = 0 := by
  obtain ⟨e, he⟩ := xq_profile hQ hr (f := lOrd a b) fun z hz => lshape_corner ha hb ha1 hb1 hG hz
  have hS : 0 < lScale a b :=
    div_pos one_pos (Real.sqrt_pos.2 (add_pos hb (mul_pos ha (sub_pos.2 hb1))))
  constructor
  · refine card_of_equiv e ?_
    have hA : 0 < lScale a b * a := mul_pos hS ha
    have hB : 0 < lScale a b * b := mul_pos hS hb
    have hA1 : lScale a b * a < lScale a b := by nlinarith
    have hB1 : lScale a b * b < lScale a b := by nlinarith
    rw [ends_lshape, ncard_eq_toFinset_card']
    generalize lScale a b * a = A at *
    generalize lScale a b * b = B at *
    generalize lScale a b = S at *
    simp only [toFinset_insert, toFinset_singleton]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [Complex.ext_iff, hS.ne', hS.ne, hA.ne', hA.ne, hB.ne, hA1.ne', hB1.ne]
  · have h0 : (⟨lScale a b * a, lScale a b * b⟩ : ℂ) ∈ ends (Table.LShape a b) := by
      rw [ends_lshape]; simp
    refine ⟨e.symm ⟨_, h0⟩, ?_, fun i hi => ?_⟩
    · have h1 := he (e.symm ⟨_, h0⟩)
      rw [Equiv.apply_symm_apply, lOrd, ite_eq_left rfl] at h1
      omega
    · have h1 := he i
      rw [lOrd, ite_eq_right fun h => hi (by
        rw [Equiv.eq_symm_apply]; exact Subtype.ext h)] at h1
      omega

end LShape

end Sat18Cnt
end RationalBilliards
