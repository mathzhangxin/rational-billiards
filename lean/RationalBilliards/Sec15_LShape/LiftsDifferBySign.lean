/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LiftsOfFamilies

/-!
# Two lifts of one billiard family differ by a sign change

"Conversely ... The choice of lift changes the cylinder only by a sign change" (tex 5684–5688), for
whole families: if the folded states of `A, A'` lie in one periodic billiard family off the axes,
then `A'` lies in the cylinder of `A` or in its image under the reflection (`lift_unique`).
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem
namespace Dims

variable {D : Dims}

/-- **a periodic billiard state lifts to a periodic state**, of half the length, and its trajectory
does not meet the regular vertices -/
theorem lift_mem (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented) {b : State Unit}
    (hb : b ∈ D.tab.billiard.periodicStates) {k : Fin 3} (hs : D.Sub k b.pos.re b.pos.im) {v : ℂ}
    (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) (hv : ‖v‖ = 1) (h1 : |b.vel.re| = |v.re|)
    (h2 : |b.vel.im| = |v.im|) :
    D.unf v b ∈ D.surf.periodicStates ∧
      D.tab.billiard.primLength b = 2 * D.surf.primLength (D.unf v b) ∧
      ∃ c, D.surf.IsCurve c ∧ c 0 = D.unf v b ∧ (∃ L, IsPer c L) ∧
        ∀ t, 0 ≤ t → ¬ D.Wp v (c t) := by
  have hS := D.isTranslationSurface
  have hW := hQ.billiard_wellFormed
  obtain ⟨C, hC, h0, M, hM⟩ := exists_curve hW (Table.billiard_regular hQ hL) hb
  have hin : (C 0).pos ∈ D.tab.carrier := by rw [h0]; exact hb.1
  obtain ⟨hc, hWp⟩ := unfold_isCurve hQ hC hin hv₁ hv₂ hv (by rw [h0, h1]) (by rw [h0, h2])
  have hper : ∀ {M}, IsPer C M → IsPer (fun s => D.unf v (C (2 * s))) (M / 2) := fun {M} hM =>
    ⟨half_pos hM.1, fun t ht => by
      show D.unf v (C (2 * (t + M / 2))) = D.unf v (C (2 * t))
      rw [show 2 * (t + M / 2) = 2 * t + M by ring, hM.2 _ (by linarith)]⟩
  have hc0 : D.unf v (C (2 * 0)) = D.unf v b := by rw [mul_zero, h0]
  have hpt : D.surf.Pt (D.unf v b) := (unf_of_sub (μ₁ := b.vel.re) (μ₂ := b.vel.im) hs).2
  have h3 := hc.mem hS.wellFormed (hper hM) (t := 0) le_rfl (by rw [hc0]; exact hpt)
  rw [hc0] at h3
  refine ⟨h3, ?_, _, hc, hc0, ⟨_, hper hM⟩, hWp⟩
  -- the lengths
  have h4 := hC.isLeast hW hM
  have h5 := hc.isLeast hS.wellFormed (hper hM)
  rw [h0] at h4
  rw [hc0] at h5
  have h6 : (D.unf v (C (2 * 0))).vel = v := rfl
  have hF := D.fold_isCurve hc h6 hv₁ hv₂ hWp
  have hF0 : D.fold (D.unf v (C (2 * (0 / 2)))) = C 0 := by
    rw [zero_div, hc0, fold_unf hb.1 h1 h2, h0]
  have h7 : IsPer C (2 * D.surf.primLength (D.unf v b)) := by
    refine ⟨mul_pos two_pos h5.1.1, fun t ht => ?_⟩
    have e1 := hF.unique hW hC hF0 (t := t + 2 * D.surf.primLength (D.unf v b))
      (by linarith [h5.1.1])
    have e2 := hF.unique hW hC hF0 (t := t) ht
    rw [← e1, ← e2]
    have h8 := h5.1.2 (t / 2) (by linarith)
    dsimp only at h8 ⊢
    rw [show (t + 2 * D.surf.primLength (D.unf v b)) / 2 =
      t / 2 + D.surf.primLength (D.unf v b) by ring, h8]
  have h8 := h4.2 h7
  have h9 := h5.2 (hper h4.1)
  linarith

/-- (D) `A` lies over the trajectory of `b` -/
structure Over (D : Dims) (b : State Unit) (A : State (Fin 3)) : Prop where
  mem : A ∈ D.surf.periodicStates
  good : D.Good A
  ex : ∃ C, D.tab.billiard.IsCurve C ∧ C 0 = b ∧ (∃ M, IsPer C M) ∧ ∃ t, 0 ≤ t ∧ C t = D.fold A

lemma Over.vel (hQ : D.tab.IsPolygonalDomain) {b : State Unit} {A : State (Fin 3)}
    (h : D.Over b A) : |A.vel.re| = |b.vel.re| ∧ |A.vel.im| = |b.vel.im| := by
  obtain ⟨C, hC, h0, -, t, ht, h1⟩ := h.ex
  have h2 := abs_vel hQ hC ht
  have h3 := h.good.fold.2.2
  rw [h1, h0] at h2
  exact ⟨h3.1.symm.trans h2.1, h3.2.symm.trans h2.2⟩

lemma gen_of_abs {v w : ℂ} (h1 : |v.re| = |w.re|) (h2 : |v.im| = |w.im|)
    (hw : w.re ≠ 0 ∧ w.im ≠ 0) : v.re ≠ 0 ∧ v.im ≠ 0 := by
  rw [← abs_pos, ← abs_pos (a := v.im), h1, h2, abs_pos, abs_pos]; exact hw

/-- a state over an open quarter on the trajectory gives a lift -/
lemma over_unf (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented) {C : ℝ → State Unit}
    (hC : D.tab.billiard.IsCurve C) {M : ℝ} (hM : IsPer C M) {t : ℝ} (ht : 0 ≤ t) {k : Fin 3}
    (hs : D.Sub k (C t).pos.re (C t).pos.im) (hin : (C t).pos ∈ D.tab.carrier) {v : ℂ}
    (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) (hv : ‖v‖ = 1) (h1 : |(C 0).vel.re| = |v.re|)
    (h2 : |(C 0).vel.im| = |v.im|) : D.Over (C 0) (D.unf v (C t)) := by
  have hW := hQ.billiard_wellFormed
  have hab := abs_vel hQ hC ht
  have hm := hC.mem hW hM ht ⟨hin, Finset.notMem_empty _⟩
  exact ⟨(lift_mem hQ hL hm hs hv₁ hv₂ hv (hab.1.trans h1) (hab.2.trans h2)).1,
    (good_unf hs).1, C, hC, rfl, ⟨M, hM⟩, t, ht,
    (fold_unf hin (hab.1.trans h1) (hab.2.trans h2)).symm⟩

/-- just after the start a trajectory runs over an open quarter -/
lemma ev_sub {b : State Unit} (hin : b.pos ∈ D.tab.carrier) (h : b.vel.re ≠ 0 ∧ b.vel.im ≠ 0) :
    ∃ k, ∀ᶠ s in 𝓝[>] (0 : ℝ), D.Sub k (b.fwd s).pos.re (b.fwd s).pos.im := by
  obtain ⟨-, k', -, ⟨h3, -⟩, -⟩ := shape_S h.1 h.2 hin
  refine ⟨k', ?_⟩
  filter_upwards [h3] with s hs
  convert hs using 1
  · simp only [State.fwd, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
  · simp only [State.fwd, Complex.add_im, Complex.smul_im, smul_eq_mul]; ring

/-- every periodic billiard state off the axes has a lift with a given direction -/
lemma exists_over (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented) {b : State Unit}
    (hb : b ∈ D.tab.billiard.periodicStates) (hg : b.vel.re ≠ 0 ∧ b.vel.im ≠ 0) :
    ∃ A, D.Over b A := by
  have hW := hQ.billiard_wellFormed
  obtain ⟨C, hC, rfl, M, hM⟩ := exists_curve hW (Table.billiard_regular hQ hL) hb
  obtain ⟨k, hk⟩ := ev_sub hb.1 hg
  obtain ⟨ε, h0, h1⟩ := hC.start
  obtain ⟨s, hs, hs'⟩ := (hk.and (ev_of_lt h0)).exists
  have h2 := h1 s hs'.1 hs'.2
  rw [← h2.1] at hs
  exact ⟨_, over_unf hQ hL hC hM hs'.1.le hs h2.2.1 hg.1 hg.2 hb.2.2.1 rfl rfl⟩

/-- two lifts of one trajectory differ by a sign change -/
lemma Over.uniq (hQ : D.tab.IsPolygonalDomain) (_hL : D.tab.LeftOriented) {b : State Unit}
    (hin : b.pos ∈ D.tab.carrier) (hg : b.vel.re ≠ 0 ∧ b.vel.im ≠ 0) {A A' : State (Fin 3)}
    (h : D.Over b A) (h' : D.Over b A') : D.Eqv A A' := by
  have hS := D.isTranslationSurface
  have hW := hQ.billiard_wellFormed
  have hv := h.vel hQ
  have hv' := h'.vel hQ
  have hgA := gen_of_abs hv.1 hv.2 hg
  have hgA' := gen_of_abs hv'.1 hv'.2 hg
  obtain ⟨C, hC, h0, ⟨M, hM⟩, t, ht, h1⟩ := h.ex
  obtain ⟨C', hC', h0', -, t', ht', h1'⟩ := h'.ex
  rw [← hC.unique hW hC' (h0.trans h0'.symm) ht'] at h1'
  obtain ⟨hc, -⟩ := unfold_isCurve hQ hC (by rw [h0]; exact hin) hgA.1 hgA.2 h.mem.2.2.1
    (by rw [h0, hv.1]) (by rw [h0, hv.2])
  have hper : IsPer (fun s => D.unf A.vel (C (2 * s))) (M / 2) :=
    ⟨half_pos hM.1, fun t ht => by
      show D.unf A.vel (C (2 * (t + M / 2))) = D.unf A.vel (C (2 * t))
      rw [show 2 * (t + M / 2) = 2 * t + M by ring, hM.2 _ (by linarith)]⟩
  -- the two points of the lifted curve
  have e1 : D.unf A.vel (C (2 * (t / 2))) = A := by
    rw [mul_div_cancel₀ t two_ne_zero, h1]
    obtain ⟨y₁, y₂, g1, g2, g3, g4, g5⟩ := h.good
    have g6 : D.fold A = D.fo |A.vel.re| |A.vel.im| A.piece y₁ y₂ := by
      conv_lhs => rw [g1]
      exact D.fold_ct _ _ _ _
    rw [g6, unf_fo (abs_pos.2 hgA.1) (abs_pos.2 hgA.2) g2 g3 g4 g5]
    exact g1.symm
  obtain ⟨ς₁, ς₂, hς₁, hς₂, hς⟩ : ∃ ς₁ ς₂ : ℝ, (ς₁ = 1 ∨ ς₁ = -1) ∧ (ς₂ = 1 ∨ ς₂ = -1) ∧
      A.vel = ⟨ς₁ * A'.vel.re, ς₂ * A'.vel.im⟩ := by
    have g1 : A.vel.re = A'.vel.re ∨ A.vel.re = -A'.vel.re := abs_eq_abs.1 (hv.1.trans hv'.1.symm)
    have g2 : A.vel.im = A'.vel.im ∨ A.vel.im = -A'.vel.im := abs_eq_abs.1 (hv.2.trans hv'.2.symm)
    rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, Complex.ext (by simp [g1]) (by simp [g2])⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, Complex.ext (by simp [g1]) (by simp [g2])⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, Complex.ext (by simp [g1]) (by simp [g2])⟩
    · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, Complex.ext (by simp [g1]) (by simp [g2])⟩
  have e2 : D.unf A.vel (C (2 * (t' / 2))) = D.flip ς₁ ς₂ A' := by
    rw [mul_div_cancel₀ t' two_ne_zero, h1']
    obtain ⟨y₁, y₂, g1, g2, g3, g4, g5⟩ := h'.good
    have g6 : D.fold A' = D.fo |A'.vel.re| |A'.vel.im| A'.piece y₁ y₂ := by
      conv_lhs => rw [g1]
      exact D.fold_ct _ _ _ _
    rw [g6, unf_fo (abs_pos.2 hgA'.1) (abs_pos.2 hgA'.2) g2 g3 g4 g5]
    conv_rhs => rw [g1]
    rw [flip_ct hς₁ hς₂ hgA'.1 hgA'.2, hς]
  have h4 := (flip_mem hς₁ hς₂ h'.mem hgA'.1 hgA'.2).1
  have h5 := hc.sameFam hS.wellFormed hS.regular hper (t := t / 2) (t' := t' / 2) (by linarith)
    (by linarith) (by rw [e1]; exact ⟨h.mem.1, h.mem.2.1⟩) (by rw [e2]; exact ⟨h4.1, h4.2.1⟩)
  rw [e1, e2] at h5
  exact (eqv_of_flip h'.mem hgA'.1 hgA'.2 hς₁ hς₂ h5.symm).symm hgA'.1 hgA'.2

/-- lifts of a later point of the trajectory -/
lemma Over.of_later {C : ℝ → State Unit} (hQ : D.tab.IsPolygonalDomain)
    (hC : D.tab.billiard.IsCurve C) {M : ℝ} (hM : IsPer C M) {t : ℝ} (ht : 0 ≤ t)
    {A : State (Fin 3)} (h : D.Over (C t) A) : D.Over (C 0) A := by
  have hW := hQ.billiard_wellFormed
  obtain ⟨C', hC', h0', -, t', ht', h1'⟩ := h.ex
  refine ⟨h.mem, h.good, C, hC, rfl, ⟨M, hM⟩, t + t', by linarith, ?_⟩
  rw [← h1']
  exact (hC.shift ht).unique hW hC' (by rw [h0', add_zero]) ht'

lemma fold_rev {A : State (Fin 3)} (h : D.Good A) (hg : A.vel.re ≠ 0 ∧ A.vel.im ≠ 0) :
    D.Good A.rev ∧ D.fold A.rev = (D.fold A).rev := by
  obtain ⟨y₁, y₂, g1, g2, g3, g4, g5⟩ := h
  have e1 : A.rev = D.ct A.rev.vel A.piece (-y₁) (-y₂) := by
    have h1 : sg (-A.vel.re) = -sg A.vel.re := by
      have := sg_smul (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) hg.1
      rwa [neg_one_mul, neg_one_mul] at this
    have h2 : sg (-A.vel.im) = -sg A.vel.im := by
      have := sg_smul (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) hg.2
      rwa [neg_one_mul, neg_one_mul] at this
    conv_lhs => rw [g1]
    refine State.ext rfl (Complex.ext ?_ ?_) rfl
    · show (D.wd A.piece + sg A.vel.re * y₁) / 2 = (D.wd A.piece + sg (-A.vel.re) * -y₁) / 2
      rw [h1]; ring
    · show (D.hg A.piece + sg A.vel.im * y₂) / 2 = (D.hg A.piece + sg (-A.vel.im) * -y₂) / 2
      rw [h2]; ring
  refine ⟨⟨-y₁, -y₂, e1, by rwa [abs_neg], by rwa [abs_neg], neg_ne_zero.2 g4,
    neg_ne_zero.2 g5⟩, ?_⟩
  rw [e1, fold_ct]
  have e2 : D.fold A = D.fo |A.vel.re| |A.vel.im| A.piece y₁ y₂ := by
    conv_lhs => rw [g1]
    exact D.fold_ct _ _ _ _
  have h1 : sg (-y₁) = -sg y₁ := by
    have := sg_smul (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) g4
    rwa [neg_one_mul, neg_one_mul] at this
  have h2 : sg (-y₂) = -sg y₂ := by
    have := sg_smul (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) g5
    rwa [neg_one_mul, neg_one_mul] at this
  rw [e2]
  show D.fo |-A.vel.re| |-A.vel.im| A.piece (-y₁) (-y₂) = _
  unfold fo State.rev
  rw [abs_neg, abs_neg, abs_neg, abs_neg, h1, h2]
  refine State.ext rfl rfl (Complex.ext ?_ ?_)
  · show e₁ A.piece * -sg y₁ * |A.vel.re| = -(e₁ A.piece * sg y₁ * |A.vel.re|); ring
  · show e₂ A.piece * -sg y₂ * |A.vel.im| = -(e₂ A.piece * sg y₂ * |A.vel.im|); ring

/-- lifts of a state and of the reversed state -/
lemma Over.rev (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented) {b : State Unit}
    (hb : b ∈ D.tab.billiard.periodicStates) (hb' : b.rev ∈ D.tab.billiard.periodicStates)
    (hg : b.vel.re ≠ 0 ∧ b.vel.im ≠ 0) {A A' : State (Fin 3)}
    (h : D.Over b A) (h' : D.Over b.rev A') : D.Eqv A A' := by
  have hS := D.isTranslationSurface
  have hW := hQ.billiard_wellFormed
  have hR := Table.billiard_regular hQ hL
  obtain ⟨C, hC, h0, M, hM⟩ := exists_curve hW hR hb
  obtain ⟨C', hC', h0', M', hM'⟩ := exists_curve hW hR hb'
  obtain ⟨k, hk⟩ := ev_sub hb.1 hg
  obtain ⟨ε, h1, h2⟩ := hC.start
  have h3 : C' M' = b.rev := by
    have := hM'.2 0 le_rfl
    rwa [zero_add, h0'] at this
  obtain ⟨ε', h4, h5⟩ := hC'.straight_of_mem hR hM'.1 (by rw [h3]; exact hb'.1)
  obtain ⟨s, ⟨⟨hs, hs1⟩, hs2⟩, hs3⟩ := (((hk.and (ev_of_lt h1)).and (ev_of_lt h4)).and
    (ev_of_lt hM'.1)).exists
  have h6 := h2 s hs1.1 hs1.2
  rw [h0] at h6
  have h7 := (h5 (-s) (by rw [abs_neg, abs_of_pos hs2.1]; exact hs2.2)).1
  rw [h3] at h7
  have h8 : C' (M' + -s) = (C s).rev := by
    rw [h7, h6.1]
    refine State.ext rfl ?_ rfl
    show b.pos + (-s) • -b.vel = b.pos + s • b.vel
    rw [neg_smul, smul_neg, neg_neg]
  rw [← h6.1] at hs
  have h9 := over_unf hQ hL hC hM hs1.1.le hs h6.2.1 (v := b.vel) hg.1 hg.2 hb.2.2.1
    (by rw [h0]) (by rw [h0])
  rw [h0] at h9
  have hgB := gen_of_abs (h9.vel hQ).1 (h9.vel hQ).2 hg
  have hf : D.fold (D.unf b.vel (C s)) = C s := by
    have hab := abs_vel hQ hC hs1.1.le
    rw [h0] at hab
    exact fold_unf h6.2.1 hab.1 hab.2
  obtain ⟨h10, h11⟩ := fold_rev h9.good hgB
  rw [hf] at h11
  have h12 : D.Over b.rev (D.unf b.vel (C s)).rev :=
    ⟨rev_mem_periodicStates hS h9.mem, h10, C', hC', h0', ⟨M', hM'⟩, M' + -s, by linarith [hs3.2],
      by rw [h8, h11]⟩
  have hgA := gen_of_abs (h.vel hQ).1 (h.vel hQ).2 hg
  have hg' : b.rev.vel.re ≠ 0 ∧ b.rev.vel.im ≠ 0 := ⟨neg_ne_zero.2 hg.1, neg_ne_zero.2 hg.2⟩
  have e1 := h.uniq hQ hL hb.1 hg h9
  have e2 := h12.uniq hQ hL hb'.1 hg' h'
  have e3 : D.Eqv (D.unf b.vel (C s)) (D.unf b.vel (C s)).rev :=
    Or.inl (sameFam_of_reversal h9.mem h12.mem rfl)
  exact (e1.trans hgA.1 hgA.2 e3).trans hgA.1 hgA.2 e2

lemma isOpen_sub (k : Fin 3) : IsOpen {z : ℂ | D.Sub k z.re z.im} := by
  have h : ∀ a b c d : ℝ, IsOpen {z : ℂ | (a < z.re ∧ z.re < b) ∧ c < z.im ∧ z.im < d} :=
    fun a b c d => (isOpen_Ioo (a := a) (b := b)).reProdIm (isOpen_Ioo (a := c) (b := d))
  match k with
  | 0 =>
    have e : {z : ℂ | D.Sub 0 z.re z.im} =
        {z : ℂ | (0 < z.re ∧ z.re < D.a₀) ∧ 0 < z.im ∧ z.im < D.b₀} := by
      refine Set.ext fun z => ⟨?_, fun hz => Or.inl ⟨rfl, hz⟩⟩
      rintro (h | h | h)
      exacts [h.2, absurd h.1 (by decide), absurd h.1 (by decide)]
    rw [e]; exact h _ _ _ _
  | 1 =>
    have e : {z : ℂ | D.Sub 1 z.re z.im} =
        {z : ℂ | (D.a₀ < z.re ∧ z.re < D.a₀ + D.a₁) ∧ 0 < z.im ∧ z.im < D.b₀} := by
      refine Set.ext fun z => ⟨?_, fun hz => Or.inr (Or.inl ⟨rfl, hz⟩)⟩
      rintro (h | h | h)
      exacts [absurd h.1 (by decide), h.2, absurd h.1 (by decide)]
    rw [e]; exact h _ _ _ _
  | 2 =>
    have e : {z : ℂ | D.Sub 2 z.re z.im} =
        {z : ℂ | (0 < z.re ∧ z.re < D.a₀) ∧ D.b₀ < z.im ∧ z.im < D.b₀ + D.b₁} := by
      refine Set.ext fun z => ⟨?_, fun hz => Or.inr (Or.inr ⟨rfl, hz⟩)⟩
      rintro (h | h | h)
      exacts [absurd h.1 (by decide), absurd h.1 (by decide), h.2]
    rw [e]; exact h _ _ _ _

/-- nearby parallel periodic billiard trajectories have lifts in one family -/
lemma over_near (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented) {q₀ w : ℂ}
    (hq₀ : q₀ ∈ D.tab.carrier) (hg : w.re ≠ 0 ∧ w.im ≠ 0) :
    ∃ ρ > 0, ∀ q q', dist q q₀ < ρ → dist q' q₀ < ρ →
      (∀ y ∈ segment ℝ q q', (⟨(), y, w⟩ : State Unit) ∈ D.tab.billiard.periodicStates) →
      ∃ A A', D.Over ⟨(), q, w⟩ A ∧ D.Over ⟨(), q', w⟩ A' ∧ D.surf.SameFam A A' := by
  have hW := hQ.billiard_wellFormed
  have hR := Table.billiard_regular hQ hL
  obtain ⟨ρ₀, h1, h2⟩ := Metric.isOpen_iff.1 hQ.isOpen q₀ hq₀
  obtain ⟨k, hk⟩ := ev_sub (b := ⟨(), q₀, w⟩) hq₀ hg
  have hn : 0 < ρ₀ / (2 * (‖w‖ + 1)) := by positivity
  obtain ⟨s, hs, hs1⟩ := (hk.and (ev_of_lt hn)).exists
  obtain ⟨ρ₁, h3, h4⟩ := Metric.isOpen_iff.1 (isOpen_sub (D := D) k) (q₀ + s • w) hs
  have hsw : ∀ t, 0 ≤ t → t ≤ s → ‖t • w‖ < ρ₀ / 2 := fun t ht ht' => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    have h5 := (lt_div_iff₀ (by positivity)).1 hs1.2
    have h6 := mul_le_mul_of_nonneg_right ht' (norm_nonneg w)
    nlinarith [hs1.1, norm_nonneg w]
  -- the points over the ball
  have key : ∀ q, dist q q₀ < min (ρ₀ / 2) ρ₁ →
      (⟨(), q, w⟩ : State Unit) ∈ D.tab.billiard.periodicStates →
      D.Over ⟨(), q, w⟩ (D.unf w ⟨(), q + s • w, w⟩) ∧
        D.Sub k (q + s • w).re (q + s • w).im := fun q hq hper => by
    have hq1 := hq.trans_le (min_le_left _ _)
    have hq2 := hq.trans_le (min_le_right _ _)
    obtain ⟨C, hC, h0, M, hM⟩ := exists_curve hW hR hper
    have hin : ∀ t, 0 ≤ t → t ≤ s → q + t • w ∈ D.tab.carrier := fun t ht ht' => h2 (by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖q + t • w - q₀‖ = ‖(q - q₀) + t • w‖ := by congr 1; ring
        _ ≤ ‖q - q₀‖ + ‖t • w‖ := norm_add_le _ _
        _ < ρ₀ := by rw [← dist_eq_norm]; linarith [hsw t ht ht'])
    have hv0 : (⟨(), q, w⟩ : State Unit).vel ≠ 0 := fun h => hg.1 (by
      have h : w = 0 := h
      rw [h]; rfl)
    have hlt : s < D.tab.billiard.hitTime ⟨(), q, w⟩ := by
      refine lt_of_le_of_ne (le_hitTime hW _ hv0 fun t ht ht' => hin t ht.le ht') fun h => ?_
      have h5 := hitPoint_not_mem hW (⟨(), q, w⟩ : State Unit) hv0
      rw [hitPoint_eq, ← h] at h5
      exact h5 (hin s hs1.1.le le_rfl)
    have h5 := (hC.leg hW le_rfl).2.1 s hs1.1 (by rw [h0]; exact hlt)
    rw [zero_add, h0] at h5
    have h6 : C s = ⟨(), q + s • w, w⟩ := h5.1
    have h7 : D.Sub k (q + s • w).re (q + s • w).im := h4 (by
      rw [Metric.mem_ball, dist_add_right]; exact hq2)
    have h8 := over_unf hQ hL hC hM hs1.1.le (k := k) (by rw [h6]; exact h7)
      (by rw [h6]; exact hin s hs1.1.le le_rfl) (v := w) hg.1 hg.2 hper.2.2.1
      (by rw [h0]) (by rw [h0])
    rw [h0, h6] at h8
    exact ⟨h8, h7⟩
  refine ⟨min (ρ₀ / 2) ρ₁, lt_min (by linarith) h3, fun q q' hq hq' hseg => ?_⟩
  have h5 := key q hq (hseg q (left_mem_segment ℝ _ _))
  have h6 := key q' hq' (hseg q' (right_mem_segment ℝ _ _))
  refine ⟨_, _, h5.1, h6.1, sameFam_of_transverse h5.1.mem h6.1.mem ?_⟩
  -- the lifts are affine over one quarter
  have hu : ∀ z : ℂ, D.Sub k z.re z.im → D.unf w ⟨(), z, w⟩ =
      D.ct w k (sg w.re * (z.re - D.c₁ k)) (sg w.im * (z.im - D.c₂ k)) := fun z hz =>
    (unf_of_sub (v := w) (μ₁ := w.re) (μ₂ := w.im) hz).1
  have hu5 := hu _ h5.2
  have hu6 := hu _ h6.2
  have hseg' : ∀ y ∈ segment ℝ (D.unf w ⟨(), q + s • w, w⟩).pos
      (D.unf w ⟨(), q' + s • w, w⟩).pos,
      (⟨(D.unf w ⟨(), q + s • w, w⟩).piece, y, (D.unf w ⟨(), q + s • w, w⟩).vel⟩ :
        State (Fin 3)) ∈ D.surf.periodicStates := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have hy : a • q + b • q' ∈ segment ℝ q q' := ⟨a, b, ha, hb, hab, rfl⟩
    have h7 := key _ (by
      have h8 : a • q + b • q' ∈ Metric.ball q₀ (min (ρ₀ / 2) ρ₁) :=
        (convex_ball q₀ _).segment_subset hq hq' hy
      exact h8) (hseg _ hy)
    have h8 := h7.1.mem
    convert h8 using 1
    rw [hu _ h7.2, hu5, hu6]
    obtain rfl : a = 1 - b := by linarith
    refine State.ext rfl (Complex.ext ?_ ?_) rfl
    · simp only [ct, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
    · simp only [ct, Complex.add_im, Complex.smul_im, smul_eq_mul]; ring
  refine ⟨by rw [hu5, hu6]; rfl, rfl, fun y hy => (hseg' y hy).1, hseg'⟩

/-- the direction of a billiard family off the axes stays off the axes -/
lemma billiard_gen (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented)
    {a b : D.tab.billiard.periodicStates} (h : Relation.EqvGen D.tab.billiard.FamilyStep a b) :
    |b.1.vel.re| = |a.1.vel.re| ∧ |b.1.vel.im| = |a.1.vel.im| := by
  have hW := hQ.billiard_wellFormed
  induction h with
  | rel a b h =>
    rcases h with h | h | h
    · obtain ⟨C, hC, h0, M, hM⟩ := exists_curve hW (Table.billiard_regular hQ hL) a.2
      rw [← h0] at h
      obtain ⟨t, ht, h1⟩ := hC.of_sameTrajectory hW h
      rw [h1, ← h0]
      exact abs_vel hQ hC ht.le
    · rw [h.2.1]; exact ⟨rfl, rfl⟩
    · have h : b.1 = _ := h
      rw [h]; exact ⟨abs_neg _, abs_neg _⟩
  | refl a => exact ⟨rfl, rfl⟩
  | symm a b _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans a b c _ _ ih1 ih2 => exact ⟨ih2.1.trans ih1.1, ih2.2.trans ih1.2⟩

/-- **two lifts of one billiard family differ by a sign change** -/
theorem lift_unique (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented)
    {a b : D.tab.billiard.periodicStates} (h : Relation.EqvGen D.tab.billiard.FamilyStep a b) :
    a.1.vel.re ≠ 0 ∧ a.1.vel.im ≠ 0 → ∀ A A', D.Over a.1 A → D.Over b.1 A' → D.Eqv A A' := by
  have hW := hQ.billiard_wellFormed
  induction h with
  | rel a b h =>
    intro hg A A' hA hA'
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    dsimp only at hg hA hA'
    have hgA := gen_of_abs (hA.vel hQ).1 (hA.vel hQ).2 hg
    rcases h with h | h | h
    · obtain ⟨C, hC, h0, M, hM⟩ := exists_curve hW (Table.billiard_regular hQ hL) ha
      subst h0
      obtain ⟨t, ht, h1⟩ := hC.of_sameTrajectory hW h
      dsimp only at h1
      subst h1
      exact hA.uniq hQ hL ha.1 hg (hA'.of_later hQ hC hM ht.le)
    · obtain ⟨-, h2, h3, h4⟩ := h
      dsimp only at h2 h3 h4
      have ea : a = ⟨(), a.pos, a.vel⟩ := rfl
      have eb : b = ⟨(), b.pos, a.vel⟩ := State.ext rfl rfl h2
      rw [ea] at hA
      rw [eb] at hA'
      refine (convex_segment a.pos b.pos).isPreconnected.induction₂'
        (fun q q' => ∀ A A', D.Over ⟨(), q, a.vel⟩ A → D.Over ⟨(), q', a.vel⟩ A' → D.Eqv A A')
        (fun q hq => ?_) (fun q₁ q₂ q₃ _ h6 _ h7 h8 A A' hA hA' => ?_)
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) A A' hA hA'
      · obtain ⟨ρ, hρ, h5⟩ := over_near hQ hL (h3 hq) hg
        have hρ' : ∀ᶠ y in 𝓝[segment ℝ a.pos b.pos] q, dist y q < ρ :=
          nhdsWithin_le_nhds (Metric.ball_mem_nhds q hρ)
        filter_upwards [hρ', self_mem_nhdsWithin] with y hy1 hy2
        have hy := And.intro hy1 hy2
        have hseg : ∀ z ∈ segment ℝ q y, (⟨(), z, a.vel⟩ : State Unit) ∈
            D.tab.billiard.periodicStates := fun z hz =>
          h4 z ((convex_segment a.pos b.pos).segment_subset hq hy.2 hz)
        obtain ⟨B, B', h6, h7, h8⟩ := h5 q y (by rwa [dist_self]) hy.1 hseg
        have p1 := hseg q (left_mem_segment ℝ _ _)
        have p2 := hseg y (right_mem_segment ℝ _ _)
        constructor
        · intro A A' hA hA'
          have g := gen_of_abs (hA.vel hQ).1 (hA.vel hQ).2 hg
          exact ((hA.uniq hQ hL p1.1 hg h6).trans g.1 g.2 (Or.inl h8)).trans g.1 g.2
            (h7.uniq hQ hL p2.1 hg hA')
        · intro A A' hA hA'
          have g := gen_of_abs (hA.vel hQ).1 (hA.vel hQ).2 hg
          exact ((hA.uniq hQ hL p2.1 hg h7).trans g.1 g.2 (Or.inl h8.symm)).trans g.1 g.2
            (h6.uniq hQ hL p1.1 hg hA')
      · obtain ⟨B, hB⟩ := exists_over hQ hL (h4 q₂ h6) hg
        have g := gen_of_abs (hA.vel hQ).1 (hA.vel hQ).2 hg
        exact (h7 A B hA hB).trans g.1 g.2 (h8 B A' hB hA')
    · have h : b = a.rev := h
      subst h
      exact hA.rev hQ hL ha hb hg hA'
  | refl a =>
    exact fun hg A A' hA hA' => hA.uniq hQ hL a.2.1 hg hA'
  | symm a b h ih =>
    intro hg A A' hA hA'
    have hg' := billiard_gen hQ hL h
    have hgb := gen_of_abs hg'.1.symm hg'.2.symm hg
    have g := gen_of_abs (hA'.vel hQ).1 (hA'.vel hQ).2 hgb
    exact (ih hgb A' A hA' hA).symm g.1 g.2
  | trans a b c h1 h2 ih1 ih2 =>
    intro hg A A' hA hA'
    have hg' := billiard_gen hQ hL h1
    have hgb := gen_of_abs hg'.1 hg'.2 hg
    obtain ⟨B, hB⟩ := exists_over hQ hL b.2 hgb
    have g := gen_of_abs (hA.vel hQ).1 (hA.vel hQ).2 hg
    exact (ih1 hg A B hA hB).trans g.1 g.2 (ih2 hgb B A' hB hA')

end Dims
end PolySystem
end RationalBilliards
