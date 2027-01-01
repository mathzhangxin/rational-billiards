/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.Folding
import RationalBilliards.Sec15_LShape.HalfTurn

/-!
# Lifts of the periodic billiard families to the surface

Lemma 15.2 (tex 5664–5688), first equality, for the table `D.tab` and the surface `X = D.surf`
with only its zero marked: the relation between the families.

* `flip`: the four sign changes of the surface; `flip_sameFam`;
* `lift_unique`: two lifts of one billiard family off the axes differ by a sign change.
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem

/-! ### Points of a periodic curve -/

section General

variable {ι : Type*} {S : PolySystem ι} {c : ℝ → State ι}

lemma IsCurve.straight_of_mem (hR : S.Regular) (h : S.IsCurve c) {t : ℝ}
    (ht : 0 < t) (hm : (c t).pos ∈ S.piece (c t).piece) : S.Straight c t := by
  rcases h.loc t ht with h1 | ⟨ε, h0, b, e, h2, h3, h4, -⟩
  · exact h1
  · rw [h4] at hm
    exact absurd hm (hR.out b e h2 h3)

lemma IsPer.shift {L t₀ : ℝ} (hL : IsPer c L) (ht₀ : 0 ≤ t₀) : IsPer (fun t => c (t₀ + t)) L :=
  ⟨hL.1, fun t ht => by dsimp only; rw [← add_assoc, hL.2 _ (by linarith)]⟩

lemma IsCurve.mem (hW : S.WellFormed) (h : S.IsCurve c) {L : ℝ} (hL : IsPer c L) {t : ℝ}
    (ht : 0 ≤ t) (hm : S.Pt (c t)) : c t ∈ S.periodicStates := by
  have h1 := (h.shift ht).isPeriodic hW (hL.shift ht)
  rw [add_zero] at h1
  exact ⟨hm.1, hm.2, h.vel t ht, h1⟩

lemma IsCurve.sameFam (hW : S.WellFormed) (hR : S.Regular) (h : S.IsCurve c) {L : ℝ}
    (hL : IsPer c L) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hm : S.Pt (c t))
    (hm' : S.Pt (c t')) : S.SameFam (c t) (c t') := by
  have hL0 := hL.1
  refine sameFam_of_sameTrajectory (h.mem hW hL ht hm) (h.mem hW hL ht' hm') ?_
  obtain ⟨q, hq⟩ := exists_nat_gt (t / L)
  have h1 : t < q * L := (div_lt_iff₀ hL0).1 hq
  have h2 := (h.shift ht).sameTrajectory hW (hL.shift ht) (t := t' + q * L - t) (by linarith)
    ((h.shift ht).straight_of_mem hR (by linarith) (by
      have e : t + (t' + q * L - t + L) = t' + q * L + L := by ring
      show (c (t + (t' + q * L - t + L))).pos ∈ S.piece (c (t + (t' + q * L - t + L))).piece
      rw [e, hL.2 _ (by positivity), hL.nat q ht']
      exact hm'.1))
  rwa [add_zero, add_sub_cancel, hL.nat q ht'] at h2

lemma SameFam.elim_eqvGen {P : State ι → State ι → Prop} {A B : State ι} (h : S.SameFam A B)
    (H : ∀ a b : S.periodicStates, Relation.EqvGen S.FamilyStep a b → P a.1 b.1) : P A B := by
  obtain ⟨hA, hB, h⟩ := h
  exact H _ _ h

end General

namespace Dims

variable {D : Dims}

/-- (D) an interior state off the centre lines of its rectangle -/
def Good (D : Dims) (A : State (Fin 3)) : Prop :=
  ∃ y₁ y₂, A = D.ct A.vel A.piece y₁ y₂ ∧ |y₁| < D.wd A.piece ∧ |y₂| < D.hg A.piece ∧
    y₁ ≠ 0 ∧ y₂ ≠ 0

lemma e_pm (k : Fin 3) : (e₁ k = 1 ∨ e₁ k = -1) ∧ (e₂ k = 1 ∨ e₂ k = -1) := by
  fin_cases k <;> simp [e₁, e₂]

lemma fo_sub {α β : ℝ} {k : Fin 3} {y₁ y₂ : ℝ} (h1 : |y₁| < D.wd k) (h2 : |y₂| < D.hg k)
    (h3 : y₁ ≠ 0) (h4 : y₂ ≠ 0) :
    D.Sub k (D.fo α β k y₁ y₂).pos.re (D.fo α β k y₁ y₂).pos.im := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  have p1 := abs_pos.2 h3
  have p2 := abs_pos.2 h4
  fin_cases k
  · have h1 : |y₁| < D.a₀ := h1
    have h2 : |y₂| < D.b₀ := h2
    refine Or.inl ⟨rfl, ?_⟩
    show (0 < 0 + 1 * |y₁| ∧ 0 + 1 * |y₁| < _) ∧ 0 < 0 + 1 * |y₂| ∧ 0 + 1 * |y₂| < _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have h1 : |y₁| < D.a₁ := h1
    have h2 : |y₂| < D.b₀ := h2
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    show (D.a₀ < D.a₀ + D.a₁ + -1 * |y₁| ∧ D.a₀ + D.a₁ + -1 * |y₁| < _) ∧
      0 < 0 + 1 * |y₂| ∧ 0 + 1 * |y₂| < _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have h1 : |y₁| < D.a₀ := h1
    have h2 : |y₂| < D.b₁ := h2
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    show (0 < 0 + 1 * |y₁| ∧ 0 + 1 * |y₁| < _) ∧ D.b₀ < D.b₀ + D.b₁ + -1 * |y₂| ∧
      D.b₀ + D.b₁ + -1 * |y₂| < _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- folding and lifting back -/
lemma unf_fo {v : ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {k : Fin 3} {y₁ y₂ : ℝ} (h1 : |y₁| < D.wd k) (h2 : |y₂| < D.hg k) (h3 : y₁ ≠ 0)
    (h4 : y₂ ≠ 0) : D.unf v (D.fo α β k y₁ y₂) = D.ct v k y₁ y₂ := by
  have h5 := (unf_of_sub (v := v) (μ₁ := (D.fo α β k y₁ y₂).vel.re)
    (μ₂ := (D.fo α β k y₁ y₂).vel.im) (fo_sub (α := α) (β := β) h1 h2 h3 h4)).1
  have gen : ∀ {ε y a c : ℝ}, (ε = 1 ∨ ε = -1) → 0 < a →
      sg (ε * sg y * a) * (c + ε * |y| - c) = y := fun {ε y a c} hε ha => by
    have e3 := sg_mul y
    rcases hε with rfl | rfl <;> rcases sg_pm y with h' | h' <;> rw [h'] at e3 ⊢
    · rw [sg_of_pos (by linarith)]; linarith
    · rw [sg_of_neg (by linarith)]; linarith
    · rw [sg_of_neg (by linarith)]; linarith
    · rw [sg_of_pos (by linarith)]; linarith
  have h6 : D.unf v (D.fo α β k y₁ y₂) = _ := h5
  rw [h6]
  show D.ct v k (sg (e₁ k * sg y₁ * α) * (D.c₁ k + e₁ k * |y₁| - D.c₁ k))
    (sg (e₂ k * sg y₂ * β) * (D.c₂ k + e₂ k * |y₂| - D.c₂ k)) = _
  rw [gen (e_pm k).1 hα, gen (e_pm k).2 hβ]

/-- the lift of a state over an open quarter is good -/
lemma good_unf {v : ℂ} {b : State Unit} {k : Fin 3} (h : D.Sub k b.pos.re b.pos.im) :
    D.Good (D.unf v b) ∧ (D.unf v b).vel = v ∧ (D.unf v b).piece = k := by
  have h1 := (unf_of_sub (v := v) (μ₁ := b.vel.re) (μ₂ := b.vel.im) h).1
  have h1 : D.unf v b = D.ct v k (sg b.vel.re * (b.pos.re - D.c₁ k))
    (sg b.vel.im * (b.pos.im - D.c₂ k)) := h1
  have h2 := h.bound (sg_pm b.vel.re) (sg_pm b.vel.im)
  have h3 : b.pos.re - D.c₁ k ≠ 0 ∧ b.pos.im - D.c₂ k ≠ 0 := by
    rcases h with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
    · exact ⟨by show b.pos.re - 0 ≠ 0; linarith [h3.1], by show b.pos.im - 0 ≠ 0; linarith [h4.1]⟩
    · exact ⟨by show b.pos.re - (D.a₀ + D.a₁) ≠ 0; linarith [h3.2],
        by show b.pos.im - 0 ≠ 0; linarith [h4.1]⟩
    · exact ⟨by show b.pos.re - 0 ≠ 0; linarith [h3.1],
        by show b.pos.im - (D.b₀ + D.b₁) ≠ 0; linarith [h4.2]⟩
  have hs : ∀ x : ℝ, sg x ≠ 0 := fun x => by rcases sg_pm x with h | h <;> rw [h] <;> norm_num
  rw [h1]
  exact ⟨⟨_, _, rfl, h2.1, h2.2, mul_ne_zero (hs _) h3.1, mul_ne_zero (hs _) h3.2⟩, rfl, rfl⟩

/-- the folded state of a good state -/
lemma Good.fold {A : State (Fin 3)} (h : D.Good A) :
    D.Sub A.piece (D.fold A).pos.re (D.fold A).pos.im ∧ (D.fold A).pos ∈ D.tab.carrier ∧
      |(D.fold A).vel.re| = |A.vel.re| ∧ |(D.fold A).vel.im| = |A.vel.im| := by
  obtain ⟨y₁, y₂, h1, h2, h3, h4, h5⟩ := h
  have h6 : D.fold A = D.fo |A.vel.re| |A.vel.im| A.piece y₁ y₂ := by
    conv_lhs => rw [h1]
    exact D.fold_ct _ _ _ _
  have hab : ∀ {ε y a : ℝ}, (ε = 1 ∨ ε = -1) → |ε * sg y * (|a|)| = |a| := fun {ε y a} hε => by
    rw [abs_mul, abs_mul, abs_abs]
    rcases hε with rfl | rfl <;> rcases sg_pm y with h' | h' <;> rw [h'] <;> simp
  rw [h6]
  exact ⟨fo_sub h2 h3 h4 h5, D.fo_mem h2 h3 h4 h5, hab (e_pm _).1, hab (e_pm _).2⟩

/-! ### The sign changes of the surface -/

/-- (D) the sign change `(ς₁, ς₂)` of the surface, about the centres of the rectangles -/
noncomputable def flip (D : Dims) (ς₁ ς₂ : ℝ) (A : State (Fin 3)) : State (Fin 3) :=
  ⟨A.piece, ⟨D.wd A.piece / 2 + ς₁ * (A.pos.re - D.wd A.piece / 2),
    D.hg A.piece / 2 + ς₂ * (A.pos.im - D.hg A.piece / 2)⟩, ⟨ς₁ * A.vel.re, ς₂ * A.vel.im⟩⟩

lemma sg_smul {ς x : ℝ} (h : ς = 1 ∨ ς = -1) (hx : x ≠ 0) : sg (ς * x) = ς * sg x := by
  rcases h with rfl | rfl
  · rw [one_mul, one_mul]
  · rcases lt_or_gt_of_ne hx with h | h
    · rw [sg_of_neg h, sg_of_pos (by linarith)]; ring
    · rw [sg_of_pos h, sg_of_neg (by linarith)]; ring

variable {ς₁ ς₂ : ℝ} (hς₁ : ς₁ = 1 ∨ ς₁ = -1) (hς₂ : ς₂ = 1 ∨ ς₂ = -1)

include hς₁ hς₂ in
lemma flip_ct {v : ℂ} (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) (k : Fin 3) (y₁ y₂ : ℝ) :
    D.flip ς₁ ς₂ (D.ct v k y₁ y₂) = D.ct ⟨ς₁ * v.re, ς₂ * v.im⟩ k y₁ y₂ := by
  refine State.ext rfl (Complex.ext ?_ ?_) rfl
  · show D.wd k / 2 + ς₁ * ((D.wd k + sg v.re * y₁) / 2 - D.wd k / 2) =
      (D.wd k + sg (ς₁ * v.re) * y₁) / 2
    rw [sg_smul hς₁ hv₁]; ring
  · show D.hg k / 2 + ς₂ * ((D.hg k + sg v.im * y₂) / 2 - D.hg k / 2) =
      (D.hg k + sg (ς₂ * v.im) * y₂) / 2
    rw [sg_smul hς₂ hv₂]; ring

lemma flip_flip (a b a' b' : ℝ) (A : State (Fin 3)) :
    D.flip a b (D.flip a' b' A) = D.flip (a * a') (b * b') A := by
  refine State.ext rfl (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · show D.wd A.piece / 2 + a * (D.wd A.piece / 2 + a' * (A.pos.re - D.wd A.piece / 2) -
      D.wd A.piece / 2) = D.wd A.piece / 2 + a * a' * (A.pos.re - D.wd A.piece / 2)
    ring
  · show D.hg A.piece / 2 + b * (D.hg A.piece / 2 + b' * (A.pos.im - D.hg A.piece / 2) -
      D.hg A.piece / 2) = D.hg A.piece / 2 + b * b' * (A.pos.im - D.hg A.piece / 2)
    ring
  · show a * (a' * A.vel.re) = a * a' * A.vel.re; ring
  · show b * (b' * A.vel.im) = b * b' * A.vel.im; ring

lemma flip_one (A : State (Fin 3)) : D.flip 1 1 A = A := by
  refine State.ext rfl (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · show D.wd A.piece / 2 + 1 * (A.pos.re - D.wd A.piece / 2) = _; ring
  · show D.hg A.piece / 2 + 1 * (A.pos.im - D.hg A.piece / 2) = _; ring
  · exact one_mul _
  · exact one_mul _

lemma flip_neg (A : State (Fin 3)) : D.flip (-1) (-1) A = (D.half A).rev := by
  refine State.ext rfl (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · show D.wd A.piece / 2 + -1 * (A.pos.re - D.wd A.piece / 2) = D.wd A.piece - A.pos.re; ring
  · show D.hg A.piece / 2 + -1 * (A.pos.im - D.hg A.piece / 2) = D.hg A.piece - A.pos.im; ring
  · exact neg_one_mul _
  · exact neg_one_mul _

lemma flip_rev (a b : ℝ) (A : State (Fin 3)) : D.flip a b A.rev = (D.flip a b A).rev := by
  refine State.ext rfl rfl (Complex.ext ?_ ?_)
  · exact mul_neg _ _
  · exact mul_neg _ _

include hς₁ hς₂ in
/-- a sign change maps trajectories off the axes to trajectories -/
lemma flip_isCurve {c : ℝ → State (Fin 3)} (h : D.surf.IsCurve c) (hv₁ : (c 0).vel.re ≠ 0)
    (hv₂ : (c 0).vel.im ≠ 0) : D.surf.IsCurve fun t => D.flip ς₁ ς₂ (c t) := by
  have hS := D.isTranslationSurface
  obtain ⟨v, hv⟩ : ∃ v, v = (c 0).vel := ⟨_, rfl⟩
  rw [← hv] at hv₁ hv₂
  have a1 : |ς₁ * v.re| = |v.re| := by
    rcases hς₁ with rfl | rfl <;> simp
  have a2 : |ς₂ * v.im| = |v.im| := by
    rcases hς₂ with rfl | rfl <;> simp
  have hvt : ∀ t, 0 ≤ t → (c t).vel = v := fun t ht => (h.vel_eq hS ht).trans hv.symm
  have hpt : ∀ A : State (Fin 3), A.vel = v → D.surf.Pt A → D.surf.Pt (D.flip ς₁ ς₂ A) :=
    fun A hA hm => by
      obtain ⟨y₁, y₂, h1⟩ := D.exists_ct A
      rw [hA] at h1
      rw [h1] at hm ⊢
      rw [flip_ct hς₁ hς₂ hv₁ hv₂]
      exact (D.pt_ct _ _ _ _).2 ((D.pt_ct _ _ _ _).1 hm)
  refine ⟨fun t ht => ?_, ?_, fun t ht => ?_⟩
  · show ‖(⟨ς₁ * (c t).vel.re, ς₂ * (c t).vel.im⟩ : ℂ)‖ = 1
    have h1 := h.vel t ht
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at h1 ⊢
    rw [← h1]
    show ς₁ * (c t).vel.re * (ς₁ * (c t).vel.re) + ς₂ * (c t).vel.im * (ς₂ * (c t).vel.im) = _
    rcases hς₁ with rfl | rfl <;> rcases hς₂ with rfl | rfl <;> ring
  · obtain ⟨ε, h1, h2⟩ := h.start
    refine ⟨ε, h1, fun s hs hs' => ?_⟩
    have h3 := h2 s hs hs'
    refine ⟨?_, hpt _ (hvt _ hs.le) h3.2⟩
    rw [h3.1]
    obtain ⟨y₁, y₂, h4⟩ := D.exists_ct (c 0)
    rw [← hv] at h4
    rw [h4, ct_fwd, flip_ct hς₁ hς₂ hv₁ hv₂, flip_ct hς₁ hς₂ hv₁ hv₂, ct_fwd]
    dsimp only
    rw [a1, a2]
  · have key : ∀ {k k' : Fin 3} {y₁ y₂ z₁ z₂ : ℝ}, D.Near v c t k k' y₁ y₂ z₁ z₂ →
        c t = D.ct v k' z₁ z₂ →
        ((k' = k ∧ z₁ = y₁ ∧ z₂ = y₂ ∧ |y₁| < D.wd k ∧ |y₂| < D.hg k) ∨
        (k' = r k ∧ y₁ = D.wd k ∧ z₁ = -D.wd (r k) ∧ z₂ = y₂ ∧ |y₂| < D.hg k) ∨
        (k' = u k ∧ y₂ = D.hg k ∧ z₂ = -D.hg (u k) ∧ z₁ = y₁ ∧ |y₁| < D.wd k)) →
        D.surf.Straight (fun t => D.flip ς₁ ς₂ (c t)) t ∨
          D.surf.Turns (fun t => D.flip ς₁ ς₂ (c t)) t := by
      intro k k' y₁ y₂ z₁ z₂ hN h0 hc
      obtain ⟨ε, h1, h2, h3⟩ := hN.ex
      refine surf_loc (v := ⟨ς₁ * v.re, ς₂ * v.im⟩) (k := k) (k' := k') (y₁ := y₁) (y₂ := y₂)
        (z₁ := z₁) (z₂ := z₂) ?_ ?_ (by rw [h0, flip_ct hς₁ hς₂ hv₁ hv₂]) hc
      · filter_upwards [ev_of_lt h1] with s hs
        have h4 := h2 s hs.1 hs.2
        rw [h4.1, flip_ct hς₁ hς₂ hv₁ hv₂, a1, a2]
        exact ⟨rfl, (D.pt_ct _ _ _ _).2 h4.2⟩
      · filter_upwards [ev_of_lt h1] with s hs
        have h4 := h3 s hs.1.le hs.2
        rw [h4.1, flip_ct hς₁ hς₂ hv₁ hv₂, a1, a2]
        exact ⟨rfl, (D.pt_ct _ _ _ _).2 (h4.2 hs.1)⟩
    rcases near_cases h hv.symm hv₁ hv₂ ht with ⟨k, y₁, y₂, h1, h2, h3, h4⟩ |
      ⟨k, y₂, h1, h2, h4⟩ | ⟨k, y₁, h1, h2, h4⟩
    · exact key h4 h1 (Or.inl ⟨rfl, rfl, rfl, h2, h3⟩)
    · exact key h4 h1 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, h2⟩))
    · exact key h4 h1 (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, h2⟩))

include hς₁ hς₂ in
lemma flip_mem {A : State (Fin 3)} (hA : A ∈ D.surf.periodicStates) (hv₁ : A.vel.re ≠ 0)
    (hv₂ : A.vel.im ≠ 0) : D.flip ς₁ ς₂ A ∈ D.surf.periodicStates ∧
      D.surf.primLength (D.flip ς₁ ς₂ A) = D.surf.primLength A := by
  have hS := D.isTranslationSurface
  obtain ⟨c, h1, rfl, L, hL⟩ := exists_curve hS.wellFormed hS.regular hA
  have h2 := flip_isCurve hς₁ hς₂ h1 hv₁ hv₂
  have h3 : ∀ {L}, IsPer c L → IsPer (fun t => D.flip ς₁ ς₂ (c t)) L := fun {L} hL =>
    ⟨hL.1, fun t ht => by dsimp only; rw [hL.2 t ht]⟩
  have h4 : ∀ {L}, IsPer (fun t => D.flip ς₁ ς₂ (c t)) L → IsPer c L := fun {L} hL =>
    ⟨hL.1, fun t ht => by
      have h5 := congrArg (D.flip ς₁ ς₂) (hL.2 t ht)
      dsimp only at h5
      rw [flip_flip, flip_flip] at h5
      have e1 : ς₁ * ς₁ = 1 := by rcases hς₁ with rfl | rfl <;> norm_num
      have e2 : ς₂ * ς₂ = 1 := by rcases hς₂ with rfl | rfl <;> norm_num
      rwa [e1, e2, flip_one, flip_one] at h5⟩
  constructor
  · refine h2.mem hS.wellFormed (h3 hL) le_rfl ?_
    obtain ⟨y₁, y₂, h5⟩ := D.exists_ct (c 0)
    have h6 : D.surf.Pt (c 0) := ⟨hA.1, hA.2.1⟩
    rw [h5] at h6 ⊢
    rw [flip_ct hς₁ hς₂ hv₁ hv₂]
    exact (D.pt_ct _ _ _ _).2 ((D.pt_ct _ _ _ _).1 h6)
  · have h5 := h2.isLeast hS.wellFormed (h3 hL)
    have h6 := h1.isLeast hS.wellFormed hL
    exact le_antisymm (h5.2 (h3 h6.1)) (h6.2 (h4 h5.1))

lemma vel_of_sameFam {ι : Type*} {S : PolySystem ι} (hS : S.IsTranslationSurface) {A B : State ι}
    (h : S.SameFam A B) : B.vel = A.vel ∨ B.vel = -A.vel := by
  obtain ⟨hA, hB, h⟩ := h
  have key : ∀ {a b : S.periodicStates}, Relation.EqvGen S.FamilyStep a b →
      b.1.vel = a.1.vel ∨ b.1.vel = -a.1.vel := by
    intro a b h
    induction h with
    | rel a b h =>
      rcases h with h | h | h
      · obtain ⟨c, h1, h2, L, hL⟩ := exists_curve hS.wellFormed hS.regular a.2
        rw [← h2] at h
        obtain ⟨t, ht, h3⟩ := h1.of_sameTrajectory hS.wellFormed h
        rw [h3, h1.vel_eq hS ht.le, h2]; exact Or.inl rfl
      · exact Or.inl h.2.1
      · have h : b.1 = _ := h
        rw [h]; exact Or.inr rfl
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2 <;> rw [h2, h1]
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
  exact key h

include hς₁ hς₂ in
lemma flip_step {a b : D.surf.periodicStates} (h : D.surf.FamilyStep a b)
    (hv : a.1.vel.re ≠ 0 ∧ a.1.vel.im ≠ 0) (hv' : b.1.vel.re ≠ 0 ∧ b.1.vel.im ≠ 0) :
    D.surf.SameFam (D.flip ς₁ ς₂ a.1) (D.flip ς₁ ς₂ b.1) := by
  have hS := D.isTranslationSurface
  obtain ⟨a, ha0⟩ := a
  obtain ⟨b, hb0⟩ := b
  dsimp only at hv hv' ⊢
  have ha := (flip_mem hς₁ hς₂ ha0 hv.1 hv.2).1
  have hb := (flip_mem hς₁ hς₂ hb0 hv'.1 hv'.2).1
  rcases h with h | h | h
  · obtain ⟨c, h1, h2, L, hL⟩ := exists_curve hS.wellFormed hS.regular ha0
    subst h2
    obtain ⟨t, ht, h3⟩ := h1.of_sameTrajectory hS.wellFormed h
    dsimp only at h3
    subst h3
    exact (flip_isCurve hς₁ hς₂ h1 hv.1 hv.2).sameFam hS.wellFormed hS.regular (L := L)
      ⟨hL.1, fun t ht => congrArg _ (hL.2 t ht)⟩ (t := 0) (t' := t) le_rfl ht.le
      ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    dsimp only at h1 h2 h3 h4
    have hseg : ∀ y ∈ segment ℝ (D.flip ς₁ ς₂ a).pos (D.flip ς₁ ς₂ b).pos,
        (⟨(D.flip ς₁ ς₂ a).piece, y, (D.flip ς₁ ς₂ a).vel⟩ : State (Fin 3)) ∈
          D.surf.periodicStates := by
      rintro _ ⟨p, q, hp, hq, hpq, rfl⟩
      have h5 := h4 (p • a.pos + q • b.pos) ⟨p, q, hp, hq, hpq, rfl⟩
      have h6 := (flip_mem hς₁ hς₂ h5 hv.1 hv.2).1
      convert h6 using 1
      obtain rfl : p = 1 - q := by linarith
      refine State.ext rfl (Complex.ext ?_ ?_) rfl
      · show ((1 - q) • (D.flip ς₁ ς₂ a).pos + q • (D.flip ς₁ ς₂ b).pos).re =
          D.wd a.piece / 2 + ς₁ * (((1 - q) • a.pos + q • b.pos).re - D.wd a.piece / 2)
        simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, flip, h1]; ring
      · show ((1 - q) • (D.flip ς₁ ς₂ a).pos + q • (D.flip ς₁ ς₂ b).pos).im =
          D.hg a.piece / 2 + ς₂ * (((1 - q) • a.pos + q • b.pos).im - D.hg a.piece / 2)
        simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, flip, h1]; ring
    refine sameFam_of_transverse ha hb ⟨h1, ?_, fun y hy => (hseg y hy).1, hseg⟩
    show (⟨ς₁ * b.vel.re, ς₂ * b.vel.im⟩ : ℂ) = ⟨ς₁ * a.vel.re, ς₂ * a.vel.im⟩
    rw [h2]
  · have h : b = a.rev := h
    refine sameFam_of_reversal ha hb ?_
    rw [h, flip_rev]; rfl

include hς₁ hς₂ in
lemma flip_eqvGen {a b : D.surf.periodicStates} (h : Relation.EqvGen D.surf.FamilyStep a b) :
    a.1.vel.re ≠ 0 ∧ a.1.vel.im ≠ 0 →
      D.surf.SameFam (D.flip ς₁ ς₂ a.1) (D.flip ς₁ ς₂ b.1) := by
  have hS := D.isTranslationSurface
  have hgen : ∀ {a b : D.surf.periodicStates}, Relation.EqvGen D.surf.FamilyStep a b →
      a.1.vel.re ≠ 0 ∧ a.1.vel.im ≠ 0 → b.1.vel.re ≠ 0 ∧ b.1.vel.im ≠ 0 := fun {a b} h ha => by
    rcases vel_of_sameFam hS ⟨a.2, b.2, h⟩ with h1 | h1 <;> rw [h1]
    · exact ha
    · exact ⟨neg_ne_zero.2 ha.1, neg_ne_zero.2 ha.2⟩
  induction h with
  | rel a b h => exact fun hv => flip_step hς₁ hς₂ h hv (hgen (.rel _ _ h) hv)
  | refl a => exact fun hv => sameFam_refl (flip_mem hς₁ hς₂ a.2 hv.1 hv.2).1
  | symm a b h ih => exact fun hv => (ih (hgen (.symm _ _ h) hv)).symm
  | trans a b c h1 h2 ih1 ih2 => exact fun hv => (ih1 hv).trans (ih2 (hgen h1 hv))

include hς₁ hς₂ in
/-- a sign change maps families to families -/
lemma flip_sameFam {A B : State (Fin 3)} (h : D.surf.SameFam A B) (hv₁ : A.vel.re ≠ 0)
    (hv₂ : A.vel.im ≠ 0) : D.surf.SameFam (D.flip ς₁ ς₂ A) (D.flip ς₁ ς₂ B) := by
  exact h.elim_eqvGen (P := fun A B => A.vel.re ≠ 0 ∧ A.vel.im ≠ 0 →
    D.surf.SameFam (D.flip ς₁ ς₂ A) (D.flip ς₁ ς₂ B))
    (fun a b h => flip_eqvGen hς₁ hς₂ h) ⟨hv₁, hv₂⟩

/-- (D) equal up to a sign change of the surface -/
def Eqv (D : Dims) (A A' : State (Fin 3)) : Prop :=
  D.surf.SameFam A A' ∨ D.surf.SameFam (D.flip 1 (-1) A) A'

lemma eqv_of_flip {A : State (Fin 3)} (hA : A ∈ D.surf.periodicStates) (hv₁ : A.vel.re ≠ 0)
    (hv₂ : A.vel.im ≠ 0) {A' : State (Fin 3)} (hς₁ : ς₁ = 1 ∨ ς₁ = -1) (hς₂ : ς₂ = 1 ∨ ς₂ = -1)
    (h : D.surf.SameFam (D.flip ς₁ ς₂ A) A') : D.Eqv A A' := by
  have hS := D.isTranslationSurface
  -- the half-turn
  have hneg : ∀ {B : State (Fin 3)}, B ∈ D.surf.periodicStates → B.vel.re ≠ 0 → B.vel.im ≠ 0 →
      D.surf.SameFam B (D.flip (-1) (-1) B) := fun {B} hB h1 h2 => by
    have h3 := half_sameFam hB h1 h2
    refine h3.trans (sameFam_of_reversal h3.2.1 ?_ ?_)
    · rw [flip_neg]; exact rev_mem_periodicStates hS h3.2.1
    · rw [flip_neg]; rfl
  rcases hς₁ with rfl | rfl <;> rcases hς₂ with rfl | rfl
  · rw [flip_one] at h; exact Or.inl h
  · exact Or.inr h
  · have h1 := (flip_mem (Or.inl rfl) (Or.inr rfl) hA hv₁ hv₂).1
    have h2 := hneg h1 (by show 1 * A.vel.re ≠ 0; rwa [one_mul])
      (by show -1 * A.vel.im ≠ 0; rw [neg_one_mul]; exact neg_ne_zero.2 hv₂)
    rw [flip_flip] at h2
    norm_num at h2
    exact Or.inr (h2.trans h)
  · exact Or.inl ((hneg hA hv₁ hv₂).trans h)

lemma Eqv.symm {A A' : State (Fin 3)} (hv₁ : A.vel.re ≠ 0) (hv₂ : A.vel.im ≠ 0)
    (h : D.Eqv A A') : D.Eqv A' A := by
  rcases h with h | h
  · exact Or.inl h.symm
  · have h1 := flip_sameFam (Or.inl rfl) (Or.inr rfl) h (by show 1 * A.vel.re ≠ 0; rwa [one_mul])
      (by show -1 * A.vel.im ≠ 0; rw [neg_one_mul]; exact neg_ne_zero.2 hv₂)
    rw [flip_flip] at h1
    norm_num at h1
    rw [flip_one] at h1
    exact Or.inr h1.symm

lemma Eqv.gen {A A' : State (Fin 3)} (hv₁ : A.vel.re ≠ 0) (hv₂ : A.vel.im ≠ 0)
    (h : D.Eqv A A') : A'.vel.re ≠ 0 ∧ A'.vel.im ≠ 0 := by
  have hS := D.isTranslationSurface
  rcases h with h | h <;> rcases vel_of_sameFam hS h with h1 | h1 <;> rw [h1]
  · exact ⟨hv₁, hv₂⟩
  · exact ⟨neg_ne_zero.2 hv₁, neg_ne_zero.2 hv₂⟩
  · exact ⟨by show 1 * _ ≠ 0; rwa [one_mul],
      by show -1 * _ ≠ 0; rw [neg_one_mul]; exact neg_ne_zero.2 hv₂⟩
  · exact ⟨by show -(1 * _) ≠ 0; rw [one_mul]; exact neg_ne_zero.2 hv₁,
      by show -(-1 * _) ≠ 0; rwa [neg_one_mul, neg_neg]⟩

lemma Eqv.trans {A A' A'' : State (Fin 3)} (hv₁ : A.vel.re ≠ 0) (hv₂ : A.vel.im ≠ 0)
    (h : D.Eqv A A') (h' : D.Eqv A' A'') : D.Eqv A A'' := by
  have hg := h.gen hv₁ hv₂
  rcases h' with h' | h'
  · rcases h with h | h
    exacts [Or.inl (h.trans h'), Or.inr (h.trans h')]
  · rcases h with h | h
    · exact Or.inr ((flip_sameFam (Or.inl rfl) (Or.inr rfl) h hv₁ hv₂).trans h')
    · have h1 := flip_sameFam (Or.inl rfl) (Or.inr rfl) h
        (by show 1 * A.vel.re ≠ 0; rwa [one_mul])
        (by show -1 * A.vel.im ≠ 0; rw [neg_one_mul]; exact neg_ne_zero.2 hv₂)
      rw [flip_flip] at h1
      norm_num at h1
      rw [flip_one] at h1
      exact Or.inl (h1.trans h')

end Dims
end PolySystem
end RationalBilliards
