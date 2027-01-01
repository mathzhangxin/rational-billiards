/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Lyapunov.ExponentList

/-!
# The splitting at one point

For the multiplicative ergodic theorem [Ru79], Theorem 3.1.  `Spl`: the forward and the backward
products at one point, with opposite exponents, such that the forward slow space below a level and
the backward slow space from this level on meet only in `0`.  Then `po r`, `r < cnt χ`, are the
projections of a splitting of the space, and the vectors of the `r`-th summand have the exponent
`lv χ r` in both directions.
-/

open Set Filter Topology MeasureTheory Matrix Ruelle79
open scoped InnerProductSpace RealInnerProductSpace

namespace RationalBilliards
namespace Sat19Met

variable {k : ℕ}

/-- the exponents of the backward products -/
def bx (χ : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := fun i => -χ (Fin.rev i)

lemma mem_bx {χ : Fin (k + 1) → ℝ} {w : ℝ} : w ∈ vals (bx χ) ↔ -w ∈ vals χ := by
  rw [mem_vals, mem_vals]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨Fin.rev i, (neg_neg _).symm⟩
  · rintro ⟨i, hi⟩; exact ⟨Fin.rev i, by rw [bx, Fin.rev_rev, hi, neg_neg]⟩

/-- the forward slow space below the level `r` -/
noncomputable def FF (χ : Fin (k + 1) → ℝ) (P : ℝ → EV (k + 1) →L[ℝ] EV (k + 1)) (r : ℕ) :
    EV (k + 1) →L[ℝ] EV (k + 1) := Fl χ P (lv χ r - gap χ / 2)

/-- the backward slow space from the level `r` on -/
noncomputable def BB (χ : Fin (k + 1) → ℝ) (P' : ℝ → EV (k + 1) →L[ℝ] EV (k + 1)) (r : ℕ) :
    EV (k + 1) →L[ℝ] EV (k + 1) := Fl (bx χ) P' (-lv χ r + gap χ / 4)

/-- the projection onto the backward space along the forward space -/
noncomputable def Qo (χ : Fin (k + 1) → ℝ) (P P' : ℝ → EV (k + 1) →L[ℝ] EV (k + 1)) (r : ℕ) :
    EV (k + 1) →L[ℝ] EV (k + 1) := obl (FF χ P r) (BB χ P' r)

/-- the projection onto the `r`-th summand -/
noncomputable def po (χ : Fin (k + 1) → ℝ) (P P' : ℝ → EV (k + 1) →L[ℝ] EV (k + 1)) (r : ℕ) :
    EV (k + 1) →L[ℝ] EV (k + 1) := Qo χ P P' r - Qo χ P P' (r + 1)

/-- the data at one point -/
structure Spl (χ : Fin (k + 1) → ℝ) (A A' : ℕ → EV (k + 1) →L[ℝ] EV (k + 1))
    (b b' : ℕ → OrthonormalBasis (Fin (k + 1)) ℝ (EV (k + 1))) (σ σ' : ℕ → Fin (k + 1) → ℝ)
    (P P' : ℝ → EV (k + 1) →L[ℝ] EV (k + 1)) : Prop where
  anti : Antitone χ
  H : Reg A b σ χ
  L : LimP A b χ P
  H' : Reg A' b' σ' (bx χ)
  L' : LimP A' b' (bx χ) P'
  tr : ∀ r x, FF χ P r x = x → BB χ P' r x = x → x = 0

lemma aF_iff {χ : Fin (k + 1) → ℝ} (ha : Antitone χ) (r : ℕ) (i : Fin (k + 1)) :
    χ i ≤ lv χ r - gap χ / 2 ↔ χ i < lv χ r := by
  have := gap_pos (χ := χ)
  rcases lv_sep ha r i with h | h <;> constructor <;> intro h1 <;> linarith

lemma aB_iff {χ : Fin (k + 1) → ℝ} (ha : Antitone χ) (r : ℕ) (i : Fin (k + 1)) :
    bx χ i ≤ -lv χ r + gap χ / 4 ↔ lv χ r ≤ χ (Fin.rev i) := by
  have := gap_pos (χ := χ)
  unfold bx
  rcases lv_sep ha r (Fin.rev i) with h | h <;> constructor <;> intro h1 <;> linarith

namespace Spl

variable {χ : Fin (k + 1) → ℝ} {A A' : ℕ → EV (k + 1) →L[ℝ] EV (k + 1)}
    {b b' : ℕ → OrthonormalBasis (Fin (k + 1)) ℝ (EV (k + 1))} {σ σ' : ℕ → Fin (k + 1) → ℝ}
    {P P' : ℝ → EV (k + 1) →L[ℝ] EV (k + 1)} (S : Spl χ A A' b b' σ σ' P P')

include S

lemma FF_iff (r : ℕ) (x : EV (k + 1)) :
    FF χ P r x = x ↔ ∀ v ∈ vals χ, lv χ r ≤ v → P v x = 0 := by
  rw [FF, S.L.Fl_eq_iff]
  refine forall₂_congr fun v hv => ?_
  obtain ⟨i, rfl⟩ := mem_vals.1 hv
  rw [← not_le, aF_iff S.anti, not_lt]

lemma BB_iff (r : ℕ) (x : EV (k + 1)) :
    BB χ P' r x = x ↔ ∀ v ∈ vals χ, v < lv χ r → P' (-v) x = 0 := by
  rw [BB, S.L'.Fl_eq_iff]
  constructor
  · intro h v hv hlt
    obtain ⟨i, rfl⟩ := mem_vals.1 hv
    refine h _ (mem_bx.2 (by rwa [neg_neg])) ?_
    have := aB_iff S.anti r (Fin.rev i)
    rw [Fin.rev_rev, bx, Fin.rev_rev] at this
    exact not_le.1 fun h1 => absurd (this.1 h1) (not_le.2 hlt)
  · intro h w hw hlt
    obtain ⟨i, rfl⟩ := mem_vals.1 hw
    have h1 := h _ (mem_bx.1 hw) (by
      have := aB_iff S.anti r i
      have h2 := not_le.1 fun h1 => absurd (this.2 h1) (not_le.2 hlt)
      simpa [bx] using h2)
    rwa [neg_neg] at h1

lemma cardB (r : ℕ) : Module.finrank ℝ (LinearMap.range (BB χ P' r).toLinearMap) =
    (Finset.univ.filter fun i => lv χ r ≤ χ i).card := by
  rw [BB, S.L'.finrank_Fl]
  refine Finset.card_bij (fun i _ => Fin.rev i) (fun i hi => ?_) (fun i _ j _ h => Fin.rev_inj.1 h)
    fun i hi => ⟨Fin.rev i, ?_, Fin.rev_rev i⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (aB_iff S.anti r i).1 (Finset.mem_filter.1 hi).2⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (aB_iff S.anti r _).2 ?_⟩
    rw [Fin.rev_rev]; exact (Finset.mem_filter.1 hi).2

lemma dim (r : ℕ) : Module.finrank ℝ (LinearMap.range (FF χ P r).toLinearMap) +
    Module.finrank ℝ (LinearMap.range (BB χ P' r).toLinearMap) = k + 1 := by
  rw [S.cardB, FF, S.L.finrank_Fl]
  have h1 : (Finset.univ.filter fun i => χ i ≤ lv χ r - gap χ / 2) =
      Finset.univ.filter fun i => ¬ lv χ r ≤ χ i :=
    Finset.filter_congr fun i _ => by rw [aF_iff S.anti, not_le]
  rw [h1, add_comm, Finset.card_filter_add_card_filter_not]
  simp

lemma Q_spec (r : ℕ) (y : EV (k + 1)) : BB χ P' r (Qo χ P P' r y) = Qo χ P P' r y ∧
    FF χ P r (y - Qo χ P P' r y) = y - Qo χ P P' r y :=
  obl_spec (S.L.Fl_symm _) (S.L'.Fl_symm _) (S.L.Fl_idem _) (S.L'.Fl_idem _) (S.tr r) (S.dim r) y

lemma Q_fix (r : ℕ) (y : EV (k + 1)) : Qo χ P P' r y = y ↔ BB χ P' r y = y :=
  obl_fix (S.L.Fl_symm _) (S.L'.Fl_symm _) (S.L.Fl_idem _) (S.L'.Fl_idem _) (S.tr r) (S.dim r) y

lemma Q_ker (r : ℕ) (y : EV (k + 1)) : Qo χ P P' r y = 0 ↔ FF χ P r y = y :=
  obl_ker (S.L.Fl_symm _) (S.L'.Fl_symm _) (S.L.Fl_idem _) (S.L'.Fl_idem _) (S.tr r) (S.dim r) y

lemma F_mono {r r' : ℕ} (h : r ≤ r') {x : EV (k + 1)} (hx : FF χ P r x = x) :
    FF χ P r' x = x := by
  rw [S.FF_iff] at hx ⊢
  exact fun v hv h1 => hx v hv ((lv_mono S.anti h).trans h1)

lemma B_mono {r r' : ℕ} (h : r ≤ r') {x : EV (k + 1)} (hx : BB χ P' r' x = x) :
    BB χ P' r x = x := by
  rw [S.BB_iff] at hx ⊢
  exact fun v hv h1 => hx v hv (h1.trans_le (lv_mono S.anti h))

lemma Q_Q {r r' : ℕ} (h : r ≤ r') (y : EV (k + 1)) :
    Qo χ P P' r (Qo χ P P' r' y) = Qo χ P P' r' y ∧
    Qo χ P P' r' (Qo χ P P' r y) = Qo χ P P' r' y := by
  refine ⟨(S.Q_fix r _).2 (S.B_mono h (S.Q_spec r' y).1), ?_⟩
  have h1 := (S.Q_ker r' _).2 (S.F_mono h (S.Q_spec r y).2)
  rw [map_sub, sub_eq_zero] at h1
  exact h1.symm

lemma Q_zero (y : EV (k + 1)) : Qo χ P P' 0 y = y := by
  refine (S.Q_fix 0 y).2 ((S.BB_iff 0 y).2 fun v hv h => ?_)
  exact absurd h (not_lt.2 (le_vals S.anti hv))

lemma Q_top {r : ℕ} (h : cnt χ ≤ r) (y : EV (k + 1)) : Qo χ P P' r y = 0 := by
  refine (S.Q_ker r y).2 ((S.FF_iff r y).2 fun v hv h1 => ?_)
  rw [lv_cnt S.anti h] at h1
  linarith [vals_le S.anti hv]

lemma po_top {r : ℕ} (h : cnt χ ≤ r) : po χ P P' r = 0 := by
  ext1 y
  show Qo χ P P' r y - Qo χ P P' (r + 1) y = 0
  rw [S.Q_top h, S.Q_top (h.trans r.le_succ), sub_zero]

/-- the projections of the splitting -/
lemma po_po (r r' : ℕ) (y : EV (k + 1)) :
    po χ P P' r (po χ P P' r' y) = if r = r' then po χ P P' r y else 0 := by
  show Qo χ P P' r (Qo χ P P' r' y - Qo χ P P' (r' + 1) y) -
    Qo χ P P' (r + 1) (Qo χ P P' r' y - Qo χ P P' (r' + 1) y) = _
  rw [map_sub, map_sub]
  split_ifs with h
  · subst h
    rw [(S.Q_Q le_rfl y).1, (S.Q_Q r.le_succ y).1, (S.Q_Q r.le_succ y).2, (S.Q_Q le_rfl y).1]
    show _ = Qo χ P P' r y - Qo χ P P' (r + 1) y
    abel
  · rcases lt_or_gt_of_ne h with h | h
    · rw [(S.Q_Q h.le y).1, (S.Q_Q (h.le.trans r'.le_succ) y).1,
        (S.Q_Q (Nat.succ_le_of_lt h) y).1, (S.Q_Q ((Nat.succ_le_of_lt h).trans r'.le_succ) y).1]
      abel
    · rw [(S.Q_Q h.le y).2, (S.Q_Q (Nat.succ_le_of_lt h) y).2,
        (S.Q_Q (h.le.trans r.le_succ) y).2, (S.Q_Q ((Nat.succ_le_of_lt h).trans r.le_succ) y).2]
      abel

lemma sum_po (y : EV (k + 1)) : ∑ r ∈ Finset.range (cnt χ), po χ P P' r y = y := by
  have h1 := Finset.sum_range_sub' (fun r => Qo χ P P' r y) (cnt χ)
  rw [S.Q_zero, S.Q_top le_rfl, sub_zero] at h1
  exact h1

/-- the summands -/
lemma po_fix (r : ℕ) (x : EV (k + 1)) :
    po χ P P' r x = x ↔ BB χ P' r x = x ∧ FF χ P (r + 1) x = x := by
  constructor
  · intro h
    have h0 : x = Qo χ P P' r x - Qo χ P P' (r + 1) x := h.symm
    constructor
    · have h1 := (S.Q_spec r x).1
      have h2 := S.B_mono r.le_succ (S.Q_spec (r + 1) x).1
      conv_lhs => rw [h0]
      rw [map_sub, h1, h2, ← h0]
    · refine (S.Q_ker (r + 1) x).1 ?_
      conv_lhs => rw [h0]
      rw [map_sub, (S.Q_Q r.le_succ x).2, (S.Q_Q le_rfl x).1, sub_self]
  · rintro ⟨h1, h2⟩
    show Qo χ P P' r x - Qo χ P P' (r + 1) x = x
    rw [(S.Q_fix r x).2 h1, (S.Q_ker (r + 1) x).2 h2, sub_zero]

lemma mem_po (r : ℕ) (x : EV (k + 1)) :
    x ∈ LinearMap.range (po χ P P' r).toLinearMap ↔ po χ P P' r x = x :=
  ⟨by rintro ⟨y, rfl⟩; exact (S.po_po r r y).trans (ite_eq_left rfl), fun h => ⟨x, h⟩⟩

/-- the dimension of the summands -/
lemma finrank_po {r : ℕ} (hr : r < cnt χ) :
    Module.finrank ℝ (LinearMap.range (po χ P P' r).toLinearMap) = (gp χ (lv χ r)).card := by
  have h1 : LinearMap.IsProj (LinearMap.range (po χ P P' r).toLinearMap)
      (po χ P P' r).toLinearMap :=
    ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨y, rfl⟩; exact (S.po_po r r y).trans (ite_eq_left rfl)⟩
  have hQ : ∀ r, LinearMap.trace ℝ (EV (k + 1)) (Qo χ P P' r).toLinearMap =
      ((Finset.univ.filter fun i => lv χ r ≤ χ i).card : ℝ) := fun r => by
    have := trace_obl (S.L.Fl_symm _) (S.L'.Fl_symm _) (S.L.Fl_idem _) (S.L'.Fl_idem _) (S.tr r)
      (S.dim r)
    rw [← S.cardB]; exact this
  have h2 : (po χ P P' r).toLinearMap = (Qo χ P P' r).toLinearMap -
      (Qo χ P P' (r + 1)).toLinearMap := rfl
  have h3 := h1.trace
  rw [h2, map_sub, hQ, hQ, ← h2] at h3
  have h4 : (Finset.univ.filter fun i => lv χ r ≤ χ i).card = (gp χ (lv χ r)).card +
      (Finset.univ.filter fun i => lv χ (r + 1) ≤ χ i).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_gp]
      constructor
      · intro h
        rcases h.eq_or_lt with h5 | h5
        · exact Or.inl h5.symm
        · exact Or.inr (lv_between (mem_vals.2 ⟨i, rfl⟩) h5)
      · rintro (h | h)
        · exact h.ge
        · exact (lv_le_succ S.anti r).trans h
    · refine Finset.disjoint_left.2 fun i h5 h6 => ?_
      have h7 := lv_lt_succ S.anti ((lt_cnt S.anti r).1 hr)
      rw [← mem_gp.1 h5] at h7
      exact absurd (Finset.mem_filter.1 h6).2 (not_le.2 h7)
  rw [h4] at h3
  push_cast at h3
  have h5 : ((Module.finrank ℝ (LinearMap.range (po χ P P' r).toLinearMap) : ℕ) : ℝ) =
      (gp χ (lv χ r)).card := by linarith
  exact_mod_cast h5

/-- **the exponent of a vector of a summand** -/
theorem rate {r : ℕ} (hr : r < cnt χ) {x : EV (k + 1)} (hx : po χ P P' r x = x) (h0 : x ≠ 0) :
    Tendsto (fun n : ℕ => Real.log ‖A n x‖ / n) atTop (𝓝 (lv χ r)) ∧
    Tendsto (fun n : ℕ => Real.log ‖A' n x‖ / n) atTop (𝓝 (-lv χ r)) := by
  obtain ⟨h1, h2⟩ := (S.po_fix r x).1 hx
  have hv := (lt_cnt_mem S.anti r).1 hr
  constructor
  · have h3 := (S.FF_iff (r + 1) x).1 h2
    refine S.L.rate_eq S.H hv (fun h4 => h0 (S.tr r x ((S.FF_iff r x).2 fun v hv' h5 => ?_) h1))
      fun w hw h5 => h3 w hw (lv_between hw h5)
    rcases h5.eq_or_lt with h6 | h6
    · rw [← h6]; exact h4
    · exact h3 v hv' (lv_between hv' h6)
  · have h3 := (S.BB_iff r x).1 h1
    refine S.L'.rate_eq S.H' (mem_bx.2 (by rwa [neg_neg]))
      (fun h4 => h0 (S.tr (r + 1) x h2 ((S.BB_iff (r + 1) x).2 fun v hv' h5 => ?_)))
      fun w hw h5 => ?_
    · rcases lt_or_ge (lv χ r) v with h6 | h6
      · exact absurd h5 (not_lt.2 (lv_between hv' h6))
      · rcases h6.eq_or_lt with h7 | h7
        · rw [h7]; exact h4
        · exact h3 v hv' h7
    · have := h3 (-w) (mem_bx.1 hw) (by linarith)
      rwa [neg_neg] at this

end Spl

end Sat19Met
end RationalBilliards
