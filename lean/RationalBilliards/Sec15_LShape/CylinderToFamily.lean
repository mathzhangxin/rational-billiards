/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LiftsDifferBySign

/-!
# A cylinder of the surface folds to one billiard family

"Its two fixed points cut the middle circle ... Restoring the marks splits the cylinder into two
bands" (tex 5680–5682).  A trajectory in a cylinder of `X = D.surf` that meets one of the five
regular vertices does not fold to a billiard trajectory.  The two sides of it are exchanged by the
half-turn about the vertex, so they fold to the same family.  Hence all the other trajectories of
the cylinder fold to one billiard family (`fold_sameFam`).
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem

section General

variable {ι : Type*} {S : PolySystem ι} {β γ : State ι} {n : ℕ}

lemma IsCycle.onCycle_congr (hc : S.IsCycle β n) (hγ : γ ∈ S.cyc β) {B : State ι} :
    S.OnCycle γ B ↔ S.OnCycle β B := by
  unfold OnCycle; rw [hc.cyc_eq hγ]

lemma Band.of_mem (hc : S.IsCycle β n) (hγ : γ ∈ S.cyc β) {η : ℝ} (h : S.Band β η) :
    S.Band γ η := (band_congr (hc.cyc_eq hγ)).2 h

/-- sliding a leg of the cycle gives a leg of the slid cycle -/
lemma Band.slide_mem (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) {η : ℝ}
    (h : S.Band β η) (hγ : γ ∈ S.cyc β) : S.slide γ η ∈ S.cyc (S.slide β η) := by
  rw [h.cyc_slide hS hc]; exact ⟨γ, hγ, rfl⟩

/-- points near a leaf lie on the slid leaves -/
lemma onCycle_near (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) {B : State ι}
    (hB : S.OnCycle β B) : ∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ →
      S.Band β (w / β.vel).im ∧ S.OnCycle (S.slide β (w / β.vel).im) (B.disp w) := by
  obtain ⟨γ, hγ, s, hs0, hs, rfl⟩ := hB
  obtain ⟨ε, h0, h1⟩ := hc.exists_band hS
  obtain ⟨k, hk⟩ := hγ
  have hcγ := hc.of_orbit hS hk
  have hv := hc.vel_of_orbit hS _ _ hk
  obtain ⟨ρ, h2, h3⟩ := hcγ.near_leg hS h0 (fun δ hδ => (h1 δ hδ).of_mem hc ⟨k, hk⟩) hs0 hs
  refine ⟨ρ, h2, fun w hw => ?_⟩
  obtain ⟨h4, s', h5, h6, h7⟩ := h3 w hw
  rw [hv] at h4 h6 h7
  have hb := h1 _ h4
  exact ⟨hb, _, hb.slide_mem hS hc ⟨k, hk⟩, s', h5, h6, h7⟩

lemma slide_slide' (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) {η η' : ℝ}
    (h : S.Band β η) : S.slide (S.slide β η) η' = S.slide β (η + η') := by
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  exact hl.entry.slide_slide hS.wellFormed (h β (mem_cyc_self S β) e e' hl).1.entry η'

lemma IsCycle.vel_mem (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hγ : γ ∈ S.cyc β) :
    γ.vel = β.vel := by
  obtain ⟨k, hk⟩ := hγ
  exact hc.vel_of_orbit hS _ _ hk

lemma IsCycle.of_mem (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hγ : γ ∈ S.cyc β) :
    S.IsCycle γ n := by
  obtain ⟨k, hk⟩ := hγ
  exact hc.of_orbit hS hk

lemma OnCycle.mem (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hu : ‖β.vel‖ = 1)
    {B : State ι} (h : S.OnCycle β B) : B ∈ S.periodicStates := by
  obtain ⟨γ, hγ, s, hs0, hs, rfl⟩ := h
  exact (hc.of_mem hS hγ).fwd_mem hS (by rwa [hc.vel_mem hS hγ]) hs0 hs

lemma OnCycle.vel (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) {B : State ι}
    (h : S.OnCycle β B) : B.vel = β.vel := by
  obtain ⟨γ, hγ, s, hs0, hs, rfl⟩ := h
  show γ.vel = β.vel
  exact hc.vel_mem hS hγ

/-- the curve from a point of a leaf runs along the legs -/
lemma curve_onCycle (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) {c : ℝ → State ι}
    (h : S.IsCurve c) (h0 : S.OnCycle β (c 0)) :
    (∀ t, 0 ≤ t → ∃ γ ∈ S.cyc β, ∃ s, 0 ≤ s ∧ s < S.hitTime γ ∧ c t = γ.fwd s) ∧
      ∀ γ ∈ S.cyc β, ∀ s, 0 ≤ s → s < S.hitTime γ → ∃ t, 0 ≤ t ∧ c t = γ.fwd s := by
  have hW := hS.wellFormed
  obtain ⟨γ₀, hγ₀, s₀, hs0, hs, h1⟩ := h0
  have hc₀ := hc.of_mem hS hγ₀
  obtain ⟨e, e', hl, -⟩ := hc₀.isLeg hS
  have hv := hl.entry.vel_ne_zero
  have horb : ∀ k, 1 ≤ k → S.orbit γ₀ k = some (c (S.times c k)) := fun k hk => by
    rw [← h.orbit_eq hW, h1, orbit_fwd hW γ₀ hv hs0.le hs hl.regularHit hk]
  constructor
  · intro t ht
    obtain ⟨k, h2, h3⟩ := h.exists_index hW ht
    have h4 := h.eq_fwd hW h2 h3
    have h5 : S.times c (k + 1) = S.times c k + S.hitTime (c (S.times c k)) := rfl
    rcases k with _ | k
    · have h6 : S.times c 0 = 0 := rfl
      rw [h6, sub_zero, h1, State.fwd_fwd] at h4
      rw [h6, h1, hitTime_fwd hW γ₀ hv hs0.le hs] at h5
      exact ⟨γ₀, hγ₀, s₀ + t, by linarith, by linarith, h4⟩
    · refine ⟨_, ?_, _, sub_nonneg.2 h2, by linarith, h4⟩
      rw [← hc.cyc_eq hγ₀]
      exact ⟨k + 1, horb _ (by omega)⟩
  · intro γ hγ s hs1 hs2
    rw [← hc.cyc_eq hγ₀] at hγ
    obtain ⟨k, hk⟩ := hγ
    have hk' : S.orbit γ₀ (n + k) = some γ := by rw [hc₀.orbit_add, hk]
    have h2 := horb (n + k) (by have := hc.pos; omega)
    rw [hk'] at h2
    have h2 := Option.some.inj h2
    have h3 := h.times_nonneg hW (n + k)
    refine ⟨S.times c (n + k) + s, by linarith, ?_⟩
    rcases hs1.eq_or_lt with rfl | hs1
    · rw [add_zero, State.fwd_zero, h2]
    · rw [((h.leg hW h3).2.1 s hs1 (by rwa [← h2])).1, ← h2]

end General

namespace Dims

variable {D : Dims} {β : State (Fin 3)} {n : ℕ}

/-- (D) the leaf through `β` does not meet the regular vertices -/
def Free (D : Dims) (β : State (Fin 3)) : Prop :=
  ∀ γ ∈ D.surf.cyc β, ∀ s, 0 ≤ s → s < D.surf.hitTime γ → ¬ D.Wp β.vel (γ.fwd s)

/-- points of a free leaf fold to periodic states of one family -/
lemma Free.fold (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented)
    (hc : D.surf.IsCycle β n) (hu : ‖β.vel‖ = 1) (hg : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0)
    (hF : D.Free β) {A A' : State (Fin 3)} (hA : D.surf.OnCycle β A) (hA' : D.surf.OnCycle β A')
    (h : D.Good A) (h' : D.Good A') : D.tab.billiard.SameFam (D.fold A) (D.fold A') := by
  have hS := D.isTranslationSurface
  have hW := hQ.billiard_wellFormed
  have hAp := hA.mem hS hc hu
  obtain ⟨c, h1, h0, L, hL'⟩ := exists_curve hS.wellFormed hS.regular hAp
  rw [← h0] at hA
  obtain ⟨h2, h3⟩ := curve_onCycle hS hc h1 hA
  have hv : (c 0).vel = β.vel := by rw [h0]; rw [h0] at hA; exact hA.vel hS hc
  have hC := D.fold_isCurve h1 hv hg.1 hg.2 fun t ht hWp => by
    obtain ⟨γ, hγ, s, hs0, hs, h4⟩ := h2 t ht
    rw [h4] at hWp
    exact hF γ hγ s hs0 hs hWp
  have hper : IsPer (fun s => D.fold (c (s / 2))) (2 * L) :=
    ⟨mul_pos two_pos hL'.1, fun t ht => by
      show D.fold (c ((t + 2 * L) / 2)) = D.fold (c (t / 2))
      rw [show (t + 2 * L) / 2 = t / 2 + L by ring, hL'.2 _ (by linarith)]⟩
  obtain ⟨γ, hγ, s, hs0, hs, h4⟩ := hA'
  obtain ⟨t, ht, h5⟩ := h3 γ hγ s hs0.le hs
  rw [← h4] at h5
  have e1 : D.fold (c (0 / 2)) = D.fold A := by rw [zero_div, h0]
  have e2 : D.fold (c (2 * t / 2)) = D.fold A' := by
    rw [mul_div_cancel_left₀ t two_ne_zero, h5]
  have h6 := hC.sameFam hW (Table.billiard_regular hQ hL) hper (t := 0) (t' := 2 * t) le_rfl
    (by linarith) (by rw [e1]; exact ⟨h.fold.2.1, Finset.notMem_empty _⟩)
    (by rw [e2]; exact ⟨h'.fold.2.1, Finset.notMem_empty _⟩)
  rwa [e1, e2] at h6

/-- a leaf with a point whose folded state is periodic is free -/
lemma free_of_mem (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented)
    (hc : D.surf.IsCycle β n) (hu : ‖β.vel‖ = 1) (hg : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0)
    {A : State (Fin 3)} (hA : D.surf.OnCycle β A) (h : D.Good A)
    (hf : D.fold A ∈ D.tab.billiard.periodicStates) : D.Free β := by
  have hS := D.isTranslationSurface
  have hv := hA.vel hS hc
  obtain ⟨h1, -, h2, h3⟩ := h.fold
  rw [hv] at h2 h3
  obtain ⟨-, -, c, h4, h5, -, h6⟩ := lift_mem hQ hL hf h1 hg.1 hg.2 hu h2 h3
  have h7 : D.unf β.vel (D.fold A) = A := by
    obtain ⟨y₁, y₂, g1, g2, g3, g4, g5⟩ := h
    have g6 : D.fold A = D.fo |A.vel.re| |A.vel.im| A.piece y₁ y₂ := by
      conv_lhs => rw [g1]
      exact D.fold_ct _ _ _ _
    rw [g6, hv, unf_fo (abs_pos.2 hg.1) (abs_pos.2 hg.2) g2 g3 g4 g5, ← hv]
    exact g1.symm
  rw [h7] at h5
  intro γ hγ s hs0 hs hWp
  obtain ⟨t, ht, h8⟩ := (curve_onCycle hS hc h4 (by rw [h5]; exact hA)).2 γ hγ s hs0 hs
  rw [← h8] at hWp
  exact h6 t ht hWp

/-! ### Displacements across the flow -/

/-- (D) the transverse vector of size `η` -/
noncomputable def tv (v : ℂ) (η : ℝ) : ℂ := (η * Complex.I) * v

lemma tv_im {v : ℂ} (hv : v ≠ 0) (η : ℝ) : (tv v η / v).im = η := by
  unfold tv; rw [mul_div_cancel_right₀ _ hv]; simp

lemma tv_norm {v : ℂ} (hv : ‖v‖ = 1) (η : ℝ) : ‖tv v η‖ = |η| := by
  unfold tv; rw [norm_mul, hv, mul_one, norm_mul, Complex.norm_I, mul_one]; simp

/-- (D) the change of the centred coordinates -/
noncomputable def d₁ (v : ℂ) : ℝ := -2 * sg v.re * v.im
/-- (D) the change of the centred coordinates -/
noncomputable def d₂ (v : ℂ) : ℝ := 2 * sg v.im * v.re

lemma d_ne {v : ℂ} (hg : v.re ≠ 0 ∧ v.im ≠ 0) : d₁ v ≠ 0 ∧ d₂ v ≠ 0 := by
  have hs : ∀ x : ℝ, sg x ≠ 0 := fun x => by rcases sg_pm x with h | h <;> rw [h] <;> norm_num
  exact ⟨mul_ne_zero (mul_ne_zero (by norm_num) (hs _)) hg.2,
    mul_ne_zero (mul_ne_zero (by norm_num) (hs _)) hg.1⟩

lemma ct_disp (v : ℂ) (k : Fin 3) (y₁ y₂ η : ℝ) :
    (D.ct v k y₁ y₂).disp (tv v η) = D.ct v k (y₁ + d₁ v * η) (y₂ + d₂ v * η) := by
  have e1 := sg_sq v.re
  have e2 := sg_sq v.im
  have h1 : (tv v η).re = -(η * v.im) := by simp [tv, Complex.mul_re, Complex.mul_im]
  have h2 : (tv v η).im = η * v.re := by simp [tv, Complex.mul_re, Complex.mul_im]
  refine State.ext rfl (Complex.ext ?_ ?_) rfl
  · show (D.wd k + sg v.re * y₁) / 2 + (tv v η).re =
      (D.wd k + sg v.re * (y₁ + -2 * sg v.re * v.im * η)) / 2
    rw [h1]; linear_combination (v.im * η) * e1
  · show (D.hg k + sg v.im * y₂) / 2 + (tv v η).im =
      (D.hg k + sg v.im * (y₂ + 2 * sg v.im * v.re * η)) / 2
    rw [h2]; linear_combination (-(v.re * η)) * e2

/-- small changes keep a point good, and the folding is affine there -/
lemma good_near {v : ℂ} {k : Fin 3} {y₁ y₂ : ℝ} (h1 : |y₁| < D.wd k) (h2 : |y₂| < D.hg k)
    (h3 : y₁ ≠ 0) (h4 : y₂ ≠ 0) : ∃ ρ > 0, ∀ η, |η| < ρ →
      D.Good (D.ct v k (y₁ + d₁ v * η) (y₂ + d₂ v * η)) ∧
      |y₁ + d₁ v * η| = |y₁| + sg y₁ * (d₁ v * η) ∧ sg (y₁ + d₁ v * η) = sg y₁ ∧
      |y₂ + d₂ v * η| = |y₂| + sg y₂ * (d₂ v * η) ∧ sg (y₂ + d₂ v * η) = sg y₂ := by
  have key : ∀ {y w d : ℝ}, |y| < w → y ≠ 0 → ∃ ρ > 0, ∀ η, |η| < ρ →
      |y + d * η| < w ∧ y + d * η ≠ 0 ∧ |y + d * η| = |y| + sg y * (d * η) ∧
        sg (y + d * η) = sg y := by
    intro y w d hw hy
    have hy' := abs_pos.2 hy
    refine ⟨min (|y|) (w - |y|) / (|d| + 1), div_pos (lt_min hy' (by linarith)) (by positivity),
      fun η hη => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hη
    have h5 : |d * η| < min (|y|) (w - |y|) := by
      rw [abs_mul]; nlinarith [abs_nonneg η, abs_nonneg d]
    have h6 := h5.trans_le (min_le_left _ _)
    have h7 := h5.trans_le (min_le_right _ _)
    have h8 : |y + d * η| < w := (abs_add_le _ _).trans_lt (by linarith)
    rcases lt_or_gt_of_ne hy with hn | hn
    · rw [abs_of_neg hn, abs_lt] at h6
      have h9 : y + d * η < 0 := by linarith [h6.2]
      refine ⟨h8, h9.ne, ?_, by rw [sg_of_neg h9, sg_of_neg hn]⟩
      rw [abs_of_neg h9, abs_of_neg hn, sg_of_neg hn]; ring
    · rw [abs_of_pos hn, abs_lt] at h6
      have h9 : 0 < y + d * η := by linarith [h6.1]
      refine ⟨h8, h9.ne', ?_, by rw [sg_of_pos h9, sg_of_pos hn]⟩
      rw [abs_of_pos h9, abs_of_pos hn, sg_of_pos hn]; ring
  obtain ⟨ρ₁, p1, q1⟩ := key (d := d₁ v) h1 h3
  obtain ⟨ρ₂, p2, q2⟩ := key (d := d₂ v) h2 h4
  refine ⟨min ρ₁ ρ₂, lt_min p1 p2, fun η hη => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := q1 η (hη.trans_le (min_le_left _ _))
  obtain ⟨b1, b2, b3, b4⟩ := q2 η (hη.trans_le (min_le_right _ _))
  exact ⟨⟨_, _, rfl, a1, b1, a2, b2⟩, a3, a4, b3, b4⟩

/-- every leaf has a good point -/
lemma exists_good (hc : D.surf.IsCycle β n) (hg : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0) :
    ∃ A, D.surf.OnCycle β A ∧ D.Good A := by
  have hS := D.isTranslationSurface
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  have hT := hl.entry.hitTime_pos hS
  obtain ⟨y₁, y₂, h1⟩ := D.exists_ct β
  have a1 := abs_pos.2 hg.1
  have a2 := abs_pos.2 hg.2
  obtain ⟨ε₁, h2, -, h3⟩ := near_abs y₁
  obtain ⟨ε₂, h4, -, h5⟩ := near_abs y₂
  obtain ⟨s, ⟨⟨hs, hs1⟩, hs2⟩⟩ := (((ev_of_lt hT).and (ev_of_lt (div_pos h2 (show
    0 < 2 * |β.vel.re| by positivity)))).and (ev_of_lt (div_pos h4 (show
    0 < 2 * |β.vel.im| by positivity)))).exists
  have h6 := (lt_div_iff₀ (by positivity)).1 hs1.2
  have h7 := (lt_div_iff₀ (by positivity)).1 hs2.2
  have h8 : β.fwd s = D.ct β.vel β.piece (y₁ + 2 * |β.vel.re| * s) (y₂ + 2 * |β.vel.im| * s) := by
    conv_lhs => rw [h1]
    exact D.ct_fwd _ _ _ _ _
  have h9 := (D.mem_piece β.vel β.piece (y₁ + 2 * |β.vel.re| * s) (y₂ + 2 * |β.vel.im| * s)).1
    (by rw [← h8]; exact mem_piece_of_lt_hitTime β hs.1 hs.2)
  have hs0 := hs.1
  refine ⟨β.fwd s, ⟨β, mem_cyc_self _ β, s, hs.1, hs.2, rfl⟩, ?_⟩
  rw [h8]
  exact ⟨_, _, rfl, h9.1, h9.2, (h3 _ (by positivity) (by linarith)).2.2 (by positivity),
    (h5 _ (by positivity) (by linarith)).2.2 (by positivity)⟩

/-- the vertices are finite in number in each rectangle -/
lemma finite_Wp (v : ℂ) (k : Fin 3) : {z : ℂ | D.Wp v ⟨k, z, v⟩}.Finite := by
  let P : Finset (ℝ × ℝ) :=
    ({0, D.wd k, -D.wd k} : Finset ℝ) ×ˢ ({0, D.hg k, -D.hg k} : Finset ℝ)
  refine ((P.finite_toSet).image fun p : ℝ × ℝ => (D.ct v k p.1 p.2).pos).subset ?_
  rintro z ⟨k', y₁, y₂, h1, h2⟩
  obtain rfl : k = k' := congrArg State.piece h1
  refine ⟨(y₁, y₂), ?_, (congrArg State.pos h1).symm⟩
  have hw := D.wd_pos k
  have hh := D.hg_pos k
  simp only [P, Finset.coe_product, mem_prod, Finset.coe_insert, Finset.coe_singleton,
    mem_insert_iff, mem_singleton_iff]
  rcases h2 with ⟨h2, h3⟩ | ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h3⟩
  · exact ⟨Or.inl h2, Or.inl h3⟩
  · exact ⟨Or.inr ((abs_eq hw.le).1 h2), Or.inl h3⟩
  · exact ⟨Or.inl h3, Or.inr ((abs_eq hh.le).1 h2)⟩

/-- the leaves near a given leaf are free -/
lemma exists_free (hc : D.surf.IsCycle β n) :
    ∃ ε > 0, ∀ η, |η| < ε → D.surf.Band β η ∧ (η ≠ 0 ∨ D.Free β → D.Free (D.surf.slide β η)) := by
  have hS := D.isTranslationSurface
  obtain ⟨ε, h0, h1⟩ := hc.exists_band hS
  let Z : Set ℝ := ⋃ γ ∈ D.surf.cyc β,
    (fun z : ℂ => ((z - γ.pos) / β.vel).im) '' {z : ℂ | D.Wp β.vel ⟨γ.piece, z, β.vel⟩}
  have hZ : Z.Finite := hc.cyc_finite.biUnion fun γ _ => (finite_Wp β.vel γ.piece).image _
  obtain ⟨ε', h2, h3⟩ := exists_pos_forall_finite (O := Z) (P := fun z δ => δ = z → z = 0) hZ
    fun z _ => by
      by_cases hz : z = 0
      · exact ⟨1, one_pos, fun _ _ _ => hz⟩
      · exact ⟨|z|, abs_pos.2 hz, fun δ hδ h => by rw [h] at hδ; exact absurd hδ (lt_irrefl _)⟩
  refine ⟨min ε ε', lt_min h0 h2, fun η hη => ?_⟩
  have hb := h1 η (hη.trans_le (min_le_left _ _))
  refine ⟨hb, fun h => ?_⟩
  by_cases hη0 : η = 0
  · subst hη0
    rw [slide_zero]; exact h.resolve_left fun h => h rfl
  intro γ' hγ' s hs0 hs hWp
  rw [hb.cyc_slide hS hc] at hγ'
  obtain ⟨γ, hγ, rfl⟩ := hγ'
  have hv := hc.vel_mem hS hγ
  obtain ⟨e, e', hl, -⟩ := (hc.of_mem hS hγ).isLeg hS
  have hd := im_div_symm_ne hl.entry.im_pos.ne'
  refine hη0 (h3 η ?_ η (hη.trans_le (min_le_right _ _)) rfl)
  refine mem_biUnion hγ ⟨((D.surf.slide γ η).fwd s).pos, ?_, ?_⟩
  · have h4 : (⟨γ.piece, ((D.surf.slide γ η).fwd s).pos, β.vel⟩ : State (Fin 3)) =
        (D.surf.slide γ η).fwd s := State.ext rfl rfl hv.symm
    show D.Wp β.vel _
    rw [h4]; exact hWp
  · show ((((D.surf.slide γ η).pos + s • (D.surf.slide γ η).vel) - γ.pos) / β.vel).im = η
    rw [slide_vel, hl.entry.slide_eq hS.wellFormed, hv]
    show ((γ.pos + sideDisp β.vel (e.2 - e.1) η + s • β.vel - γ.pos) / β.vel).im = η
    have hv0 : β.vel ≠ 0 := by rw [← hv]; exact hl.entry.vel_ne_zero
    rw [show γ.pos + sideDisp β.vel (e.2 - e.1) η + s • β.vel - γ.pos =
      sideDisp β.vel (e.2 - e.1) η + s • β.vel by ring, add_div, Complex.add_im,
      sideDisp_im _ _ _ (by rw [← hv]; exact hd), Complex.real_smul,
      mul_div_cancel_right₀ _ hv0]
    simp

/-- (D) the free leaves near the leaf of `β` fold to the family of `b` -/
def NearC (D : Dims) (β : State (Fin 3)) (b : State Unit) : Prop :=
  ∃ ε > 0, ∀ η, η ≠ 0 → |η| < ε → D.surf.Band β η ∧ D.Free (D.surf.slide β η) ∧
    ∀ A, D.surf.OnCycle (D.surf.slide β η) A → D.Good A → D.tab.billiard.SameFam b (D.fold A)

/-- free leaves on one side fold to one family -/
lemma side_const (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented)
    (hc : D.surf.IsCycle β n) (hu : ‖β.vel‖ = 1) (hg : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0) :
    ∃ ε > 0, ∀ η η', |η| < ε → |η'| < ε →
      (∀ z ∈ uIcc η η', D.Free (D.surf.slide β z)) →
      ∀ A A', D.surf.OnCycle (D.surf.slide β η) A → D.surf.OnCycle (D.surf.slide β η') A' →
        D.Good A → D.Good A' → D.tab.billiard.SameFam (D.fold A) (D.fold A') := by
  have hS := D.isTranslationSurface
  have hv0 : β.vel ≠ 0 := fun h => hg.1 (by rw [h]; rfl)
  obtain ⟨B, hB, hBg⟩ := exists_good hc hg
  obtain ⟨y₁, y₂, h1, h2, h3, h4, h5⟩ := hBg
  have hBv := hB.vel hS hc
  rw [hBv] at h1
  obtain ⟨ρ, h6, h7⟩ := onCycle_near hS hc hB
  obtain ⟨ρ', h8, h9⟩ := good_near (v := β.vel) h2 h3 h4 h5
  -- the points over the good point
  have key : ∀ z, |z| < min ρ ρ' → D.surf.Band β z ∧
      D.surf.OnCycle (D.surf.slide β z)
        (D.ct β.vel B.piece (y₁ + d₁ β.vel * z) (y₂ + d₂ β.vel * z)) := fun z hz => by
    have h10 := h7 (tv β.vel z) (by rw [tv_norm hu]; exact hz.trans_le (min_le_left _ _))
    rw [tv_im hv0] at h10
    rw [h1, ct_disp] at h10
    exact h10
  refine ⟨min ρ ρ', lt_min h6 h8, fun η η' hη hη' hfree A A' hA hA' hAg hAg' => ?_⟩
  have hcs : ∀ z, |z| < min ρ ρ' → D.surf.IsCycle (D.surf.slide β z) n := fun z hz =>
    (key z hz).1.isCycle hS hc
  have hz : ∀ z ∈ uIcc η η', |z| < min ρ ρ' := fun z hz => by
    rw [abs_lt] at hη hη' ⊢
    rcases mem_uIcc.1 hz with h | h <;> constructor <;> linarith
  have hG : ∀ z ∈ uIcc η η', D.fold (D.ct β.vel B.piece (y₁ + d₁ β.vel * z) (y₂ + d₂ β.vel * z)) ∈
      D.tab.billiard.periodicStates := fun z hz' => by
    have h10 := (h9 z ((hz z hz').trans_le (min_le_right _ _))).1
    exact ((hfree z hz').fold hQ hL (hcs z (hz z hz')) hu hg (key z (hz z hz')).2
      (key z (hz z hz')).2 h10 h10).1
  have e1 := (hfree η left_mem_uIcc).fold hQ hL (hcs η hη) hu hg hA (key η hη).2 hAg
    (h9 η (hη.trans_le (min_le_right _ _))).1
  have e2 := (hfree η' right_mem_uIcc).fold hQ hL (hcs η' hη') hu hg (key η' hη').2 hA'
    (h9 η' (hη'.trans_le (min_le_right _ _))).1 hAg'
  refine (e1.trans ?_).trans e2
  have hfo : ∀ z, |z| < min ρ ρ' →
      D.fold (D.ct β.vel B.piece (y₁ + d₁ β.vel * z) (y₂ + d₂ β.vel * z)) =
      ⟨(), ⟨D.c₁ B.piece + e₁ B.piece * (|y₁| + sg y₁ * (d₁ β.vel * z)),
        D.c₂ B.piece + e₂ B.piece * (|y₂| + sg y₂ * (d₂ β.vel * z))⟩,
        ⟨e₁ B.piece * sg y₁ * |β.vel.re|, e₂ B.piece * sg y₂ * |β.vel.im|⟩⟩ := fun z hz => by
    obtain ⟨-, g1, g2, g3, g4⟩ := h9 z (hz.trans_le (min_le_right _ _))
    rw [fold_ct]; unfold fo; rw [g1, g2, g3, g4]
  have hseg : ∀ y ∈ segment ℝ
      (D.fold (D.ct β.vel B.piece (y₁ + d₁ β.vel * η) (y₂ + d₂ β.vel * η))).pos
      (D.fold (D.ct β.vel B.piece (y₁ + d₁ β.vel * η') (y₂ + d₂ β.vel * η'))).pos,
      (⟨(D.fold (D.ct β.vel B.piece (y₁ + d₁ β.vel * η) (y₂ + d₂ β.vel * η))).piece, y,
        (D.fold (D.ct β.vel B.piece (y₁ + d₁ β.vel * η) (y₂ + d₂ β.vel * η))).vel⟩ :
        State Unit) ∈ D.tab.billiard.periodicStates := by
    rintro _ ⟨p, q, hp, hq, hpq, rfl⟩
    have hm : p * η + q * η' ∈ uIcc η η' := by
      rw [← segment_eq_uIcc]; exact ⟨p, q, hp, hq, hpq, rfl⟩
    have h10 := hG _ hm
    convert h10 using 1
    rw [hfo _ hη, hfo _ hη', hfo _ (hz _ hm)]
    obtain rfl : p = 1 - q := by linarith
    refine State.ext rfl (Complex.ext ?_ ?_) rfl
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; ring
  refine sameFam_of_transverse (hG η left_mem_uIcc) (hG η' right_mem_uIcc)
    ⟨rfl, ?_, fun y hy => (hseg y hy).1, hseg⟩
  rw [hfo _ hη, hfo _ hη']

/-- the opposite point of the rectangle folds to the reversed state -/
lemma fold_neg {v : ℂ} {k : Fin 3} {y₁ y₂ : ℝ} (h1 : y₁ ≠ 0) (h2 : y₂ ≠ 0) :
    D.fold (D.ct v k (-y₁) (-y₂)) = (D.fold (D.ct v k y₁ y₂)).rev := by
  have h3 : ∀ {y : ℝ}, y ≠ 0 → sg (-y) = -sg y := fun {y} h => by
    have := sg_smul (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) h
    rwa [neg_one_mul, neg_one_mul] at this
  rw [fold_ct, fold_ct]
  unfold fo State.rev
  rw [abs_neg, abs_neg, h3 h1, h3 h2]
  refine State.ext rfl rfl (Complex.ext ?_ ?_)
  · show e₁ k * -sg y₁ * |v.re| = -(e₁ k * sg y₁ * |v.re|); ring
  · show e₂ k * -sg y₂ * |v.im| = -(e₂ k * sg y₂ * |v.im|); ring

/-- two leaves close to a leaf through a regular vertex that the half-turn about the vertex
exchanges: opposite points of a rectangle on the two -/
lemma sym_of_points (hc : D.surf.IsCycle β n) (hu : ‖β.vel‖ = 1)
    (hg : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0) {k : Fin 3} {y₁ y₂ : ℝ}
    (hA : D.surf.OnCycle β (D.ct β.vel k y₁ y₂)) (hA' : D.surf.OnCycle β (D.ct β.vel k (-y₁) (-y₂)))
    (hG : (y₁ = 0 ∧ y₂ = 0) ∨ (y₁ ≠ 0 ∧ y₂ ≠ 0)) :
    ∃ ε > 0, ∀ η, 0 < η → η < ε → ∃ A A', D.surf.OnCycle (D.surf.slide β η) A ∧
      D.surf.OnCycle (D.surf.slide β (-η)) A' ∧ D.Good A ∧ D.Good A' ∧
      D.fold A' = (D.fold A).rev := by
  have hS := D.isTranslationSurface
  have hv0 : β.vel ≠ 0 := fun h => hg.1 (by rw [h]; rfl)
  obtain ⟨ρ, h1, h2⟩ := onCycle_near hS hc hA
  obtain ⟨ρ', h3, h4⟩ := onCycle_near hS hc hA'
  have hm := hA.mem hS hc hu
  have hb := (D.pt_ct _ _ _ _).1 ⟨hm.1, hm.2.1⟩
  have hd := d_ne hg
  obtain ⟨ρ'', h5, h6⟩ : ∃ ρ > 0, ∀ η, 0 < η → η < ρ →
      |y₁ + d₁ β.vel * η| < D.wd k ∧ |y₂ + d₂ β.vel * η| < D.hg k ∧
      y₁ + d₁ β.vel * η ≠ 0 ∧ y₂ + d₂ β.vel * η ≠ 0 := by
    rcases hG with ⟨rfl, rfl⟩ | ⟨h7, h8⟩
    · have a1 := abs_pos.2 hd.1
      have a2 := abs_pos.2 hd.2
      refine ⟨min (D.wd k / |d₁ β.vel|) (D.hg k / |d₂ β.vel|),
        lt_min (div_pos (D.wd_pos k) a1) (div_pos (D.hg_pos k) a2), fun η h9 h10 => ?_⟩
      have g1 := (lt_div_iff₀ a1).1 (h10.trans_le (min_le_left _ _))
      have g2 := (lt_div_iff₀ a2).1 (h10.trans_le (min_le_right _ _))
      rw [zero_add, zero_add, abs_mul, abs_mul, abs_of_pos h9]
      exact ⟨by linarith, by linarith, mul_ne_zero hd.1 h9.ne', mul_ne_zero hd.2 h9.ne'⟩
    · obtain ⟨ρ, h9, h10⟩ := good_near (D := D) (v := β.vel) hb.1 hb.2 h7 h8
      refine ⟨ρ, h9, fun η h11 h12 => ?_⟩
      obtain ⟨⟨z₁, z₂, g1, g2, g3, g4, g5⟩, -⟩ := h10 η (by rwa [abs_of_pos h11])
      obtain ⟨-, rfl, rfl⟩ := D.ct_inj g1
      exact ⟨g2, g3, g4, g5⟩
  refine ⟨min ρ (min ρ' ρ''), lt_min h1 (lt_min h3 h5), fun η h7 h8 => ?_⟩
  have g1 := h8.trans_le (min_le_left _ _)
  have g2 := h8.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have g3 := h8.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨b1, b2, b3, b4⟩ := h6 η h7 g3
  have c1 := (h2 (tv β.vel η) (by rwa [tv_norm hu, abs_of_pos h7])).2
  have c2 := (h4 (tv β.vel (-η)) (by rwa [tv_norm hu, abs_neg, abs_of_pos h7])).2
  rw [tv_im hv0, ct_disp] at c1 c2
  have e1 : -y₁ + d₁ β.vel * -η = -(y₁ + d₁ β.vel * η) := by ring
  have e2 : -y₂ + d₂ β.vel * -η = -(y₂ + d₂ β.vel * η) := by ring
  rw [e1, e2] at c2
  exact ⟨_, _, c1, c2, ⟨_, _, rfl, b1, b2, b3, b4⟩,
    ⟨_, _, rfl, by rwa [abs_neg], by rwa [abs_neg], neg_ne_zero.2 b3, neg_ne_zero.2 b4⟩,
    fold_neg b3 b4⟩

/-- the leaf through the middle of a side that is glued to the opposite side -/
lemma sym_of_side (hc : D.surf.IsCycle β n) (hu : ‖β.vel‖ = 1)
    (hg : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0) {γ : State (Fin 3)} (hγ : γ ∈ D.surf.cyc β) {k : Fin 3}
    {a b : ℝ} (h1 : γ = D.ct β.vel k (-a) (-b)) {e : ℂ × ℂ} (he : e ∈ D.surf.sides k)
    (hp : (D.ct β.vel k a b).pos ∈ openSegment ℝ e.1 e.2)
    (hcr : D.surf.crossed (D.ct β.vel k a b) e = D.ct β.vel k (-a) (-b)) :
    ∃ ε > 0, ∀ η, 0 < η → η < ε → ∃ A A', D.surf.OnCycle (D.surf.slide β η) A ∧
      D.surf.OnCycle (D.surf.slide β (-η)) A' ∧ D.Good A ∧ D.Good A' ∧
      D.fold A' = (D.fold A).rev := by
  have hS := D.isTranslationSurface
  -- the leg before
  obtain ⟨γ', hγ', e', hl', hcr'⟩ : ∃ γ' ∈ D.surf.cyc β, ∃ e', (∃ e₀, D.surf.IsLeg γ' e₀ e') ∧
      D.surf.cross γ' e' = γ := by
    obtain ⟨j, hj⟩ := hγ
    have hn := hc.pos
    obtain ⟨γ', h2⟩ := hc.exists_orbit (n + j - 1)
    obtain ⟨e₀, e', h3, h4⟩ := hc.isLeg_of_orbit hS h2
    refine ⟨γ', ⟨_, h2⟩, e', ⟨e₀, h3⟩, ?_⟩
    rw [Nat.sub_add_cancel (by omega), hc.orbit_add, hj] at h4
    exact (Option.some.inj h4).symm
  obtain ⟨e₀, hl'⟩ := hl'
  have hT' := hl'.entry.hitTime_pos hS
  have hv' := hc.vel_mem hS hγ'
  have hb' : γ'.fwd (D.surf.hitTime γ') = D.ct β.vel k a b := by
    refine hS.regular.inj _ _ e' e hl'.mem' he hl'.hit hp ?_
    rw [hcr, ← h1, ← hcr']
    exact crossed_eq hS (γ'.fwd (D.surf.hitTime γ')) hl'.mem'
  obtain ⟨e₁, e₁', hl, -⟩ := (hc.of_mem hS hγ).isLeg hS
  have hT := hl.entry.hitTime_pos hS
  have a1 := abs_pos.2 hg.1
  have a2 := abs_pos.2 hg.2
  obtain ⟨ε₁, h2, -, h3⟩ := near_abs (-a)
  obtain ⟨ε₂, h4, -, h5⟩ := near_abs (-b)
  obtain ⟨δ, ⟨⟨⟨hs, hs'⟩, hs1⟩, hs2⟩⟩ := ((((ev_of_lt hT).and (ev_of_lt hT')).and
    (ev_of_lt (div_pos h2 (show 0 < 2 * |β.vel.re| by positivity)))).and
    (ev_of_lt (div_pos h4 (show 0 < 2 * |β.vel.im| by positivity)))).exists
  have hδ := hs.1
  have h6 := (lt_div_iff₀ (by positivity)).1 hs1.2
  have h7 := (lt_div_iff₀ (by positivity)).1 hs2.2
  refine sym_of_points hc hu hg (k := k) (y₁ := -a + 2 * |β.vel.re| * δ)
    (y₂ := -b + 2 * |β.vel.im| * δ) ⟨γ, hγ, δ, hδ, hs.2, ?_⟩
    ⟨γ', hγ', D.surf.hitTime γ' - δ, by linarith [hs'.2], by linarith, ?_⟩
    (Or.inr ⟨(h3 _ (by positivity) (by linarith)).2.2 (by positivity),
      (h5 _ (by positivity) (by linarith)).2.2 (by positivity)⟩)
  · rw [h1, ct_fwd]
  · rw [sub_eq_add_neg, ← State.fwd_fwd, hb', ct_fwd]
    congr 1 <;> ring

/-- two leaves on the two sides of a leaf through a regular vertex -/
lemma exists_sym (hc : D.surf.IsCycle β n) (hu : ‖β.vel‖ = 1)
    (hg : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0) (hF : ¬ D.Free β) :
    ∃ ε > 0, ∀ η, 0 < η → η < ε → ∃ A A', D.surf.OnCycle (D.surf.slide β η) A ∧
      D.surf.OnCycle (D.surf.slide β (-η)) A' ∧ D.Good A ∧ D.Good A' ∧
      D.fold A' = (D.fold A).rev := by
  have hS := D.isTranslationSurface
  unfold Free at hF
  push Not at hF
  obtain ⟨γ, hγ, s, hs0, hs, k, y₁, y₂, h1, h2⟩ := hF
  have hv := hc.vel_mem hS hγ
  obtain ⟨e₁, e₁', hl, -⟩ := (hc.of_mem hS hγ).isLeg hS
  have hT := hl.entry.hitTime_pos hS
  have a1 := abs_pos.2 hg.1
  have a2 := abs_pos.2 hg.2
  -- a vertex on a side is on the entry side
  have hin : 0 < s → |y₁| < D.wd k ∧ |y₂| < D.hg k := fun h => by
    have h3 := mem_piece_of_lt_hitTime γ h hs
    refine (D.mem_piece β.vel k y₁ y₂).1 ?_
    rw [← h1]; exact h3
  have hbd : s = 0 → |y₁ + 2 * |β.vel.re| * (D.surf.hitTime γ / 2)| < D.wd k ∧
      |y₂ + 2 * |β.vel.im| * (D.surf.hitTime γ / 2)| < D.hg k := fun h => by
    subst h
    have h3 := mem_piece_of_lt_hitTime γ (half_pos hT) (half_lt_self hT)
    refine (D.mem_piece β.vel k _ _).1 ?_
    rw [← ct_fwd, ← h1, State.fwd_zero]; exact h3
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, h2, rfl⟩ | ⟨rfl, h2, rfl⟩
  · have hs1 : 0 < s := by
      refine lt_of_le_of_ne hs0 fun h => ?_
      subst h
      rw [State.fwd_zero] at h1
      refine hl.entry.not_mem hS.wellFormed ?_
      rw [h1]
      exact (D.mem_piece _ _ _ _).2 ⟨by rw [abs_zero]; exact D.wd_pos k,
        by rw [abs_zero]; exact D.hg_pos k⟩
    exact sym_of_points hc hu hg ⟨γ, hγ, s, hs1, hs, h1.symm⟩
      (by rw [neg_zero]; exact ⟨γ, hγ, s, hs1, hs, h1.symm⟩) (Or.inl ⟨rfl, rfl⟩)
  · have hs1 : s = 0 := by
      by_contra h
      have h3 := (hin (lt_of_le_of_ne hs0 (Ne.symm h))).1
      rw [h2] at h3; exact lt_irrefl _ h3
    have h3 := (hbd hs1).1
    subst hs1
    rw [State.fwd_zero] at h1
    have hw := D.wd_pos 2
    have h4 : y₁ = -D.wd 2 := by
      rcases (abs_eq hw.le).1 h2 with h4 | h4
      · rw [h4, abs_lt] at h3
        have : 0 < 2 * |β.vel.re| * (D.surf.hitTime γ / 2) := by positivity
        linarith [h3.2]
      · exact h4
    subst h4
    obtain ⟨e, h5, h6, h7⟩ := D.cross_H (v := β.vel) (k := 2) (ς := 1) (y₂ := 0) (Or.inl rfl)
      (by rw [abs_zero]; exact D.hg_pos 2)
    rw [one_mul] at h6 h7
    refine sym_of_side hc hu hg hγ (k := 2) (a := D.wd 2) (b := 0) (by rw [neg_zero]; exact h1)
      h5 h6 ?_
    rw [h7, neg_zero, neg_one_mul]; rfl
  · have hs1 : s = 0 := by
      by_contra h
      have h3 := (hin (lt_of_le_of_ne hs0 (Ne.symm h))).2
      rw [h2] at h3; exact lt_irrefl _ h3
    have h3 := (hbd hs1).2
    subst hs1
    rw [State.fwd_zero] at h1
    have hw := D.hg_pos 1
    have h4 : y₂ = -D.hg 1 := by
      rcases (abs_eq hw.le).1 h2 with h4 | h4
      · rw [h4, abs_lt] at h3
        have : 0 < 2 * |β.vel.im| * (D.surf.hitTime γ / 2) := by positivity
        linarith [h3.2]
      · exact h4
    subst h4
    obtain ⟨e, h5, h6, h7⟩ := D.cross_V (v := β.vel) (k := 1) (ς := 1) (y₁ := 0) (Or.inl rfl)
      (by rw [abs_zero]; exact D.wd_pos 1)
    rw [one_mul] at h6 h7
    refine sym_of_side hc hu hg hγ (k := 1) (a := 0) (b := D.hg 1) (by rw [neg_zero]; exact h1)
      h5 h6 ?_
    rw [h7, neg_zero, neg_one_mul]; rfl

section

variable (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented)
include hQ hL

/-- the leaves near a leaf that is free fold to its family -/
lemma nearC_of_free (hc : D.surf.IsCycle β n) (hu : ‖β.vel‖ = 1)
    (hg : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0) (hF : D.Free β) {A : State (Fin 3)}
    (hA : D.surf.OnCycle β A) (h : D.Good A) : D.NearC β (D.fold A) := by
  obtain ⟨ε₁, h1, h2⟩ := exists_free hc
  obtain ⟨ε₂, h3, h4⟩ := side_const hQ hL hc hu hg
  refine ⟨min ε₁ ε₂, lt_min h1 h3, fun η _ hη => ?_⟩
  have g1 := hη.trans_le (min_le_left _ _)
  have g2 := hη.trans_le (min_le_right _ _)
  refine ⟨(h2 η g1).1, (h2 η g1).2 (Or.inr hF), fun A' hA' h' => ?_⟩
  refine h4 0 η (by rwa [abs_zero]) g2 (fun z hz => (h2 z ?_).2 (Or.inr hF)) A A'
    (by rwa [slide_zero]) hA' h h'
  rw [abs_lt] at g1 ⊢
  rcases mem_uIcc.1 hz with h | h <;> constructor <;> linarith

/-- the free leaves near any leaf off the axes fold to one family -/
lemma exists_nearC (hc : D.surf.IsCycle β n) (hu : ‖β.vel‖ = 1)
    (hg : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0) : ∃ b, D.NearC β b := by
  have hS := D.isTranslationSurface
  by_cases hF : D.Free β
  · obtain ⟨A, hA, h⟩ := exists_good hc hg
    exact ⟨_, nearC_of_free hQ hL hc hu hg hF hA h⟩
  obtain ⟨ε₁, h1, h2⟩ := exists_free hc
  obtain ⟨ε₂, h3, h4⟩ := side_const hQ hL hc hu hg
  obtain ⟨ε₃, h5, h6⟩ := exists_sym hc hu hg hF
  have hm : 0 < min ε₁ (min ε₂ ε₃) := lt_min h1 (lt_min h3 h5)
  have m1 := min_le_left ε₁ (min ε₂ ε₃)
  have m2 := (min_le_right ε₁ (min ε₂ ε₃)).trans (min_le_left _ _)
  have m3 := (min_le_right ε₁ (min ε₂ ε₃)).trans (min_le_right _ _)
  obtain ⟨A₁, A₂, h7, h8, h9, h10, h11⟩ := h6 (min ε₁ (min ε₂ ε₃) / 2) (half_pos hm) (by linarith)
  have hab : |min ε₁ (min ε₂ ε₃) / 2| < min ε₁ (min ε₂ ε₃) := by
    rw [abs_of_pos (half_pos hm)]; exact half_lt_self hm
  -- the leaves on one side
  have key : ∀ η η', 0 < η * η' → |η| < min ε₁ (min ε₂ ε₃) → |η'| < min ε₁ (min ε₂ ε₃) →
      ∀ A A', D.surf.OnCycle (D.surf.slide β η) A → D.surf.OnCycle (D.surf.slide β η') A' →
        D.Good A → D.Good A' → D.tab.billiard.SameFam (D.fold A) (D.fold A') := by
    intro η η' hs hη hη'
    refine h4 η η' (hη.trans_le m2) (hη'.trans_le m2) fun z hz => ?_
    rw [abs_lt] at hη hη'
    refine (h2 z (by
      rw [abs_lt]; rcases mem_uIcc.1 hz with h | h <;> constructor <;> linarith)).2 (Or.inl ?_)
    rintro rfl
    rcases mem_uIcc.1 hz with h | h
    · nlinarith [mul_nonneg (neg_nonneg.2 h.1) h.2]
    · nlinarith [mul_nonneg (neg_nonneg.2 h.1) h.2]
  have hs1 := key (min ε₁ (min ε₂ ε₃) / 2) (min ε₁ (min ε₂ ε₃) / 2)
    (mul_pos (half_pos hm) (half_pos hm)) hab hab A₁ A₁ h7 h7 h9 h9
  have hab' : |-(min ε₁ (min ε₂ ε₃) / 2)| < min ε₁ (min ε₂ ε₃) := by rwa [abs_neg]
  have hs2 := key (-(min ε₁ (min ε₂ ε₃) / 2)) (-(min ε₁ (min ε₂ ε₃) / 2))
    (by rw [neg_mul_neg]; exact mul_pos (half_pos hm) (half_pos hm)) hab' hab' A₂ A₂ h8 h8 h10 h10
  have h12 : D.tab.billiard.SameFam (D.fold A₁) (D.fold A₂) :=
    sameFam_of_reversal hs1.1 hs2.1 h11
  refine ⟨D.fold A₁, _, hm, fun η hη0 hη => ⟨(h2 η (hη.trans_le m1)).1,
    (h2 η (hη.trans_le m1)).2 (Or.inl hη0), fun A hA h => ?_⟩⟩
  rcases lt_or_gt_of_ne hη0 with h0 | h0
  · exact h12.trans (key _ _ (mul_pos_of_neg_of_neg (neg_lt_zero.2 (half_pos hm)) h0) hab' hη
      A₂ A h8 hA h10 h)
  · exact key _ _ (mul_pos (half_pos hm) h0) hab hη A₁ A h7 hA h9 h

omit hQ hL in
/-- the family is determined by the leaf -/
lemma NearC.uniq (hc : D.surf.IsCycle β n) (hg : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0) {b b' : State Unit}
    (h : D.NearC β b) (h' : D.NearC β b') : D.tab.billiard.SameFam b b' := by
  have hS := D.isTranslationSurface
  obtain ⟨ε, h1, h2⟩ := h
  obtain ⟨ε', h3, h4⟩ := h'
  have hm := lt_min h1 h3
  have hη : |min ε ε' / 2| < min ε ε' := by rw [abs_of_pos (half_pos hm)]; exact half_lt_self hm
  have g1 := h2 _ (half_pos hm).ne' (hη.trans_le (min_le_left _ _))
  have g2 := h4 _ (half_pos hm).ne' (hη.trans_le (min_le_right _ _))
  obtain ⟨A, h5, h6⟩ := exists_good (g1.1.isCycle hS hc) hg
  exact (g1.2.2 A h5 h6).trans (g2.2.2 A h5 h6).symm

/-- the family does not change along a band -/
lemma nearC_const (hc : D.surf.IsCycle β n) (hu : ‖β.vel‖ = 1)
    (hg : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0) {η : ℝ} (hη : ∀ η' ∈ uIcc 0 η, D.surf.Band β η')
    {b b' : State Unit} (h : D.NearC β b) (h' : D.NearC (D.surf.slide β η) b') :
    D.tab.billiard.SameFam b b' := by
  have hS := D.isTranslationSurface
  have hcs : ∀ x ∈ uIcc 0 η, D.surf.IsCycle (D.surf.slide β x) n := fun x hx =>
    (hη x hx).isCycle hS hc
  have key := (isPreconnected_uIcc (a := (0 : ℝ)) (b := η)).induction₂'
    (fun x y => ∀ b b', D.NearC (D.surf.slide β x) b → D.NearC (D.surf.slide β y) b' →
      D.tab.billiard.SameFam b b') (fun x hx => ?_)
    (fun x y z _ hy _ h1 h2 b b' hb hb' => ?_) (left_mem_uIcc (a := (0 : ℝ)) (b := η))
    (right_mem_uIcc (a := (0 : ℝ)) (b := η))
  · exact key b b' (by rwa [slide_zero]) h'
  · obtain ⟨b₀, h1⟩ := exists_nearC hQ hL (hcs x hx) hu hg
    have h1' := h1
    obtain ⟨ε, h2, h3⟩ := h1'
    have hev : ∀ᶠ y in 𝓝[uIcc 0 η] x, |y - x| < ε :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds x h2)
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hy'
    have hloc : ∀ b', D.NearC (D.surf.slide β y) b' → D.tab.billiard.SameFam b₀ b' := by
      intro b' hb'
      by_cases hxy : y = x
      · subst hxy
        exact NearC.uniq (hcs _ hx) hg h1 hb'
      obtain ⟨ε', h4, h5⟩ := hb'
      have hd : y - x ≠ 0 := sub_ne_zero.2 hxy
      have ht : 0 < min ε' (ε - |y - x|) / 2 := half_pos (lt_min h4 (by linarith))
      have ht1 : min ε' (ε - |y - x|) / 2 < ε' := by
        linarith [min_le_left ε' (ε - |y - x|)]
      have ht2 : min ε' (ε - |y - x|) / 2 < ε - |y - x| := by
        linarith [min_le_right ε' (ε - |y - x|)]
      obtain ⟨z, hz0, hz1, hz2, hz3⟩ : ∃ z, z ≠ 0 ∧ |z| < ε' ∧ y - x + z ≠ 0 ∧
          |y - x + z| < ε := by
        rcases lt_or_gt_of_ne hd with h6 | h6
        · rw [abs_of_neg h6] at ht ht1 ht2
          refine ⟨-(min ε' (ε - -(y - x)) / 2), by linarith, ?_, by linarith, ?_⟩
          · rwa [abs_neg, abs_of_pos ht]
          · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos h6] at ht ht1 ht2
          refine ⟨min ε' (ε - (y - x)) / 2, by linarith, ?_, by linarith, ?_⟩
          · rwa [abs_of_pos ht]
          · rw [abs_of_pos (by linarith)]; linarith
      have g1 := h3 (y - x + z) hz2 hz3
      have g2 := h5 z hz0 hz1
      have e1 : D.surf.slide (D.surf.slide β x) (y - x + z) =
          D.surf.slide (D.surf.slide β y) z := by
        rw [slide_slide' hS hc (hη x hx), slide_slide' hS hc (hη y hy')]
        congr 1; ring
      obtain ⟨A, h6, h7⟩ := exists_good (g2.1.isCycle hS (hcs y hy')) hg
      exact (g1.2.2 A (by rw [e1]; exact h6) h7).trans (g2.2.2 A h6 h7).symm
    constructor
    · intro b b' hb hb'
      exact (NearC.uniq (hcs x hx) hg hb h1).trans (hloc b' hb')
    · intro b b' hb hb'
      exact (hloc b hb).symm.trans (NearC.uniq (hcs x hx) hg h1 hb')
  · obtain ⟨b₀, hb₀⟩ := exists_nearC hQ hL (hcs y hy) hu hg
    exact (h1 b b₀ hb hb₀).trans (h2 b₀ b' hb₀ hb')

omit hQ hL in
/-- the leaf of the reversed state has the same family -/
lemma nearC_rev {β' : State (Fin 3)} {n' : ℕ} (hc : D.surf.IsCycle β n)
    (hc' : D.surf.IsCycle β' n') (hu : ‖β.vel‖ = 1) (hg : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0)
    {A : State (Fin 3)} (hA : D.surf.OnCycle β A) (hA' : D.surf.OnCycle β' A.rev) (h : D.Good A)
    {b b' : State Unit} (hb : D.NearC β b) (hb' : D.NearC β' b') :
    D.tab.billiard.SameFam b b' := by
  have hS := D.isTranslationSurface
  have hv0 : β.vel ≠ 0 := fun h => hg.1 (by rw [h]; rfl)
  have hv := hA.vel hS hc
  have hv' : β'.vel = -β.vel := by
    rw [← hA'.vel hS hc', ← hv]; rfl
  obtain ⟨ρ, h1, h2⟩ := onCycle_near hS hc hA
  obtain ⟨ρ', h3, h4⟩ := onCycle_near hS hc' hA'
  obtain ⟨y₁, y₂, h5, h6, h7, h8, h9⟩ := h
  rw [hv] at h5
  obtain ⟨ρ'', h10, h11⟩ := good_near (v := β.vel) h6 h7 h8 h9
  obtain ⟨ε, h12, h13⟩ := hb
  obtain ⟨ε', h14, h15⟩ := hb'
  have hm : 0 < min (min ρ ρ') (min ρ'' (min ε ε')) :=
    lt_min (lt_min h1 h3) (lt_min h10 (lt_min h12 h14))
  obtain ⟨η, hη, hη'⟩ : ∃ η, 0 < η ∧ η < min (min ρ ρ') (min ρ'' (min ε ε')) :=
    ⟨_, half_pos hm, half_lt_self hm⟩
  have m1 := hη'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have m2 := hη'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have m3 := hη'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have m4 := hη'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have m5 := hη'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hab : |η| = η := abs_of_pos hη
  have g1 := (h2 (tv β.vel η) (by rwa [tv_norm hu, hab])).2
  have g2 := (h4 (tv β.vel η) (by rwa [tv_norm hu, hab])).2
  rw [tv_im hv0] at g1
  have e1 : (tv β.vel η / β'.vel).im = -η := by
    rw [hv', div_neg, Complex.neg_im, tv_im hv0]
  rw [e1] at g2
  have hG : D.Good (A.disp (tv β.vel η)) := by
    rw [h5, ct_disp]; exact (h11 η (by rwa [hab])).1
  have hgv : (A.disp (tv β.vel η)).vel.re ≠ 0 ∧ (A.disp (tv β.vel η)).vel.im ≠ 0 := by
    show A.vel.re ≠ 0 ∧ A.vel.im ≠ 0
    rw [hv]; exact hg
  obtain ⟨g3, g4⟩ := fold_rev hG hgv
  have g5 : A.rev.disp (tv β.vel η) = (A.disp (tv β.vel η)).rev := rfl
  rw [g5] at g2
  have g6 := (h13 η hη.ne' (by rwa [hab])).2.2 _ g1 hG
  have g7 := (h15 (-η) (neg_ne_zero.2 hη.ne') (by rwa [abs_neg, hab])).2.2 _ g2 g3
  rw [g4] at g7
  exact (g6.trans (sameFam_of_reversal g6.2.1 g7.2.1 rfl)).trans g7.symm

/-- **the trajectories of one cylinder of the surface fold to one billiard family** -/
theorem fold_sameFam {A A' : State (Fin 3)} (h : D.surf.SameFam A A')
    (hg : A.vel.re ≠ 0 ∧ A.vel.im ≠ 0) (hA : D.Good A) (hA' : D.Good A')
    (hf : D.fold A ∈ D.tab.billiard.periodicStates)
    (hf' : D.fold A' ∈ D.tab.billiard.periodicStates) :
    D.tab.billiard.SameFam (D.fold A) (D.fold A') := by
  have hS := D.isTranslationSurface
  have hAA := h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨β, n, hc, hv, s, hs0, hs, h4⟩ := exists_cycle_of_periodic hS h1
  have hu : ‖β.vel‖ = 1 := by rw [hv]; exact h1.2.2.1
  rw [← hv] at hg
  have h5 : D.surf.OnCycle β A := ⟨β, mem_cyc_self _ β, s, hs0, hs, h4⟩
  have h6 := nearC_of_free hQ hL hc hu hg (free_of_mem hQ hL hc hu hg h5 hA hf) h5 hA
  have h7 : D.surf.InBand β A' := by
    refine (inBand_of_eqvGen hS hc h3).1 ?_
    show D.surf.InBand β A
    rw [h4]; exact inBand_fwd _ hs0 hs
  rcases h7 with ⟨η, h7, h8⟩ | ⟨η, h7, h8⟩
  · have hc' := (h7 η right_mem_uIcc).isCycle hS hc
    have hg' : (D.surf.slide β η).vel.re ≠ 0 ∧ (D.surf.slide β η).vel.im ≠ 0 := hg
    have h9 := nearC_of_free hQ hL hc' hu hg' (free_of_mem hQ hL hc' hu hg' h8 hA' hf') h8 hA'
    exact nearC_const hQ hL hc hu hg h7 h6 h9
  · have hc' := (h7 η right_mem_uIcc).isCycle hS hc
    have hg' : (D.surf.slide β η).vel.re ≠ 0 ∧ (D.surf.slide β η).vel.im ≠ 0 := hg
    obtain ⟨b, h9⟩ := exists_nearC hQ hL hc' hu hg'
    obtain ⟨β₂, n₂, hc₂, hv₂, s₂, hs₂0, hs₂, h10⟩ := exists_cycle_of_periodic hS h2
    have hu₂ : ‖β₂.vel‖ = 1 := by rw [hv₂]; exact h2.2.2.1
    have hg₂ : β₂.vel.re ≠ 0 ∧ β₂.vel.im ≠ 0 := by
      rw [hv₂]
      rcases vel_of_sameFam hS hAA with h | h <;> rw [h, ← hv]
      · exact hg
      · exact ⟨neg_ne_zero.2 hg.1, neg_ne_zero.2 hg.2⟩
    have h11 : D.surf.OnCycle β₂ A' := ⟨β₂, mem_cyc_self _ β₂, s₂, hs₂0, hs₂, h10⟩
    have h12 := nearC_of_free hQ hL hc₂ hu₂ hg₂ (free_of_mem hQ hL hc₂ hu₂ hg₂ h11 hA' hf') h11 hA'
    exact (nearC_const hQ hL hc hu hg h7 h6 h9).trans
      (nearC_rev hc₂ hc' hu₂ hg₂ h11 h8 hA' h12 h9).symm

end

end Dims
end PolySystem
end RationalBilliards
