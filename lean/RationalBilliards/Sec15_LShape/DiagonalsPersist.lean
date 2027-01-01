/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.CylinderCountZeroMarked
import RationalBilliards.Sec15_LShape.LegsUnderDeformation

/-!
# Finitely many diagonals persist under a change of the table

A generalized diagonal off the axes, unfolded, is a point that depends on the table only plus the
time times the first direction; so it persists when the table changes little (`Dims.diag_persist`).
"A finite list persists on an open subbox, by transversality" (`diagPersist_of_finite`). Used in
the proof of Theorem 15.1. Paper: tex 6007–6008.
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem
namespace Dims

section Leg

variable {D : Dims} {x y α β t : ℝ} {m : Fin 11}

lemma opt_persist {Ω : Type*} [TopologicalSpace Ω] {o : Ω} {E : Ω → Dims} (hE : CtsAt E o)
    {X Y α β : Ω → ℝ} (hX : ContinuousAt X o) (hY : ContinuousAt Y o) (hα : ContinuousAt α o)
    (hβ : ContinuousAt β o) (h0 : Opt (E o) m (X o) (Y o) (α o) (β o)) :
    ∀ᶠ w in 𝓝 o, Opt (E w) m (X w) (Y w) (α w) (β w) := by
  have c0 : ContinuousAt (fun _ : Ω => (0 : ℝ)) o := continuousAt_const
  have k1 := pers c0 hX
  have k2 := pers hX (hE.a₀.add hE.a₁)
  have k3 := pers c0 hY
  have k4 := pers hY hE.b₀
  have k5 := pers hX hE.a₀
  have k6 := pers hY (hE.b₀.add hE.b₁)
  have k7 := pers hα c0
  have k8 := pers c0 hα
  have k9 := pers hβ c0
  have k10 := pers c0 hβ
  have k11 := pers hE.a₀ hX
  have k12 := pers hE.b₀ hY
  simp only [Pi.add_apply] at k2 k6
  filter_upwards [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12] with w l1 l2 l3 l4 l5 l6 l7 l8
    l9 l10 l11 l12
  unfold Opt at h0 ⊢
  rcases h0 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, or_false, false_or]
  · exact ⟨l10 h.1, l1 h.2.1, l2 h.2.2⟩
  · exact ⟨l7 h.1, l3 h.2.1, l4 h.2.2⟩
  · exact ⟨l9 h.1, l11 h.2.1, l2 h.2.2⟩
  · exact ⟨l7 h.1, l12 h.2.1, l6 h.2.2⟩
  · exact ⟨l9 h.1, l1 h.2.1, l5 h.2.2⟩
  · exact ⟨l8 h.1, l3 h.2.1, l6 h.2.2⟩
  · exact ⟨l8 h.1, l10 h.2⟩
  · exact ⟨l7 h.1, l10 h.2⟩
  · exact ⟨l7 h.1, l9 h.2⟩
  · exact ⟨l7 h.1, l9 h.2⟩
  · exact ⟨l8 h.1, l9 h.2⟩

lemma pos_add (x y α β s : ℝ) : (⟨x, y⟩ : ℂ) + s • (⟨α, β⟩ : ℂ) = ⟨x + s * α, y + s * β⟩ := by
  apply Complex.ext <;> simp

/-- the end of a leg -/
lemma leg_end (hQ : D.tab.IsPolygonalDomain) (hα : α ≠ 0) (ht : 0 < t)
    (hin : ∀ s, 0 < s → s < t → D.Cin (x + s * α) (y + s * β))
    (heq : D.Eqt m (x + t * α) (y + t * β))
    (hopt : D.Opt m (x + t * α) (y + t * β) (-α) (-β)) :
    D.tab.billiard.hitTime ⟨(), ⟨x, y⟩, ⟨α, β⟩⟩ = t ∧
      D.tab.billiard.hitPoint ⟨(), ⟨x, y⟩, ⟨α, β⟩⟩ = ⟨x + t * α, y + t * β⟩ := by
  have hv : (⟨(), ⟨x, y⟩, ⟨α, β⟩⟩ : State Unit).vel ≠ 0 := fun h => hα (congrArg Complex.re h)
  have h1 : D.tab.billiard.hitTime ⟨(), ⟨x, y⟩, ⟨α, β⟩⟩ = t := by
    refine hitTime_eq_of hQ.billiard_wellFormed _ hv ht (fun s hs0 hs => ?_) ?_
    · show (⟨x, y⟩ : ℂ) + s • (⟨α, β⟩ : ℂ) ∈ D.tab.carrier
      rw [pos_add]; exact cin_iff.2 (hin s hs0 hs)
    · show ¬ (⟨x, y⟩ : ℂ) + t • (⟨α, β⟩ : ℂ) ∈ D.tab.carrier
      rw [pos_add]; exact fun h => not_cin heq hopt (cin_iff.1 h)
  refine ⟨h1, ?_⟩
  unfold hitPoint
  rw [h1]
  exact pos_add x y α β t

lemma bstep_V (hQ : D.tab.IsPolygonalDomain) {st : State Unit} {x y α β : ℝ}
    (hp : D.tab.billiard.hitPoint st = ⟨x, y⟩) (hv : st.vel = ⟨α, β⟩) (h : D.OnV x y) :
    D.tab.billiard.step st = some ⟨(), ⟨x, y⟩, ⟨-α, β⟩⟩ := by
  obtain ⟨e, he, h1, h2⟩ := D.wall_V h α β
  have h3 := PolySystem.step_eq hQ.billiard_wellFormed st
    (fun m hm => absurd hm (Finset.notMem_empty _)) he (by rw [hp]; exact h1)
  rw [h3, ← h2, hp, hv]
  rfl

lemma bstep_H (hQ : D.tab.IsPolygonalDomain) {st : State Unit} {x y α β : ℝ}
    (hp : D.tab.billiard.hitPoint st = ⟨x, y⟩) (hv : st.vel = ⟨α, β⟩) (h : D.OnH x y) :
    D.tab.billiard.step st = some ⟨(), ⟨x, y⟩, ⟨α, -β⟩⟩ := by
  obtain ⟨e, he, h1, h2⟩ := D.wall_H h α β
  have h3 := PolySystem.step_eq hQ.billiard_wellFormed st
    (fun m hm => absurd hm (Finset.notMem_empty _)) he (by rw [hp]; exact h1)
  rw [h3, ← h2, hp, hv]
  rfl

/-- (D) the vertical wall `m` with the equation `x = c` -/
structure IsV (m : Fin 11) (c : Dims → ℝ) : Prop where
  cts : ∀ {Ω : Type} [TopologicalSpace Ω] {o : Ω} {E : Ω → Dims}, CtsAt E o →
    ContinuousAt (fun w => c (E w)) o
  eqt : ∀ D y, Eqt D m (c D) y
  on : ∀ D x y α β, Eqt D m x y → Opt D m x y α β → D.OnV x y
  opt : ∀ D x y α β β', Opt D m x y α β → Opt D m x y α β'

/-- (D) the horizontal wall `m` with the equation `y = c` -/
structure IsH (m : Fin 11) (c : Dims → ℝ) : Prop where
  cts : ∀ {Ω : Type} [TopologicalSpace Ω] {o : Ω} {E : Ω → Dims}, CtsAt E o →
    ContinuousAt (fun w => c (E w)) o
  eqt : ∀ D x, Eqt D m x (c D)
  on : ∀ D x y α β, Eqt D m x y → Opt D m x y α β → D.OnH x y
  opt : ∀ D x y α α' β, Opt D m x y α β → Opt D m x y α' β

lemma exists_isV (ht : 0 < t) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hin : ∀ s, 0 < s → s < t → D.Cin (x - s * α) (y - s * β)) (h : D.OnV x y) :
    ∃ m c, IsV m c ∧ x = c D ∧ D.Opt m x y (-α) (-β) := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · refine ⟨5, fun _ => 0, ⟨fun _ => continuousAt_const, fun _ _ => by simp [Eqt], ?_, ?_⟩, h,
      opt_of_end ht hα hβ hin (by simp [Eqt, h]) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Eqt, Opt, OnV, Fin.isValue, Fin.reduceEq, true_and, false_and, or_false, false_or,
        false_implies, true_implies]
    · exact fun D x y α β h1 h2 => Or.inl ⟨h1, h2.2⟩
    · exact fun D x y α β β' h1 => h1
    · exact h'
  · refine ⟨1, fun D => D.a₀ + D.a₁, ⟨fun h => h.a₀.add h.a₁, fun _ _ => by simp [Eqt], ?_, ?_⟩, h,
      opt_of_end ht hα hβ hin (by simp [Eqt, h]) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Eqt, Opt, OnV, Fin.isValue, Fin.reduceEq, true_and, false_and, or_false, false_or,
        false_implies, true_implies]
    · exact fun D x y α β h1 h2 => Or.inr (Or.inl ⟨h1, h2.2⟩)
    · exact fun D x y α β β' h1 => h1
    · exact h'
  · refine ⟨3, fun D => D.a₀, ⟨fun h => h.a₀, fun _ _ => by simp [Eqt], ?_, ?_⟩, h,
      opt_of_end ht hα hβ hin (by simp [Eqt, h]) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Eqt, Opt, OnV, Fin.isValue, Fin.reduceEq, true_and, false_and, or_false, false_or,
        false_implies, true_implies]
    · exact fun D x y α β h1 h2 => Or.inr (Or.inr ⟨h1, h2.2⟩)
    · exact fun D x y α β β' h1 => h1
    · exact h'

lemma exists_isH (ht : 0 < t) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hin : ∀ s, 0 < s → s < t → D.Cin (x - s * α) (y - s * β)) (h : D.OnH x y) :
    ∃ m c, IsH m c ∧ y = c D ∧ D.Opt m x y (-α) (-β) := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · refine ⟨0, fun _ => 0, ⟨fun _ => continuousAt_const, fun _ _ => by simp [Eqt], ?_, ?_⟩, h,
      opt_of_end ht hα hβ hin (by simp [Eqt, h]) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Eqt, Opt, OnH, Fin.isValue, Fin.reduceEq, true_and, false_and, or_false, false_or,
        false_implies, true_implies]
    · exact fun D x y α β h1 h2 => Or.inl ⟨h1, h2.2⟩
    · exact fun D x y α α' β h1 => h1
    · exact h'
  · refine ⟨4, fun D => D.b₀ + D.b₁, ⟨fun h => h.b₀.add h.b₁, fun _ _ => by simp [Eqt], ?_, ?_⟩, h,
      opt_of_end ht hα hβ hin (by simp [Eqt, h]) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Eqt, Opt, OnH, Fin.isValue, Fin.reduceEq, true_and, false_and, or_false, false_or,
        false_implies, true_implies]
    · exact fun D x y α β h1 h2 => Or.inr (Or.inl ⟨h1, h2.2⟩)
    · exact fun D x y α α' β h1 => h1
    · exact h'
  · refine ⟨2, fun D => D.b₀, ⟨fun h => h.b₀, fun _ _ => by simp [Eqt], ?_, ?_⟩, h,
      opt_of_end ht hα hβ hin (by simp [Eqt, h]) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Eqt, Opt, OnH, Fin.isValue, Fin.reduceEq, true_and, false_and, or_false, false_or,
        false_implies, true_implies]
    · exact fun D x y α β h1 h2 => Or.inr (Or.inr ⟨h1, h2.2⟩)
    · exact fun D x y α α' β h1 => h1
    · exact h'

/-- a leg from a wall or corner has positive length and stays inside -/
lemma hit_pos (hQ : D.tab.IsPolygonalDomain) (hα : α ≠ 0) (heq : D.Eqt m x y)
    (hopt : D.Opt m x y α β) : 0 < D.tab.billiard.hitTime ⟨(), ⟨x, y⟩, ⟨α, β⟩⟩ ∧
      ∀ s, 0 < s → s < D.tab.billiard.hitTime ⟨(), ⟨x, y⟩, ⟨α, β⟩⟩ →
        D.Cin (x + s * α) (y + s * β) := by
  have hv : (⟨(), ⟨x, y⟩, ⟨α, β⟩⟩ : State Unit).vel ≠ 0 := fun h => hα (congrArg Complex.re h)
  have hE : CtsAt (fun _ : Unit => D) () :=
    ⟨continuousAt_const, continuousAt_const, continuousAt_const, continuousAt_const⟩
  obtain ⟨δ, hδ, h1⟩ := start_local hE (X := fun _ => x) (Y := fun _ => y) (α := fun _ => α)
    (β := fun _ => β) continuousAt_const continuousAt_const continuousAt_const continuousAt_const
    hopt (Eventually.of_forall fun _ => heq)
  have h2 := h1.self_of_nhds
  have h3 : δ / 2 ≤ D.tab.billiard.hitTime ⟨(), ⟨x, y⟩, ⟨α, β⟩⟩ := by
    refine le_hitTime hQ.billiard_wellFormed _ hv fun s hs0 hs => ?_
    show (⟨x, y⟩ : ℂ) + s • (⟨α, β⟩ : ℂ) ∈ D.tab.carrier
    rw [pos_add]; exact cin_iff.2 (h2 s hs0 (by linarith))
  refine ⟨by linarith, fun s hs0 hs => ?_⟩
  have h4 := mem_piece_of_lt_hitTime (S := D.tab.billiard) ⟨(), ⟨x, y⟩, ⟨α, β⟩⟩ hs0 hs
  have h5 : (⟨x, y⟩ : ℂ) + s • (⟨α, β⟩ : ℂ) ∈ D.tab.carrier := h4
  rw [pos_add] at h5
  exact cin_iff.1 h5

end Leg

/-! ### Unfolding a trajectory, uniformly in the table -/

section Family

variable {Z : Type} [TopologicalSpace Z] {E : Z → Dims} {P : Z → ℂ} {z₁ : Z} {w₁ : ℂ}

/-- (D) after `l` reflections, for all tables and directions near the given ones: the trajectory has
hit the same wall `m`, and its position is unfolded with the signs `σ` -/
def Inv (E : Z → Dims) (P : Z → ℂ) (z₁ : Z) (w₁ : ℂ) (l : ℕ) : Prop :=
  ∃ (X Y T : Z × ℂ → ℝ) (σ₁ σ₂ : ℝ) (O₁ O₂ : Z → ℝ) (m : Fin 11),
    σ₁ * σ₁ = 1 ∧ σ₂ * σ₂ = 1 ∧ ContinuousAt X (z₁, w₁) ∧ ContinuousAt Y (z₁, w₁) ∧
    ContinuousAt T (z₁, w₁) ∧ ContinuousAt O₁ z₁ ∧ ContinuousAt O₂ z₁ ∧
    Opt (E z₁) m (X (z₁, w₁)) (Y (z₁, w₁)) (σ₁ * w₁.re) (σ₂ * w₁.im) ∧
    ∀ᶠ w in 𝓝 (z₁, w₁), Eqt (E w.1) m (X w) (Y w) ∧
      (E w.1).tab.billiard.orbit ⟨(), P w.1, w.2⟩ l =
        some ⟨(), ⟨X w, Y w⟩, ⟨σ₁ * w.2.re, σ₂ * w.2.im⟩⟩ ∧
      ∑ j ∈ Finset.range l, (E w.1).tab.billiard.segLength
        ((E w.1).tab.billiard.orbit ⟨(), P w.1, w.2⟩ j) = T w * ‖w.2‖ ∧
      σ₁ * X w = O₁ w.1 + T w * w.2.re ∧ σ₂ * Y w = O₂ w.1 + T w * w.2.im

lemma norm_sign {σ₁ σ₂ : ℝ} (h1 : σ₁ * σ₁ = 1) (h2 : σ₂ * σ₂ = 1) (w : ℂ) :
    ‖(⟨σ₁ * w.re, σ₂ * w.im⟩ : ℂ)‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  linear_combination (w.re * w.re) * h1 + (w.im * w.im) * h2

lemma ctsAt_fst (hE : CtsAt E z₁) : CtsAt (fun w : Z × ℂ => E w.1) (z₁, w₁) := by
  have hf : ContinuousAt (Prod.fst : Z × ℂ → Z) (z₁, w₁) := continuousAt_fst
  exact ⟨ContinuousAt.comp (g := fun z => (E z).a₀) (x := (z₁, w₁)) hE.a₀ hf,
    ContinuousAt.comp (g := fun z => (E z).a₁) (x := (z₁, w₁)) hE.a₁ hf,
    ContinuousAt.comp (g := fun z => (E z).b₀) (x := (z₁, w₁)) hE.b₀ hf,
    ContinuousAt.comp (g := fun z => (E z).b₁) (x := (z₁, w₁)) hE.b₁ hf⟩

lemma inv_zero (hP : ContinuousAt P z₁) {m : Fin 11}
    (heq : ∀ᶠ z in 𝓝 z₁, Eqt (E z) m (P z).re (P z).im)
    (hopt : Opt (E z₁) m (P z₁).re (P z₁).im w₁.re w₁.im) : Inv E P z₁ w₁ 0 := by
  have hf : ContinuousAt (Prod.fst : Z × ℂ → Z) (z₁, w₁) := continuousAt_fst
  have hP' : ContinuousAt (fun w : Z × ℂ => P w.1) (z₁, w₁) :=
    ContinuousAt.comp (x := (z₁, w₁)) hP hf
  refine ⟨fun w => (P w.1).re, fun w => (P w.1).im, fun _ => 0, 1, 1, fun z => (P z).re,
    fun z => (P z).im, m, one_mul 1, one_mul 1, Complex.continuous_re.continuousAt.comp hP',
    Complex.continuous_im.continuousAt.comp hP', continuousAt_const,
    Complex.continuous_re.continuousAt.comp hP, Complex.continuous_im.continuousAt.comp hP,
    by simpa using hopt, ?_⟩
  filter_upwards [hf.eventually heq] with w hw
  refine ⟨hw, ?_, by simp, by simp, by simp⟩
  show some _ = some _
  simp only [one_mul]

lemma inv_succ (hE : CtsAt E z₁) (hQ : ∀ᶠ z in 𝓝 z₁, (E z).tab.IsPolygonalDomain)
    (hre : w₁.re ≠ 0) (him : w₁.im ≠ 0) {l : ℕ} (h : Inv E P z₁ w₁ l)
    (hs : ((E z₁).tab.billiard.orbit ⟨(), P z₁, w₁⟩ (l + 1)).isSome) : Inv E P z₁ w₁ (l + 1) := by
  obtain ⟨X, Y, T, σ₁, σ₂, O₁, O₂, m, s1, s2, hX, hY, hT, hO₁, hO₂, hopt, hev⟩ := h
  have hE' : CtsAt (fun w : Z × ℂ => E w.1) (z₁, w₁) := ctsAt_fst hE
  have hf : ContinuousAt (Prod.fst : Z × ℂ → Z) (z₁, w₁) := continuousAt_fst
  have hg : ContinuousAt (Prod.snd : Z × ℂ → ℂ) (z₁, w₁) := continuousAt_snd
  have hr : ContinuousAt (fun w : Z × ℂ => w.2.re) (z₁, w₁) :=
    Complex.continuous_re.continuousAt.comp hg
  have hi : ContinuousAt (fun w : Z × ℂ => w.2.im) (z₁, w₁) :=
    Complex.continuous_im.continuousAt.comp hg
  have hα : ContinuousAt (fun w : Z × ℂ => σ₁ * w.2.re) (z₁, w₁) := continuousAt_const.mul hr
  have hβ : ContinuousAt (fun w : Z × ℂ => σ₂ * w.2.im) (z₁, w₁) := continuousAt_const.mul hi
  have n1 : σ₁ ≠ 0 := fun h => by rw [h, zero_mul] at s1; exact zero_ne_one s1
  have n2 : σ₂ ≠ 0 := fun h => by rw [h, zero_mul] at s2; exact zero_ne_one s2
  have hα0 : σ₁ * w₁.re ≠ 0 := mul_ne_zero n1 hre
  have hβ0 : σ₂ * w₁.im ≠ 0 := mul_ne_zero n2 him
  -- the leg of the given trajectory
  obtain ⟨b1, b2, -, -, -⟩ := hev.self_of_nhds
  have hQ1 := hQ.self_of_nhds
  obtain ⟨ht, hin⟩ := hit_pos hQ1 hα0 b1 hopt
  set t₀ := (E z₁).tab.billiard.hitTime ⟨(), ⟨X (z₁, w₁), Y (z₁, w₁)⟩, ⟨σ₁ * w₁.re, σ₂ * w₁.im⟩⟩
    with ht₀
  obtain ⟨st', hst'⟩ : ∃ st', (E z₁).tab.billiard.step
      ⟨(), ⟨X (z₁, w₁), Y (z₁, w₁)⟩, ⟨σ₁ * w₁.re, σ₂ * w₁.im⟩⟩ = some st' := by
    obtain ⟨st', h1⟩ := Option.isSome_iff_exists.1 hs
    have h2 : (E z₁).tab.billiard.orbit ⟨(), P z₁, w₁⟩ (l + 1) =
        ((E z₁).tab.billiard.orbit ⟨(), P z₁, w₁⟩ l).bind (E z₁).tab.billiard.step := rfl
    rw [h2, b2] at h1
    exact ⟨st', h1⟩
  obtain ⟨-, e, he, hp⟩ := regularHit_of_step_eq_some hst'
  have hpt : (E z₁).tab.billiard.hitPoint
      ⟨(), ⟨X (z₁, w₁), Y (z₁, w₁)⟩, ⟨σ₁ * w₁.re, σ₂ * w₁.im⟩⟩ =
      ⟨X (z₁, w₁) + t₀ * (σ₁ * w₁.re), Y (z₁, w₁) + t₀ * (σ₂ * w₁.im)⟩ := pos_add _ _ _ _ _
  rw [hpt] at hp
  have hin' : ∀ s, 0 < s → s < t₀ → (E z₁).Cin (X (z₁, w₁) + t₀ * (σ₁ * w₁.re) - s * (σ₁ * w₁.re))
      (Y (z₁, w₁) + t₀ * (σ₂ * w₁.im) - s * (σ₂ * w₁.im)) := fun s hs0 hs => by
    have := hin (t₀ - s) (by linarith) (by linarith)
    rw [show X (z₁, w₁) + t₀ * (σ₁ * w₁.re) - s * (σ₁ * w₁.re) =
      X (z₁, w₁) + (t₀ - s) * (σ₁ * w₁.re) by ring, show Y (z₁, w₁) + t₀ * (σ₂ * w₁.im) -
      s * (σ₂ * w₁.im) = Y (z₁, w₁) + (t₀ - s) * (σ₂ * w₁.im) by ring]
    exact this
  rcases wall_cases (E z₁) (b := ⟨(), ⟨X (z₁, w₁) + t₀ * (σ₁ * w₁.re),
    Y (z₁, w₁) + t₀ * (σ₂ * w₁.im)⟩, ⟨σ₁ * w₁.re, σ₂ * w₁.im⟩⟩) he hp with ⟨hon, -⟩ | ⟨hon, -⟩
  · obtain ⟨m', c, hw, hc, ho⟩ := exists_isV ht hα0 hβ0 hin' hon
    have hcc := hw.cts hE'
    have hcz := hw.cts hE
    set τ : Z × ℂ → ℝ := fun w => (c (E w.1) - X w) / (σ₁ * w.2.re) with hτ
    have hτ0 : τ (z₁, w₁) = t₀ := by
      show (c (E z₁) - X (z₁, w₁)) / (σ₁ * w₁.re) = t₀
      rw [← hc, div_eq_iff hα0]; ring
    have hτc : ContinuousAt τ (z₁, w₁) := (hcc.sub hX).div hα hα0
    have hne : ∀ᶠ w : Z × ℂ in 𝓝 (z₁, w₁), w.2.re ≠ 0 := hr.eventually_ne hre
    have hq : ∀ᶠ w : Z × ℂ in 𝓝 (z₁, w₁), X w + τ w * (σ₁ * w.2.re) = c (E w.1) := by
      filter_upwards [hne] with w hw0
      rw [hτ]; dsimp only
      rw [div_mul_cancel₀ _ (mul_ne_zero n1 hw0)]; ring
    have hX' : ContinuousAt (fun w : Z × ℂ => X w + τ w * (σ₁ * w.2.re)) (z₁, w₁) :=
      hX.add (hτc.mul hα)
    have hY' : ContinuousAt (fun w : Z × ℂ => Y w + τ w * (σ₂ * w.2.im)) (z₁, w₁) :=
      hY.add (hτc.mul hβ)
    have heq' : ∀ᶠ w : Z × ℂ in 𝓝 (z₁, w₁), Eqt (E w.1) m' (X w + τ w * (σ₁ * w.2.re))
        (Y w + τ w * (σ₂ * w.2.im)) := by
      filter_upwards [hq] with w hw0
      rw [hw0]; exact hw.eqt _ _
    have ho' : Opt (E z₁) m' (X (z₁, w₁) + τ (z₁, w₁) * (σ₁ * w₁.re))
        (Y (z₁, w₁) + τ (z₁, w₁) * (σ₂ * w₁.im)) (-(σ₁ * w₁.re)) (-(σ₂ * w₁.im)) := by
      rw [hτ0]; exact ho
    have hleg := legs_persist hE' hX hY hα hβ hτc hopt (hev.mono fun w h => h.1) ho' heq'
      (by rw [hτ0]; exact hin)
    have hoo := opt_persist hE' hX' hY' hα.neg hβ.neg ho'
    have hpos : ∀ᶠ w : Z × ℂ in 𝓝 (z₁, w₁), 0 < τ w :=
      continuousAt_const.eventually_lt hτc (by rw [hτ0]; exact ht)
    refine ⟨fun w => X w + τ w * (σ₁ * w.2.re), fun w => Y w + τ w * (σ₂ * w.2.im),
      fun w => T w + τ w, -σ₁, σ₂, fun z => O₁ z - 2 * σ₁ * c (E z), O₂, m',
      by rw [neg_mul_neg, s1], s2, hX', hY', hT.add hτc, hO₁.sub (continuousAt_const.mul hcz), hO₂,
      ?_, ?_⟩
    · rw [neg_mul]; exact hw.opt _ _ _ _ _ _ ho'
    filter_upwards [hev, hq, heq', hleg, hoo, hpos, hr.eventually_ne hre, hf.eventually hQ]
      with w ⟨l1, l2, l3, l4, l5⟩ l6 l7 l8 l9 l10 l11 l12
    obtain ⟨j1, j2⟩ := leg_end l12 (mul_ne_zero n1 l11) l10 l8 l7 l9
    refine ⟨l7, ?_, ?_, ?_, ?_⟩
    · have h2 : (E w.1).tab.billiard.orbit ⟨(), P w.1, w.2⟩ (l + 1) =
        ((E w.1).tab.billiard.orbit ⟨(), P w.1, w.2⟩ l).bind (E w.1).tab.billiard.step := rfl
      rw [h2, l2]
      show (E w.1).tab.billiard.step _ = _
      rw [bstep_V l12 j2 rfl (hw.on _ _ _ _ _ l7 l9), neg_mul]
    · rw [Finset.sum_range_succ, l3, l2]
      show _ + (E w.1).tab.billiard.hitTime _ * ‖(⟨σ₁ * w.2.re, σ₂ * w.2.im⟩ : ℂ)‖ = _
      rw [j1, norm_sign s1 s2]; ring
    · linear_combination l4 - 2 * σ₁ * l6 + (τ w * w.2.re) * s1
    · linear_combination l5 + (τ w * w.2.im) * s2
  · obtain ⟨m', c, hw, hc, ho⟩ := exists_isH ht hα0 hβ0 hin' hon
    have hcc := hw.cts hE'
    have hcz := hw.cts hE
    set τ : Z × ℂ → ℝ := fun w => (c (E w.1) - Y w) / (σ₂ * w.2.im) with hτ
    have hτ0 : τ (z₁, w₁) = t₀ := by
      show (c (E z₁) - Y (z₁, w₁)) / (σ₂ * w₁.im) = t₀
      rw [← hc, div_eq_iff hβ0]; ring
    have hτc : ContinuousAt τ (z₁, w₁) := (hcc.sub hY).div hβ hβ0
    have hne : ∀ᶠ w : Z × ℂ in 𝓝 (z₁, w₁), w.2.im ≠ 0 := hi.eventually_ne him
    have hq : ∀ᶠ w : Z × ℂ in 𝓝 (z₁, w₁), Y w + τ w * (σ₂ * w.2.im) = c (E w.1) := by
      filter_upwards [hne] with w hw0
      rw [hτ]; dsimp only
      rw [div_mul_cancel₀ _ (mul_ne_zero n2 hw0)]; ring
    have hX' : ContinuousAt (fun w : Z × ℂ => X w + τ w * (σ₁ * w.2.re)) (z₁, w₁) :=
      hX.add (hτc.mul hα)
    have hY' : ContinuousAt (fun w : Z × ℂ => Y w + τ w * (σ₂ * w.2.im)) (z₁, w₁) :=
      hY.add (hτc.mul hβ)
    have heq' : ∀ᶠ w : Z × ℂ in 𝓝 (z₁, w₁), Eqt (E w.1) m' (X w + τ w * (σ₁ * w.2.re))
        (Y w + τ w * (σ₂ * w.2.im)) := by
      filter_upwards [hq] with w hw0
      rw [hw0]; exact hw.eqt _ _
    have ho' : Opt (E z₁) m' (X (z₁, w₁) + τ (z₁, w₁) * (σ₁ * w₁.re))
        (Y (z₁, w₁) + τ (z₁, w₁) * (σ₂ * w₁.im)) (-(σ₁ * w₁.re)) (-(σ₂ * w₁.im)) := by
      rw [hτ0]; exact ho
    have hleg := legs_persist hE' hX hY hα hβ hτc hopt (hev.mono fun w h => h.1) ho' heq'
      (by rw [hτ0]; exact hin)
    have hoo := opt_persist hE' hX' hY' hα.neg hβ.neg ho'
    have hpos : ∀ᶠ w : Z × ℂ in 𝓝 (z₁, w₁), 0 < τ w :=
      continuousAt_const.eventually_lt hτc (by rw [hτ0]; exact ht)
    refine ⟨fun w => X w + τ w * (σ₁ * w.2.re), fun w => Y w + τ w * (σ₂ * w.2.im),
      fun w => T w + τ w, σ₁, -σ₂, O₁, fun z => O₂ z - 2 * σ₂ * c (E z), m',
      s1, by rw [neg_mul_neg, s2], hX', hY', hT.add hτc, hO₁, hO₂.sub (continuousAt_const.mul hcz),
      ?_, ?_⟩
    · rw [neg_mul]; exact hw.opt _ _ _ _ _ _ ho'
    filter_upwards [hev, hq, heq', hleg, hoo, hpos, hr.eventually_ne hre, hf.eventually hQ]
      with w ⟨l1, l2, l3, l4, l5⟩ l6 l7 l8 l9 l10 l11 l12
    obtain ⟨j1, j2⟩ := leg_end l12 (mul_ne_zero n1 l11) l10 l8 l7 l9
    refine ⟨l7, ?_, ?_, ?_, ?_⟩
    · have h2 : (E w.1).tab.billiard.orbit ⟨(), P w.1, w.2⟩ (l + 1) =
        ((E w.1).tab.billiard.orbit ⟨(), P w.1, w.2⟩ l).bind (E w.1).tab.billiard.step := rfl
      rw [h2, l2]
      show (E w.1).tab.billiard.step _ = _
      rw [bstep_H l12 j2 rfl (hw.on _ _ _ _ _ l7 l9), neg_mul]
    · rw [Finset.sum_range_succ, l3, l2]
      show _ + (E w.1).tab.billiard.hitTime _ * ‖(⟨σ₁ * w.2.re, σ₂ * w.2.im⟩ : ℂ)‖ = _
      rw [j1, norm_sign s1 s2]; ring
    · linear_combination l4 + (τ w * w.2.re) * s1
    · linear_combination l5 - 2 * σ₂ * l6 + (τ w * w.2.im) * s2

lemma orbit_isSome {ι : Type*} {S : PolySystem ι} {st : State ι} {k : ℕ}
    (h : (S.orbit st k).isSome) : ∀ l ≤ k, (S.orbit st l).isSome := by
  intro l hl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [PolySystem.orbit_add] at h
  by_contra h'
  rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h'
  rw [h'] at h
  simp at h

/-- **a generalized diagonal off the axes persists** when the table changes a little, with a
direction and a length that depend continuously on the table -/
theorem diag_persist (hE : CtsAt E z₁) (hQ : ∀ᶠ z in 𝓝 z₁, (E z).tab.IsPolygonalDomain)
    (hP : ContinuousAt P z₁) {P' : Z → ℂ} (hP' : ContinuousAt P' z₁) {m m'' : Fin 11}
    (heq : ∀ᶠ z in 𝓝 z₁, Eqt (E z) m (P z).re (P z).im)
    (heq' : ∀ᶠ z in 𝓝 z₁, Eqt (E z) m'' (P' z).re (P' z).im) (hm : 6 ≤ m.1) (hm'' : 6 ≤ m''.1)
    (hre : w₁.re ≠ 0) (him : w₁.im ≠ 0) {ℓ : ℝ}
    (h : (E z₁).tab.IsDiagonal (P z₁) (P' z₁) w₁ ℓ) :
    ∃ (v : Z → ℂ) (r : Z → ℝ), ContinuousAt v z₁ ∧ v z₁ = w₁ ∧ ContinuousAt r z₁ ∧ r z₁ = ℓ ∧
      ∀ᶠ z in 𝓝 z₁, (E z).tab.IsDiagonal (P z) (P' z) (v z) (r z) := by
  obtain ⟨hn, hst, k, x, hk, hx, hℓ⟩ := h
  have hQ1 := hQ.self_of_nhds
  have side : ∀ {m : Fin 11}, 6 ≤ m.1 → ∀ {p : Prop} (i : Fin 11), i.1 < 6 → m = i → p :=
    fun {_} hm {_} i hi h => absurd (by rw [← h]; exact hm) (not_le.2 hi)
  -- the start
  have hopt : Opt (E z₁) m (P z₁).re (P z₁).im w₁.re w₁.im := by
    obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hst
    have h1 := opt_of_end (D := E z₁) (m := m) (x := (P z₁).re) (y := (P z₁).im) (α := -w₁.re)
      (β := -w₁.im) (t := u) hu (neg_ne_zero.2 hre) (neg_ne_zero.2 him) (fun s hs0 hs => by
        have h2 : P z₁ + s • w₁ ∈ (E z₁).tab.carrier := hu' ⟨hs0, hs⟩
        have h3 : P z₁ + s • w₁ = ⟨(P z₁).re - s * -w₁.re, (P z₁).im - s * -w₁.im⟩ := by
          apply Complex.ext <;> simp
        rw [h3] at h2
        exact cin_iff.1 h2) heq.self_of_nhds (side hm 0 (by decide)) (side hm 1 (by decide))
      (side hm 2 (by decide)) (side hm 3 (by decide)) (side hm 4 (by decide))
      (side hm 5 (by decide))
    rwa [neg_neg, neg_neg] at h1
  -- the reflections
  have hinv : ∀ l ≤ k, Inv E P z₁ w₁ l := by
    intro l
    induction l with
    | zero => exact fun _ => inv_zero hP heq hopt
    | succ l ih =>
      exact fun hl => inv_succ hE hQ hre him (ih (by omega)) (orbit_isSome (by rw [hk]; rfl) _ hl)
  obtain ⟨X, Y, T, σ₁, σ₂, O₁, O₂, m₀, s1, s2, hX, hY, hT, hO₁, hO₂, hopt₀, hev⟩ := hinv k le_rfl
  have n1 : σ₁ ≠ 0 := fun h => by rw [h, zero_mul] at s1; exact zero_ne_one s1
  have n2 : σ₂ ≠ 0 := fun h => by rw [h, zero_mul] at s2; exact zero_ne_one s2
  have hα0 : σ₁ * w₁.re ≠ 0 := mul_ne_zero n1 hre
  have hβ0 : σ₂ * w₁.im ≠ 0 := mul_ne_zero n2 him
  obtain ⟨b1, b2, b3, b4, b5⟩ := hev.self_of_nhds
  dsimp only at b1 b2 b3 b4 b5
  rw [hk] at b2
  obtain rfl := Option.some.inj b2
  obtain ⟨ht, hin⟩ := hit_pos hQ1 hα0 b1 hopt₀
  set t₀ := (E z₁).tab.billiard.hitTime ⟨(), ⟨X (z₁, w₁), Y (z₁, w₁)⟩, ⟨σ₁ * w₁.re, σ₂ * w₁.im⟩⟩
    with ht₀
  have hpt : (⟨X (z₁, w₁) + t₀ * (σ₁ * w₁.re), Y (z₁, w₁) + t₀ * (σ₂ * w₁.im)⟩ : ℂ) = P' z₁ := by
    rw [← hx]; exact (pos_add _ _ _ _ _).symm
  have hpr : X (z₁, w₁) + t₀ * (σ₁ * w₁.re) = (P' z₁).re := congrArg Complex.re hpt
  have hpi : Y (z₁, w₁) + t₀ * (σ₂ * w₁.im) = (P' z₁).im := congrArg Complex.im hpt
  -- the unfolded vector from corner to corner
  set V : Z → ℂ := fun z => ⟨σ₁ * (P' z).re - O₁ z, σ₂ * (P' z).im - O₂ z⟩ with hV
  have hVc : ContinuousAt V z₁ := by
    have h1 : ContinuousAt (fun z => σ₁ * (P' z).re - O₁ z) z₁ :=
      (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hP')).sub hO₁
    have h2 : ContinuousAt (fun z => σ₂ * (P' z).im - O₂ z) z₁ :=
      (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp hP')).sub hO₂
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (h1.prodMk h2)
  have hT0 : 0 ≤ T (z₁, w₁) := by
    rw [hn, mul_one] at b3
    rw [← b3]
    refine Finset.sum_nonneg fun j _ => ?_
    unfold segLength
    cases (E z₁).tab.billiard.orbit ⟨(), P z₁, w₁⟩ j with
    | none => exact le_rfl
    | some b =>
      exact mul_nonneg (Real.sInf_nonneg fun t ht => ht.1.le) (norm_nonneg _)
  have hV1 : V z₁ = (T (z₁, w₁) + t₀) • w₁ := by
    apply Complex.ext
    · show σ₁ * (P' z₁).re - O₁ z₁ = _
      rw [Complex.smul_re, smul_eq_mul, ← hpr]
      linear_combination b4 + (t₀ * w₁.re) * s1
    · show σ₂ * (P' z₁).im - O₂ z₁ = _
      rw [Complex.smul_im, smul_eq_mul, ← hpi]
      linear_combination b5 + (t₀ * w₁.im) * s2
  have hTt : 0 < T (z₁, w₁) + t₀ := by linarith
  have hVn : ‖V z₁‖ = T (z₁, w₁) + t₀ := by
    rw [hV1, norm_smul, hn, mul_one, Real.norm_of_nonneg hTt.le]
  have hV0 : ‖V z₁‖ ≠ 0 := by rw [hVn]; exact hTt.ne'
  set v : Z → ℂ := fun z => (‖V z‖)⁻¹ • V z with hv
  have hvc : ContinuousAt v z₁ := (hVc.norm.inv₀ hV0).smul hVc
  have hv1 : v z₁ = w₁ := by
    show (‖V z₁‖)⁻¹ • V z₁ = w₁
    rw [hVn, hV1, smul_smul, inv_mul_cancel₀ hTt.ne', one_smul]
  have hlen : ℓ = ‖V z₁‖ := by
    rw [hℓ, Finset.sum_range_succ, b3, hk, hVn, hn, mul_one]
    show _ + (E z₁).tab.billiard.hitTime _ * ‖(⟨σ₁ * w₁.re, σ₂ * w₁.im⟩ : ℂ)‖ = _
    rw [norm_sign s1 s2, hn, mul_one]
  refine ⟨v, fun z => ‖V z‖, hvc, hv1, hVc.norm, hlen.symm, ?_⟩
  -- the direction as a function of the table
  have hj : ContinuousAt (fun z => (z, v z)) z₁ := continuousAt_id.prodMk hvc
  have hjt : Tendsto (fun z => (z, v z)) (𝓝 z₁) (𝓝 (z₁, w₁)) := by
    have := hj.tendsto; rwa [hv1] at this
  have cmp : ∀ {f : Z × ℂ → ℝ}, ContinuousAt f (z₁, w₁) → ContinuousAt (fun z => f (z, v z)) z₁ :=
    fun {f} hf => ContinuousAt.comp (f := fun z => (z, v z)) (x := z₁) (by rw [hv1]; exact hf) hj
  have hXc := cmp hX
  have hYc := cmp hY
  have hTc := cmp hT
  have hαc : ContinuousAt (fun z => σ₁ * (v z).re) z₁ :=
    continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hvc)
  have hβc : ContinuousAt (fun z => σ₂ * (v z).im) z₁ :=
    continuousAt_const.mul (Complex.continuous_im.continuousAt.comp hvc)
  have htc : ContinuousAt (fun z => ‖V z‖ - T (z, v z)) z₁ := hVc.norm.sub hTc
  have ht1 : ‖V z₁‖ - T (z₁, v z₁) = t₀ := by rw [hv1, hVn]; ring
  have hev' := hjt.eventually hev
  have hVne : ∀ᶠ z in 𝓝 z₁, ‖V z‖ ≠ 0 := hVc.norm.eventually_ne hV0
  have hend : ∀ᶠ z in 𝓝 z₁,
      X (z, v z) + (‖V z‖ - T (z, v z)) * (σ₁ * (v z).re) = (P' z).re ∧
        Y (z, v z) + (‖V z‖ - T (z, v z)) * (σ₂ * (v z).im) = (P' z).im := by
    filter_upwards [hev', hVne] with z ⟨_, _, _, l4, l5⟩ hz
    have e1 : ‖V z‖ * (v z).re = σ₁ * (P' z).re - O₁ z := by
      show ‖V z‖ * ((‖V z‖)⁻¹ • V z).re = (V z).re
      rw [Complex.smul_re, smul_eq_mul, mul_inv_cancel_left₀ hz]
    have e2 : ‖V z‖ * (v z).im = σ₂ * (P' z).im - O₂ z := by
      show ‖V z‖ * ((‖V z‖)⁻¹ • V z).im = (V z).im
      rw [Complex.smul_im, smul_eq_mul, mul_inv_cancel_left₀ hz]
    constructor
    · linear_combination σ₁ * l4 + σ₁ * e1 + ((P' z).re - X (z, v z)) * s1
    · linear_combination σ₂ * l5 + σ₂ * e2 + ((P' z).im - Y (z, v z)) * s2
  have hopt₁ : Opt (E z₁) m₀ (X (z₁, v z₁)) (Y (z₁, v z₁)) (σ₁ * (v z₁).re) (σ₂ * (v z₁).im) := by
    rw [hv1]; exact hopt₀
  have hendo := hend.self_of_nhds
  have hopt₂ : Opt (E z₁) m'' (X (z₁, v z₁) + (‖V z₁‖ - T (z₁, v z₁)) * (σ₁ * (v z₁).re))
      (Y (z₁, v z₁) + (‖V z₁‖ - T (z₁, v z₁)) * (σ₂ * (v z₁).im)) (-(σ₁ * (v z₁).re))
        (-(σ₂ * (v z₁).im)) := by
    rw [hendo.1, hendo.2, hv1]
    refine opt_of_end ht hα0 hβ0 (fun s hs0 hs => ?_) heq'.self_of_nhds (side hm'' 0 (by decide))
      (side hm'' 1 (by decide)) (side hm'' 2 (by decide)) (side hm'' 3 (by decide))
      (side hm'' 4 (by decide)) (side hm'' 5 (by decide))
    have := hin (t₀ - s) (by linarith) (by linarith)
    rw [← hpr, ← hpi, show X (z₁, w₁) + t₀ * (σ₁ * w₁.re) - s * (σ₁ * w₁.re) =
      X (z₁, w₁) + (t₀ - s) * (σ₁ * w₁.re) by ring, show Y (z₁, w₁) + t₀ * (σ₂ * w₁.im) -
      s * (σ₂ * w₁.im) = Y (z₁, w₁) + (t₀ - s) * (σ₂ * w₁.im) by ring]
    exact this
  have heq₂ : ∀ᶠ z in 𝓝 z₁, Eqt (E z) m'' (X (z, v z) + (‖V z‖ - T (z, v z)) * (σ₁ * (v z).re))
      (Y (z, v z) + (‖V z‖ - T (z, v z)) * (σ₂ * (v z).im)) := by
    filter_upwards [hend, heq'] with z h1 h2
    rw [h1.1, h1.2]; exact h2
  have hleg := legs_persist hE hXc hYc hαc hβc htc hopt₁ (hev'.mono fun z h => h.1) hopt₂ heq₂
    (by rw [ht1, hv1]; exact hin)
  have hoo := opt_persist hE (hXc.add (htc.mul hαc)) (hYc.add (htc.mul hβc)) hαc.neg hβc.neg hopt₂
  have hpos : ∀ᶠ z in 𝓝 z₁, 0 < ‖V z‖ - T (z, v z) :=
    continuousAt_const.eventually_lt htc (by rw [ht1]; exact ht)
  have hrne : ∀ᶠ z in 𝓝 z₁, (v z).re ≠ 0 :=
    (Complex.continuous_re.continuousAt.comp hvc).eventually_ne (by
      show (v z₁).re ≠ 0
      rw [hv1]; exact hre)
  obtain ⟨δ, hδ, hstart⟩ := start_local hE (X := fun z => (P z).re) (Y := fun z => (P z).im)
    (α := fun z => (v z).re) (β := fun z => (v z).im)
    (Complex.continuous_re.continuousAt.comp hP) (Complex.continuous_im.continuousAt.comp hP)
    (Complex.continuous_re.continuousAt.comp hvc) (Complex.continuous_im.continuousAt.comp hvc)
    (by rw [hv1]; exact hopt) heq
  filter_upwards [hev', hend, heq₂, hleg, hoo, hpos, hrne, hQ, hVne, hstart]
    with z ⟨_, l2, l3, _, _⟩ l6 l7 l8 l9 l10 l11 l12 l13 l14
  obtain ⟨j1, j2⟩ := leg_end l12 (mul_ne_zero n1 l11) l10 l8 l7 l9
  have hvn : ‖v z‖ = 1 := by
    show ‖(‖V z‖)⁻¹ • V z‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ l13]
  refine ⟨hvn, ?_, k, _, l2, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    have h1 : P z + s • v z = ⟨(P z).re + s * (v z).re, (P z).im + s * (v z).im⟩ := by
      apply Complex.ext <;> simp
    rw [h1]
    exact cin_iff.2 (l14 s hs.1 hs.2)
  · rw [j2, l6.1, l6.2]
  · rw [Finset.sum_range_succ, l3, l2]
    show _ = _ + (E z).tab.billiard.hitTime _ * ‖(⟨σ₁ * (v z).re, σ₂ * (v z).im⟩ : ℂ)‖
    rw [j1, norm_sign s1 s2, hvn]; ring

end Family

end Dims
end PolySystem

/-! ### The tables of the paper -/

open PolySystem PolySystem.Dims

lemma gn_of_isGeneric {z : ℝ × ℝ} (hz : z ∈ lParams) {w : ℂ} (h : (lQ z).IsGeneric w) :
    w.re ≠ 0 ∧ w.im ≠ 0 := by
  by_contra h3
  have h4 : w.re = 0 ∨ w.im = 0 := by
    by_contra h
    push Not at h
    exact h3 h
  have h5 := h cnj (cnj_mem_lQ hz) (by
    rcases h4 with h4 | h4
    · exact Or.inr (Complex.ext (by simp [h4]) (by simp))
    · exact Or.inl (Complex.ext (by simp) (by simp [h4])))
  rcases h5 with h5 | h5
  · have := congrArg Complex.im (h5 Complex.I)
    simp at this
    norm_num at this
  · have := congrArg Complex.re (h5 1)
    simp at this
    norm_num at this

lemma isGeneric_of_gn {z : ℝ × ℝ} (hz : z ∈ lParams) {w : ℂ} (h1 : w.re ≠ 0) (h2 : w.im ≠ 0) :
    (lQ z).IsGeneric w := by
  intro f hf hor
  rcases lQ_reflGroup_cases hz ⟨f, hf⟩ with h | h | h | h
  · obtain rfl : f = 1 := h
    exact Or.inl fun _ => rfl
  · obtain rfl : f = cnj := h
    exfalso
    rcases hor with h3 | h3
    · have := congrArg Complex.im h3
      simp at this
      exact h2 (by linarith)
    · have := congrArg Complex.re h3
      simp at this
      exact h1 (by linarith)
  · obtain rfl : f = ncnj := h
    exfalso
    rcases hor with h3 | h3
    · have := congrArg Complex.re h3
      simp at this
      exact h1 (by linarith)
    · have := congrArg Complex.im h3
      simp at this
      exact h2 (by linarith)
  · obtain rfl : f = nid := h
    exact Or.inr fun w => by simp

open Classical in
/-- (D) the dimensions of the table `Q(z)`, for all parameters -/
noncomputable def lE (z : ℝ × ℝ) : PolySystem.Dims :=
  if h : z ∈ lParams then lDims h.1.1 h.1.2 h.2.1 h.2.2
  else lDims (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma lE_eq {z : ℝ × ℝ} (h : z ∈ lParams) : lE z = lDims h.1.1 h.1.2 h.2.1 h.2.2 := by
  unfold lE
  exact dite_eq_left_of_eq_true (eq_true h)

lemma lE_tab {z : ℝ × ℝ} (h : z ∈ lParams) : (lE z).tab = lQ z := by
  rw [lE_eq h]; exact lDims_tab h.1.1 h.1.2 h.2.1 h.2.2

lemma isOpen_lParams : IsOpen lParams := isOpen_Ioo.prod isOpen_Ioo

lemma continuousAt_lScale {z : ℝ × ℝ} (h : z ∈ lParams) :
    ContinuousAt (fun z : ℝ × ℝ => Table.lScale z.1 z.2) z := by
  have hA : 0 < z.2 + z.1 * (1 - z.2) := by
    nlinarith [h.1.1, h.1.2, h.2.1, h.2.2, mul_pos h.1.1 (sub_pos.2 h.2.2)]
  have h1 : ContinuousAt (fun z : ℝ × ℝ => √(z.2 + z.1 * (1 - z.2))) z := by fun_prop
  exact continuousAt_const.div h1 (Real.sqrt_pos.2 hA).ne'

lemma lE_cts {z : ℝ × ℝ} (h : z ∈ lParams) : CtsAt lE z := by
  have hs := continuousAt_lScale h
  have h1 : ContinuousAt (fun z : ℝ × ℝ => z.1) z := continuousAt_fst
  have h2 : ContinuousAt (fun z : ℝ × ℝ => z.2) z := continuousAt_snd
  have c1 : ContinuousAt (fun _ : ℝ × ℝ => (1 : ℝ)) z := continuousAt_const
  have hn := isOpen_lParams.mem_nhds h
  refine ⟨(hs.mul h1).congr ?_, (hs.mul (c1.sub h1)).congr ?_,
    (hs.mul h2).congr ?_, (hs.mul (c1.sub h2)).congr ?_⟩ <;>
    filter_upwards [hn] with w hw <;> rw [lE_eq hw] <;> rfl

/-- (D) the number of a convex corner -/
def cornerNo (i : Fin 5) : Fin 11 := ⟨6 + i.1, by omega⟩

lemma eqt_corner {z : ℝ × ℝ} (h : z ∈ lParams) (i : Fin 5) :
    Eqt (lE z) (cornerNo i) (lCorner z i).re (lCorner z i).im := by
  have e1 : (lE z).a₀ = Table.lScale z.1 z.2 * z.1 := by rw [lE_eq h]; rfl
  have e2 : (lE z).a₀ + (lE z).a₁ = Table.lScale z.1 z.2 := by
    rw [lE_eq h]
    show Table.lScale z.1 z.2 * z.1 + Table.lScale z.1 z.2 * (1 - z.1) = _; ring
  have e3 : (lE z).b₀ = Table.lScale z.1 z.2 * z.2 := by rw [lE_eq h]; rfl
  have e4 : (lE z).b₀ + (lE z).b₁ = Table.lScale z.1 z.2 := by
    rw [lE_eq h]
    show Table.lScale z.1 z.2 * z.2 + Table.lScale z.1 z.2 * (1 - z.2) = _; ring
  unfold Eqt
  rw [e2, e4, e1, e3]
  fin_cases i <;> simp [cornerNo, lCorner, Table.LShapeCorner]

lemma continuousAt_corner {z : ℝ × ℝ} (h : z ∈ lParams) (i : Fin 5) :
    ContinuousAt (fun z => lCorner z i) z := by
  have hs := continuousAt_lScale h
  have h1 : ContinuousAt (fun z : ℝ × ℝ => z.1) z := continuousAt_fst
  have h2 : ContinuousAt (fun z : ℝ × ℝ => z.2) z := continuousAt_snd
  have mk : ∀ {f g : ℝ × ℝ → ℝ}, ContinuousAt f z → ContinuousAt g z →
      ContinuousAt (fun z => (⟨f z, g z⟩ : ℂ)) z := fun hf hg =>
    Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (hf.prodMk hg)
  have c0 : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℝ)) z := continuousAt_const
  fin_cases i
  · exact mk c0 c0
  · exact mk hs c0
  · exact mk hs (hs.mul h2)
  · exact mk (hs.mul h1) hs
  · exact mk c0 hs

/-- one diagonal off the axes persists -/
lemma genDiag_persist {z₁ : ℝ × ℝ} (hz : z₁ ∈ lParams) {L : ℝ} {x : (Fin 5 × Fin 5) × ℂ}
    (hx : x ∈ genDiag z₁ (Iio L)) : ∃ v : ℝ × ℝ → ℂ, ContinuousAt v z₁ ∧ v z₁ = x.2 ∧
      ∀ᶠ z in 𝓝 z₁, (x.1, v z) ∈ genDiag z (Iio L) := by
  obtain ⟨hp, hg, ℓ, hℓ, hd⟩ := hx
  obtain ⟨hre, him⟩ := gn_of_isGeneric hz hg
  have hn := isOpen_lParams.mem_nhds hz
  obtain ⟨v, r, h1, h2, h3, h4, h5⟩ := diag_persist (E := lE) (lE_cts hz)
    (by filter_upwards [hn] with z hz; rw [lE_tab hz]; exact lQ_hQ hz)
    (continuousAt_corner hz x.1.1) (continuousAt_corner hz x.1.2) (m := cornerNo x.1.1)
    (m'' := cornerNo x.1.2) (by filter_upwards [hn] with z hz using eqt_corner hz _)
    (by filter_upwards [hn] with z hz using eqt_corner hz _) (by simp [cornerNo])
    (by simp [cornerNo]) hre him (ℓ := ℓ) (by rw [lE_tab hz]; exact hd)
  refine ⟨v, h1, h2, ?_⟩
  have h6 : ∀ᶠ z in 𝓝 z₁, r z < L :=
    h3.eventually_lt continuousAt_const (by rw [h4]; exact hℓ)
  have h7 : ∀ᶠ z in 𝓝 z₁, (v z).re ≠ 0 :=
    (Complex.continuous_re.continuousAt.comp h1).eventually_ne (by
      show (v z₁).re ≠ 0
      rw [h2]; exact hre)
  have h8 : ∀ᶠ z in 𝓝 z₁, (v z).im ≠ 0 :=
    (Complex.continuous_im.continuousAt.comp h1).eventually_ne (by
      show (v z₁).im ≠ 0
      rw [h2]; exact him)
  filter_upwards [hn, h5, h6, h7, h8] with z hz h5 h6 h7 h8
  rw [lE_tab hz] at h5
  exact ⟨hp, isGeneric_of_gn hz h7 h8, r z, h6, h5⟩

/-- **"A finite list persists on an open subbox, by transversality of the open-side hits"**
(tex 6007–6008), if every table has finitely many diagonals of bounded length off the axes -/
theorem diagPersist_of_finite (hfin : ∀ z ∈ lParams, ∀ L : ℝ, (genDiag z (Iio L)).Finite) :
    DiagPersist := by
  intro z₁ hz₁ L
  have hS := hfin z₁ hz₁ L
  have hv : ∀ x : (Fin 5 × Fin 5) × ℂ, ∃ v : ℝ × ℝ → ℂ, x ∈ genDiag z₁ (Iio L) →
      ContinuousAt v z₁ ∧ v z₁ = x.2 ∧ ∀ᶠ z in 𝓝 z₁, (x.1, v z) ∈ genDiag z (Iio L) := fun x => by
    by_cases hx : x ∈ genDiag z₁ (Iio L)
    · obtain ⟨v, hv⟩ := genDiag_persist hz₁ hx
      exact ⟨v, fun _ => hv⟩
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose v hv using hv
  have h1 : ∀ᶠ z in 𝓝 z₁, ∀ x ∈ genDiag z₁ (Iio L), (x.1, v x z) ∈ genDiag z (Iio L) :=
    (eventually_all_finite hS).2 fun x hx => (hv x hx).2.2
  have h2 : ∀ᶠ z in 𝓝 z₁, ∀ x ∈ genDiag z₁ (Iio L), ∀ y ∈ genDiag z₁ (Iio L),
      x.2 ≠ y.2 → v x z ≠ v y z := by
    refine (eventually_all_finite hS).2 fun x hx => (eventually_all_finite hS).2 fun y hy => ?_
    by_cases hxy : x.2 = y.2
    · exact Eventually.of_forall fun z h => absurd hxy h
    · have h3 : v x z₁ ≠ v y z₁ := by rw [(hv x hx).2.1, (hv y hy).2.1]; exact hxy
      filter_upwards [((hv x hx).1.sub (hv y hy).1).eventually_ne (sub_ne_zero.2 h3)] with z hz _
        using sub_ne_zero.1 hz
  obtain ⟨W, hW, hWo, hzW⟩ := mem_nhds_iff.1 (h1.and h2)
  refine ⟨W, hWo, hzW, fun z hz => ?_⟩
  obtain ⟨h3, h4⟩ := hW hz.1
  refine ncard_le_ncard_of_injOn (fun x => (x.1, v x z)) h3 (fun x hx y hy hxy => ?_)
    (hfin z hz.2 L)
  have hxy' : (x.1, v x z) = (y.1, v y z) := hxy
  obtain ⟨h5, h6⟩ := Prod.mk.inj hxy'
  refine Prod.ext h5 ?_
  by_contra h7
  exact h4 x hx y hy h7 h6

/-- the persistence of the diagonals from the second equality of Lemma 15.2, which gives the
finiteness -/
theorem diagPersist_of_inputs (I : ∀ z (hz : z ∈ lParams), LDiagInputs z hz) : DiagPersist :=
  diagPersist_of_finite fun z hz L =>
    ((I z hz).finite_genDiag_Iic L).subset (genDiag_mono Iio_subset_Iic_self)

end RationalBilliards
