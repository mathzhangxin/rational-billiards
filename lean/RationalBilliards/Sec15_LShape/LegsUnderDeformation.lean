/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.Folding
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# Legs of a billiard trajectory in an L-shaped table under a change of the table

"A finite list persists on an open subbox, by transversality of the open-side hits"
(tex 6007–6008).  This file has the local part: a leg of a trajectory from a wall or a convex corner
to a wall or a convex corner stays inside the table when the table and the leg change a little
(`legs_persist`).  Walls and corners are numbered `0 … 5` and `6 … 10`; `Eqt` is the equation of the
wall or corner, `Opt` the open conditions for a direction that points into the table.
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem
namespace Dims

/-- (D) the inside of the table `D.tab`, in coordinates -/
def Cin (D : Dims) (x y : ℝ) : Prop :=
  ((0 < x ∧ x < D.a₀ + D.a₁) ∧ 0 < y ∧ y < D.b₀) ∨ ((0 < x ∧ x < D.a₀) ∧ 0 < y ∧ y < D.b₀ + D.b₁)

/-- (D) the equation of the wall (`0 … 5`) or of the convex corner (`6 … 10`) -/
def Eqt (D : Dims) (m : Fin 11) (x y : ℝ) : Prop :=
  (m = 0 ∧ y = 0) ∨ (m = 1 ∧ x = D.a₀ + D.a₁) ∨ (m = 2 ∧ y = D.b₀) ∨ (m = 3 ∧ x = D.a₀) ∨
  (m = 4 ∧ y = D.b₀ + D.b₁) ∨ (m = 5 ∧ x = 0) ∨ (m = 6 ∧ x = 0 ∧ y = 0) ∨
  (m = 7 ∧ x = D.a₀ + D.a₁ ∧ y = 0) ∨ (m = 8 ∧ x = D.a₀ + D.a₁ ∧ y = D.b₀) ∨
  (m = 9 ∧ x = D.a₀ ∧ y = D.b₀ + D.b₁) ∨ (m = 10 ∧ x = 0 ∧ y = D.b₀ + D.b₁)

/-- (D) the point is inside the wall and the direction `(α, β)` points into the table -/
def Opt (D : Dims) (m : Fin 11) (x y α β : ℝ) : Prop :=
  (m = 0 ∧ 0 < β ∧ 0 < x ∧ x < D.a₀ + D.a₁) ∨ (m = 1 ∧ α < 0 ∧ 0 < y ∧ y < D.b₀) ∨
  (m = 2 ∧ β < 0 ∧ D.a₀ < x ∧ x < D.a₀ + D.a₁) ∨ (m = 3 ∧ α < 0 ∧ D.b₀ < y ∧ y < D.b₀ + D.b₁) ∨
  (m = 4 ∧ β < 0 ∧ 0 < x ∧ x < D.a₀) ∨ (m = 5 ∧ 0 < α ∧ 0 < y ∧ y < D.b₀ + D.b₁) ∨
  (m = 6 ∧ 0 < α ∧ 0 < β) ∨ (m = 7 ∧ α < 0 ∧ 0 < β) ∨ (m = 8 ∧ α < 0 ∧ β < 0) ∨
  (m = 9 ∧ α < 0 ∧ β < 0) ∨ (m = 10 ∧ 0 < α ∧ β < 0)

lemma pers {Ω : Type*} [TopologicalSpace Ω] {o : Ω} {f g : Ω → ℝ} (hf : ContinuousAt f o)
    (hg : ContinuousAt g o) : ∀ᶠ w in 𝓝 o, f o < g o → f w < g w := by
  by_cases h : f o < g o
  · filter_upwards [hf.eventually_lt hg h] with w hw _ using hw
  · exact Eventually.of_forall fun w h' => absurd h' h

variable {Ω : Type*} [TopologicalSpace Ω] {o : Ω} {E : Ω → Dims}

/-- (D) the dimensions of the table vary continuously -/
structure CtsAt (E : Ω → Dims) (o : Ω) : Prop where
  a₀ : ContinuousAt (fun w => (E w).a₀) o
  a₁ : ContinuousAt (fun w => (E w).a₁) o
  b₀ : ContinuousAt (fun w => (E w).b₀) o
  b₁ : ContinuousAt (fun w => (E w).b₁) o

/-- near the start of a leg -/
lemma start_local (hE : CtsAt E o) {X Y α β : Ω → ℝ} (hX : ContinuousAt X o)
    (hY : ContinuousAt Y o) (hα : ContinuousAt α o) (hβ : ContinuousAt β o) {m : Fin 11}
    (h0 : Opt (E o) m (X o) (Y o) (α o) (β o)) (heq : ∀ᶠ w in 𝓝 o, Eqt (E w) m (X w) (Y w)) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 o, ∀ s, 0 < s → s < δ → (E w).Cin (X w + s * α w) (Y w + s * β w) := by
  have e0 := heq.self_of_nhds
  have hfst : ContinuousAt (Prod.fst : Ω × ℝ → Ω) (o, 0) := continuousAt_fst
  have hsnd : ContinuousAt (Prod.snd : Ω × ℝ → ℝ) (o, 0) := continuousAt_snd
  have lift : ∀ {f : Ω → ℝ}, ContinuousAt f o → ContinuousAt (fun p : Ω × ℝ => f p.1) (o, 0) :=
    fun {f} hf => ContinuousAt.comp (f := (Prod.fst : Ω × ℝ → Ω)) (x := (o, (0 : ℝ))) hf hfst
  have x1 : ContinuousAt (fun p : Ω × ℝ => X p.1 + p.2 * α p.1) (o, 0) :=
    (lift hX).add (hsnd.mul (lift hα))
  have y1 : ContinuousAt (fun p : Ω × ℝ => Y p.1 + p.2 * β p.1) (o, 0) :=
    (lift hY).add (hsnd.mul (lift hβ))
  have c0 : ContinuousAt (fun _ : Ω × ℝ => (0 : ℝ)) (o, 0) := continuousAt_const
  have k1 := pers c0 x1
  have k2 := pers x1 ((lift hE.a₀).add (lift hE.a₁))
  have k3 := pers c0 y1
  have k4 := pers y1 (lift hE.b₀)
  have k5 := pers x1 (lift hE.a₀)
  have k6 := pers y1 ((lift hE.b₀).add (lift hE.b₁))
  have k7 := pers (lift hα) c0
  have k8 := pers c0 (lift hα)
  have k9 := pers (lift hβ) c0
  have k10 := pers c0 (lift hβ)
  have k11 : ∀ᶠ p : Ω × ℝ in 𝓝 (o, 0), Eqt (E p.1) m (X p.1) (Y p.1) := hfst.eventually heq
  simp only [zero_mul, add_zero, Pi.add_apply] at k1 k2 k3 k4 k5 k6 k7 k8 k9 k10
  have hall : ∀ᶠ p : Ω × ℝ in 𝓝 (o, 0),
      0 < p.2 → (E p.1).Cin (X p.1 + p.2 * α p.1) (Y p.1 + p.2 * β p.1) := by
    have b1 := (E o).ha₀; have b2 := (E o).ha₁; have b3 := (E o).hb₀; have b4 := (E o).hb₁
    filter_upwards [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11] with p l1 l2 l3 l4 l5 l6 l7 l8 l9
      l10 l11 hs
    have m1 : ∀ {t : ℝ}, 0 < t → 0 < p.2 * t := fun h => mul_pos hs h
    have m2 : ∀ {t : ℝ}, t < 0 → p.2 * t < 0 := fun h => mul_neg_of_pos_of_neg hs h
    unfold Opt at h0
    unfold Eqt at e0 l11
    rcases h0 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, or_false, false_or] at e0 l11
    · have := m1 (l10 h.1)
      exact Or.inl ⟨⟨l1 h.2.1, l2 h.2.2⟩, by linarith, l4 (by linarith)⟩
    · have := m2 (l7 h.1)
      exact Or.inl ⟨⟨l1 (by linarith), by linarith⟩, l3 h.2.1, l4 h.2.2⟩
    · have := m2 (l9 h.1)
      exact Or.inl ⟨⟨l1 (by linarith), l2 h.2.2⟩, l3 (by linarith), by linarith⟩
    · have := m2 (l7 h.1)
      exact Or.inr ⟨⟨l1 (by linarith), by linarith⟩, l3 (by linarith), l6 h.2.2⟩
    · have := m2 (l9 h.1)
      exact Or.inr ⟨⟨l1 h.2.1, l5 h.2.2⟩, l3 (by linarith), by linarith⟩
    · have := m1 (l8 h.1)
      exact Or.inr ⟨⟨by linarith, l5 (by linarith)⟩, l3 h.2.1, l6 h.2.2⟩
    · have := m1 (l8 h.1)
      have := m1 (l10 h.2)
      exact Or.inr ⟨⟨by linarith, l5 (by linarith)⟩, by linarith, l6 (by linarith)⟩
    · have := m2 (l7 h.1)
      have := m1 (l10 h.2)
      exact Or.inl ⟨⟨l1 (by linarith), by linarith⟩, by linarith, l4 (by linarith)⟩
    · have := m2 (l7 h.1)
      have := m2 (l9 h.2)
      exact Or.inl ⟨⟨l1 (by linarith), by linarith⟩, l3 (by linarith), by linarith⟩
    · have := m2 (l7 h.1)
      have := m2 (l9 h.2)
      exact Or.inr ⟨⟨l1 (by linarith), by linarith⟩, l3 (by linarith), by linarith⟩
    · have := m1 (l8 h.1)
      have := m2 (l9 h.2)
      exact Or.inr ⟨⟨by linarith, l5 (by linarith)⟩, l3 (by linarith), by linarith⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hall
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hU] with w hw s hs0 hs
  exact hUV (mk_mem_prod hw (hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hs))) hs0

/-- **a leg between two walls or corners persists** when the table and the leg change a little -/
theorem legs_persist (hE : CtsAt E o) {X Y α β t : Ω → ℝ} (hX : ContinuousAt X o)
    (hY : ContinuousAt Y o) (hα : ContinuousAt α o) (hβ : ContinuousAt β o)
    (ht : ContinuousAt t o) {m m' : Fin 11}
    (h0 : Opt (E o) m (X o) (Y o) (α o) (β o)) (heq : ∀ᶠ w in 𝓝 o, Eqt (E w) m (X w) (Y w))
    (h0' : Opt (E o) m' (X o + t o * α o) (Y o + t o * β o) (-α o) (-β o))
    (heq' : ∀ᶠ w in 𝓝 o, Eqt (E w) m' (X w + t w * α w) (Y w + t w * β w))
    (hin : ∀ s, 0 < s → s < t o → (E o).Cin (X o + s * α o) (Y o + s * β o)) :
    ∀ᶠ w in 𝓝 o, ∀ s, 0 < s → s < t w → (E w).Cin (X w + s * α w) (Y w + s * β w) := by
  obtain ⟨δ, hδ, h1⟩ := start_local hE hX hY hα hβ h0 heq
  obtain ⟨δ', hδ', h2⟩ := start_local hE (hX.add (ht.mul hα)) (hY.add (ht.mul hβ)) hα.neg hβ.neg
    h0' heq'
  have h3 : ∀ᶠ w in 𝓝 o, ∀ s ∈ Icc δ (t o - δ' / 2),
      (E w).Cin (X w + s * α w) (Y w + s * β w) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have h4 := hin s (hδ.trans_le hs.1) (by linarith [hs.2])
    have hfst : ContinuousAt (Prod.fst : Ω × ℝ → Ω) (o, s) := continuousAt_fst
    have hsnd : ContinuousAt (Prod.snd : Ω × ℝ → ℝ) (o, s) := continuousAt_snd
    have lift : ∀ {f : Ω → ℝ}, ContinuousAt f o → ContinuousAt (fun p : Ω × ℝ => f p.1) (o, s) :=
      fun {f} hf => ContinuousAt.comp (f := (Prod.fst : Ω × ℝ → Ω)) (x := (o, s)) hf hfst
    have x1 : ContinuousAt (fun p : Ω × ℝ => X p.1 + p.2 * α p.1) (o, s) :=
      (lift hX).add (hsnd.mul (lift hα))
    have y1 : ContinuousAt (fun p : Ω × ℝ => Y p.1 + p.2 * β p.1) (o, s) :=
      (lift hY).add (hsnd.mul (lift hβ))
    have c0 : ContinuousAt (fun _ : Ω × ℝ => (0 : ℝ)) (o, s) := continuousAt_const
    filter_upwards [pers c0 x1, pers x1 ((lift hE.a₀).add (lift hE.a₁)), pers c0 y1,
      pers y1 (lift hE.b₀), pers x1 (lift hE.a₀),
      pers y1 ((lift hE.b₀).add (lift hE.b₁))] with p l1 l2 l3 l4 l5 l6
    rcases h4 with h | h
    · exact Or.inl ⟨⟨l1 h.1.1, l2 h.1.2⟩, l3 h.2.1, l4 h.2.2⟩
    · exact Or.inr ⟨⟨l1 h.1.1, l5 h.1.2⟩, l3 h.2.1, l6 h.2.2⟩
  have h5 : ∀ᶠ w in 𝓝 o, t w < t o + δ' / 2 := ht.eventually_lt continuousAt_const (by linarith)
  filter_upwards [h1, h2, h3, h5] with w l1 l2 l3 l5 s hs0 hs
  by_cases a1 : s < δ
  · exact l1 s hs0 a1
  by_cases a2 : t w - s < δ'
  · have := l2 (t w - s) (by linarith) a2
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply] at this
    rw [show X w + t w * α w + (t w - s) * -α w = X w + s * α w by ring,
      show Y w + t w * β w + (t w - s) * -β w = Y w + s * β w by ring] at this
    exact this
  · exact l3 s ⟨not_lt.1 a1, by linarith [not_lt.1 a2]⟩

/-! ### The billiard at a wall or a corner -/

lemma cin_iff {D : Dims} {x y : ℝ} : (⟨x, y⟩ : ℂ) ∈ D.tab.carrier ↔ D.Cin x y := D.mem_tab x y

/-- a point on a wall or a convex corner is not inside -/
lemma not_cin {D : Dims} {m : Fin 11} {x y α β : ℝ} (h : D.Eqt m x y) (h' : D.Opt m x y α β) :
    ¬ D.Cin x y := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  unfold Opt at h'
  unfold Eqt at h
  unfold Cin
  rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ |
    ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
    simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, or_false, false_or] at h <;>
    rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) <;> linarith

/-- the directions at the end of a leg: a leg inside the table that ends on a wall or a corner comes
from inside -/
lemma opt_of_end {D : Dims} {m : Fin 11} {x y α β t : ℝ} (ht : 0 < t) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hin : ∀ s, 0 < s → s < t → D.Cin (x - s * α) (y - s * β))
    (h : D.Eqt m x y) (h1 : m = 0 → 0 < x ∧ x < D.a₀ + D.a₁) (h2 : m = 1 → 0 < y ∧ y < D.b₀)
    (h3 : m = 2 → D.a₀ < x ∧ x < D.a₀ + D.a₁) (h4 : m = 3 → D.b₀ < y ∧ y < D.b₀ + D.b₁)
    (h5 : m = 4 → 0 < x ∧ x < D.a₀) (h6 : m = 5 → 0 < y ∧ y < D.b₀ + D.b₁) :
    D.Opt m x y (-α) (-β) := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  -- a point just before the end
  obtain ⟨s, hs0, hs, hsx, hsy⟩ : ∃ s, 0 < s ∧ s < t ∧ (D.a₀ < x → D.a₀ < x - s * α) ∧
      (D.b₀ < y → D.b₀ < y - s * β) := by
    have c1 : ContinuousAt (fun s : ℝ => x - s * α) 0 := by fun_prop
    have c2 : ContinuousAt (fun s : ℝ => y - s * β) 0 := by fun_prop
    have k1 := pers (continuousAt_const (y := D.a₀)) c1
    have k2 := pers (continuousAt_const (y := D.b₀)) c2
    simp only [zero_mul, sub_zero] at k1 k2
    have k3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < t := nhdsWithin_le_nhds (Iio_mem_nhds ht)
    have k1' := k1.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    have k2' := k2.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    have k4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    obtain ⟨s, ⟨⟨l1, l2⟩, l3⟩, l4⟩ := (((k1'.and k2').and k3).and k4).exists
    exact ⟨s, l4, l3, l1, l2⟩
  have hc := hin s hs0 hs
  have sα : 0 < s * α → 0 < α := fun h => (pos_iff_pos_of_mul_pos h).1 hs0
  have sα' : s * α < 0 → α < 0 := fun h => by
    by_contra h'
    exact absurd (mul_nonneg hs0.le (not_lt.1 h')) (not_le.2 h)
  have sβ : 0 < s * β → 0 < β := fun h => (pos_iff_pos_of_mul_pos h).1 hs0
  have sβ' : s * β < 0 → β < 0 := fun h => by
    by_contra h'
    exact absurd (mul_nonneg hs0.le (not_lt.1 h')) (not_le.2 h)
  have hx0 : 0 < x - s * α := by rcases hc with h | h <;> exact h.1.1
  have hy0 : 0 < y - s * β := by rcases hc with h | h <;> exact h.2.1
  have hxA : x - s * α < D.a₀ + D.a₁ := by rcases hc with h | h <;> linarith [h.1.2]
  have hyB : y - s * β < D.b₀ + D.b₁ := by rcases hc with h | h <;> linarith [h.2.2]
  unfold Eqt at h
  unfold Opt
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, or_false, false_or]
  · exact ⟨by linarith [sβ' (by linarith)], h1 rfl⟩
  · exact ⟨by linarith [sα (by linarith)], h2 rfl⟩
  · have hx := hsx (h3 rfl).1
    have : y - s * β < D.b₀ := by rcases hc with h | h <;> [exact h.2.2; linarith [h.1.2]]
    exact ⟨by linarith [sβ (by linarith)], h3 rfl⟩
  · have hy := hsy (h4 rfl).1
    have : x - s * α < D.a₀ := by rcases hc with h | h <;> [linarith [h.2.2]; exact h.1.2]
    exact ⟨by linarith [sα (by linarith)], h4 rfl⟩
  · exact ⟨by linarith [sβ (by linarith)], h5 rfl⟩
  · exact ⟨by linarith [sα' (by linarith)], h6 rfl⟩
  · exact ⟨by linarith [sα' (by linarith)], by linarith [sβ' (by linarith)]⟩
  · exact ⟨by linarith [sα (by linarith)], by linarith [sβ' (by linarith)]⟩
  · have hx := hsx (by linarith)
    have : y - s * β < D.b₀ := by rcases hc with h | h <;> [exact h.2.2; linarith [h.1.2]]
    exact ⟨by linarith [sα (by linarith)], by linarith [sβ (by linarith)]⟩
  · have hy := hsy (by linarith)
    have : x - s * α < D.a₀ := by rcases hc with h | h <;> [linarith [h.2.2]; exact h.1.2]
    exact ⟨by linarith [sα (by linarith)], by linarith [sβ (by linarith)]⟩
  · exact ⟨by linarith [sα' (by linarith)], by linarith [sβ (by linarith)]⟩

end Dims
end PolySystem
end RationalBilliards
