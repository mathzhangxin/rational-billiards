/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.Cylinders

/-!
# The saddle connections of a marked translation surface, counted

A *saddle connection* of a marked surface `X` is a straight segment that joins two marked points
(the same one allowed) and has no marked point in its interior.  It is counted once, without
orientation, by its length; different segments with the same holonomy are counted separately.  The
marked points may be regular.

* `Saddle α`: (D) the saddle connections: the holonomy up to sign and the open segment, as a subset
  of the surface;
* `sadCount α L`: (D) the number `N^sc_X(L)` of saddle connections of length at most `L`.

The parametrized segments are `Moduli.IsSaddleConnection`.  No `sorry`, no axiom.
-/

open Set Filter Topology Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Moduli

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **(D) the saddle connections** of `α`, without orientation: the one of the two holonomies `± v`
with `Pos v`, and the open segment -/
def Saddle (α : TranslationStructure S₀ p₀ κ) : Type :=
  {c : ℂ × Set S₀ // Pos c.1 ∧ ∃ γ, IsSaddleConnection α γ c.1 ∧ c.2 = γ '' Ioo (0 : ℝ) 1}

/-- (D) the holonomy, up to sign -/
def Saddle.vec {α : TranslationStructure S₀ p₀ κ} (c : Saddle α) : ℂ := c.1.1

/-- (D) the open segment -/
def Saddle.seg {α : TranslationStructure S₀ p₀ κ} (c : Saddle α) : Set S₀ := c.1.2

/-- (D) **`N^sc_X(L)`**, the number of saddle connections of length at most `L` -/
noncomputable def sadCount (α : TranslationStructure S₀ p₀ κ) (L : ℝ) : ℕ∞ :=
  {c : Saddle α | ‖c.vec‖ ≤ L}.encard

lemma Saddle.pos {α : TranslationStructure S₀ p₀ κ} (c : Saddle α) : Pos c.vec := c.2.1

lemma Saddle.vec_ne {α : TranslationStructure S₀ p₀ κ} (c : Saddle α) : c.vec ≠ 0 := c.pos.ne_zero

lemma Saddle.ext {α : TranslationStructure S₀ p₀ κ} {c c' : Saddle α} (h : c.vec = c'.vec)
    (h' : c.seg = c'.seg) : c = c' := Subtype.ext (Prod.ext h h')

lemma Saddle.exists_param {α : TranslationStructure S₀ p₀ κ} (c : Saddle α) :
    ∃ γ, IsSaddleConnection α γ c.vec ∧ c.seg = γ '' Ioo (0 : ℝ) 1 := c.2.2

end Sat18Cnt
end RationalBilliards
