/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.CylindersOfCovers

/-!
# Regular marked points at the fixed points of a half-turn cut every cylinder into two

Paper v14, Lemma 15.2 (tex 5673–5684): "On each cylinder the half-turn sends `(s, t)` to
`(c - s, H - t)`, with `s` modulo the circumference and `H` the height.  Its two fixed points cut
the middle circle into halves … Restoring the marks splits the cylinder into two bands."

`α` is a translation structure on `S₀`, `β` one on `E`, `F : E ≃ₜ S₀` identifies the two surfaces
and forms, and `β` has more marked points.

* `FormMap b α f l`: off the marked points of `α`, `f` pulls the form of `α` back to `l` times the
  form of `b`;
* `HalfTurn α τ`: `τ` pulls the form of `α` back to its negative and preserves every cylinder;
* `HalfTurn.center`: on the strip of a cylinder with middle line `im z = 0`, `τ` is `z ↦ w - z` with
  `w` real, so its fixed points lie on the middle circle, and there are such points;
* **`MarksHalf.exists_map`**: if the marked points of `β` are, off the marked points of `α`, the
  fixed points of `τ`, then every cylinder of `α` contains exactly two cylinders of `β`: they are
  what is left of it without one closed geodesic, which runs through exactly two marked points, the
  only ones in the cylinder;
* `cylCount_of_two`: so `N_β(L) = 2 N_α(L)` for every `L`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics Function
open scoped Manifold ENNReal Real

namespace RationalBilliards
namespace Sat22

open Sat11Top Sat12Com Sat13 Sec13 Sat18Cnt

set_option linter.unusedSectionVars false

variable {E S₀ : Type} [TopologicalSpace E] [T2Space E] [CompactSpace E] [ConnectedSpace E]
  [ChartedSpace ℂ E] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) E]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m m' : ℕ}
  {q : Fin m' → E} {p₀ : Fin m → S₀} {κ' : Fin m' → ℕ} {κ : Fin m → ℕ}
  {b : TranslationStructure E q κ'} {α : TranslationStructure S₀ p₀ κ}
  {f : E → S₀} {l : ℝ} {𝓛' : FlatLoc E (range q)} {𝓛 : FlatLoc S₀ (range p₀)}

/-- (D) off the marked points of `α`, `f` pulls the form of `α` back to `l` times the form of `b`;
`b` may have marked points where `α` has none, and `l` may be negative -/
structure FormMap (b : TranslationStructure E q κ') (α : TranslationStructure S₀ p₀ κ) (f : E → S₀)
    (l : ℝ) : Prop where
  ne : l ≠ 0
  continuous : Continuous f
  diff : ∀ x, f x ∉ range p₀ → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  form : ∀ x, f x ∉ range p₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
    α.complexCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = l * b.complexCovector x v

namespace FormMap

variable (h : FormMap b α f l)
include h

lemma neC : (l : ℂ) ≠ 0 := by exact_mod_cast h.ne

/-- a primitive of the form of `α` gives a primitive of the form of `b` -/
lemma prim_up {P : S₀ → ℂ} {x : E} (hx : f x ∉ range p₀)
    (hP : IsPrimAt α P (f x)) : IsPrimAt b (fun y => (l : ℂ)⁻¹ * P (f y)) x := by
  obtain ⟨L, hL, hLv⟩ := hP
  have h1 := HasMFDerivAt.comp x hL (h.diff x hx).hasMFDerivAt
  have e : (fun y => (l : ℂ)⁻¹ * P (f y)) = (l⁻¹ : ℝ) • (P ∘ f) := by
    ext y; simp
  rw [e]
  refine ⟨_, h1.const_smul l⁻¹, fun v => ?_⟩
  show (l⁻¹ : ℝ) • L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = _
  rw [hLv, h.form x hx v, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel_left₀ h.neC]

/-- flat coordinates go down with the factor `l` -/
lemma sol_down (h𝓛' : IsNatural b 𝓛') (h𝓛 : IsNatural α 𝓛)
    {T : Type*} [TopologicalSpace T] {e : T → E} {Φ : T → ℂ} {t : T} (hs : Sol 𝓛' e Φ t)
    (hm : f (e t) ∉ range p₀) : Sol 𝓛 (fun s => f (e s)) (fun s => (l : ℂ) * Φ s) t := by
  obtain ⟨P, -, hP⟩ := exists_c1_prim α (f (e t))
  have h1 : ∀ᶠ y in 𝓝 (e t), IsPrimAt b (fun y => (l : ℂ)⁻¹ * P (f y)) y := by
    filter_upwards [h.continuous.continuousAt.eventually hP, h.continuous.continuousAt.eventually
      ((finite_range p₀).isClosed.isOpen_compl.mem_nhds hm)] with y h1 h2
    exact h.prim_up h2 h1
  refine sol_of_prim h𝓛 (h.continuous.continuousAt.comp hs.cont) hm hP ?_
  filter_upwards [prim_of_sol h𝓛' hs h1] with s hs'
  rw [← mul_sub, ← hs', ← mul_sub, mul_inv_cancel_left₀ h.neC]

/-- flat coordinates go up, off the marked points of `b` -/
lemma sol_up (h𝓛' : IsNatural b 𝓛') (h𝓛 : IsNatural α 𝓛)
    {T : Type*} [TopologicalSpace T] {e : T → E} {Φ : T → ℂ} {t : T} (hc : ContinuousAt e t)
    (hm : e t ∉ range q) (hs : Sol 𝓛 (fun s => f (e s)) Φ t) :
    Sol 𝓛' e (fun s => (l : ℂ)⁻¹ * Φ s) t := by
  obtain ⟨P, -, hP⟩ := exists_c1_prim α (f (e t))
  have h1 : ∀ᶠ y in 𝓝 (e t), IsPrimAt b (fun y => (l : ℂ)⁻¹ * P (f y)) y := by
    filter_upwards [h.continuous.continuousAt.eventually hP, h.continuous.continuousAt.eventually
      ((finite_range p₀).isClosed.isOpen_compl.mem_nhds hs.notMem)] with y h1 h2
    exact h.prim_up h2 h1
  refine sol_of_prim h𝓛' hc hm h1 ?_
  filter_upwards [prim_of_sol h𝓛 hs hP] with s hs'
  rw [← mul_sub, ← mul_sub, hs']

end FormMap

/-! ### Strips with the same vector -/

/-- two strips that agree at one point up to the translation `d` agree up to it where both are
defined -/
lemma str_eq_add {v : ℂ} {D G : ℂ → S₀} {A B : ℝ} (hD : Str 𝓛 v D A B)
    (hG : Str 𝓛 v G A B) {d z₀ z : ℂ} (h0 : G z₀ = D (z₀ + d))
    (h1 : A < z₀.im ∧ z₀.im < B ∧ A < z₀.im + d.im ∧ z₀.im + d.im < B)
    (h2 : A < z.im ∧ z.im < B ∧ A < z.im + d.im ∧ z.im + d.im < B) : G z = D (z + d) := by
  have hconv : Convex ℝ {z : ℂ | max A (A - d.im) < z.im ∧ z.im < min B (B - d.im)} :=
    convex_strip _ _
  have hmem : ∀ z : ℂ, (A < z.im ∧ z.im < B ∧ A < z.im + d.im ∧ z.im + d.im < B) →
      z ∈ {z : ℂ | max A (A - d.im) < z.im ∧ z.im < min B (B - d.im)} := fun z hz =>
    ⟨max_lt hz.1 (by linarith), lt_min hz.2.1 (by linarith)⟩
  refine Sol.eqOn' (𝓛 := 𝓛) hconv.isPreconnected (-(d * v))
    (e₁ := G) (e₂ := fun z => D (z + d)) (Φ := fun w => w * v) (Φ₂ := fun w => (w + d) * v)
    (fun z hz => ?_) (fun z hz => ?_) (fun s => by ring) (hmem z₀ h1) h0 (hmem z h2)
  · exact hG.sol z ((le_max_left _ _).trans_lt hz.1) (hz.2.trans_le (min_le_left _ _))
  · have h3 := (le_max_right _ _).trans_lt hz.1
    have h4 := hz.2.trans_le (min_le_right _ _)
    exact Sol.comp (g := fun z : ℂ => z + d) (t' := z)
      (hD.sol (z + d) (by rw [Complex.add_im]; linarith) (by rw [Complex.add_im]; linarith))
      (by fun_prop)

/-! ### The half-turn on a cylinder -/

/-- (D) **a half-turn**: it takes the form to its negative and preserves every cylinder -/
structure HalfTurn (α : TranslationStructure S₀ p₀ κ) (τ : S₀ → S₀) : Prop where
  map : FormMap α α τ (-1)
  notMem : ∀ x, x ∉ range p₀ → τ x ∉ range p₀
  band : ∀ v, ∀ x ∈ core α v, τ x ∈ connectedComponentIn (core α v) x

/-- only the form matters -/
lemma HalfTurn.congr {α' : TranslationStructure S₀ p₀ κ} {τ : S₀ → S₀} (h : HalfTurn α τ)
    (e : ∀ x (v : TangentSpace 𝓘(ℝ, ℂ) x), α'.complexCovector x v = α.complexCovector x v) :
    HalfTurn α' τ := by
  have hg : ∀ {γ v}, IsClosedGeo α' γ v ↔ IsClosedGeo α γ v := fun {γ v} =>
    ⟨fun h => ⟨⟨h.cont, h.notMem, h.mdiff, fun t => (e _ _).symm.trans (h.vel t)⟩, h.ne_zero,
      h.periodic, h.primitive⟩, fun h => ⟨⟨h.cont, h.notMem, h.mdiff, fun t =>
        (e _ _).trans (h.vel t)⟩, h.ne_zero, h.periodic, h.primitive⟩⟩
  have hc : ∀ v, core α' v = core α v := fun v => by
    ext x; exact exists_congr fun γ => and_congr_left fun _ => hg
  refine ⟨⟨h.map.ne, h.map.continuous, h.map.diff, fun x hx v => ?_⟩, h.notMem, fun v x hx => ?_⟩
  · rw [e, e]; exact h.map.form x hx v
  · rw [hc] at hx ⊢; exact h.band v x hx

section Center

variable {τ : S₀ → S₀} (h : HalfTurn α τ) (h𝓛 : IsNatural α 𝓛)
include h h𝓛

/-- the half-turn takes a strip, run backwards, to a strip -/
lemma HalfTurn.str {v : ℂ} {D : ℂ → S₀} {h₀ : ℝ} (hD : Str 𝓛 v D (-h₀) h₀) :
    Str 𝓛 v (fun z => τ (D (-z))) (-h₀) h₀ := by
  refine ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
  · have h3 := Sol.comp (g := fun z : ℂ => -z) (t' := z)
      (hD.sol (-z) (by rw [Complex.neg_im]; linarith) (by rw [Complex.neg_im]; linarith))
      (by fun_prop)
    exact (h.map.sol_down h𝓛 h𝓛 h3 (h.notMem _ h3.notMem)).congr_coord 0
      (Eventually.of_forall fun s => by simp only [Function.comp_apply]; push_cast; ring)
  · have h3 := hD.per (-(z + 1)) (by simp; linarith) (by simp; linarith)
    show τ (D (-(z + 1))) = τ (D (-z))
    rw [← h3]; congr 2; ring

/-- **on a cylinder the half-turn is `z ↦ w - z`**, `w` real, where `im z = 0` is the middle circle
(tex 5679–5681) -/
theorem HalfTurn.center [Nonempty (Fin m)] {c : Cylinder α} {D : ℂ → S₀} {h₀ : ℝ}
    (P : Param 𝓛 c D h₀) :
    ∃ w : ℝ, ∀ z : ℂ, -h₀ < z.im → z.im < h₀ → τ (D z) = D (w - z) := by
  have hZ : (range p₀).Nonempty := range_nonempty _
  have hpos := P.pos
  set G : ℂ → S₀ := fun z => τ (D (-z)) with hGdef
  have hG : Str 𝓛 c.vec G (-h₀) h₀ := h.str h𝓛 P.str
  have hGb : ∀ z : ℂ, -h₀ < z.im → z.im < h₀ → G z ∈ c.band := fun z h1 h2 => by
    have h3 := P.mem (-z) (by rw [Complex.neg_im]; linarith) (by rw [Complex.neg_im]; linarith)
    obtain ⟨h4, h5⟩ := c.band_eq h3
    rw [h5]; exact h.band _ _ h4
  have hinj : ∀ {z z' : ℂ}, -h₀ < z.im → z.im < h₀ → -h₀ < z'.im → z'.im < h₀ → D z = D z' →
      z'.im = z.im := fun h1 h2 h3 h4 he => by
    obtain ⟨k, hk⟩ := P.str.injective hZ c.vec_ne P.once h1 h2 h3 h4 he
    rw [hk]; simp
  obtain ⟨w, w1, w2, hw⟩ := P.surj _ (hGb 0 (by simpa using hpos) (by simpa using hpos))
  have hw0 : G 0 = D (0 + w) := by rw [zero_add]; exact hw.symm
  have h0' : -h₀ < (0 : ℂ).im ∧ (0 : ℂ).im < h₀ ∧ -h₀ < (0 : ℂ).im + w.im ∧
      (0 : ℂ).im + w.im < h₀ := by
    rw [Complex.zero_im, zero_add]; exact ⟨by linarith, hpos, w1, w2⟩
  -- the height changes by `im w` where the translated strip comes near
  have key : ∀ z₁ : ℂ, -h₀ < z₁.im → z₁.im < h₀ →
      (∀ ε > 0, ∃ y : ℝ, |y - z₁.im| < ε ∧ -h₀ < y ∧ y < h₀ ∧ -h₀ < y + w.im ∧ y + w.im < h₀) →
      -h₀ < z₁.im + w.im ∧ z₁.im + w.im < h₀ := fun z₁ h1 h2 hy => by
    obtain ⟨z₂, a1, a2, a3⟩ := P.surj _ (hGb z₁ h1 h2)
    obtain ⟨y, y1, y2, y3, y4, y5⟩ := hy (min (z₂.im + h₀) (h₀ - z₂.im))
      (lt_min (by linarith) (by linarith))
    have y6 := y1.trans_le (min_le_left _ _)
    have y7 := y1.trans_le (min_le_right _ _)
    rw [abs_lt] at y6 y7
    set z : ℂ := ⟨0, y⟩ with hz
    have b1 := str_eq_add P.str hG hw0 h0' (z := z) ⟨y2, y3, y4, y5⟩
    have e1 : (z₂ - z₁).im = z₂.im - z₁.im := Complex.sub_im _ _
    have b2 := str_eq_add P.str hG (d := z₂ - z₁) (z₀ := z₁) (z := z)
      (by rw [add_sub_cancel]; exact a3.symm)
      ⟨h1, h2, by rw [e1]; linarith, by rw [e1]; linarith⟩
      ⟨y2, y3, by rw [e1]; change _ < y + _; linarith [y6.1],
        by rw [e1]; change y + _ < _; linarith [y7.2]⟩
    have b3 := hinj (by rw [Complex.add_im]; exact y4) (by rw [Complex.add_im]; exact y5)
      (by rw [Complex.add_im, e1]; change _ < y + _; linarith [y6.1])
      (by rw [Complex.add_im, e1]; change y + _ < _; linarith [y7.2]) (b1.symm.trans b2)
    rw [Complex.add_im, Complex.add_im, e1] at b3
    constructor <;> linarith
  have hwim : w.im = 0 := by
    rcases lt_trichotomy w.im 0 with hn | hn | hn
    · exfalso
      have := (key ⟨0, -h₀ - w.im⟩ (by change _ < -h₀ - w.im; linarith)
        (by change -h₀ - w.im < _; linarith) fun ε hε => by
          refine ⟨-h₀ - w.im + min (ε / 2) h₀, ?_, ?_, ?_, ?_, ?_⟩
          · change |-h₀ - w.im + min (ε / 2) h₀ - (-h₀ - w.im)| < ε
            have a1 := min_le_left (ε / 2) h₀
            have a2 : 0 < min (ε / 2) h₀ := lt_min (by linarith) hpos
            rw [add_sub_cancel_left, abs_of_pos a2]; linarith
          all_goals
            have a1 := min_le_right (ε / 2) h₀
            have a2 : 0 < min (ε / 2) h₀ := lt_min (by linarith) hpos
            linarith).1
      change -h₀ < -h₀ - w.im + w.im at this
      linarith
    · exact hn
    · exfalso
      have := (key ⟨0, h₀ - w.im⟩ (by change _ < h₀ - w.im; linarith)
        (by change h₀ - w.im < _; linarith) fun ε hε => by
          refine ⟨h₀ - w.im - min (ε / 2) h₀, ?_, ?_, ?_, ?_, ?_⟩
          · change |h₀ - w.im - min (ε / 2) h₀ - (h₀ - w.im)| < ε
            have a1 := min_le_left (ε / 2) h₀
            have a2 : 0 < min (ε / 2) h₀ := lt_min (by linarith) hpos
            rw [sub_sub_cancel_left, abs_neg, abs_of_pos a2]; linarith
          all_goals
            have a1 := min_le_right (ε / 2) h₀
            have a2 : 0 < min (ε / 2) h₀ := lt_min (by linarith) hpos
            linarith).2
      change h₀ - w.im + w.im < h₀ at this
      linarith
  refine ⟨w.re, fun z h1 h2 => ?_⟩
  have hwr : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [hwim])
  have h3 := str_eq_add P.str hG hw0 h0' (z := -z)
    (by rw [hwim, Complex.neg_im, add_zero]; exact ⟨by linarith, by linarith, by linarith,
      by linarith⟩)
  rw [hwr, sub_eq_neg_add, ← h3, hGdef]
  dsimp only
  rw [neg_neg]

end Center

/-! ### The two halves of a cylinder -/

/-- the marked points of `β` are regular points of `α` fixed by the half-turn, and the marked
points of `α` -/
structure MarksHalf (β : TranslationStructure E q κ') (α : TranslationStructure S₀ p₀ κ)
    (F : E ≃ₜ S₀) (τ : S₀ → S₀) : Prop where
  map : FormMap β α F 1
  sub : ∀ x, F x ∈ range p₀ → x ∈ range q
  half : HalfTurn α τ
  fixed : ∀ x, F x ∉ range p₀ → (x ∈ range q ↔ τ (F x) = F x)

section Two

variable {β : TranslationStructure E q κ'} {F : E ≃ₜ S₀} {τ : S₀ → S₀}

variable (h : MarksHalf β α F τ)
include h

/-- a closed geodesic of `β` is one of `α` -/
lemma MarksHalf.geo_down (h𝓛' : IsNatural β 𝓛') (h𝓛 : IsNatural α 𝓛) {γ : ℝ → E} {v : ℂ}
    (hγ : IsClosedGeo β γ v) : IsClosedGeo α (fun t => F (γ t)) v where
  toIsGeo := geo_of_sol h𝓛 fun t =>
    (h.map.sol_down h𝓛' h𝓛 (sol_of_geo h𝓛' hγ.toIsGeo t) fun hm =>
      hγ.notMem t (h.sub _ hm)).congr_coord 0 (Eventually.of_forall fun s => by push_cast; ring)
  ne_zero := hγ.ne_zero
  periodic t := congrArg F (hγ.periodic t)
  primitive t ht e := hγ.primitive t ht (F.injective e)

lemma MarksHalf.core_down (h𝓛' : IsNatural β 𝓛') (h𝓛 : IsNatural α 𝓛) {v : ℂ} {x : E}
    (hx : x ∈ core β v) : F x ∈ core α v := by
  obtain ⟨γ, hγ, rfl⟩ := hx
  exact ⟨_, h.geo_down h𝓛' h𝓛 hγ, rfl⟩

/-- the cylinder of `α` around a cylinder of `β` -/
lemma MarksHalf.exists_down (h𝓛' : IsNatural β 𝓛') (h𝓛 : IsNatural α 𝓛) (d : Cylinder β) :
    ∃ c : Cylinder α, c.vec = d.vec ∧ F '' d.band ⊆ c.band := by
  obtain ⟨x, hx⟩ := d.nonempty
  obtain ⟨h1, h2⟩ := d.band_eq hx
  have h3 := h.core_down h𝓛' h𝓛 h1
  refine ⟨mkCyl d.vec_ne h3, (mkCyl_vec d.vec_ne h3).resolve_right fun e =>
    not_pos_neg d.pos (e ▸ (mkCyl d.vec_ne h3).pos), ?_⟩
  rw [mkCyl_band, h2]
  refine (isPreconnected_connectedComponentIn.image F
    F.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem F (mem_connectedComponentIn h1)) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h.core_down h𝓛' h𝓛 (connectedComponentIn_subset _ _ hy)

omit h in
/-- a line of a strip whose lines are run once is a closed geodesic -/
lemma _root_.RationalBilliards.Sat18Cnt.Param.closedGeo (h𝓛 : IsNatural α 𝓛) {c : Cylinder α}
    {D : ℂ → S₀} {h₀ : ℝ} (P : Param 𝓛 c D h₀) {z : ℂ} (h1 : -h₀ < z.im) (h2 : z.im < h₀) :
    IsClosedGeo α (fun t : ℝ => D (z + t)) c.vec where
  toIsGeo := geo_of_sol h𝓛 (P.str.line h1 h2)
  ne_zero := c.vec_ne
  periodic t := by
    have := P.str.per (z + t) (by simpa using h1) (by simpa using h2)
    show D (z + ((t + 1 : ℝ) : ℂ)) = D (z + t)
    rw [← this]; congr 1; push_cast; ring
  primitive t ht e := P.once z h1 h2 t ht (by simpa using e)

/-- **every cylinder of `α` contains exactly two cylinders of `β`**, the two components of the
complement of one closed geodesic, the middle circle (tex 5681–5684) -/
theorem MarksHalf.exists_halves [Nonempty (Fin m)] (h𝓛' : IsNatural β 𝓛') (h𝓛 : IsNatural α 𝓛)
    (c : Cylinder α) : ∃ (d₁ d₂ : Cylinder β) (γ : ℝ → S₀), d₁ ≠ d₂ ∧ IsClosedGeo α γ c.vec ∧
      range γ ⊆ c.band ∧ F '' d₁.band ∪ F '' d₂.band = c.band \ range γ ∧
      (∃ x y, x ≠ y ∧ x ∈ range γ ∧ y ∈ range γ ∧ F '' range q ∩ c.band = {x, y}) ∧
      ∀ d : Cylinder β, (d.vec = c.vec ∧ (F '' d.band ∩ c.band).Nonempty) ↔ d = d₁ ∨ d = d₂ := by
  have hZ : (range p₀).Nonempty := range_nonempty _
  obtain ⟨D, h₀, P⟩ := c.exists_center h𝓛
  obtain ⟨w, hw⟩ := h.half.center h𝓛 P
  have hpos := P.pos
  have hinj : ∀ {z z' : ℂ}, -h₀ < z.im → z.im < h₀ → -h₀ < z'.im → z'.im < h₀ → D z = D z' →
      z'.im = z.im := fun h1 h2 h3 h4 he => by
    obtain ⟨k, hk⟩ := P.str.injective hZ c.vec_ne P.once h1 h2 h3 h4 he
    rw [hk]; simp
  have hreg : ∀ z : ℂ, -h₀ < z.im → z.im < h₀ → D z ∉ range p₀ := fun z h1 h2 =>
    (P.str.sol z h1 h2).notMem
  have hF : ∀ y, F (F.symm y) = y := F.apply_symm_apply
  -- a marked point on the middle circle, and none elsewhere
  have hmid : F.symm (D ((w / 2 : ℝ) : ℂ)) ∈ range q := by
    have h1 : -h₀ < (((w / 2 : ℝ) : ℂ)).im := by rw [Complex.ofReal_im]; linarith
    have h2 : (((w / 2 : ℝ) : ℂ)).im < h₀ := by rw [Complex.ofReal_im]; exact hpos
    rw [h.fixed _ (by rw [hF]; exact hreg _ h1 h2), hF, hw _ h1 h2]
    congr 1; push_cast; ring
  have hoff : ∀ z : ℂ, -h₀ < z.im → z.im < h₀ → z.im ≠ 0 → F.symm (D z) ∉ range q :=
    fun z h1 h2 h0 hm => by
      rw [h.fixed _ (by rw [hF]; exact hreg _ h1 h2), hF, hw _ h1 h2] at hm
      have h3 : ((w : ℂ) - z).im = -z.im := by simp
      have := hinj (by rw [h3]; linarith) (by rw [h3]; linarith) h1 h2 hm
      rw [h3] at this
      exact h0 (by linarith)
  -- the lines off the middle circle are closed geodesics of `β`
  have hcore : ∀ z : ℂ, -h₀ < z.im → z.im < h₀ → z.im ≠ 0 → F.symm (D z) ∈ core β c.vec :=
    fun z h1 h2 h0 => by
      have hg := P.closedGeo h𝓛 h1 h2
      refine ⟨fun t => F.symm (D (z + t)), ⟨geo_of_sol h𝓛' fun t => ?_, c.vec_ne,
        fun t => congrArg F.symm (hg.periodic t),
        fun t ht e => hg.primitive t ht (F.symm.injective e)⟩, by simp⟩
      have hs := sol_of_geo h𝓛 hg.toIsGeo t
      have hu := h.map.sol_up h𝓛' h𝓛 (e := fun t : ℝ => F.symm (D (z + t)))
        (Φ := fun t => (t : ℂ) * c.vec) (t := t) (F.symm.continuous.continuousAt.comp hs.cont)
        (hoff _ (by simpa using h1) (by simpa using h2) (by simpa using h0))
        (by simpa only [hF] using hs)
      exact hu.congr_coord 0 (Eventually.of_forall fun s => by simp)
  -- a half of the strip lies in one cylinder of `β`
  have hhalf : ∀ {A B : ℝ}, -h₀ ≤ A → B ≤ h₀ → (∀ y, A < y → y < B → y ≠ 0) → ∀ d : Cylinder β,
      d.vec = c.vec → ∀ z₀ : ℂ, A < z₀.im → z₀.im < B → F.symm (D z₀) ∈ d.band →
      ∀ z : ℂ, A < z.im → z.im < B → F.symm (D z) ∈ d.band := fun {A B} hA hB h0 d hd z₀ a1 a2 a3 z
      b1 b2 => by
    obtain ⟨-, hb⟩ := d.band_eq a3
    rw [hb, hd]
    have hc : ContinuousOn (fun z => F.symm (D z)) {z : ℂ | A < z.im ∧ z.im < B} := fun z hz =>
      (F.symm.continuous.continuousAt.comp (P.str.sol z (by linarith [hz.1])
        (by linarith [hz.2])).cont).continuousWithinAt
    refine ((convex_strip A B).isPreconnected.image _ hc).subset_connectedComponentIn
      (mem_image_of_mem _ (show z₀ ∈ _ from ⟨a1, a2⟩)) ?_ (mem_image_of_mem _
        (show z ∈ _ from ⟨b1, b2⟩))
    rintro _ ⟨z, hz, rfl⟩
    exact hcore z (by linarith [hz.1]) (by linarith [hz.2]) (h0 _ hz.1 hz.2)
  -- a point of a cylinder of `β` inside `c` is off the middle circle
  have hside : ∀ x ∈ core β c.vec, F x ∈ c.band →
      ∃ z : ℂ, -h₀ < z.im ∧ z.im < h₀ ∧ z.im ≠ 0 ∧ D z = F x := by
    rintro _ ⟨γ, hγ, rfl⟩ hx
    obtain ⟨z, h1, h2, hz⟩ := P.surj _ hx
    refine ⟨z, h1, h2, fun h0 => ?_, hz⟩
    have h3 := Sol.eqOn (𝓛 := 𝓛) isPreconnected_univ
      (fun t _ => sol_of_geo h𝓛 (h.geo_down h𝓛' h𝓛 hγ).toIsGeo t)
      (fun t _ => P.str.line h1 h2 t) (mem_univ 0) (by simpa using hz.symm)
      (mem_univ (w / 2 - z.re))
    dsimp only at h3
    have h4 : z + ((w / 2 - z.re : ℝ) : ℂ) = ((w / 2 : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [h0])
    rw [h4] at h3
    refine hγ.notMem (w / 2 - z.re) ?_
    rw [← F.symm_apply_apply (γ _), h3]; exact hmid
  -- a cylinder of `β` that meets `c` lies in it
  have hsub : ∀ d : Cylinder β, d.vec = c.vec → (F '' d.band ∩ c.band).Nonempty →
      F '' d.band ⊆ c.band := by
    rintro d hd ⟨y, hy, hyc⟩
    obtain ⟨c', e1, e2⟩ := h.exists_down h𝓛' h𝓛 d
    obtain rfl : c' = c := Cylinder.eq_of_mem (v := c.vec) (Or.inl (e1.trans hd)) (Or.inl rfl)
      (e2 hy) hyc
    exact e2
  -- the two halves
  have p1 : (⟨0, h₀ / 2⟩ : ℂ).im = h₀ / 2 := rfl
  have p2 : (⟨0, -(h₀ / 2)⟩ : ℂ).im = -(h₀ / 2) := rfl
  have q1 := hcore ⟨0, h₀ / 2⟩ (by rw [p1]; linarith) (by rw [p1]; linarith)
    (by rw [p1]; linarith)
  have q2 := hcore ⟨0, -(h₀ / 2)⟩ (by rw [p2]; linarith) (by rw [p2]; linarith)
    (by rw [p2]; linarith)
  set d₁ := mkCyl c.vec_ne q1 with hd₁
  set d₂ := mkCyl c.vec_ne q2 with hd₂
  have v1 : d₁.vec = c.vec := (mkCyl_vec c.vec_ne q1).resolve_right fun e =>
    not_pos_neg c.pos (e ▸ (mkCyl c.vec_ne q1).pos)
  have v2 : d₂.vec = c.vec := (mkCyl_vec c.vec_ne q2).resolve_right fun e =>
    not_pos_neg c.pos (e ▸ (mkCyl c.vec_ne q2).pos)
  have m1 : F.symm (D ⟨0, h₀ / 2⟩) ∈ d₁.band := by
    rw [hd₁, mkCyl_band]; exact mem_connectedComponentIn q1
  have m2 : F.symm (D ⟨0, -(h₀ / 2)⟩) ∈ d₂.band := by
    rw [hd₂, mkCyl_band]; exact mem_connectedComponentIn q2
  have r1 : ∀ z : ℂ, 0 < z.im → z.im < h₀ → F.symm (D z) ∈ d₁.band :=
    hhalf (by linarith) le_rfl (fun y h1 _ => h1.ne') d₁ v1 _ (by rw [p1]; linarith)
      (by rw [p1]; linarith) m1
  have r2 : ∀ z : ℂ, -h₀ < z.im → z.im < 0 → F.symm (D z) ∈ d₂.band :=
    hhalf le_rfl hpos.le (fun y _ h1 => h1.ne) d₂ v2 _ (by rw [p2]; linarith)
      (by rw [p2]; linarith) m2
  have n1 : (F '' d₁.band ∩ c.band).Nonempty :=
    ⟨_, mem_image_of_mem F m1, (hF _).symm ▸ P.mem _ (by rw [p1]; linarith)
      (by rw [p1]; linarith)⟩
  have n2 : (F '' d₂.band ∩ c.band).Nonempty :=
    ⟨_, mem_image_of_mem F m2, (hF _).symm ▸ P.mem _ (by rw [p2]; linarith)
      (by rw [p2]; linarith)⟩
  have hopen : ∀ A B : ℝ, -h₀ ≤ A → B ≤ h₀ → IsOpen (D '' {z : ℂ | A < z.im ∧ z.im < B}) :=
    fun A B hA hB => by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      refine nhds_le_map c.vec_ne (P.str.sol z (by linarith [hz.1]) (by linarith [hz.2]))
        (image_mem_map (IsOpen.mem_nhds ?_ hz))
      exact (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
  have g0 := P.closedGeo h𝓛 (z := 0) (by simpa using hpos) (by simpa using hpos)
  refine ⟨d₁, d₂, _, fun e => ?_, g0, ?_, ?_, ?_, fun d => ⟨?_, ?_⟩⟩
  · -- they are different: a cylinder is connected
    have hc : IsPreconnected d₁.band := by
      rw [(d₁.band_eq m1).2]; exact isPreconnected_connectedComponentIn
    have k1 := hc.subset_left_of_subset_union
      (u := F ⁻¹' (D '' {z : ℂ | 0 < z.im ∧ z.im < h₀}))
      (v := F ⁻¹' (D '' {z : ℂ | -h₀ < z.im ∧ z.im < 0}))
      ((hopen 0 h₀ (by linarith) le_rfl).preimage F.continuous)
      ((hopen (-h₀) 0 le_rfl hpos.le).preimage F.continuous) ?_ ?_
      ⟨_, m1, ⟨_, ⟨by rw [p1]; linarith, by rw [p1]; linarith⟩, (hF _).symm⟩⟩
    · rw [← e] at m2
      obtain ⟨z, hz, hz'⟩ := k1 m2
      rw [hF] at hz'
      have := hinj (by linarith [hz.1]) hz.2 (by rw [p2]; linarith) (by rw [p2]; linarith) hz'
      rw [p2] at this
      linarith [hz.1]
    · rw [Set.disjoint_left]
      rintro x ⟨z, hz, h1⟩ ⟨z', hz', h2⟩
      have := hinj (by linarith [hz.1]) hz.2 hz'.1 (by linarith [hz'.2]) (h1.trans h2.symm)
      linarith [hz.1, hz'.2]
    · intro x hx
      obtain ⟨z, h1, h2, h0, h3⟩ := hside x (v1 ▸ (d₁.band_eq hx).1)
        (hsub d₁ v1 n1 (mem_image_of_mem F hx))
      rcases lt_or_gt_of_ne h0 with h0 | h0
      · exact Or.inr ⟨z, ⟨h1, h0⟩, h3⟩
      · exact Or.inl ⟨z, ⟨h0, h2⟩, h3⟩
  · rintro _ ⟨t, rfl⟩
    exact P.mem _ (by simpa using hpos) (by simpa using hpos)
  · have key : ∀ d : Cylinder β, d.vec = c.vec → (F '' d.band ∩ c.band).Nonempty →
        F '' d.band ⊆ c.band \ range fun t : ℝ => D (0 + t) := by
      rintro d hd hn _ ⟨x, hx, rfl⟩
      have h1 := hsub d hd hn (mem_image_of_mem F hx)
      refine ⟨h1, ?_⟩
      rintro ⟨t, ht⟩
      obtain ⟨z, a1, a2, a0, a3⟩ := hside x (hd ▸ (d.band_eq hx).1) h1
      have := hinj a1 a2 (by simpa using hpos) (by simpa using hpos) (a3.trans ht.symm)
      exact a0 (by simpa using this.symm)
    refine Subset.antisymm (union_subset (key d₁ v1 n1) (key d₂ v2 n2)) ?_
    rintro y ⟨hy, hy'⟩
    obtain ⟨z, h1, h2, rfl⟩ := P.surj y hy
    have h0 : z.im ≠ 0 := fun h0 => hy' ⟨z.re, by
      show D (0 + (z.re : ℂ)) = D z
      rw [zero_add]; exact congrArg D (Complex.ext (by simp) (by simp [h0]))⟩
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · exact Or.inr ⟨_, r2 z h1 h0, hF _⟩
    · exact Or.inl ⟨_, r1 z h0 h2, hF _⟩
  · -- the marked points in the cylinder
    have i0 : ∀ t : ℝ, -h₀ < ((t : ℝ) : ℂ).im ∧ ((t : ℝ) : ℂ).im < h₀ := fun t => by
      rw [Complex.ofReal_im]; exact ⟨by linarith, hpos⟩
    have hk : ∀ (k : ℕ) (t : ℝ), D ((t + k : ℝ) : ℂ) = D (t : ℂ) := fun k t => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← ih, ← P.str.per ((t + k : ℝ) : ℂ) (i0 _).1 (i0 _).2]; congr 1; push_cast; ring
    have hk' : ∀ (k : ℤ) (t : ℝ), D ((t + k : ℝ) : ℂ) = D (t : ℂ) := fun k t => by
      obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
      · exact_mod_cast hk n t
      · rw [← hk n (t + ((-n : ℤ) : ℝ))]; congr 1; push_cast; ring
    refine ⟨D ((w / 2 : ℝ) : ℂ), D ((w / 2 + 1 / 2 : ℝ) : ℂ), fun e => ?_, ⟨w / 2, ?_⟩,
      ⟨w / 2 + 1 / 2, ?_⟩, Subset.antisymm ?_ ?_⟩
    · refine P.once _ (i0 (w / 2)).1 (i0 _).2 (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
      rw [e]; congr 1; push_cast; ring
    · show D (0 + ((w / 2 : ℝ) : ℂ)) = _
      rw [zero_add]
    · show D (0 + ((w / 2 + 1 / 2 : ℝ) : ℂ)) = _
      rw [zero_add]
    · rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
      obtain ⟨z, h1, h2, h3⟩ := P.surj _ hy
      have h4 : F.symm (D z) ∈ range q := by rwa [h3, F.symm_apply_apply]
      have h0 : z.im = 0 := by_contra fun h0 => hoff z h1 h2 h0 h4
      rw [h.fixed _ (by rw [hF]; exact hreg _ h1 h2), hF, hw _ h1 h2] at h4
      obtain ⟨k, h5⟩ := P.str.injective hZ c.vec_ne P.once h1 h2
        (z' := w - z) (by simp [h0, hpos]) (by simp [h0, hpos]) h4.symm
      have h6 : z = ((w / 2 - k / 2 : ℝ) : ℂ) := by push_cast; linear_combination -h5 / 2
      rw [← h3, h6, mem_insert_iff, mem_singleton_iff]
      rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
      · left; rw [← hk' j]; congr 2; push_cast; ring
      · right; rw [← hk' (j + 1)]; congr 2; push_cast; ring
    · rintro _ (rfl | rfl)
      · exact ⟨⟨_, hmid, hF _⟩, P.mem _ (i0 _).1 (i0 _).2⟩
      · refine ⟨⟨F.symm (D ((w / 2 + 1 / 2 : ℝ) : ℂ)), ?_, hF _⟩, P.mem _ (i0 _).1 (i0 _).2⟩
        rw [h.fixed _ (by rw [hF]; exact hreg _ (i0 _).1 (i0 _).2), hF, hw _ (i0 _).1 (i0 _).2]
        have := hk' (-1) (w / 2 + 1 / 2)
        rw [← this]; congr 1; push_cast; ring
  · rintro ⟨hd, hn⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := hn
    obtain ⟨z, h1, h2, h0, h3⟩ := hside x (hd ▸ (d.band_eq hx).1) hy
    have h4 : F.symm (D z) = x := by rw [h3, F.symm_apply_apply]
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · exact Or.inr (Cylinder.eq_of_mem (v := c.vec) (Or.inl hd) (Or.inl v2) hx (h4 ▸ r2 z h1 h0))
    · exact Or.inl (Cylinder.eq_of_mem (v := c.vec) (Or.inl hd) (Or.inl v1) hx (h4 ▸ r1 z h0 h2))
  · rintro (rfl | rfl)
    exacts [⟨v1, n1⟩, ⟨v2, n2⟩]

/-- **the map from the cylinders of `β` to the cylinders of `α`**: it keeps the core vector, a
cylinder lies in its image, and every cylinder of `α` is the image of exactly two -/
theorem MarksHalf.exists_map [Nonempty (Fin m)] :
    ∃ f : Cylinder β → Cylinder α, (∀ d, (f d).vec = d.vec ∧ F '' d.band ⊆ (f d).band) ∧
      ∀ c, ∃ (d₁ d₂ : Cylinder β) (γ : ℝ → S₀), d₁ ≠ d₂ ∧ {d | f d = c} = {d₁, d₂} ∧
        IsClosedGeo α γ c.vec ∧ range γ ⊆ c.band ∧
        F '' d₁.band ∪ F '' d₂.band = c.band \ range γ ∧
        ∃ x y, x ≠ y ∧ x ∈ range γ ∧ y ∈ range γ ∧ F '' range q ∩ c.band = {x, y} := by
  obtain ⟨𝓛', h𝓛'⟩ := exists_natural β
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  choose f hf1 hf2 using h.exists_down h𝓛' h𝓛
  refine ⟨f, fun d => ⟨hf1 d, hf2 d⟩, fun c => ?_⟩
  obtain ⟨d₁, d₂, γ, h1, h2, h3, h4, h6, h5⟩ := h.exists_halves h𝓛' h𝓛 c
  refine ⟨d₁, d₂, γ, h1, ?_, h2, h3, h4, h6⟩
  ext d
  rw [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, ← h5]
  constructor
  · rintro rfl
    obtain ⟨x, hx⟩ := d.nonempty
    exact ⟨(hf1 d).symm, F x, mem_image_of_mem F hx, hf2 d (mem_image_of_mem F hx)⟩
  · rintro ⟨hd, y, hy, hyc⟩
    exact Cylinder.eq_of_mem (v := c.vec) (Or.inl ((hf1 d).trans hd)) (Or.inl rfl) (hf2 d hy) hyc

end Two

/-- a map of the cylinders with two points in each fibre that keeps the lengths doubles the
count -/
theorem cylCount_of_two {β : TranslationStructure E q κ'} {f : Cylinder β → Cylinder α}
    (h1 : ∀ d, ‖(f d).vec‖ = ‖d.vec‖) (h2 : ∀ c, ∃ d₁ d₂, d₁ ≠ d₂ ∧ {d | f d = c} = {d₁, d₂})
    (L : ℝ) : cylCount β L = 2 * cylCount α L := by
  choose g₁ g₂ hne hg using h2
  have e1 : ∀ c, f (g₁ c) = c := fun c => by
    have : g₁ c ∈ {d | f d = c} := by rw [hg]; exact Or.inl rfl
    exact this
  have e2 : ∀ c, f (g₂ c) = c := fun c => by
    have : g₂ c ∈ {d | f d = c} := by rw [hg]; exact Or.inr rfl
    exact this
  have e3 : {d : Cylinder β | ‖d.vec‖ ≤ L} =
      g₁ '' {c | ‖c.vec‖ ≤ L} ∪ g₂ '' {c | ‖c.vec‖ ≤ L} := by
    ext d
    constructor
    · intro hd
      have h3 : d ∈ ({g₁ (f d), g₂ (f d)} : Set (Cylinder β)) := by rw [← hg]; rfl
      have h4 : ‖(f d).vec‖ ≤ L := (h1 d).trans_le hd
      rcases h3 with h3 | h3
      · exact Or.inl ⟨f d, h4, h3.symm⟩
      · exact Or.inr ⟨f d, h4, h3.symm⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact ((h1 _).symm.trans (by rw [e1])).trans_le hc
      · exact ((h1 _).symm.trans (by rw [e2])).trans_le hc
  have e4 : Disjoint (g₁ '' {c : Cylinder α | ‖c.vec‖ ≤ L}) (g₂ '' {c | ‖c.vec‖ ≤ L}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨c, -, rfl⟩ ⟨c', -, h⟩
    have h5 : c' = c := by rw [← e2 c', h, e1]
    subst h5
    exact hne c' h.symm
  rw [cylCount, e3, encard_union_eq e4, (LeftInverse.injective e1).encard_image,
    (LeftInverse.injective e2).encard_image, cylCount, two_mul]

end Sat22
end RationalBilliards
