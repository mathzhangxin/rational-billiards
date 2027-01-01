/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.Continuity
import RationalBilliards.Sec13_MarkedPoints.SummaryForCovers

/-!
# Cylinders of a cyclic triple cover

Paper, Section 14.1 (tex 5300–5312, 5407–5413): the cylinders of `X` and those of its cyclic
triple cover `X̃`, branched over the obstacles, lengths divided by `√3`.

For `IsTripleCover α' α π τ` (`α'` upstairs, `α` downstairs):
* `sol_down`, `sol_up`: flat coordinates downstairs are `√3` times those upstairs;
* `exists_lift`: a closed geodesic downstairs lifts (`π` is a covering map off the obstacles);
* `Above c c'`: the band of `c'` upstairs lies over the band of `c`;
* `exists_above`: every cylinder downstairs has a cylinder above it, of circumference at most `√3`
  times its own; `Above.unique`: it is determined by that cylinder.
* `Above.tall`: if the cylinder upstairs is high, so is the one downstairs.  Hence no heights
  collapse downstairs if none do upstairs, and the exceptional null set of the ordinary stratum of
  the covers serves for `X`: the linearity of `q` (Lemma 13.2 (i)) is not needed;
* `cylCount_le_up`: `N_X(L) ≤ N_X̃(√3 L)`.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {α' : TranslationStructure T₀ q₀ (upOrder κ)} {α : TranslationStructure S₀ p₀ κ}
  {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀} {𝓛' : FlatLoc T₀ (range q₀)} {𝓛 : FlatLoc S₀ (range p₀)}

lemma sqrt3_ne : ((√3 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'

/-- a primitive downstairs, divided by `√3`, is a primitive upstairs -/
lemma prim_up (h : IsTripleCover α' α π τ) {P : S₀ → ℂ} {x : T₀} (hx : x ∉ range q₀)
    (hP : IsPrimAt α P (π x)) : IsPrimAt α' (fun y => ((√3 : ℝ) : ℂ)⁻¹ * P (π y)) x := by
  obtain ⟨L, hL, hLv⟩ := hP
  have h1 := HasMFDerivAt.comp x hL
    ((h.contMDiffAt hx).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have e : (fun y => ((√3 : ℝ) : ℂ)⁻¹ * P (π y)) = ((√3 : ℝ)⁻¹ : ℝ) • (P ∘ π) := by
    ext y; simp
  rw [e]
  refine ⟨_, h1.const_smul (√3 : ℝ)⁻¹, fun v => ?_⟩
  have h2 := h.form x hx v
  have h3 : α.complexCovector (π x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π x v) =
      ((√3 : ℝ) : ℂ) * α'.complexCovector x v := by
    have e0 := congrFun h2 0
    have e1 := congrFun h2 1
    simp only [Pi.smul_apply, smul_eq_mul] at e0 e1
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]; exact e0
    · rw [Complex.im_ofReal_mul]; exact e1
  show ((√3 : ℝ)⁻¹ : ℝ) • L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π x v) = _
  rw [hLv, h3, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel_left₀ sqrt3_ne]

/-- flat coordinates go down with a factor `√3` -/
lemma sol_down (h : IsTripleCover α' α π τ) (h𝓛' : IsNatural α' 𝓛') (h𝓛 : IsNatural α 𝓛)
    {T : Type*} [TopologicalSpace T] {E : T → T₀} {Φ : T → ℂ} {t : T} (hs : Sol 𝓛' E Φ t) :
    Sol 𝓛 (fun s => π (E s)) (fun s => ((√3 : ℝ) : ℂ) * Φ s) t := by
  obtain ⟨P, -, hP⟩ := exists_c1_prim α (π (E t))
  have h1 : ∀ᶠ y in 𝓝 (E t), IsPrimAt α' (fun y => ((√3 : ℝ) : ℂ)⁻¹ * P (π y)) y := by
    filter_upwards [h.continuous.continuousAt.eventually hP,
      (finite_range q₀).isClosed.isOpen_compl.mem_nhds hs.notMem] with y h1 h2
    exact prim_up h h2 h1
  refine sol_of_prim h𝓛 (h.continuous.continuousAt.comp hs.cont) (h.notMem hs.notMem) hP ?_
  filter_upwards [prim_of_sol h𝓛' hs h1] with s hs'
  rw [← mul_sub, ← hs', ← mul_sub, mul_inv_cancel_left₀ sqrt3_ne]

/-- flat coordinates of a lift -/
lemma sol_up (h : IsTripleCover α' α π τ) (h𝓛' : IsNatural α' 𝓛') (h𝓛 : IsNatural α 𝓛)
    {T : Type*} [TopologicalSpace T] {E : T → T₀} {Φ : T → ℂ} {t : T} (hc : ContinuousAt E t)
    (hs : Sol 𝓛 (fun s => π (E s)) Φ t) :
    Sol 𝓛' E (fun s => ((√3 : ℝ) : ℂ)⁻¹ * Φ s) t := by
  obtain ⟨P, -, hP⟩ := exists_c1_prim α (π (E t))
  have hreg : E t ∉ range q₀ := by
    rintro ⟨i, hi⟩
    exact hs.notMem ⟨i, by rw [← hi]; exact (h.map_marked i).symm⟩
  have h1 : ∀ᶠ y in 𝓝 (E t), IsPrimAt α' (fun y => ((√3 : ℝ) : ℂ)⁻¹ * P (π y)) y := by
    filter_upwards [h.continuous.continuousAt.eventually hP,
      (finite_range q₀).isClosed.isOpen_compl.mem_nhds hreg] with y h1 h2
    exact prim_up h h2 h1
  refine sol_of_prim h𝓛' hc hreg h1 ?_
  filter_upwards [prim_of_sol h𝓛 hs hP] with s hs'
  rw [← mul_sub, ← mul_sub, hs']

/-- **`π` is a covering map off the obstacles** (tex 5095–5097) -/
lemma isCoveringMapOn_triple (h : IsTripleCover α' α π τ) : IsCoveringMapOn π (range p₀)ᶜ := by
  refine IsCoveringMapOn.of_isLocalHomeomorphOn h.continuous
    (IsLocalHomeomorphOn.mk _ _ fun x hx => ?_)
  have hreg : x ∉ range q₀ := by
    rintro ⟨i, rfl⟩
    exact hx ⟨i, (h.map_marked i).symm⟩
  obtain ⟨Φ, hΦ, hE⟩ := h.isLocalDiffeomorphAt hreg
  exact ⟨Φ.toOpenPartialHomeomorph, hΦ, hE⟩

/-- **closed geodesics lift** through any point above their initial point -/
lemma exists_lift (h : IsTripleCover α' α π τ) (h𝓛' : IsNatural α' 𝓛') (h𝓛 : IsNatural α 𝓛)
    {γ : ℝ → S₀} {v : ℂ} (hγ : IsGeo α γ v) {x : T₀} (hx : π x = γ 0) :
    ∃ γ' : ℝ → T₀, γ' 0 = x ∧ (∀ t, π (γ' t) = γ t) ∧
      ∀ t, Sol 𝓛' γ' (fun t => (t : ℂ) * (((√3 : ℝ) : ℂ)⁻¹ * v)) t := by
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := (isCoveringMapOn_triple h).existsUnique_continuousMap_lifts
    ⟨γ, hγ.cont⟩ (a₀ := (0 : ℝ)) (e₀ := x) hx (fun t => hγ.notMem t)
  have hF' : ∀ t, π (F t) = γ t := fun t => congrFun hF t
  refine ⟨F, hF0, hF', fun t => ?_⟩
  have h1 : Sol 𝓛 (fun s => π (F s)) (fun t : ℝ => (t : ℂ) * v) t :=
    (sol_of_geo h𝓛 hγ t).congr (Eventually.of_forall hF')
  exact (sol_up h h𝓛' h𝓛 F.continuous.continuousAt h1).congr_coord 0
    (Eventually.of_forall fun s => by ring)

/-- the deck transformation preserves flat coordinates -/
lemma sol_deck (h : IsTripleCover α' α π τ) (h𝓛' : IsNatural α' 𝓛') {T : Type*} [TopologicalSpace T]
    {E : T → T₀} {Φ : T → ℂ} {t : T} (hs : Sol 𝓛' E Φ t) : Sol 𝓛' (τ ∘ E) Φ t :=
  sol_affine h.deck.aut h𝓛' h𝓛' hs

/-- **the lift of a closed geodesic closes after three turns** -/
lemma lift_periodic (h : IsTripleCover α' α π τ) (h𝓛' : IsNatural α' 𝓛') {γ : ℝ → S₀}
    (hper : Function.Periodic γ 1) {γ' : ℝ → T₀} {w : ℂ} (hπ : ∀ t, π (γ' t) = γ t)
    (hs : ∀ t, Sol 𝓛' γ' (fun t => (t : ℂ) * w) t) : Function.Periodic γ' 3 := by
  -- a translation automorphism `σ` with `γ' (t + 1) = σ (γ' t)`
  have key : ∀ σ : T₀ → T₀, (∀ t, Sol 𝓛' (σ ∘ γ') (fun t => (t : ℂ) * w) t) →
      γ' 1 = σ (γ' 0) → ∀ t, γ' (t + 1) = σ (γ' t) := fun σ hσ h1 t => by
    refine Sol.eqOn' (𝓛 := 𝓛') isPreconnected_univ w (e₁ := fun t => γ' (t + 1)) (e₂ := σ ∘ γ')
      (Φ := fun t : ℝ => ((t + 1 : ℝ) : ℂ) * w) (Φ₂ := fun t : ℝ => (t : ℂ) * w)
      (fun t _ => Sol.comp (g := fun t : ℝ => t + 1) (t' := t) (hs (t + 1)) (by fun_prop))
      (fun t _ => hσ t) (fun t => by push_cast; ring) (mem_univ 0) (by simpa using h1) (mem_univ t)
  have h1 : π (γ' 0) = π (γ' 1) := by
    have h2 : γ (0 + 1) = γ 0 := hper 0
    rw [zero_add] at h2
    rw [hπ, hπ, h2]
  have hc := h.deck.cube
  intro t
  have e3 : t + 3 = t + 1 + 1 + 1 := by ring
  rcases (h.fibre _ _).1 h1 with h2 | h2 | h2
  · have k := key id (fun t => hs t) h2
    rw [e3, k, k, k]; rfl
  · have k := key τ (fun t => sol_deck h h𝓛' (hs t)) h2
    rw [e3, k, k, k, hc]
  · have k := key (fun x => τ (τ x)) (fun t => sol_deck h h𝓛' (sol_deck h h𝓛' (hs t))) h2
    rw [e3, k, k, k]
    simp only [hc]

/-- (D) the cylinder `c'` upstairs lies over the cylinder `c` -/
def Above (π : T₀ → S₀) (c : Cylinder α) (c' : Cylinder α') : Prop :=
  (∃ x ∈ c'.band, π x ∈ c.band) ∧ ∃ r : ℝ, r ≠ 0 ∧ c.vec = r * c'.vec

/-- **a strip upstairs that meets a cylinder in its direction projects to it** -/
theorem push_strip (h : IsTripleCover α' α π τ) (h𝓛' : IsNatural α' 𝓛') (h𝓛 : IsNatural α 𝓛)
    {w : ℂ} (hw : w ≠ 0) {E : ℂ → T₀} {A B : ℝ} (hE : Str 𝓛' w E A B) {ζ : ℂ} (h1 : A < ζ.im)
    (h2 : ζ.im < B) {c : Cylinder α} (hc : π (E ζ) ∈ c.band) {r : ℝ} (hr : r ≠ 0)
    (hcr : c.vec = r * w) :
    ∃ k : ℕ, 0 < k ∧ (c.vec = ((√3 : ℝ) : ℂ) * w / k ∨ c.vec = -(((√3 : ℝ) : ℂ) * w / k)) ∧
      Str 𝓛 (((√3 : ℝ) : ℂ) * w / k) (fun z => π (E (z / k))) (k * A) (k * B) ∧
      (∀ z : ℂ, k * A < z.im → z.im < k * B → Once (fun z => π (E (z / k))) z) ∧
      ∀ z : ℂ, k * A < z.im → z.im < k * B → π (E (z / k)) ∈ c.band := by
  have hw3 : ((√3 : ℝ) : ℂ) * w ≠ 0 := mul_ne_zero sqrt3_ne hw
  have hs3 : 0 < (√3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hS : Str 𝓛 (((√3 : ℝ) : ℂ) * w) (fun z => π (E z)) A B :=
    ⟨fun z k1 k2 => (sol_down h h𝓛' h𝓛 (hE.sol z k1 k2)).congr_coord 0
      (Eventually.of_forall fun s => by ring), fun z k1 k2 => congrArg π (hE.per z k1 k2)⟩
  obtain ⟨k, hk, hcore⟩ := hS.exists_primitive h𝓛 hw3 h1 h2
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set v := ((√3 : ℝ) : ℂ) * w / k with hv
  have hv0 : v ≠ 0 := div_ne_zero hw3 hkC
  -- the core vector
  have hpar : c.vec = ((r * k / √3 : ℝ) : ℂ) * v := by
    rw [hcr, hv]; push_cast; field_simp
  have hcv : c.vec = v ∨ c.vec = -v := by
    have hcc := (c.band_eq hc).1
    rcases lt_or_gt_of_ne hr with hr' | hr'
    · right
      have h3 : -c.vec = ((-(r * k / √3) : ℝ) : ℂ) * v := by rw [hpar]; push_cast; ring
      have h4 := vec_unique h𝓛 (v := v) (v' := -c.vec) (r := -(r * k / √3))
        (by rw [neg_pos]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr' hkR) hs3) h3 hcore
        (by rw [core_neg]; exact hcc)
      rw [h4, neg_neg]
    · left
      exact (vec_unique h𝓛 (v := v) (v' := c.vec) (r := r * k / √3) (by positivity) hpar hcore
        hcc).symm
  -- the period
  obtain ⟨γ, hγ, hγ0⟩ := hcore
  have hline : ∀ t : ℝ, γ (k * t) = π (E (ζ + t)) := fun t =>
    Sol.eqOn (𝓛 := 𝓛) (e₁ := fun t : ℝ => γ (k * t)) isPreconnected_univ
      (fun t _ => (Sol.comp (g := fun t : ℝ => (k : ℝ) * t) (t' := t)
        (sol_of_geo h𝓛 hγ.toIsGeo (k * t)) (by fun_prop)).congr_coord
          (Ψ := fun t : ℝ => (t : ℂ) * (((√3 : ℝ) : ℂ) * w)) 0
          (Eventually.of_forall fun s => by
            simp only [Function.comp_apply, hv]; push_cast; field_simp; ring))
      (fun t _ => hS.line h1 h2 t) (mem_univ 0) (by simpa using hγ0) (mem_univ t)
  have hper0 : π (E (ζ + ((k : ℝ)⁻¹ : ℝ))) = π (E ζ) := by
    rw [← hline, mul_inv_cancel₀ hkR.ne']
    have h3 : γ (0 + 1) = γ 0 := hγ.periodic 0
    rw [← hγ0, ← h3, zero_add]
  have him : ∀ z : ℂ, (z / k).im = z.im / k := fun z => by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
  have hin : ∀ z : ℂ, k * A < z.im → z.im < k * B → A < (z / k).im ∧ (z / k).im < B := by
    intro z k1 k2
    rw [him, lt_div_iff₀ hkR, div_lt_iff₀ hkR]
    constructor <;> linarith
  have hS' : Str 𝓛 v (fun z => π (E (z / k))) (k * A) (k * B) := by
    refine ⟨fun z k1 k2 => ?_, fun z k1 k2 => ?_⟩
    · obtain ⟨j1, j2⟩ := hin z k1 k2
      refine (Sol.comp (g := fun z : ℂ => z / k) (t' := z) (hS.sol _ j1 j2)
        (by fun_prop)).congr_coord 0 (Eventually.of_forall fun s => ?_)
      simp only [Function.comp_apply, hv]; field_simp; ring
    · obtain ⟨j1, j2⟩ := hin z k1 k2
      show π (E ((z + 1) / k)) = π (E (z / k))
      rw [show (z + 1) / (k : ℂ) = z / k + ((k : ℝ)⁻¹ : ℝ) by push_cast; field_simp]
      exact hS.eq_add (z₀ := ζ) ⟨h1, h2, by simpa using h1, by simpa using h2⟩ hper0
        ⟨j1, j2, by simpa using j1, by simpa using j2⟩
  -- the middle point
  have hζk : k * A < ((k : ℂ) * ζ).im ∧ ((k : ℂ) * ζ).im < k * B := by
    rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]
    exact ⟨mul_lt_mul_of_pos_left h1 hkR, mul_lt_mul_of_pos_left h2 hkR⟩
  have hζe : π (E ((k : ℂ) * ζ / k)) = π (E ζ) := by rw [mul_div_cancel_left₀ _ hkC]
  have hcore' : π (E ((k : ℂ) * ζ / k)) ∈ core α v := by rw [hζe]; exact ⟨γ, hγ, hγ0⟩
  have hon := hS'.once_of_core h𝓛 hζk.1 hζk.2 hcore'
  refine ⟨k, hk, hcv, hS', fun z k1 k2 => hS'.once hζk.1 hζk.2 hon k1 k2, fun z k1 k2 => ?_⟩
  exact hS'.subset_band' c hcv (fun z k1 k2 => hS'.subset_core h𝓛 hv0 hζk.1 hζk.2 hon k1 k2)
    hζk.1 hζk.2 (by simp only [hζe]; exact hc) k1 k2

/-- the band upstairs projects into the band downstairs -/
lemma Above.image_subset [Nonempty (Fin m)] (h : IsTripleCover α' α π τ) {c : Cylinder α}
    {c' : Cylinder α'} (hA : Above π c c') : ∀ x ∈ c'.band, π x ∈ c.band := by
  obtain ⟨𝓛', h𝓛'⟩ := exists_natural α'
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  obtain ⟨⟨x, hx, hxc⟩, r, hr, hcr⟩ := hA
  obtain ⟨E, a, b, -, hE, -, -, hsur, -⟩ := c'.exists_param h𝓛'
  obtain ⟨ζ, h1, h2, rfl⟩ := hsur x hx
  obtain ⟨k, hk, -, -, -, hb⟩ := push_strip h h𝓛' h𝓛 c'.vec_ne hE h1 h2 hxc hr hcr
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  intro y hy
  obtain ⟨z, j1, j2, rfl⟩ := hsur y hy
  have := hb ((k : ℂ) * z) (by
    rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]; exact mul_lt_mul_of_pos_left j1 hkR) (by
    rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]; exact mul_lt_mul_of_pos_left j2 hkR)
  rwa [mul_div_cancel_left₀ _ hkC] at this

/-- **a cylinder upstairs lies over one cylinder** -/
theorem Above.unique [Nonempty (Fin m)] (h : IsTripleCover α' α π τ) {c₁ c₂ : Cylinder α}
    {c' : Cylinder α'} (h₁ : Above π c₁ c') (h₂ : Above π c₂ c') : c₁ = c₂ := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  obtain ⟨x, hx⟩ := c'.nonempty
  have b1 := h₁.image_subset h x hx
  have b2 := h₂.image_subset h x hx
  obtain ⟨-, r₁, hr₁, e₁⟩ := h₁
  obtain ⟨-, r₂, hr₂, e₂⟩ := h₂
  have hpar : c₂.vec = ((r₂ / r₁ : ℝ) : ℂ) * c₁.vec := by
    have : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁
    rw [e₁, e₂]; push_cast; field_simp
  have hq : r₂ / r₁ ≠ 0 := div_ne_zero hr₂ hr₁
  have g1 := (c₁.band_eq b1).1
  have g2 := (c₂.band_eq b2).1
  refine Cylinder.eq_of_mem (v := c₁.vec) (Or.inl rfl) ?_ b1 b2
  rcases lt_or_gt_of_ne hq with hq' | hq'
  · right
    have h4 := vec_unique h𝓛 (v := c₁.vec) (v' := -c₂.vec) (r := -(r₂ / r₁)) (neg_pos.2 hq')
      (by rw [hpar]; push_cast; ring) g1 (by rw [core_neg]; exact g2)
    rw [h4, neg_neg]
  · left
    exact (vec_unique h𝓛 (v := c₁.vec) (v' := c₂.vec) hq' hpar g1 g2).symm

/-- **heights upstairs give heights downstairs** -/
theorem Above.tall [Nonempty (Fin m)] (h : IsTripleCover α' α π τ) (h𝓛' : IsNatural α' 𝓛')
    (h𝓛 : IsNatural α 𝓛) {c : Cylinder α} {c' : Cylinder α'} (hA : Above π c c') {r : ℝ}
    (hr : 0 < r) (hT : Tall 𝓛' c' r) : Tall 𝓛 c r := by
  obtain ⟨E, hE, -, h0⟩ := hT
  have h0' := hA.image_subset h _ h0
  obtain ⟨-, s, hs, hcs⟩ := hA
  obtain ⟨k, hk, hcv, hS, hon, hb⟩ := push_strip h h𝓛' h𝓛 c'.vec_ne hE (ζ := 0) (by simpa using hr)
    (by simpa using hr) h0' hs hcs
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (k : ℝ) * -r ≤ -r := by nlinarith
  have k2 : r ≤ k * r := by nlinarith
  have j1 : (k : ℝ) * -r < (0 : ℂ).im := by rw [Complex.zero_im]; nlinarith
  have j2 : (0 : ℂ).im < k * r := by rw [Complex.zero_im]; nlinarith
  rcases hcv with hcv | hcv
  · exact ⟨_, by rw [hcv]; exact hS.mono k1 k2, hon 0 j1 j2, hb 0 j1 j2⟩
  · refine ⟨fun z => π (E (-z / k)), ?_, fun t ht e => ?_, by simpa using hb 0 j1 j2⟩
    · rw [hcv]
      have := (hS.mono k1 k2).reverse
      rwa [neg_neg] at this
    · have h5 := hS.per (-(0 + (t : ℂ))) (by simpa using j1) (by simpa using j2)
      rw [show -(0 + (t : ℂ)) + 1 = 0 + ((1 - t : ℝ) : ℂ) by push_cast; ring] at h5
      refine hon 0 j1 j2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_
      show π (E ((0 + ((1 - t : ℝ) : ℂ)) / k)) = π (E (0 / k))
      rw [h5]
      simpa using e

/-- **every cylinder downstairs has one above it** (tex 5408–5413) -/
theorem exists_above [Nonempty (Fin m)] (h : IsTripleCover α' α π τ) (c : Cylinder α) :
    ∃ c' : Cylinder α', Above π c c' ∧ ‖c'.vec‖ ≤ √3 * ‖c.vec‖ := by
  obtain ⟨𝓛', h𝓛'⟩ := exists_natural α'
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  have hs3 : 0 < (√3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨x, hx⟩ := c.nonempty
  obtain ⟨γ, hγ, hγ0⟩ := (c.band_eq hx).1
  obtain ⟨x', hx'⟩ := h.surjective (γ 0)
  obtain ⟨γ', h0, hπ, hs⟩ := exists_lift h h𝓛' h𝓛 hγ.toIsGeo hx'
  have hper := lift_periodic h h𝓛' hγ.periodic hπ hs
  -- run in time one
  set w : ℂ := 3 * (((√3 : ℝ) : ℂ)⁻¹ * c.vec) with hw
  have hw' : w = ((√3 : ℝ) : ℂ) * c.vec := by
    have h1 : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hw, ← h1]; field_simp
  have hw0 : w ≠ 0 := by rw [hw']; exact mul_ne_zero sqrt3_ne c.vec_ne
  have hs3' : ∀ t, Sol 𝓛' (fun t : ℝ => γ' (3 * t)) (fun t => (t : ℂ) * w) t := fun t =>
    (Sol.comp (g := fun t : ℝ => 3 * t) (t' := t) (hs (3 * t)) (by fun_prop)).congr_coord 0
      (Eventually.of_forall fun s => by
        simp only [Function.comp_apply, hw]; push_cast; ring)
  obtain ⟨d, hd, E, hE, hEq⟩ := tube (𝓛 := 𝓛') hw0 hs3' (fun t => by
    show γ' (3 * (t + 1)) = γ' (3 * t)
    rw [mul_add, mul_one]; exact hper _)
  have e0 : E 0 = x' := by have := hEq 0; simpa [h0] using this
  obtain ⟨k, hk, hcore⟩ := hE.exists_primitive h𝓛' hw0 (z := 0) (by simpa using hd)
      (by simpa using hd)
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hwk : w / k ≠ 0 := div_ne_zero hw0 hkC
  have hcv : c.vec = ((k / √3 : ℝ) : ℂ) * (w / k) := by
    rw [hw']; push_cast; field_simp [sqrt3_ne]
  refine ⟨mkCyl hwk hcore, ⟨⟨E 0, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkCyl_band]; exact mem_connectedComponentIn hcore
  · rw [e0, hx', hγ0]; exact hx
  · rcases mkCyl_vec hwk hcore with hv | hv <;> rw [hv]
    · exact ⟨k / √3, (div_pos hkR hs3).ne', hcv⟩
    · exact ⟨-(k / √3), neg_ne_zero.2 (div_pos hkR hs3).ne', by rw [hcv]; push_cast; ring⟩
  · have hn : ‖(mkCyl hwk hcore).vec‖ = ‖w / k‖ := by
      rcases mkCyl_vec hwk hcore with hv | hv <;> rw [hv]; rw [norm_neg]
    rw [hn, norm_div, Complex.norm_natCast, hw', norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs3.le]
    exact div_le_self (by positivity) hk1

/-- a cylinder upstairs gives one downstairs -/
theorem nonempty_down (h : IsTripleCover α' α π τ) (c' : Cylinder α') : Nonempty (Cylinder α) := by
  obtain ⟨𝓛', h𝓛'⟩ := exists_natural α'
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  obtain ⟨x, hx⟩ := c'.nonempty
  obtain ⟨d, hd, E, hE, hE0, -⟩ := exists_strip_of_core h𝓛' c'.vec_ne (c'.band_eq hx).1
  have hS : Str 𝓛 (((√3 : ℝ) : ℂ) * c'.vec) (fun z => π (E z)) (-d) d :=
    ⟨fun z k1 k2 => (sol_down h h𝓛' h𝓛 (hE.sol z k1 k2)).congr_coord 0
      (Eventually.of_forall fun s => by ring), fun z k1 k2 => congrArg π (hE.per z k1 k2)⟩
  have hw3 : ((√3 : ℝ) : ℂ) * c'.vec ≠ 0 := mul_ne_zero sqrt3_ne c'.vec_ne
  obtain ⟨k, hk, hcore⟩ := hS.exists_primitive h𝓛 hw3 (z := 0) (by simpa using hd)
      (by simpa using hd)
  exact ⟨mkCyl (div_ne_zero hw3 (by exact_mod_cast hk.ne')) hcore⟩

/-- **`N_X(L) ≤ N_X̃(√3 L)`** -/
theorem cylCount_le_up [Nonempty (Fin m)] (h : IsTripleCover α' α π τ) (L : ℝ) :
    cylCount α L ≤ cylCount α' (√3 * L) := by
  choose f hf hfn using exists_above h
  have hinj : Function.Injective f := fun c₁ c₂ e => (hf c₁).unique h (by rw [e]; exact hf c₂)
  rw [cylCount, ← hinj.encard_image]
  refine encard_le_encard ?_
  rintro _ ⟨c, hc, rfl⟩
  exact (hfn c).trans (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _))

end Sat18Cnt
end RationalBilliards
