/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.E5_Tiling
import RationalBilliards.Strata.C24_LSurfaceArea

/-!
# Every surface, 6: closed forms on a square-tiled surface

`Q : Tile a 𝓛` is the tiling by unit squares (`Strata/E5_Tiling.lean`).

* `Q.pr ξ i`: the integral of the closed form `ξ` from the centre of the square `i`; `Q.lm ξ i`: its
  limits at the corners; `Q.cc ξ`: the cocycle of `ξ`, its integrals along the bottom and the left
  sides (`cc_mem`);
* **`exists_edge`**: a `C¹` path along each side with the integral `cc ξ`;
* **`exists_prim`**: a closed form whose cocycle is the coboundary of `h` is `df`, with `f = h` at
  the vertices;
* **`exists_form`**: every integral cocycle is the cocycle of a closed form that vanishes near the
  vertices and has integral integrals along the paths between vertices.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat20

open Sec13 Sat12Com Sat13 Sat18 Sat19

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-! ### General closed forms -/

/-- a closed form is a form that vanishes near the marked points plus an exact form -/
lemma exists_split (hm : 0 < m) (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ)
    {ξ : FF S₀} (hξ : IsCl ξ) : ∃ ξ' ∈ VF p₀, ∃ h : S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h ∧
      ξ = ξ' + dm h := by
  obtain ⟨ξ', h1, h2⟩ := exists_cut hinj hξ
  obtain ⟨h, h3, h4, -⟩ := exists_exact' hm a (ξ := ξ + (-1 : ℂ) • ξ') (hξ.add (h1.1.smul _))
    fun δ hδ => by rw [fP_add hξ (h1.1.smul _) hδ.1, fP_smul, h2 δ hδ]; ring
  refine ⟨ξ', h1, h, h3, ?_⟩
  rw [h4]; module

/-- the integrals along segments are additive for all closed forms -/
lemma add_cl (hm : 0 < m) (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ)
    {J : ℂ → S₀} {V : Set ℂ} (G : Good J V) {ξ : FF S₀} (hξ : IsCl ξ) {x y z : ℂ} (hx : x ∈ V)
    (hy : y ∈ V) (hz : z ∈ V) : fP ξ (fun t => J (sg x z t)) =
      fP ξ (fun t => J (sg x y t)) + fP ξ fun t => J (sg y z t) := by
  obtain ⟨ξ', h1, h, h2, rfl⟩ := exists_split hm hinj a hξ
  have hd := isCl_dm h2
  rw [fP_add h1.1 hd (G.seg hx hz).smooth, fP_add h1.1 hd (G.seg hx hy).smooth,
    fP_add h1.1 hd (G.seg hy hz).smooth, fP_dm h2 (G.seg hx hz).smooth,
    fP_dm h2 (G.seg hx hy).smooth, fP_dm h2 (G.seg hy hz).smooth, G.add hinj a h1 hx hy hz]
  simp only [sg_zero, sg_one]
  ring

/-- small neighbourhoods on which all closed forms have primitives -/
lemma nice_cl (hm : 0 < m) (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ)
    (x : S₀) : ∃ O ∈ 𝓝 x, ∀ ξ, IsCl ξ → ∃ f : S₀ → ℂ, ∀ y ∈ O, HD f (ξ y) y := by
  obtain ⟨O, hO, -, h⟩ := exists_nice hinj a x univ_mem
  refine ⟨O, hO, fun ξ hξ => ?_⟩
  obtain ⟨ξ', h1, u, h2, rfl⟩ := exists_split hm hinj a hξ
  obtain ⟨f, hf⟩ := h ξ' h1
  exact ⟨fun y => f y + u y, fun y hy => (hf y hy).add (HD.of_contMDiffAt (h2 y))⟩

namespace Tile

variable (Q : Tile a 𝓛)

/-! ### The squares as coordinates -/

/-- the coordinates on the squares are `C¹` -/
lemma c1J (h𝓛 : IsNatural a 𝓛) (i : Q.I) {w : ℂ} (hw : w ∈ Dm) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Q.J i) w := by
  have hs := Q.sol i w hw
  have h0 := c1_flat h𝓛 (Q.J i w)
  have h1 : Q.J i =ᶠ[𝓝 w] fun s => (𝓛.c (Q.J i w)).symm (s - w) := by
    filter_upwards [hs.dev, hs.cont.eventually ((𝓛.c (Q.J i w)).open_source.mem_nhds (𝓛.mem _))]
      with s b1 b2
    rw [← b1, (𝓛.c (Q.J i w)).left_inv b2]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (𝓛.c (Q.J i w)).symm (w - w) := by
    rw [sub_self]; exact h0.2
  exact ContMDiffAt.comp (g := (𝓛.c (Q.J i w)).symm) (f := fun s : ℂ => s - w) w h3
    (by fun_prop : ContDiff ℝ 1 fun s : ℂ => s - w).contMDiff.contMDiffAt

/-- the coordinates on the squares map `C¹` paths to `C¹` paths -/
lemma good (h𝓛 : IsNatural a 𝓛) (i : Q.I) : Good (Q.J i) Dm where
  conv := convex_dm
  cont := fun z hz => (Q.sol i z hz).cont.continuousWithinAt
  path := fun _ hφ ht t => (Q.c1J h𝓛 i (ht t)).comp t hφ.contMDiff.contMDiffAt

/-- near a point of a square -/
lemma near_reg (i : Q.I) {z : ℂ} (hz : z ∈ Dm) {E : Set ℂ} (hE : E ∈ 𝓝 z) :
    ∀ᶠ y in 𝓝 (Q.J i z), z + 𝓛.c (Q.J i z) y ∈ E ∧ Q.J i (z + 𝓛.c (Q.J i z) y) = y := by
  have hs := Q.sol i z hz
  set x := Q.J i z
  have hx : x ∈ (𝓛.c x).source := 𝓛.mem x
  have h1 : Tendsto (fun y => z + 𝓛.c x y) (𝓝 x) (𝓝 z) := by
    have h : ContinuousAt (fun y => z + 𝓛.c x y) x :=
      continuousAt_const.add ((𝓛.c x).continuousAt hx)
    have h' := h.tendsto
    simp only [𝓛.c_self, add_zero] at h'
    exact h'
  have h2 : ∀ᶠ z' in 𝓝 z, Q.J i z' ∈ (𝓛.c x).source :=
    hs.cont.eventually ((𝓛.c x).open_source.mem_nhds hx)
  filter_upwards [h1.eventually hs.dev, h1.eventually h2, h1.eventually hE,
    (𝓛.c x).open_source.mem_nhds hx] with y b1 b2 b3 b4
  refine ⟨b3, (𝓛.c x).injOn b2 b4 ?_⟩
  rw [b1]; ring

/-- near a vertex -/
lemma near_vx (v : Q.V) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 (Q.vx v), y = Q.vx v ∨
    ∃ i α β, ∃ ζ : ℂ, Q.S.cr i α β = v ∧ ‖ζ‖ < ε ∧ cp α β + ζ ∈ Dm ∧ y = Q.J i (cp α β + ζ) := by
  obtain ⟨ε', hε', h2, h1, -⟩ := Q.star v
  have hc := (𝓛.c (Q.vx v)).continuousAt (𝓛.mem (Q.vx v))
  have h3 : ∀ᶠ y in 𝓝 (Q.vx v), ‖𝓛.c (Q.vx v) y ^ (𝓛.k (Q.vx v) + 1)‖ < min ε ε' := by
    refine (hc.pow (𝓛.k (Q.vx v) + 1)).norm.eventually (gt_mem_nhds ?_)
    change ‖𝓛.c (Q.vx v) (Q.vx v) ^ (𝓛.k (Q.vx v) + 1)‖ < _
    rw [𝓛.c_self, zero_pow (Nat.succ_ne_zero _), norm_zero]; exact lt_min hε hε'
  filter_upwards [h3, (𝓛.c (Q.vx v)).open_source.mem_nhds (𝓛.mem (Q.vx v))] with y b1 b2
  by_cases hy : 𝓛.c (Q.vx v) y = 0
  · exact Or.inl ((𝓛.c (Q.vx v)).injOn b2 (𝓛.mem _) (by rw [hy, 𝓛.c_self]))
  · have b3 := b1.trans_le (min_le_right _ _)
    obtain ⟨α, β, hD⟩ := exists_cp (pow_ne_zero (𝓛.k (Q.vx v) + 1) hy) (b3.trans_le h2)
    obtain ⟨k, hk, hk'⟩ := (h1 _ b3).2 α β hD
    rw [(𝓛.c (Q.vx v)).left_inv b2] at hk
    exact Or.inr ⟨k, α, β, _, hk', b1.trans_le (min_le_left _ _), hD, hk.symm⟩

/-- **functions on the surface from functions on the squares** -/
lemma exists_glue {X : Type*} [Inhabited X] {E : Set ℂ} (hE : E ⊆ Dm) (u : Q.I → ℂ → X)
    (h : Q.V → X) (hr : ∀ i z, z ∈ E → z + 1 ∈ E → u i (z + 1) = u (Q.S.r i) z)
    (hu : ∀ i z, z ∈ E → z + Complex.I ∈ E → u i (z + Complex.I) = u (Q.S.u i) z) :
    ∃ U : S₀ → X, (∀ i, ∀ z ∈ E, U (Q.J i z) = u i z) ∧ ∀ v, U (Q.vx v) = h v := by
  classical
  have key : ∀ i j z w, z ∈ E → w ∈ E → Q.J i z = Q.J j w → u i z = u j w :=
    fun i j z w hz hw e => by
    obtain ⟨m, n, hmn⟩ := Q.inj i j z w (hE hz) (hE hw) e
    rcases dm_sub (hE hz) (hE hw) hmn with rfl | rfl | rfl | rfl | rfl
    · rw [Q.inj' _ _ _ (hE hz) e]
    · rw [Q.right _ _ (hE hw) (hE hz)] at e
      rw [hr _ _ hw hz, Q.inj' _ _ _ (hE hw) e]
    · rw [Q.right _ _ (hE hz) (hE hw)] at e
      rw [hr _ _ hz hw, Q.inj' _ _ _ (hE hz) e]
    · rw [Q.up _ _ (hE hw) (hE hz)] at e
      rw [hu _ _ hw hz, Q.inj' _ _ _ (hE hw) e]
    · rw [Q.up _ _ (hE hz) (hE hw)] at e
      rw [hu _ _ hz hw, Q.inj' _ _ _ (hE hz) e]
  let U : S₀ → X := fun x => if hv : ∃ v, Q.vx v = x then h hv.choose else
    if hx : ∃ q : Q.I × ℂ, q.2 ∈ E ∧ Q.J q.1 q.2 = x then u hx.choose.1 hx.choose.2 else default
  refine ⟨U, fun i z hz => ?_, fun v => ?_⟩
  · have h1 : ¬∃ v, Q.vx v = Q.J i z := fun ⟨v, hv⟩ => Q.notV i z (hE hz) v hv.symm
    have h2 : ∃ q : Q.I × ℂ, q.2 ∈ E ∧ Q.J q.1 q.2 = Q.J i z := ⟨(i, z), hz, rfl⟩
    simp only [U, h1, h2, ↓reduceDIte]
    exact key _ _ _ _ h2.choose_spec.1 hz h2.choose_spec.2
  · have h1 : ∃ v', Q.vx v' = Q.vx v := ⟨v, rfl⟩
    simp only [U, h1, ↓reduceDIte]
    rw [Q.vx_inj h1.choose_spec]

/-! ### The cocycle of a closed form -/

/-- (D) the integral from the centre -/
noncomputable def pr (ξ : FF S₀) (i : Q.I) (z : ℂ) : ℂ := fP ξ fun t => Q.J i (sg ctr z t)

/-- (D) the limits at the corners -/
noncomputable def lm (ξ : FF S₀) (i : Q.I) (α β : Bool) : ℂ :=
  limUnder (𝓝[Dm] (cp α β)) (Q.pr ξ i)

/-- (D) **the cocycle of a closed form** -/
noncomputable def cc (ξ : FF S₀) : (Q.I → ℂ) × (Q.I → ℂ) :=
  (fun i => Q.lm ξ i true false - Q.lm ξ i false false,
    fun i => Q.lm ξ i false true - Q.lm ξ i false false)

section Form

variable (hm : 0 < m) (hinj : Function.Injective p₀) (h𝓛 : IsNatural a 𝓛) {ξ : FF S₀}
  (hξ : IsCl ξ)

include hm hinj h𝓛 hξ

lemma pr_sub (i : Q.I) {z w : ℂ} (hz : z ∈ Dm) (hw : w ∈ Dm) :
    fP ξ (fun t => Q.J i (sg z w t)) = Q.pr ξ i w - Q.pr ξ i z := by
  have := add_cl hm hinj a (Q.good h𝓛 i) hξ ctr_mem hz hw
  simp only [pr]
  rw [this]; ring

/-- the integral near a corner in terms of a primitive -/
lemma lm_spec {i : Q.I} {α β : Bool} {ρ : ℝ} (hρ : 0 < ρ) {f : S₀ → ℂ}
    (hf : ∀ z ∈ Dm ∩ ball (cp α β) ρ, HD f (ξ (Q.J i z)) (Q.J i z))
    (hf0 : ContinuousAt f (Q.vx (Q.S.cr i α β))) :
    Tendsto (Q.pr ξ i) (𝓝[Dm] (cp α β)) (𝓝 (Q.lm ξ i α β)) ∧ ∀ z ∈ Dm ∩ ball (cp α β) ρ,
      Q.pr ξ i z = Q.lm ξ i α β + (f (Q.J i z) - f (Q.vx (Q.S.cr i α β))) := by
  have hev : ∀ᶠ z in 𝓝[Dm] (cp α β), z ∈ Dm ∩ ball (cp α β) ρ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)]
      with z h1 h2 using ⟨h1, h2⟩
  obtain ⟨w, hw⟩ := hev.exists
  have h1 : ∀ z ∈ Dm ∩ ball (cp α β) ρ, Q.pr ξ i z =
      Q.pr ξ i w + (f (Q.J i z) - f (Q.J i w)) := fun z hz => by
    have h2 := (Q.good h𝓛 i).prim hξ (convex_ball (cp α β) ρ) hw hz hf
    rw [Q.pr_sub hm hinj h𝓛 hξ i hw.1 hz.1] at h2
    linear_combination h2
  have h3 : Tendsto (Q.pr ξ i) (𝓝[Dm] (cp α β))
      (𝓝 (Q.pr ξ i w + (f (Q.vx (Q.S.cr i α β)) - f (Q.J i w)))) := by
    have h4 : Tendsto (fun z => f (Q.J i z)) (𝓝[Dm] (cp α β)) (𝓝 (f (Q.vx (Q.S.cr i α β)))) :=
      hf0.tendsto.comp (Q.corner i α β)
    refine (tendsto_const_nhds.add (h4.sub tendsto_const_nhds)).congr' ?_
    filter_upwards [hev] with z hz using (h1 z hz).symm
  have h4 : Q.lm ξ i α β = _ := h3.limUnder_eq
  refine ⟨h4 ▸ h3, fun z hz => ?_⟩
  rw [h1 z hz, h4]; ring

/-- the same near the corner -/
lemma lm_near (i : Q.I) (α β : Bool) {f : S₀ → ℂ}
    (hf : ∀ᶠ y in 𝓝 (Q.vx (Q.S.cr i α β)), HD f (ξ y) y) :
    ∃ ρ > 0, ∀ z ∈ Dm ∩ ball (cp α β) ρ,
      Q.pr ξ i z = Q.lm ξ i α β + (f (Q.J i z) - f (Q.vx (Q.S.cr i α β))) := by
  obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((Q.corner i α β).eventually hf)
  exact ⟨ρ, hρ, (Q.lm_spec hm hinj h𝓛 hξ hρ (fun z hz => h1 ⟨hz.2, hz.1⟩)
    hf.self_of_nhds.continuousAt).2⟩

lemma lm_tendsto (i : Q.I) (α β : Bool) :
    Tendsto (Q.pr ξ i) (𝓝[Dm] (cp α β)) (𝓝 (Q.lm ξ i α β)) := by
  obtain ⟨f, -, hf⟩ := hξ (Q.vx (Q.S.cr i α β))
  obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((Q.corner i α β).eventually hf)
  exact (Q.lm_spec hm hinj h𝓛 hξ hρ (fun z hz => h1 ⟨hz.2, hz.1⟩) hf.self_of_nhds.continuousAt).1

/-- across a side the integrals differ by a constant -/
lemma pr_nb {i j : Q.I} {t : ℂ} (h : ∀ z, z ∈ Dm → z + t ∈ Dm → Q.J i (z + t) = Q.J j z) {z w : ℂ}
    (hz : z ∈ Dm) (hz' : z + t ∈ Dm) (hw : w ∈ Dm) (hw' : w + t ∈ Dm) :
    Q.pr ξ i (z + t) - Q.pr ξ j z = Q.pr ξ i (w + t) - Q.pr ξ j w := by
  have h1 := Q.pr_sub hm hinj h𝓛 hξ i hw' hz'
  have h2 := Q.pr_sub hm hinj h𝓛 hξ j hw hz
  have h3 : (fun s => Q.J i (sg (w + t) (z + t) s)) = fun s => Q.J j (sg w z s) := by
    funext s
    have e : sg (w + t) (z + t) s = sg w z s + t := by simp only [sg]; ring
    have h4 : sg w z s + t ∈ Dm := e ▸ sg_mem convex_dm hw' hz' s
    rw [e]; exact h _ (sg_mem convex_dm hw hz s) h4
  rw [h3] at h1
  linear_combination h2 - h1

lemma lm_nb {i j : Q.I} {t : ℂ} (h : ∀ z, z ∈ Dm → z + t ∈ Dm → Q.J i (z + t) = Q.J j z)
    {α β α' β' : Bool} (ht : cp α' β' = cp α β + t) {w : ℂ} (hw : w ∈ Dm) (hw' : w + t ∈ Dm) :
    Q.lm ξ i α' β' - Q.lm ξ j α β = Q.pr ξ i (w + t) - Q.pr ξ j w := by
  have h1 := (Q.lm_tendsto hm hinj h𝓛 hξ j α β).comp (tendsto_seg' α β hw)
  have h2 := (Q.lm_tendsto hm hinj h𝓛 hξ i α' β').comp (tendsto_seg' α' β' hw')
  refine tendsto_nhds_unique_of_eventuallyEq (h2.sub h1) tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s ⟨a1, a2⟩
  have h3 : cp α' β' + (s : ℂ) * (w + t - cp α' β') = cp α β + (s : ℂ) * (w - cp α β) + t := by
    rw [ht]; ring
  have h4 := seg_mem α' β' hw' a1 a2.le
  simp only [Function.comp_apply]
  rw [h3] at h4 ⊢
  exact Q.pr_nb hm hinj h𝓛 hξ h (seg_mem α β hw a1 a2.le) h4 hw hw'

lemma lm_right (i : Q.I) (β : Bool) {w : ℂ} (hw : w ∈ Dm) (hw' : w + 1 ∈ Dm) :
    Q.lm ξ i true β - Q.lm ξ (Q.S.r i) false β = Q.pr ξ i (w + 1) - Q.pr ξ (Q.S.r i) w :=
  Q.lm_nb hm hinj h𝓛 hξ (Q.right i) (by cases β <;> simp [cp, add_comm]) hw hw'

lemma lm_up (i : Q.I) (α : Bool) {w : ℂ} (hw : w ∈ Dm) (hw' : w + Complex.I ∈ Dm) :
    Q.lm ξ i α true - Q.lm ξ (Q.S.u i) α false =
      Q.pr ξ i (w + Complex.I) - Q.pr ξ (Q.S.u i) w :=
  Q.lm_nb hm hinj h𝓛 hξ (Q.up i) (by cases α <;> simp [cp]) hw hw'

lemma cc_right (i : Q.I) : Q.lm ξ i true true - Q.lm ξ i true false = (Q.cc ξ).2 (Q.S.r i) := by
  obtain ⟨w, hw, hw'⟩ := Pre.ex_right
  have h1 := Q.lm_right hm hinj h𝓛 hξ i true hw hw'
  have h2 := Q.lm_right hm hinj h𝓛 hξ i false hw hw'
  simp only [cc]; linear_combination h1 - h2

lemma cc_up (i : Q.I) : Q.lm ξ i true true - Q.lm ξ i false true = (Q.cc ξ).1 (Q.S.u i) := by
  obtain ⟨w, hw, hw'⟩ := Pre.ex_up
  have h1 := Q.lm_up hm hinj h𝓛 hξ i true hw hw'
  have h2 := Q.lm_up hm hinj h𝓛 hξ i false hw hw'
  simp only [cc]; linear_combination h1 - h2

/-- the integrals along the sides are a cocycle -/
theorem cc_mem : Q.cc ξ ∈ Q.S.Zc ℂ := fun i => by
  have h1 := Q.cc_right hm hinj h𝓛 hξ i
  have h2 := Q.cc_up hm hinj h𝓛 hξ i
  rw [← h1, ← h2]
  simp only [cc]; ring

omit hξ in
/-- **a `C¹` path between two corners of a square** with the integrals of all closed forms -/
theorem exists_edge (i : Q.I) (α β α' β' : Bool) :
    ∃ γ, IsC1Path (Q.vx (Q.S.cr i α β)) (Q.vx (Q.S.cr i α' β')) γ ∧
      ∀ ξ : FF S₀, IsCl ξ → fP ξ γ = Q.lm ξ i α' β' - Q.lm ξ i α β := by
  have key : ∀ α β, ∃ w ∈ Dm, ∃ γ, IsC1Path (Q.vx (Q.S.cr i α β)) (Q.J i w) γ ∧
      ∀ ξ : FF S₀, IsCl ξ → fP ξ γ = Q.pr ξ i w - Q.lm ξ i α β := fun α β => by
    obtain ⟨O, hO, hf⟩ := nice_cl hm hinj a (Q.vx (Q.S.cr i α β))
    obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((Q.corner i α β).eventually hO)
    have h2 := (Q.corner i α β).eventually (exists_short _ hO)
    obtain ⟨w, ⟨γ, hγ, hγO⟩, hw, hwb⟩ := (h2.and ((eventually_mem_nhdsWithin (s := Dm)).and
      (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (cp α β) hρ)))).exists
    refine ⟨w, hw, γ, hγ, fun ξ hξ => ?_⟩
    obtain ⟨f, hfO⟩ := hf ξ hξ
    have h3 := (Q.lm_spec hm hinj h𝓛 hξ hρ (f := f) (fun z hz => hfO _ (h1 ⟨hz.2, hz.1⟩))
      (hfO _ (mem_of_mem_nhds hO)).continuousAt).2 w ⟨hw, hwb⟩
    rw [fP_of_prim hξ hγ.smooth fun t _ => hfO _ (hγO t), hγ.left, hγ.right, h3]; ring
  obtain ⟨w₁, hw₁, γ₁, hγ₁, h1⟩ := key α β
  obtain ⟨w₂, hw₂, γ₂, hγ₂, h2⟩ := key α' β'
  obtain ⟨γ₃, hγ₃, h3⟩ := exists_concat_fP hγ₁ ((Q.good h𝓛 i).seg hw₁ hw₂)
  obtain ⟨γ, hγ, h4⟩ := exists_concat_fP hγ₃ (rev_path hγ₂)
  refine ⟨γ, hγ, fun ξ hξ => ?_⟩
  rw [h4 ξ hξ, h3 ξ hξ, fP_rev hξ hγ₂.smooth, h1 ξ hξ, h2 ξ hξ, Q.pr_sub hm hinj h𝓛 hξ i hw₁ hw₂]
  ring

/-- **a closed form whose cocycle is a coboundary is exact** -/
theorem exists_prim {h : Q.V → ℂ} (hh : Q.cc ξ = Q.S.cob h) :
    ∃ f : S₀ → ℂ, (∀ x, HD f (ξ x) x) ∧ ∀ v, f (Q.vx v) = h v := by
  have hb : ∀ i, Q.lm ξ i true false - Q.lm ξ i false false =
      h (Q.S.vt (Q.S.r i)) - h (Q.S.vt i) := fun i => congrFun (congrArg Prod.fst hh) i
  have hl : ∀ i, Q.lm ξ i false true - Q.lm ξ i false false =
      h (Q.S.vt (Q.S.u i)) - h (Q.S.vt i) := fun i => congrFun (congrArg Prod.snd hh) i
  let u : Q.I → ℂ → ℂ := fun i z => Q.pr ξ i z - Q.lm ξ i false false + h (Q.S.vt i)
  obtain ⟨f, hf, hfv⟩ := Q.exists_glue (E := Dm) Subset.rfl u h
    (fun i z hz hz' => by
      have h1 := Q.lm_right hm hinj h𝓛 hξ i false hz hz'
      simp only [u]; linear_combination hb i - h1)
    (fun i z hz hz' => by
      have h1 := Q.lm_up hm hinj h𝓛 hξ i false hz hz'
      simp only [u]; linear_combination hl i - h1)
  have hcr : ∀ i α β, Q.lm ξ i α β - Q.lm ξ i false false + h (Q.S.vt i) = h (Q.S.cr i α β) :=
    fun i α β => by
    cases α <;> cases β
    · simp [SqSys.cr, SqSys.bs]
    · simp only [SqSys.cr, SqSys.bs]; linear_combination hl i
    · simp only [SqSys.cr, SqSys.bs]; linear_combination hb i
    · have h1 := Q.cc_right hm hinj h𝓛 hξ i
      rw [hh] at h1
      simp only [SqSys.cr, SqSys.bs, SqSys.cob] at h1 ⊢; linear_combination hb i + h1
  refine ⟨f, fun x => ?_, hfv⟩
  obtain ⟨g, -, hg⟩ := hξ x
  suffices h1 : ∀ᶠ y in 𝓝 x, f y = g y + (f x - g x) by
    have h4 := hg.self_of_nhds.add (HD.const (f x - g x) x)
    rw [add_zero] at h4
    exact h4.congr h1
  rcases Q.surj x with ⟨v, rfl⟩ | ⟨i, z, hz, -, -, rfl⟩
  · -- a radius for all the corners
    have h1 : ∀ i α β, ∃ ρ > 0, Q.S.cr i α β = v → ∀ z ∈ Dm ∩ ball (cp α β) ρ,
        Q.pr ξ i z = Q.lm ξ i α β + (g (Q.J i z) - g (Q.vx v)) := fun i α β => by
      by_cases hc : Q.S.cr i α β = v
      · obtain ⟨ρ, hρ, h2⟩ := Q.lm_near hm hinj h𝓛 hξ i α β (f := g) (by rwa [hc])
        exact ⟨ρ, hρ, fun _ => by rwa [hc] at h2⟩
      · exact ⟨1, one_pos, fun h => absurd h hc⟩
    choose ρ hρ h2 using h1
    obtain ⟨r, hr, hrle⟩ : ∃ r > 0, ∀ q : Q.I × Bool × Bool, r ≤ ρ q.1 q.2.1 q.2.2 := by
      obtain ⟨q₀, hq₀⟩ := Finite.exists_min fun q : Q.I × Bool × Bool => ρ q.1 q.2.1 q.2.2
      exact ⟨_, hρ _ _ _, hq₀⟩
    filter_upwards [Q.near_vx v hr] with y hy
    rcases hy with rfl | ⟨i, α, β, ζ, h3, h4, h5, rfl⟩
    · ring
    · rw [hf i _ h5, hfv]
      have h6 := h2 i α β h3 _ ⟨h5, by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact h4.trans_le (hrle (i, α, β))⟩
      have h7 := hcr i α β
      rw [h3] at h7
      simp only [u]
      linear_combination h6 + h7
  · have h2 := (Q.good h𝓛 i).near hξ hz (f := g) hg
    rw [isOpen_dm.nhdsWithin_eq hz] at h2
    filter_upwards [Q.near_reg i hz (inter_mem (isOpen_dm.mem_nhds hz) h2)] with y ⟨⟨b1, b2⟩, b3⟩
    have b2' : fP ξ (fun t => Q.J i (sg z (z + 𝓛.c (Q.J i z) y) t)) =
      g (Q.J i (z + 𝓛.c (Q.J i z) y)) - g (Q.J i z) := b2
    rw [Q.pr_sub hm hinj h𝓛 hξ i hz b1, b3] at b2'
    have h4 : f y = u i (z + 𝓛.c (Q.J i z) y) := by rw [← hf i _ b1, b3]
    rw [h4, hf i z hz]
    simp only [u]
    linear_combination b2'

end Form

/-! ### The form of an integral cocycle -/

/-- (D) a neighbourhood of the closed unit square without its corners -/
def Em : Set ℂ := Dm ∩ {z | z.re ∈ Ioo (-1 / 3 : ℝ) (4 / 3) ∧ z.im ∈ Ioo (-1 / 3 : ℝ) (4 / 3)}

lemma isOpen_em : IsOpen Em := isOpen_dm.inter
  ((isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im))

lemma convex_em : Convex ℝ Em := convex_dm.inter
  (((convex_Ioo (𝕜 := ℝ) _ _).is_linear_preimage Complex.reLm.isLinear).inter
    ((convex_Ioo (𝕜 := ℝ) _ _).is_linear_preimage Complex.imLm.isLinear))

lemma em_of_unit {z : ℂ} (hz : z ∈ Dm) (h1 : z.re ∈ Icc (0 : ℝ) 1) (h2 : z.im ∈ Icc (0 : ℝ) 1) :
    z ∈ Em := ⟨hz, ⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩

lemma ctr_em : ctr ∈ Em := em_of_unit ctr_mem (by norm_num [ctr]) (by norm_num [ctr])

lemma em_of_near {α β : Bool} {ζ : ℂ} (hζ : ‖ζ‖ < 1 / 3) (hD : cp α β + ζ ∈ Dm) :
    cp α β + ζ ∈ Em := by
  have h1 := (Complex.abs_re_le_norm ζ).trans_lt hζ
  have h2 := (Complex.abs_im_le_norm ζ).trans_lt hζ
  rw [abs_lt] at h1 h2
  refine ⟨hD, ?_⟩
  cases α <;> cases β <;> simp only [cp, mem_ofPred_eq, mem_Ioo, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

variable {Q} in
/-- (D) the function on the square `i` for the cocycle `φ` -/
noncomputable def qf (Q : Tile a 𝓛) (φ : (Q.I → ℤ) × (Q.I → ℤ)) (i : Q.I) (z : ℂ) : ℂ :=
  (φ.1 i : ℂ) * (bmp z.re : ℝ) + (φ.2 i : ℂ) * (bmp z.im : ℝ) +
    ((φ.2 (Q.S.r i) : ℂ) - φ.2 i) * ((bmp z.re : ℝ) * (bmp z.im : ℝ))

lemma contDiff_qf (φ : (Q.I → ℤ) × (Q.I → ℤ)) (i : Q.I) : ContDiff ℝ 1 (Q.qf φ i) := by
  have h1 : ContDiff ℝ 1 fun z : ℂ => ((bmp z.re : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_bmp.comp Complex.reCLM.contDiff)
  have h2 : ContDiff ℝ 1 fun z : ℂ => ((bmp z.im : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_bmp.comp Complex.imCLM.contDiff)
  exact ((contDiff_const.mul h1).add (contDiff_const.mul h2)).add
    (contDiff_const.mul (h1.mul h2))

lemma bmp_cp {x : ℝ} (hx : |x| < 1 / 3) : bmp x = 0 ∧ bmp (1 + x) = 1 := by
  rw [abs_lt] at hx
  exact ⟨bmp_zero (by linarith), bmp_one (by linarith)⟩

/-- near the corners the function is an integer constant -/
lemma qf_cp (φ : (Q.I → ℤ) × (Q.I → ℤ)) (i : Q.I) (α β : Bool) :
    ∃ n : ℤ, ∀ ζ : ℂ, ‖ζ‖ < 1 / 3 → Q.qf φ i (cp α β + ζ) = n := by
  refine ⟨φ.1 i * (if α then 1 else 0) + φ.2 i * (if β then 1 else 0) +
    (φ.2 (Q.S.r i) - φ.2 i) * ((if α then 1 else 0) * (if β then 1 else 0)), fun ζ hζ => ?_⟩
  obtain ⟨h1, h2⟩ := bmp_cp ((Complex.abs_re_le_norm ζ).trans_lt hζ)
  obtain ⟨h3, h4⟩ := bmp_cp ((Complex.abs_im_le_norm ζ).trans_lt hζ)
  cases α <;> cases β <;> simp [qf, cp, h1, h2, h3, h4]

/-- **the closed form of an integral cocycle** -/
theorem exists_form (hm : 0 < m) (hinj : Function.Injective p₀) (h𝓛 : IsNatural a 𝓛)
    {φ : (Q.I → ℤ) × (Q.I → ℤ)} (hφ : φ ∈ Q.S.Zc ℤ) :
    ∃ θ : FF S₀, Intg p₀ θ ∧ (∀ i, ∀ z ∈ Em, Q.pr θ i z = Q.qf φ i z - Q.qf φ i ctr) ∧
      Q.cc θ = (fun i => (φ.1 i : ℂ), fun i => (φ.2 i : ℂ)) := by
  let e : ℂ → ℂ := fun w => Complex.exp (2 * Real.pi * Complex.I * w)
  have he : ∀ (n : ℤ) w, e (w + n) = e w := fun n w => by
    simp only [e, mul_add, Complex.exp_add]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * n = n * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨U, hU, hUv⟩ := Q.exists_glue (E := Em) inter_subset_left (fun i z => e (Q.qf φ i z))
    (fun _ => 1)
    (fun i z hz hz' => by
      have h1 : z.re ≤ 1 / 3 := by have := hz'.2.1.2; simp at this; linarith
      have h2 : 2 / 3 ≤ (z + 1).re := by have := hz.2.1.1; simp; linarith
      have h3 : Q.qf φ i (z + 1) = Q.qf φ (Q.S.r i) z + φ.1 i := by
        simp only [qf, bmp_one h2, bmp_zero h1, Complex.add_im, Complex.one_im, add_zero]
        push_cast; ring
      change e _ = e _
      rw [h3, he])
    (fun i z hz hz' => by
      have h1 : z.im ≤ 1 / 3 := by have := hz'.2.2.2; simp at this; linarith
      have h2 : 2 / 3 ≤ (z + Complex.I).im := by have := hz.2.2.1; simp; linarith
      have h3 : Q.qf φ i (z + Complex.I) = Q.qf φ (Q.S.u i) z + φ.2 i := by
        have h4 : (φ.1 i : ℂ) + φ.2 (Q.S.r i) = φ.2 i + φ.1 (Q.S.u i) := by exact_mod_cast hφ i
        simp only [qf, bmp_one h2, bmp_zero h1, Complex.add_re, Complex.I_re, add_zero]
        push_cast; linear_combination (bmp z.re : ℂ) * h4
      change e _ = e _
      rw [h3, he])
  have hUV : ∀ v, ∀ᶠ y in 𝓝 (Q.vx v), U y = 1 := fun v => by
    filter_upwards [Q.near_vx v (show (0 : ℝ) < 1 / 3 by norm_num)] with y hy
    rcases hy with rfl | ⟨i, α, β, ζ, h3, h4, h5, rfl⟩
    · exact hUv v
    · obtain ⟨n, hn⟩ := Q.qf_cp φ i α β
      rw [hU i _ (em_of_near h4 h5), hn ζ h4, ← zero_add (n : ℂ), he]
      simp [e]
  have hreg : ∀ i, ∀ z ∈ Em, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 U (Q.J i z) := fun i z hz => by
    have h1 : ContDiff ℝ 1 fun w => e (Q.qf φ i (z + w)) := by
      have h2 : ContDiff ℝ 1 fun w => Q.qf φ i (z + w) :=
        (Q.contDiff_qf φ i).comp (contDiff_const.add contDiff_id)
      exact (contDiff_const.mul h2).cexp
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
        (fun y => e (Q.qf φ i (z + 𝓛.c (Q.J i z) y))) (Q.J i z) :=
      h1.contMDiff.contMDiffAt.comp _ (c1_flat h𝓛 (Q.J i z)).1
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Q.near_reg i hz.1 (isOpen_em.mem_nhds hz)] with y ⟨b1, b2⟩
    rw [← hU i _ b1, b2]
  have hUc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 U := fun x => by
    rcases Q.surj x with ⟨v, rfl⟩ | ⟨i, z, hz, h1, h2, rfl⟩
    · exact contMDiffAt_const.congr_of_eventuallyEq (hUV v)
    · exact hreg i z (em_of_unit hz h1 h2)
  have hU0 : ∀ x, U x ≠ 0 := fun x => by
    rcases Q.surj x with ⟨v, rfl⟩ | ⟨i, z, hz, h1, h2, rfl⟩
    · rw [hUv]; exact one_ne_zero
    · rw [hU i z (em_of_unit hz h1 h2)]; exact Complex.exp_ne_zero _
  have hcl := isCl_lg hUc hU0
  have hpr : ∀ i, ∀ z ∈ Em, Q.pr (lg U) i z = Q.qf φ i z - Q.qf φ i ctr := fun i z hz => by
    have h1 := fP_lg hUc hU0 (δ := fun t => Q.J i (sg ctr z t))
      ((Q.good h𝓛 i).seg ctr_mem hz.1).smooth (q := fun t => Q.qf φ i (sg ctr z t))
      (((Q.contDiff_qf φ i).comp (contDiff_sg ctr z)).differentiable one_ne_zero)
      fun t => hU i _ (sg_mem convex_em ctr_em hz t)
    simpa [pr] using h1
  have hlm : ∀ i α β, Q.lm (lg U) i α β = Q.qf φ i (cp α β) - Q.qf φ i ctr := fun i α β => by
    have h1 : Tendsto (fun z => Q.qf φ i z - Q.qf φ i ctr) (𝓝[Dm] (cp α β))
        (𝓝 (Q.qf φ i (cp α β) - Q.qf φ i ctr)) :=
      (((Q.contDiff_qf φ i).continuous.sub continuous_const).tendsto _).mono_left
        nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq (Q.lm_tendsto hm hinj h𝓛 hcl i α β) h1 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (cp α β) (show (0 : ℝ) < 1 / 3 by norm_num))] with z b1 b2
    refine hpr i z ?_
    have h2 := em_of_near (α := α) (β := β) (ζ := z - cp α β) (by simpa [dist_eq_norm] using b2)
      (by rwa [add_sub_cancel])
    rwa [add_sub_cancel] at h2
  have b0 : bmp 0 = 0 := bmp_zero (by norm_num)
  have b1 : bmp 1 = 1 := bmp_one (by norm_num)
  have hpV : ∀ x ∈ range p₀, ∃ v, Q.vx v = x := by rintro _ ⟨k, rfl⟩; exact Q.marked k
  refine ⟨lg U, ⟨⟨hcl, fun k => ?_⟩, fun δ hδ => int_lg hUc hU0 hδ.1 ?_⟩, hpr, ?_⟩
  · obtain ⟨v, hv⟩ := Q.marked k
    rw [← hv]
    filter_upwards [(hUV v).eventually_nhds] with y hy
    have h2 : dm U y = 0 := ((HD.const (1 : ℂ) y).congr hy).dm_eq
    have h3 : ∀ L : ℂ →L[ℝ] ℂ, L = 0 → ((2 * Real.pi * Complex.I)⁻¹ * (U y)⁻¹ : ℂ) • L = 0 :=
      fun L hL => by subst hL; ext v; simp
    exact h3 _ h2
  · obtain ⟨v, hv⟩ := hpV _ hδ.2.1
    obtain ⟨w, hw⟩ := hpV _ hδ.2.2
    rw [← hv, ← hw, hUv, hUv]
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [cc, hlm]; simp [qf, cp, b0, b1]; ring
    · simp only [cc, hlm]; simp [qf, cp, b0, b1]; ring

/-- the integrals of the form itself -/
lemma pr_cv (h𝓛 : IsNatural a 𝓛) (i : Q.I) {z : ℂ} (hz : z ∈ Dm) : Q.pr (cv a) i z = z - ctr := by
  have hs := ((Q.good h𝓛 i).seg ctr_mem hz).smooth
  have h1 : ∀ t, HasDerivAt (sg ctr z) (fv (cv a) (fun t => Q.J i (sg ctr z t)) t) t := fun t => by
    have h2 := Q.sol i _ (sg_mem convex_dm ctr_mem hz t)
    have h3 := hasDerivAt_fv (hd_flat h𝓛 h2.notMem).self_of_nhds (δ := fun t => Q.J i (sg ctr z t))
      (hs.mdifferentiable one_ne_zero t)
    have h4 := (contDiff_sg ctr z).continuous.continuousAt.eventually h2.dev
    refine (h3.add_const (sg ctr z t)).congr_of_eventuallyEq ?_
    filter_upwards [h4] with s hs
    simp only [hs]; ring
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    (((isCl_cv a).continuous_fv hs).intervalIntegrable 0 1)
  simpa [pr, fP] using h5

end Tile

end Sat20
end RationalBilliards
