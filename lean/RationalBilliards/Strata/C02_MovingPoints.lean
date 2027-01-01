/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C01_ExactForms

/-!
# Construction of a stratum, 2: moving the points of a flat surface by a small vector field

For a translation structure `a` with natural charts `𝓛` and a `C¹` function `h` on the surface that
vanishes near the marked points and is small, the map

  `g x` = the end of the straight path of `a` from `x` with vector `h x`

is defined (`g x = x` where `h x = 0`) and `g^* ω_a = ω_a + dh`.

* `Dk`: the flat disk at a regular point as a map from a disk of the plane; `exists_dk`: disks of
  one radius for the points of a compact set without marked points;
* `Mv`: the map `g`, with its local description `Mv.dev`;
* `Mv.injective` (if `|dh| ≤ |ω_a| / 2`), `Mv.surjective` (a fixed point), `Mv.hd`: the derivative;
* **`exists_move`**: if `ω_b = ω_a + dh`, `g` is an isomorphism `b ≅ a`, homotopic to the identity,
  so it acts trivially on the relative homology (`Tor`, `tor_of_homotopy`).

Nothing here uses the class of strata.  No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

/-! ## Flat disks -/

section Disk

variable {S : Type} [TopologicalSpace S] [T2Space S] {Z : Set S} {𝓛 : FlatLoc S Z}

/-- (D) `E` is the flat disk of radius `r` at the regular point `x` -/
structure Dk (𝓛 : FlatLoc S Z) (x : S) (E : ℂ → S) (r : ℝ) : Prop where
  zero : E 0 = x
  sol : ∀ w ∈ ball (0 : ℂ) r, Sol 𝓛 E (fun w => w) w

/-- two flat disks that agree at one point, with the same coordinate up to a constant -/
lemma Dk.shift {x y : S} {E F : ℂ → S} {r r' s : ℝ} (h : Dk 𝓛 x E r) (h' : Dk 𝓛 y F r') {w₀ : ℂ}
    (hs : 0 < s) (h1 : ‖w₀‖ + s ≤ r) (h2 : s ≤ r') (e : E w₀ = y) :
    ∀ u ∈ ball (0 : ℂ) s, F u = E (w₀ + u) := by
  have a1 : ∀ u ∈ ball (0 : ℂ) s, Sol 𝓛 F (fun u => u) u := fun u hu =>
    h'.sol u (ball_subset_ball h2 hu)
  have a2 : ∀ u ∈ ball (0 : ℂ) s, Sol 𝓛 (E ∘ fun u => w₀ + u) (fun u => u) u := fun u hu => by
    have h3 : w₀ + u ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff] at hu ⊢
      linarith [norm_add_le w₀ u]
    exact ((h.sol _ h3).comp (g := fun u => w₀ + u) (by fun_prop)).congr_coord (-w₀)
      (Eventually.of_forall fun u => by simp only [Function.comp_apply]; ring)
  exact Sol.eqOn (convex_ball (0 : ℂ) s).isPreconnected a1 a2 (mem_ball_self hs)
    (by simp only [add_zero, h'.zero, e])

/-- the chart at a regular point gives flat disks of one radius at the near points -/
lemma exists_dk_near (𝓛 : FlatLoc S Z) {x : S} (hx : x ∉ Z) :
    ∃ r > 0, ∀ᶠ y in 𝓝 x, ∃ E, Dk 𝓛 y E r := by
  have hδ := 𝓛.δ_pos x
  refine ⟨𝓛.δ x / 2, half_pos hδ, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, 𝓛.c x y ∈ ball (0 : ℂ) (𝓛.δ x / 2) := by
    refine ((𝓛.c x).continuousAt (𝓛.mem x)).eventually (isOpen_ball.mem_nhds ?_)
    rw [𝓛.c_self]; exact mem_ball_self (half_pos hδ)
  filter_upwards [h1, (𝓛.c x).open_source.mem_nhds (𝓛.mem x)] with y hy hys
  refine ⟨fun u => (𝓛.c x).symm (𝓛.c x y + u), ⟨by simp [(𝓛.c x).left_inv hys], fun w hw => ?_⟩⟩
  refine Sol.chart (b := fun u => 𝓛.c x y + u) x (by fun_prop) ?_ (Or.inr hx) (𝓛.c x y)
    (Eventually.of_forall fun u => by rw [𝓛.k_zero x hx]; ring)
  rw [mem_ball_zero_iff] at hy hw ⊢
  linarith [norm_add_le (𝓛.c x y) w]

/-- **flat disks of one radius** at the points of a compact set without marked points -/
theorem exists_dk (𝓛 : FlatLoc S Z) {K : Set S} (hK : IsCompact K) (hKZ : ∀ x ∈ K, x ∉ Z) :
    ∃ r > 0, ∀ x ∈ K, ∃ E, Dk 𝓛 x E r := by
  refine hK.induction_on (p := fun K => ∃ r > 0, ∀ x ∈ K, ∃ E, Dk 𝓛 x E r)
    ⟨1, one_pos, fun x hx => hx.elim⟩ ?_ ?_ ?_
  · rintro s t hst ⟨r, hr, h⟩
    exact ⟨r, hr, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨r, hr, h⟩ ⟨r', hr', h'⟩
    refine ⟨min r r', lt_min hr hr', fun x hx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨E, hE⟩ := h x hx
      exact ⟨E, hE.zero, fun w hw => hE.sol w (ball_subset_ball (min_le_left _ _) hw)⟩
    · obtain ⟨E, hE⟩ := h' x hx
      exact ⟨E, hE.zero, fun w hw => hE.sol w (ball_subset_ball (min_le_right _ _) hw)⟩
  · intro x hx
    obtain ⟨r, hr, h⟩ := exists_dk_near 𝓛 (hKZ x hx)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, r, hr, fun y hy => hy⟩

/-! ## The map -/

/-- (D) the data of the map: disks of radius `r` at the points of `K`, and `h` smaller than
`r / 4` -/
structure Mv₀ (𝓛 : FlatLoc S Z) (K : Set S) (r : ℝ) (E : S → ℂ → S) (h : S → ℂ) : Prop where
  pos : 0 < r
  dk : ∀ x ∈ K, Dk 𝓛 x (E x) r
  cont : Continuous h
  small : ∀ x, ‖h x‖ < r / 4

/-- (D) the data, with `h` zero near the complement of `K` -/
structure Mv (𝓛 : FlatLoc S Z) (K : Set S) (r : ℝ) (E : S → ℂ → S) (h : S → ℂ) : Prop
    extends Mv₀ 𝓛 K r E h where
  zero : ∀ x ∉ K, h =ᶠ[𝓝 x] fun _ => 0

/-- (D) the end of the straight path from `x` with vector `h x` -/
noncomputable def mv (E : S → ℂ → S) (h : S → ℂ) (x : S) : S :=
  open Classical in if h x = 0 then x else E x (h x)

variable {K : Set S} {r : ℝ} {E : S → ℂ → S} {h : S → ℂ}

namespace Mv₀

lemma eq (H : Mv₀ 𝓛 K r E h) {x : S} (hx : x ∈ K) : mv E h x = E x (h x) := by
  unfold mv
  split_ifs with h0
  · rw [h0, (H.dk x hx).zero]
  · rfl

/-- the map in a flat disk -/
lemma eq_disk (H : Mv₀ 𝓛 K r E h) {x : S} {F : ℂ → S} (hF : Dk 𝓛 x F r) {w : ℂ} (hw : ‖w‖ < r / 2)
    (hK : F w ∈ K ∨ h (F w) = 0) : mv E h (F w) = F (w + h (F w)) := by
  by_cases h0 : h (F w) = 0
  · simp only [mv, h0, ↓reduceIte, add_zero]
  · have hK := hK.resolve_right h0
    rw [H.eq hK]
    refine hF.shift (H.dk _ hK) (s := r / 2) (half_pos H.pos) (by linarith)
      (by linarith [H.pos]) rfl _ ?_
    rw [mem_ball_zero_iff]
    linarith [H.small (F w), H.pos]

lemma notMem (H : Mv₀ 𝓛 K r E h) {x : S} (hx : x ∈ K) : mv E h x ∉ Z := by
  rw [H.eq hx]
  exact ((H.dk x hx).sol _ (mem_ball_zero_iff.2 (by linarith [H.small x, H.pos]))).notMem

/-- the coordinate of the disk at its centre -/
lemma coord (H : Mv₀ 𝓛 K r E h) {x : S} (hK : x ∈ K) : ∀ᶠ y in 𝓝 x, E x (𝓛.c x y) = y := by
  have hD := H.dk x hK
  have hcx : ContinuousAt (𝓛.c x) x := (𝓛.c x).continuousAt (𝓛.mem x)
  have h2 := hD.sol 0 (mem_ball_self H.pos)
  have h3 := h2.dev
  rw [hD.zero] at h3
  have h4 : ∀ᶠ w in 𝓝 (0 : ℂ), E x w ∈ (𝓛.c x).source := by
    have := h2.cont
    rw [ContinuousAt, hD.zero] at this
    exact this.eventually ((𝓛.c x).open_source.mem_nhds (𝓛.mem x))
  have h5 : Tendsto (𝓛.c x) (𝓝 x) (𝓝 0) := by
    have := hcx.tendsto; rwa [𝓛.c_self] at this
  filter_upwards [h5.eventually h3, h5.eventually h4, (𝓛.c x).open_source.mem_nhds (𝓛.mem x)]
    with y b1 b2 b3
  refine (𝓛.c x).injOn b2 b3 ?_
  rw [b1, sub_zero]

/-- **the map near a point of `K`**: it is continuous and adds `h - h x` to the flat coordinate -/
lemma dev (H : Mv₀ 𝓛 K r E h) {x : S} (hK : x ∈ K) (hn : ∀ᶠ y in 𝓝 x, y ∈ K ∨ h y = 0) :
    ContinuousAt (mv E h) x ∧
      ∀ᶠ y in 𝓝 x, 𝓛.c (mv E h x) (mv E h y) = 𝓛.c x y + (h y - h x) := by
  have hD := H.dk x hK
  have hgx := H.eq hK
  have hw₁ : h x ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 (by linarith [H.small x, H.pos])
  have hS := hD.sol _ hw₁
  have hcx : ContinuousAt (𝓛.c x) x := (𝓛.c x).continuousAt (𝓛.mem x)
  have h2 : ∀ᶠ y in 𝓝 x, mv E h y = E x (𝓛.c x y + h y) := by
    have h3 : ∀ᶠ y in 𝓝 x, 𝓛.c x y ∈ ball (0 : ℂ) (r / 2) :=
      hcx.eventually (isOpen_ball.mem_nhds (by rw [𝓛.c_self]; exact mem_ball_self (half_pos H.pos)))
    filter_upwards [H.coord hK, h3, hn] with y b1 b2 b3
    have := H.eq_disk hD (mem_ball_zero_iff.1 b2) (by rwa [b1])
    rwa [b1] at this
  have hq : Tendsto (fun y => 𝓛.c x y + h y) (𝓝 x) (𝓝 (h x)) := by
    have := hcx.tendsto.add (H.cont.tendsto x)
    rwa [𝓛.c_self, zero_add] at this
  refine ⟨?_, ?_⟩
  · rw [ContinuousAt, hgx]
    exact (hS.cont.tendsto.comp hq).congr' (h2.mono fun y hy => hy.symm)
  · filter_upwards [h2, hq.eventually hS.dev] with y b1 b2
    rw [hgx, b1, b2]; ring

end Mv₀

namespace Mv

lemma mem (H : Mv 𝓛 K r E h) {x : S} (hx : h x ≠ 0) : x ∈ K := by
  by_contra hxK; exact hx (H.zero x hxK).self_of_nhds

lemma near (H : Mv 𝓛 K r E h) (y : S) : y ∈ K ∨ h y = 0 := by
  by_cases h0 : h y = 0
  · exact Or.inr h0
  · exact Or.inl (H.mem h0)

lemma notMem (H : Mv 𝓛 K r E h) {x : S} (hx : x ∉ Z) : mv E h x ∉ Z := by
  by_cases h0 : h x = 0
  · simpa only [mv, h0, ↓reduceIte] using hx
  · exact H.toMv₀.notMem (H.mem h0)

/-- the map near a regular point -/
lemma dev (H : Mv 𝓛 K r E h) (x : S) : ContinuousAt (mv E h) x ∧
    ∀ᶠ y in 𝓝 x, 𝓛.c (mv E h x) (mv E h y) = 𝓛.c x y + (h y - h x) := by
  by_cases hK : x ∈ K
  · exact H.toMv₀.dev hK (Eventually.of_forall H.near)
  · have h0 := H.zero x hK
    have h1 : mv E h =ᶠ[𝓝 x] fun y => y := by
      filter_upwards [h0] with y hy
      simp only [mv, hy, ↓reduceIte]
    refine ⟨continuousAt_id.congr h1.symm, ?_⟩
    filter_upwards [h0, h1] with y b1 b2
    rw [b2, h1.self_of_nhds, b1, h0.self_of_nhds]; simp

/-- near the points outside `K` the map is the identity -/
lemma eq_id (H : Mv 𝓛 K r E h) {x : S} (hx : x ∉ K) : mv E h =ᶠ[𝓝 x] fun y => y := by
  filter_upwards [H.zero x hx] with y hy
  simp only [mv, hy, ↓reduceIte]

lemma continuous (H : Mv 𝓛 K r E h) : Continuous (mv E h) :=
  continuous_iff_continuousAt.2 fun x => (H.dev x).1

/-- the multiples of the data -/
lemma mul (H : Mv 𝓛 K r E h) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Mv 𝓛 K r E fun x => (s : ℂ) * h x where
  pos := H.pos
  dk := H.dk
  cont := continuous_const.mul H.cont
  small x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt (H.small x)
  zero x hx := by
    filter_upwards [H.zero x hx] with y hy
    rw [hy, mul_zero]

/-- **the homotopy to the identity** -/
theorem continuous_homotopy (H : Mv 𝓛 K r E h) :
    Continuous fun q : unitInterval × S => mv E (fun x => ((q.1 : ℝ) : ℂ) * h x) q.2 := by
  · refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
    by_cases hK : x ∈ K
    · have hD := H.dk x hK
      have hcx : ContinuousAt (𝓛.c x) x := (𝓛.c x).continuousAt (𝓛.mem x)
      have h1 := H.coord hK
      have h3 : ∀ᶠ y in 𝓝 x, 𝓛.c x y ∈ ball (0 : ℂ) (r / 2) :=
        hcx.eventually (isOpen_ball.mem_nhds (by rw [𝓛.c_self]; exact mem_ball_self (half_pos H.pos)))
      have h6 : ∀ᶠ q : unitInterval × S in 𝓝 (s, x),
          mv E (fun x => ((q.1 : ℝ) : ℂ) * h x) q.2 =
            E x (𝓛.c x q.2 + ((q.1 : ℝ) : ℂ) * h q.2) := by
        filter_upwards [(continuous_snd.tendsto (s, x)).eventually h1,
          (continuous_snd.tendsto (s, x)).eventually h3] with q b1 b2
        have hM := H.mul q.1.2.1 q.1.2.2
        have := hM.eq_disk hD (mem_ball_zero_iff.1 b2) (hM.near _)
        rwa [b1] at this
      have hq : Tendsto (fun q : unitInterval × S => 𝓛.c x q.2 + ((q.1 : ℝ) : ℂ) * h q.2)
          (𝓝 (s, x)) (𝓝 (((s : ℝ) : ℂ) * h x)) := by
        have b1 : Tendsto (fun q : unitInterval × S => 𝓛.c x q.2) (𝓝 (s, x)) (𝓝 0) := by
          have := hcx.tendsto.comp (continuous_snd.tendsto (s, x))
          rwa [𝓛.c_self] at this
        have b2 : Continuous fun q : unitInterval × S => ((q.1 : ℝ) : ℂ) * h q.2 :=
          (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul
            (H.cont.comp continuous_snd)
        have := b1.add (b2.tendsto (s, x))
        rwa [zero_add] at this
      have hHs := H.mul s.2.1 s.2.2
      have hS := hD.sol (((s : ℝ) : ℂ) * h x) (mem_ball_zero_iff.2
        (by linarith [hHs.small x, H.pos]))
      have hv : mv E (fun x => ((s : ℝ) : ℂ) * h x) x = E x (((s : ℝ) : ℂ) * h x) := hHs.eq hK
      change Tendsto _ (𝓝 (s, x)) (𝓝 (mv E (fun x => ((s : ℝ) : ℂ) * h x) x))
      rw [hv]
      exact (hS.cont.tendsto.comp hq).congr' (h6.mono fun y hy => hy.symm)
    · have h1 : (fun q : unitInterval × S => mv E (fun x => ((q.1 : ℝ) : ℂ) * h x) q.2)
          =ᶠ[𝓝 (s, x)] fun q => q.2 := by
        filter_upwards [(continuous_snd.tendsto (s, x)).eventually (H.zero x hK)] with q hq
        have : h q.2 = 0 := hq
        simp only [mv, this, mul_zero, ↓reduceIte]
      exact continuousAt_snd.congr h1.symm

end Mv

end Disk

/-! ## Derivatives -/

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b : TranslationStructure S₀ p₀ κ}
  {𝓛 𝓛' : FlatLoc S₀ (range p₀)}

/-- the flat coordinate at a regular point is a primitive of the form -/
lemma hd_flat (h𝓛 : IsNatural a 𝓛) {x : S₀} (hx : x ∉ range p₀) :
    ∀ᶠ y in 𝓝 x, HD (𝓛.c x) (cv a y) y := by
  have h1 : ∀ᶠ y in 𝓝 x, 𝓛.c x y ∈ ball (0 : ℂ) (𝓛.δ x) :=
    ((𝓛.c x).continuousAt (𝓛.mem x)).eventually (isOpen_ball.mem_nhds
      (by rw [𝓛.c_self]; exact mem_ball_self (𝓛.δ_pos x)))
  filter_upwards [h1, (𝓛.c x).open_source.mem_nhds (𝓛.mem x)] with y b1 b2
  have := hd_natural h𝓛 x b2 b1
  rw [𝓛.k_zero x hx] at this
  exact this.congr (Eventually.of_forall fun z => by simp)

lemma c1_flat (h𝓛 : IsNatural a 𝓛) (x : S₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (𝓛.c x) x ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (𝓛.c x).symm (0 : ℂ) :=
  ⟨contMDiffAt_nat a (h𝓛.2 x).1 (𝓛.mem x),
    contMDiffAt_nat_symm a (h𝓛.2 x).1 (𝓛.ball_sub x (mem_ball_self (𝓛.δ_pos x)))⟩

/-- a flat disk is `C¹` and its derivative is inverse to the form -/
lemma Sol.hd (h𝓛 : IsNatural a 𝓛) {F : ℂ → S₀} {w : ℂ} (h : Sol 𝓛 F (fun w => w) w) :
    HD F (dm F w) w ∧ ∀ v, cv a (F w) (dm F w v) = v := by
  have h0 := c1_flat h𝓛 (F w)
  have h1 : F =ᶠ[𝓝 w] fun s => (𝓛.c (F w)).symm (s - w) := by
    filter_upwards [h.dev, h.cont.eventually ((𝓛.c (F w)).open_source.mem_nhds (𝓛.mem _))]
      with s b1 b2
    rw [← b1, (𝓛.c (F w)).left_inv b2]
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F w := by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (𝓛.c (F w)).symm (w - w) := by
      rw [sub_self]; exact h0.2
    exact ContMDiffAt.comp (g := (𝓛.c (F w)).symm) (f := fun s : ℂ => s - w) w h3
      ((by fun_prop : ContDiff ℝ 1 fun s : ℂ => s - w).contMDiff.contMDiffAt)
  have h4 := HD.of_contMDiffAt h2
  refine ⟨h4, fun v => ?_⟩
  have h5 := (hd_flat h𝓛 h.notMem).self_of_nhds.comp h4
  have h6 : HD (fun s => 𝓛.c (F w) (F s)) (ContinuousLinearMap.id ℝ ℂ) w :=
    hd_iff.2 (((hasFDerivAt_id w).sub_const w).congr_of_eventuallyEq h.dev)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h5.unique h6)

variable {K : Set S₀} {r : ℝ} {E : S₀ → ℂ → S₀} {h : S₀ → ℂ}

namespace Mv

/-- **the map is `C¹`** at the regular points and pulls the form of `a` back to `ω_a + dh` -/
lemma hd (H : Mv 𝓛 K r E h) (h𝓛 : IsNatural a 𝓛) (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h) {x : S₀} (hx : x ∉ range p₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (mv E h) x ∧ pul (mv E h) (cv a) x = cv a x + dm h x := by
  obtain ⟨hc, hd⟩ := H.dev x
  have hgx := H.notMem hx
  set g := mv E h with hg
  have h0 := c1_flat h𝓛 (g x)
  have h1 : g =ᶠ[𝓝 x] fun y => (𝓛.c (g x)).symm (𝓛.c x y + (h y - h x)) := by
    filter_upwards [hd, hc.eventually ((𝓛.c (g x)).open_source.mem_nhds (𝓛.mem _))] with y b1 b2
    rw [← b1, (𝓛.c (g x)).left_inv b2]
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => 𝓛.c x y + (h y - h x)) x :=
    (c1_flat h𝓛 x).1.add ((hh x).sub contMDiffAt_const)
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g x := by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
    refine ContMDiffAt.comp (g := (𝓛.c (g x)).symm) (f := fun y => 𝓛.c x y + (h y - h x)) x ?_ h2
    rw [𝓛.c_self, sub_self, add_zero]; exact h0.2
  refine ⟨h3, ?_⟩
  have h4 := (hd_flat h𝓛 hgx).self_of_nhds.comp (HD.of_contMDiffAt h3)
  have h5 : HD (fun y => 𝓛.c x y + (h y + -h x)) (cv a x + (dm h x + 0)) x :=
    (hd_flat h𝓛 hx).self_of_nhds.add ((HD.of_contMDiffAt (hh x)).add (HD.const _ x))
  have h6 : HD (fun y => 𝓛.c (g x) (g y)) (cv a x + dm h x) x := by
    rw [add_zero] at h5
    exact h5.congr (hd.mono fun y hy => hy.trans (by ring))
  exact h4.unique h6

/-- the vector field is a contraction in the flat coordinates -/
lemma lip (h𝓛 : IsNatural a 𝓛) (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h) (hs : Small a (dm h)) {F : ℂ → S₀}
    {s : ℝ} (hF : ∀ w ∈ ball (0 : ℂ) s, Sol 𝓛 F (fun w => w) w) {u v : ℂ}
    (hu : u ∈ ball (0 : ℂ) s) (hv : v ∈ ball (0 : ℂ) s) :
    ‖h (F u) - h (F v)‖ ≤ 1 / 2 * ‖u - v‖ := by
  refine (convex_ball (0 : ℂ) s).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w => h (F w)) (f' := fun w => (dm h (F w)).comp (dm F w)) (fun w hw => ?_)
    (fun w hw => ?_) hv hu
  · exact (hd_iff.1 ((HD.of_contMDiffAt (hh (F w))).comp (Sol.hd h𝓛 (hF w hw)).1)).hasFDerivWithinAt
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have h1 := hs (F w) (dm F w v)
    rwa [(Sol.hd h𝓛 (hF w hw)).2] at h1

theorem injective (H : Mv 𝓛 K r E h) (h𝓛 : IsNatural a 𝓛)
    (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h) (hs : Small a (dm h)) : Function.Injective (mv E h) := by
  have key : ∀ x y, h x ≠ 0 → mv E h x = mv E h y → x = y := fun x y hx hxy => by
    have hxK := H.mem hx
    have hD := H.dk x hxK
    have hr := H.pos
    let F : ℂ → S₀ := fun u => E x (h x + u)
    have hF : Dk 𝓛 (mv E h x) F (r / 2) := by
      refine ⟨by simp only [F, add_zero]; exact (H.eq hxK).symm, fun u hu => ?_⟩
      rw [mem_ball_zero_iff] at hu
      have h1 := hD.sol (h x + u) (mem_ball_zero_iff.2
        (by linarith [norm_add_le (h x) u, H.small x]))
      exact (h1.comp (g := fun u => h x + u) (by fun_prop)).congr_coord (-h x)
        (Eventually.of_forall fun u => by simp only [Function.comp_apply]; ring)
    have hback : ∀ z, mv E h z = mv E h x → F (-h z) = z := fun z hz => by
      by_cases h0 : h z = 0
      · have h1 : z = mv E h x := by rw [← hz]; simp only [mv, h0, ↓reduceIte]
        rw [h0, neg_zero, hF.zero, ← h1]
      · have hzK := H.mem h0
        have h1 := (H.dk z hzK).shift (w₀ := h z) (s := r / 2) hF (by linarith)
          (by linarith [H.small z]) le_rfl (by rw [← H.eq hzK, hz]) (-h z)
          (mem_ball_zero_iff.2 (by rw [norm_neg]; linarith [H.small z]))
        rw [h1, add_neg_cancel, (H.dk z hzK).zero]
    have hb : ∀ z, -h z ∈ ball (0 : ℂ) (r / 2) := fun z => mem_ball_zero_iff.2
      (by rw [norm_neg]; linarith [H.small z])
    have h1 := lip h𝓛 hh hs (F := F) hF.sol (hb x) (hb y)
    rw [hback x rfl, hback y hxy.symm] at h1
    have h2 : ‖-h x - -h y‖ = ‖h x - h y‖ := by rw [← norm_neg]; congr 1; ring
    rw [h2] at h1
    have h3 : h x = h y := by
      have := norm_nonneg (h x - h y)
      exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
    rw [← hback x rfl, ← hback y hxy.symm, h3]
  intro x y hxy
  by_cases hx : h x = 0
  · by_cases hy : h y = 0
    · simpa only [mv, hx, hy, ↓reduceIte] using hxy
    · exact (key y x hy hxy.symm).symm
  · exact key x y hx hxy

theorem surjective (H : Mv 𝓛 K r E h) (h𝓛 : IsNatural a 𝓛)
    (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h) (hs : Small a (dm h)) :
    Function.Surjective (mv E h) := by
  intro z
  by_cases hz : h z = 0
  · exact ⟨z, by simp only [mv, hz, ↓reduceIte]⟩
  have hzK := H.mem hz
  have hD := H.dk z hzK
  have hr := H.pos
  let T : ℂ → ℂ := fun u => -h (E z u)
  let s : Set ℂ := closedBall (0 : ℂ) (r / 4)
  have hsub : s ⊆ ball (0 : ℂ) r := closedBall_subset_ball (by linarith)
  have hT : MapsTo T s s := fun u _ => mem_closedBall_zero_iff.2
    (by simp only [T, norm_neg]; exact (H.small _).le)
  have hC : ContractingWith (1 / 2) (hT.restrict T s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    have h1 := lip h𝓛 hh hs (F := E z) hD.sol (hsub u.2) (hsub v.2)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖-h (E z u) - -h (E z v)‖ ≤ _
    rw [show -h (E z u) - -h (E z v) = -(h (E z u) - h (E z v)) by ring, norm_neg]
    simpa using h1
  obtain ⟨u, hu, hfix, -⟩ := hC.exists_fixedPoint' (isCompact_closedBall _ _).isComplete hT
    (x := (0 : ℂ)) (mem_closedBall_self (by linarith)) (edist_ne_top _ _)
  have hu' : -h (E z u) = u := hfix
  have hun : ‖u‖ < r / 2 := by
    have := mem_closedBall_zero_iff.1 hu; linarith
  refine ⟨E z u, ?_⟩
  rw [H.eq_disk hD hun (H.near _)]
  have : u + h (E z u) = 0 := by linear_combination -hu'
  rw [this, hD.zero]

end Mv

/-- a property of pairs of parameters that holds for near ones holds for all -/
lemma chain {P : unitInterval → unitInterval → Prop} (hr : ∀ t, P t t)
    (hs : ∀ s t, P s t → P t s) (ht : ∀ s t u, P s t → P t u → P s u)
    (h : ∀ t, ∀ᶠ s in 𝓝 t, P s t) (s t : unitInterval) : P s t := by
  have h1 : IsClopen {u | P u t} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun u hu => ?_),
      isOpen_iff_mem_nhds.2 fun u hu => ?_⟩
    · filter_upwards [h u] with v hv hvt
      exact hu (ht _ _ _ (hs _ _ hv) hvt)
    · filter_upwards [h u] with v hv
      exact ht _ _ _ hv hu
  have h2 := h1.eq_univ ⟨t, hr t⟩
  exact h2.ge (mem_univ s)

/-- (D) `g` acts trivially on `H₁(S₀, Σ; ℤ)`: a relative path and its image have the same period for
every translation structure -/
def Tor (p₀ : Fin m → S₀) (κ : Fin m → ℕ) (g : S₀ → S₀) : Prop :=
  ∀ δ, Adm p₀ δ → SameP p₀ κ (fun t => g (δ t)) δ

/-- a homotopy by `C¹` maps that fix the marked points does not change the relative periods -/
theorem tor_of_homotopy {G : unitInterval × S₀ → S₀} (hG : Continuous G) (h0 : ∀ x, G (0, x) = x)
    (hs : ∀ s, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fun x => G (s, x)) (hp : ∀ s i, G (s, p₀ i) = p₀ i) :
    Tor p₀ κ fun x => G (1, x) := by
  classical
  intro δ hδ
  have key : ∀ t, ∀ᶠ s in 𝓝 t, SameP p₀ κ (fun u => G (s, δ u)) fun u => G (t, δ u) := by
    intro t
    by_contra hcon
    obtain ⟨s, hsl, hsn⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    simp only [SameP, not_forall] at hsn
    choose c hc using hsn
    obtain ⟨hδ1, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hδ
    have h1 := period_close (a := c) (l := atTop) (δ := fun n u => G (s n, δ u))
      (δ₀ := fun u => G (t, δ u)) (fun n => (hs _).comp hδ1) ((hs _).comp hδ1)
      (fun u => by
        have h2 : Tendsto (fun q : ℕ × ℝ => (s q.1, δ q.2)) (atTop ×ˢ 𝓝 u) (𝓝 (t, δ u)) :=
          (hsl.comp tendsto_fst).prodMk_nhds ((hδ1.continuous.tendsto u).comp tendsto_snd)
        exact (hG.tendsto _).comp h2)
      (fun n => by simp only [← hi, hp]) (fun n => by simp only [← hj, hp])
    obtain ⟨n, hn⟩ := h1.exists
    exact hc n hn
  have h1 := chain (P := fun s t => SameP p₀ κ (fun u => G (s, δ u)) fun u => G (t, δ u))
    (fun _ _ => rfl) (fun _ _ h c => (h c).symm) (fun _ _ _ h h' c => (h c).trans (h' c)) key 1 0
  simpa only [h0] using h1

/-- (D) **isomorphic by a homeomorphism that acts trivially on the relative homology** -/
def Iso₀ (a b : TranslationStructure S₀ p₀ κ) : Prop :=
  ∃ g : S₀ ≃ₜ S₀, IsAffineHomeo a b 1 g ∧ Tor p₀ κ g

lemma Mv.contMDiff (H : Mv 𝓛 K r E h) (h𝓛 : IsNatural a 𝓛) (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h)
    (hKZ : ∀ x ∈ K, x ∉ range p₀) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (mv E h) := fun x => by
  by_cases hK : x ∈ K
  · exact (H.hd h𝓛 hh (hKZ x hK)).1
  · exact contMDiffAt_id.congr_of_eventuallyEq (H.eq_id hK)

lemma c1_const_mul {h : S₀ → ℂ} (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h) (c : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fun x => c * h x := fun x =>
  ((by fun_prop : ContDiffAt ℝ 1 (fun z : ℂ => c * z) (h x)).contMDiffAt).comp x (hh x)

/-- **moving the points**: for a function `h` that vanishes near the marked points there is `ε > 0`
such that for `|t| < ε` the structure with the form `ω_a + t dh` is isomorphic to `a`, by a
homeomorphism that acts trivially on the relative homology -/
theorem exists_move (a : TranslationStructure S₀ p₀ κ) {h : S₀ → ℂ}
    (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h) (h0 : ∀ i, ∀ᶠ y in 𝓝 (p₀ i), h y = 0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ b : TranslationStructure S₀ p₀ κ,
      cv b = cv a + (t : ℂ) • dm h → Iso₀ b a := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural a
  set K : Set S₀ := tsupport h with hK
  have hKc : IsCompact K := (isClosed_tsupport h).isCompact
  have hKZ : ∀ x ∈ K, x ∉ range p₀ := by
    rintro x hx ⟨i, rfl⟩
    exact (notMem_tsupport_iff_eventuallyEq.2 (h0 i)) hx
  obtain ⟨r, hr, hdk⟩ := exists_dk 𝓛 hKc hKZ
  have : Nonempty (ℂ → S₀) := ⟨fun _ => (inferInstance : Nonempty S₀).some⟩
  choose! E hE using hdk
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (inferInstance : Nonempty S₀).some (mem_univ _))
  have hV : dm h ∈ VF p₀ := ⟨isCl_dm hh, fun i => by
    filter_upwards [(h0 i).eventually_nhds] with y hy
    exact ((HD.const 0 y).congr hy).dm_eq⟩
  obtain ⟨C, hC0, hC⟩ := exists_bound a hV
  refine ⟨min (r / (4 * (M + 1))) (1 / (2 * (C + 1))), lt_min (by positivity) (by positivity),
    fun t ht b hb => ?_⟩
  obtain ⟨ht1, ht2⟩ := lt_min_iff.1 ht
  rw [lt_div_iff₀ (by positivity)] at ht1 ht2
  let h' : S₀ → ℂ := fun x => (t : ℂ) * h x
  have hh' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h' := c1_const_mul hh t
  have hdh : dm h' = (t : ℂ) • dm h := funext fun x =>
    ((HD.of_contMDiffAt (hh x)).const_smul (t : ℂ)).dm_eq
  have hs : Small a (dm h') := fun x v => by
    rw [hdh]
    change ‖(t : ℂ) * dm h x v‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left (hC x v) (abs_nonneg t)
    have h2 := norm_nonneg (cv a x v)
    have h3 : |t| * C ≤ 1 / 2 := by nlinarith [abs_nonneg t]
    nlinarith
  have hZ' : ∀ x ∈ range p₀, h' x = 0 := by
    rintro x ⟨i, rfl⟩
    simp only [h', (h0 i).self_of_nhds, mul_zero]
  have H : Mv 𝓛 K r E h' :=
    { pos := hr
      dk := hE
      cont := hh'.continuous
      small := fun x => by
        simp only [h', norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := mul_le_mul_of_nonneg_left (hM x (mem_univ x)) (abs_nonneg t)
        nlinarith [abs_nonneg t]
      zero := fun x hx => by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        have : h y = 0 := hy
        simp only [h', this, mul_zero] }
  let g : S₀ ≃ₜ S₀ := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (mv E h') ⟨H.injective h𝓛 hh' hs, H.surjective h𝓛 hh' hs⟩)
    H.continuous
  have hg : ∀ x, g x = mv E h' x := fun x => rfl
  have hmark : ∀ i, g (p₀ i) = p₀ i := fun i => by
    rw [hg]; simp only [mv, hZ' _ (mem_range_self i), ↓reduceIte]
  have hreg : ∀ x, x ∉ range p₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g x ∧ pul g (cv a) x = cv b x :=
    fun x hx => by
      obtain ⟨h1, h2⟩ := H.hd h𝓛 hh' hx
      exact ⟨h1, h2.trans (by rw [hb, hdh]; rfl)⟩
  refine ⟨g, ⟨hmark, fun x hx => (hreg x hx).1.contMDiffWithinAt, fun z hz => ?_,
    fun x hx v => ?_⟩, ?_⟩
  · -- the inverse
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨𝓛', h𝓛'⟩ := exists_natural b
    set x := g.symm z with hxz
    have hgx : g x = z := g.apply_symm_apply z
    have hx : x ∉ range p₀ := by
      rintro ⟨i, hi⟩
      exact hz ⟨i, by rw [← hgx, ← hi, hmark]⟩
    have hsy : Tendsto g.symm (𝓝 z) (𝓝 x) := g.symm.continuous.tendsto z
    have h1 : ∀ᶠ y in 𝓝 x, HD (fun y => 𝓛.c z (g y)) (cv b y) y := by
      have b1 : ∀ᶠ y in 𝓝 x, HD (𝓛.c z) (cv a (g y)) (g y) := by
        have := g.continuous.tendsto x
        rw [hgx] at this
        exact this.eventually (hd_flat h𝓛 hz)
      filter_upwards [b1, (isOpen_unmarked p₀).mem_nhds hx] with y c1 c2
      have := c1.comp (HD.of_contMDiffAt (hreg y c2).1)
      rwa [show (cv a (g y)).comp (dm g y) = cv b y from (hreg y c2).2] at this
    have h2 := const_of_hd h1 (hd_flat h𝓛' hx)
    have h3 : g.symm =ᶠ[𝓝 z] fun z' => (𝓛'.c x).symm (𝓛.c z z') := by
      filter_upwards [hsy.eventually h2, hsy.eventually
        ((𝓛'.c x).open_source.mem_nhds (𝓛'.mem x))] with z' c1 c2
      rw [g.apply_symm_apply, hgx, 𝓛.c_self, 𝓛'.c_self, sub_zero, sub_eq_zero] at c1
      rw [c1, (𝓛'.c x).left_inv c2]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h3
    refine ContMDiffAt.comp (g := (𝓛'.c x).symm) (f := 𝓛.c z) z ?_ (c1_flat h𝓛 z).1
    rw [𝓛.c_self]; exact (c1_flat h𝓛' x).2
  · rw [Matrix.one_mulVec]
    have e : a.complexCovector (g x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x v) = b.complexCovector x v :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (hreg x hx).2
    rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, e]
  · have h1 := tor_of_homotopy (κ := κ) H.continuous_homotopy (fun x => by simp [mv])
      (fun s => (H.mul s.2.1 s.2.2).contMDiff h𝓛 (c1_const_mul hh' _) hKZ) (fun s i => by
        change mv E (fun x => ((s : ℝ) : ℂ) * h' x) (p₀ i) = p₀ i
        simp only [mv, hZ' _ (mem_range_self i), mul_zero, ↓reduceIte])
    have e : (g : S₀ → S₀) = fun x => mv E (fun x => (((1 : unitInterval) : ℝ) : ℂ) * h' x) x := by
      funext x
      simp only [Set.Icc.coe_one, Complex.ofReal_one, one_mul]
      exact hg x
    rw [e]; exact h1

end Surface

end Sat19
end RationalBilliards
