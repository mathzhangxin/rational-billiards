/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.TorusSpace
import RationalBilliards.Strata.Geodesics
import RationalBilliards.Sec13_MarkedPoints.TripleCoverArea

/-!
# A torus with one marked point is `ℝ²/Λ`

"If `X` is a torus with one marked point …" (tex 277–278, 5465–5467).  Here: every translation
structure with one marked point of order zero, on any compact connected surface, is the torus of a
lattice, whose covolume is the flat area.

* `unmark`: a structure all of whose marked points are regular, with the marks forgotten; flat
  charts exist at every point (`unif`);
* `Φ z`: the translation by `z`, an action of `ℂ` on the surface (`Φ_add`), by displacements in flat
  charts (`Φ_small`);
* `z ↦ Φ z q` is open, continuous, onto (`surj`); the stabilizer of `q` is a lattice (`lattice`);
* `flatArea_eq_volume`: the flat area is the area of a fundamental domain;
* **`exists_isTorus`**: a matrix `g ∈ SL(2, ℝ)` and a quotient map `P` with
  `IsTorus α (col g 0) (col g 1) P`, for area one.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Function Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat19

open Sat18 Sat18Cnt Sat12Com Sat13 Cx

section Flow

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) the structure with the regular marked points forgotten -/
noncomputable def unmark (α : TranslationStructure S₀ p₀ κ) (hκ : ∀ i, κ i = 0) :
    TranslationStructure S₀ (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) where
  complexCharts := α.complexCharts
  isRiemannSurface := α.isRiemannSurface
  contMDiff_id_toComplex := α.contMDiff_id_toComplex
  contMDiff_id_fromComplex := α.contMDiff_id_fromComplex
  ω := α.ω
  holomorphic := α.holomorphic
  ne_zero := α.ne_zero
  divisor_eq := α.divisor_eq.trans (by simp [hκ])

variable (α : TranslationStructure S₀ p₀ κ) (r : ℝ)

/-- (D) every point has a flat disc of radius `r` -/
def Unif : Prop := 0 < r ∧ ∀ p, ∃ e, FlatChart α e ∧ p ∈ e.source ∧ ball (e p) r ⊆ e.target

variable {α r}

lemma exists_unif (h0 : ∀ x, x ∉ range p₀) : ∃ r, Unif α r := by
  obtain ⟨r, hr, h⟩ := exists_uniform_radius (α := α) (K := univ) isCompact_univ fun p _ => h0 p
  exact ⟨r, hr, fun p => h p (mem_univ p)⟩

variable (hU : Unif α r)
include hU

lemma dsp_zero (p : S₀) : dsp α p 0 = p := by
  obtain ⟨hr, h⟩ := hU
  obtain ⟨e, he, hp, hb⟩ := h p
  rw [dsp_chart he hp hb (by rwa [norm_zero]), add_zero, e.left_inv hp]

/-- small displacements add up -/
lemma dsp_dsp {a b : ℂ} (hab : ‖a‖ + ‖b‖ < r) (p : S₀) :
    dsp α (dsp α p b) a = dsp α p (a + b) := by
  obtain ⟨hr, h⟩ := hU
  obtain ⟨e, he, hp, hb⟩ := h p
  have ha0 := norm_nonneg a
  have hbt : e p + b ∈ e.target := hb (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith)
  have h2 : ball (e (e.symm (e p + b))) (r - ‖b‖) ⊆ e.target := by
    rw [e.right_inv hbt]
    refine Subset.trans (fun z hz => ?_) hb
    rw [mem_ball_iff_norm] at hz ⊢
    calc ‖z - e p‖ = ‖(z - (e p + b)) + b‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < r := by linarith
  rw [dsp_chart he hp hb (by linarith), dsp_chart he (e.map_target hbt) h2 (by linarith),
    e.right_inv hbt, dsp_chart he hp hb ((norm_add_le a b).trans_lt hab)]
  congr 1; ring

/-- iterated displacements -/
lemma dsp_iterate {a : ℂ} : ∀ {n : ℕ}, n * ‖a‖ < r → ∀ p : S₀,
    (fun p => dsp α p a)^[n] p = dsp α p (n * a)
  | 0, _, p => by simp [dsp_zero hU]
  | n + 1, h, p => by
    have ha := norm_nonneg a
    push_cast at h
    rw [iterate_succ_apply', dsp_iterate (n := n) (by linarith), dsp_dsp hU (by
      rw [norm_mul, Complex.norm_natCast]; linarith)]
    congr 1; push_cast; ring

omit hU in
variable (α r) in
/-- (D) **the translation by `z`** of the surface -/
noncomputable def Φ (z : ℂ) (p : S₀) : S₀ :=
  (fun p => dsp α p (z / (⌊‖z‖ / r⌋₊ + 1 : ℕ)))^[⌊‖z‖ / r⌋₊ + 1] p

/-- any subdivision into small displacements gives the translation -/
lemma Φ_eq {z : ℂ} {n : ℕ} (hn : ‖z‖ < n * r) (p : S₀) :
    Φ α r z p = (fun p => dsp α p (z / n))^[n] p := by
  have hr := hU.1
  have key : ∀ {n k : ℕ}, ‖z‖ < n * r → 0 < k → (fun p => dsp α p (z / n))^[n] =
      (fun p => dsp α p (z / (n * k : ℕ)))^[k * n] := fun {n k} hn hk => by
    have hn0 : 0 < (n : ℝ) := by
      by_contra h
      have h1 : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) n.cast_nonneg
      rw [h1, zero_mul] at hn
      exact absurd hn (not_lt.2 (norm_nonneg z))
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [iterate_mul]
    congr 1
    funext p
    have h1 : ((k : ℕ) : ℝ) * ‖z / (n * k : ℕ)‖ = ‖z‖ / n := by
      rw [norm_div, Complex.norm_natCast]; push_cast; field_simp
    rw [dsp_iterate hU (by rw [h1, div_lt_iff₀ hn0, mul_comm]; exact hn)]
    congr 1
    have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have h3 : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    push_cast; field_simp
  set N := ⌊‖z‖ / r⌋₊ + 1 with hN
  have hNz : ‖z‖ < N * r := by
    have := Nat.lt_floor_add_one (‖z‖ / r)
    rw [div_lt_iff₀ hr] at this
    rw [hN]; push_cast; exact this
  have hn1 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hn
      exact absurd hn (not_lt.2 (norm_nonneg z))
    · exact h
  have h1 := key hNz hn1
  have h2 := key hn (Nat.succ_pos _ : 0 < N)
  rw [mul_comm n N] at h2
  change (fun p => dsp α p (z / (N : ℕ)))^[N] p = _
  rw [h1, h2, mul_comm n N]

lemma Φ_small {z : ℂ} (hz : ‖z‖ < r) (p : S₀) : Φ α r z p = dsp α p z := by
  rw [Φ_eq hU (n := 1) (by simpa using hz)]; simp

lemma Φ_zero (p : S₀) : Φ α r 0 p = p := by
  rw [Φ_small hU (by rw [norm_zero]; exact hU.1), dsp_zero hU]

/-- **the translations are an action of `ℂ`** -/
theorem Φ_add (z w : ℂ) (p : S₀) : Φ α r (z + w) p = Φ α r z (Φ α r w p) := by
  have hr := hU.1
  obtain ⟨n, hn⟩ := exists_nat_gt ((‖z‖ + ‖w‖) / r)
  rw [div_lt_iff₀ hr] at hn
  have hz := norm_nonneg z
  have hw := norm_nonneg w
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have h1 : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) n.cast_nonneg
    rw [h1, zero_mul] at hn; linarith
  have hs : ‖z / n‖ + ‖w / n‖ < r := by
    rw [norm_div, norm_div, Complex.norm_natCast, ← add_div, div_lt_iff₀ hn0, mul_comm]
    exact hn
  rw [Φ_eq hU (n := n) ((norm_add_le z w).trans_lt hn), Φ_eq hU (z := z) (n := n) (by linarith),
    Φ_eq hU (z := w) (n := n) (by linarith)]
  have h1 : (fun p => dsp α p ((z + w) / n)) =
      (fun p => dsp α p (z / n)) ∘ fun p => dsp α p (w / n) := funext fun p => by
    rw [comp_apply, dsp_dsp hU hs, add_div]
  have h2 : Function.Commute (fun p => dsp α p (z / n)) fun p => dsp α p (w / n) := fun p => by
    change dsp α (dsp α p (w / n)) (z / n) = dsp α (dsp α p (z / n)) (w / n)
    rw [dsp_dsp hU hs, dsp_dsp hU (by rw [add_comm]; exact hs), add_comm]
  rw [h1, h2.comp_iterate, comp_apply]

/-- near every point the translate of `q` moves along a flat chart -/
lemma Φ_near (q : S₀) (z : ℂ) : ∃ e, FlatChart α e ∧ Φ α r z q ∈ e.source ∧
    ball (e (Φ α r z q)) r ⊆ e.target ∧
    ∀ w ∈ ball z r, Φ α r w q = e.symm (e (Φ α r z q) + (w - z)) := by
  obtain ⟨e, he, hp, hb⟩ := hU.2 (Φ α r z q)
  refine ⟨e, he, hp, hb, fun w hw => ?_⟩
  rw [mem_ball_iff_norm] at hw
  rw [← dsp_chart he hp hb hw, ← Φ_small hU hw, ← Φ_add hU, sub_add_cancel]

lemma map_nhds_Φ (q : S₀) (z : ℂ) : map (fun w => Φ α r w q) (𝓝 z) = 𝓝 (Φ α r z q) := by
  obtain ⟨e, -, hp, -, h⟩ := Φ_near hU q z
  let τ : ℂ ≃ₜ ℂ := (Homeomorph.subRight z).trans (Homeomorph.addLeft (e (Φ α r z q)))
  have h1 : (fun w => Φ α r w q) =ᶠ[𝓝 z] e.symm ∘ τ := by
    filter_upwards [ball_mem_nhds z hU.1] with w hw using h w hw
  have h2 : τ z = e (Φ α r z q) := by
    change e (Φ α r z q) + (z - z) = _; rw [sub_self, add_zero]
  rw [map_congr h1, ← Filter.map_map, τ.map_nhds_eq, h2,
    e.symm.map_nhds_eq (e.map_source hp), e.left_inv hp]

lemma continuous_Φ (q : S₀) : Continuous fun w => Φ α r w q :=
  continuous_iff_continuousAt.2 fun z => (map_nhds_Φ hU q z).le

lemma isOpenMap_Φ (q : S₀) : IsOpenMap fun w => Φ α r w q :=
  IsOpenMap.of_nhds_le fun z => (map_nhds_Φ hU q z).ge

lemma Φ_injOn (q : S₀) (z : ℂ) : InjOn (fun w => Φ α r w q) (ball z r) := by
  intro w hw w' hw' h
  obtain ⟨e, -, hp, hb, h1⟩ := Φ_near hU q z
  dsimp only at h
  rw [h1 w hw, h1 w' hw'] at h
  have hm : ∀ w ∈ ball z r, e (Φ α r z q) + (w - z) ∈ e.target := fun w hw => hb (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; exact mem_ball_iff_norm.1 hw)
  have h2 := e.symm.injOn (hm w hw) (hm w' hw') h
  linear_combination h2

/-- **the translates of a point are the whole surface** -/
theorem surj (q : S₀) : Surjective fun w => Φ α r w q := by
  have ho : ∀ x : S₀, IsOpen (range fun w => Φ α r w x) := fun x => (isOpenMap_Φ hU x).isOpen_range
  have h1 : IsClopen (range fun w => Φ α r w q) := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_), ho q⟩
    have h2 : (range fun w => Φ α r w x) ∈ 𝓝 x :=
      (ho x).mem_nhds ⟨0, Φ_zero hU x⟩
    filter_upwards [h2] with y hy hyq
    obtain ⟨w, rfl⟩ := hy
    obtain ⟨z, hz⟩ := hyq
    dsimp only at hz
    refine hx ⟨-w + z, ?_⟩
    dsimp only
    rw [Φ_add hU, hz, ← Φ_add hU, neg_add_cancel, Φ_zero hU]
  exact range_eq_univ.1 (h1.eq_univ ⟨q, 0, Φ_zero hU q⟩)

/-! ### The lattice -/

omit hU in
/-- (D) the stabilizer of a point -/
noncomputable def lattice (hU : Unif α r) (q : S₀) : Submodule ℤ ℂ :=
  AddSubgroup.toIntSubmodule
    { carrier := {z | Φ α r z q = q}
      zero_mem' := Φ_zero hU q
      add_mem' := fun {a b} ha hb => by
        have ha' : Φ α r a q = q := ha
        have hb' : Φ α r b q = q := hb
        change Φ α r (a + b) q = q
        rw [Φ_add hU, hb', ha']
      neg_mem' := fun {a} ha => by
        have ha' : Φ α r a q = q := ha
        change Φ α r (-a) q = q
        conv_lhs => rw [← ha', ← Φ_add hU, neg_add_cancel, Φ_zero hU] }

omit hU in
lemma mem_lattice {hU : Unif α r} {q : S₀} {z : ℂ} : z ∈ lattice hU q ↔ Φ α r z q = q := Iff.rfl

lemma Φ_eq_iff (q : S₀) (z w : ℂ) : Φ α r z q = Φ α r w q ↔ w - z ∈ lattice hU q := by
  rw [mem_lattice, sub_eq_neg_add, Φ_add hU]
  constructor
  · intro h; rw [← h, ← Φ_add hU, neg_add_cancel, Φ_zero hU]
  · intro h
    have h1 := congrArg (Φ α r z) h
    rw [← Φ_add hU, add_neg_cancel, Φ_zero hU] at h1
    exact h1.symm

instance discrete_lattice (q : S₀) : DiscreteTopology (lattice hU q) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have h1 : IsOpen ((↑) ⁻¹' ball (0 : ℂ) r : Set (lattice hU q)) :=
    isOpen_ball.preimage continuous_subtypeVal
  convert h1
  ext z
  simp only [mem_singleton_iff, mem_preimage]
  constructor
  · rintro rfl; exact mem_ball_self hU.1
  · intro hz
    have h2 : Φ α r (z : ℂ) q = Φ α r 0 q := by rw [Φ_zero hU]; exact mem_lattice.1 z.2
    exact Subtype.ext (Φ_injOn hU q 0 hz (mem_ball_self hU.1) h2)

/-- the surface is the image of a disc -/
lemma exists_disc (q : S₀) : ∃ R : ℝ, 0 < R ∧ ∀ x, ∃ w, ‖w‖ < R ∧ Φ α r w q = x := by
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover
    (fun n : ℕ => (fun w => Φ α r w q) '' ball 0 n) (fun n => isOpenMap_Φ hU q _ isOpen_ball)
    (fun x _ => by
      obtain ⟨w, rfl⟩ := surj hU q x
      obtain ⟨n, hn⟩ := exists_nat_gt ‖w‖
      exact mem_iUnion.2 ⟨n, w, mem_ball_zero_iff.2 hn, rfl⟩)
    (Monotone.directed_le fun a b h => image_mono (ball_subset_ball (by exact_mod_cast h)))
  refine ⟨n + 1, by positivity, fun x => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hn (mem_univ x)
  exact ⟨w, (mem_ball_zero_iff.1 hw).trans (lt_add_one _), rfl⟩

instance isZLattice (q : S₀) : IsZLattice ℝ (lattice hU q) := by
  refine ⟨by_contra fun hne => ?_⟩
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨R, hR, hd⟩ := exists_disc hU q
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext h)
  let F : ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
  have hF : ∀ z, f z = F z := fun z => rfl
  set z : ℂ := ((‖F‖ * R + 1) / f v) • v with hz
  have hfz : f z = ‖F‖ * R + 1 := by
    rw [hz, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  obtain ⟨w, hw, h⟩ := hd (Φ α r z q)
  have h1 := hle (Submodule.subset_span ((Φ_eq_iff hU q w z).1 h))
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h1
  have h2 := F.le_opNorm w
  have h3 : ‖F‖ * ‖w‖ ≤ ‖F‖ * R := mul_le_mul_of_nonneg_left hw.le (norm_nonneg _)
  have h4 := le_abs_self (F w)
  rw [Real.norm_eq_abs] at h2
  rw [hfz, hF] at h1
  linarith

/-! ### Lines and the form -/

/-- the image of a line is a geodesic -/
lemma geo_Φ (q : S₀) (z v : ℂ) (t : ℝ) : GeoAt α (fun s : ℝ => Φ α r (z + s * v) q) v t := by
  obtain ⟨e, he, hp, hb, h⟩ := Φ_near hU q (z + t * v)
  refine geo_of_line he hp ?_
  have h1 : ContinuousAt (fun s : ℝ => z + s * v) t := by fun_prop
  filter_upwards [h1.eventually (ball_mem_nhds _ hU.1)] with s hs
  have h2 : e (Φ α r (z + t * v) q) + ((z + s * v) - (z + t * v)) ∈ e.target := hb (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; exact mem_ball_iff_norm.1 hs)
  rw [h _ hs]
  refine ⟨e.map_target h2, ?_⟩
  rw [e.right_inv h2]; push_cast; ring

/-- the quotient map carries the form to `dz` -/
lemma cov_Φ (q : S₀) (z : ℂ) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => Φ α r w q) z ∧ ∀ v : ℂ,
      α.complexCovector (Φ α r z q)
        ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => Φ α r w q) z) v) = v := by
  obtain ⟨e, he, hp, hb, h⟩ := Φ_near hU q z
  have h0 : (fun w => Φ α r w q) =ᶠ[𝓝 z] fun w => e.symm (e (Φ α r z q) + (w - z)) := by
    filter_upwards [ball_mem_nhds z hU.1] with w hw using h w hw
  have hd : HasFDerivAt (fun w : ℂ => e (Φ α r z q) + (w - z)) (ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).sub_const z).const_add _
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => Φ α r w q) z := by
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ h0
    refine MDifferentiableAt.comp z (I' := 𝓘(ℝ, ℂ)) (g := e.symm) (he.symm _ ?_)
      hd.differentiableAt.mdifferentiableAt
    rw [sub_self, add_zero]; exact e.map_source hp
  refine ⟨h1, fun v => ?_⟩
  obtain ⟨L, hL, hLv⟩ := he.prim _ hp
  let L' : ℂ →L[ℝ] ℂ := L
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => Φ α r w q) z
  have h2 : HasFDerivAt (e ∘ fun w => Φ α r w q) (L'.comp D) z :=
    (HasMFDerivAt.comp z hL h1.hasMFDerivAt).hasFDerivAt
  have h3 : (e ∘ fun w => Φ α r w q) =ᶠ[𝓝 z] fun w => e (Φ α r z q) + (w - z) := by
    filter_upwards [ball_mem_nhds z hU.1] with w hw
    rw [comp_apply, h w hw, e.right_inv (hb (by
      rw [mem_ball_iff_norm, add_sub_cancel_left]; exact mem_ball_iff_norm.1 hw))]
  have h4 := h2.unique (hd.congr_of_eventuallyEq h3)
  have h5 := congrArg (fun M : ℂ →L[ℝ] ℂ => M v) h4
  exact (hLv (D v)).symm.trans h5

/-! ### The area -/

/-- (D) the quotient map, to the Riemann surface of `α` -/
noncomputable def Pc (_hU : Unif α r) (q : S₀) (z : ℂ) : Cx α := toC α (Φ α r z q)

omit hU in
lemma continuous_Pc (hU : Unif α r) (q : S₀) : Continuous (Pc hU q) := continuous_Φ hU q

omit hU in
/-- the derivative of the quotient map in a chart -/
lemma det_Pc (hU : Unif α r) (q : S₀) {c : OpenPartialHomeomorph (Cx α) ℂ} (hc : c ∈ atlas ℂ (Cx α))
    {u : ℂ} (hu : Pc hU q u ∈ c.source) : ∃ D : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun u => c (Pc hU q u)) D u ∧
        |D.det| * ‖(om α).coeff c (c (Pc hU q u))‖ ^ 2 = 1 := by
  obtain ⟨h1, h2⟩ := cov_Φ hU q u
  have h3 := ((contMDiffAt_Z hc hu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h4 := HasMFDerivAt.comp u h3 h1.hasMFDerivAt
  let D : ℂ →L[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z α c) (Φ α r u q)).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => Φ α r w q) u)
  refine ⟨D, h4.hasFDerivAt, ?_⟩
  set b : ℂ := (om α).coeff c (c (Pc hU q u)) with hb
  have key : ∀ v : ℂ, b * D v = v := fun v => by
    refine Eq.trans ?_ (h2 v)
    exact (cov_coeff hc hu _).symm
  have e3 : ((ContinuousLinearMap.toSpanSingleton ℂ b).restrictScalars ℝ : ℂ →L[ℝ] ℂ).comp D =
      ContinuousLinearMap.id ℝ ℂ :=
    ContinuousLinearMap.ext fun v => by
      have := key v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ContinuousLinearMap.id_apply]
      rw [mul_comm, this]
  have e4 := congrArg ContinuousLinearMap.det e3
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp] at e4
  have e5 := det_mul_complex b
  simp only [ContinuousLinearMap.det] at e5
  rw [e5] at e4
  have h5 := congrArg abs e4
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖b‖)] at h5
  rw [mul_comm]
  refine h5.trans ?_
  simp

omit hU in
/-- the area of a small piece -/
lemma area_piece (hU : Unif α r) (q : S₀) (z : ℂ) : ∃ O, IsOpen O ∧ z ∈ O ∧
    ∀ D ⊆ O, MeasurableSet D → MeasurableSet (Pc hU q '' D) ∧
      energyMeas (S₀ := S₀) α α.ω (Pc hU q '' D) = volume D := by
  classical
  let ν : Measure (Cx α) := energyMeas (S₀ := S₀) α α.ω
  have hν : IsEnergy (om α) ν := energyMeas_spec α α.ω
  set c := chartAt ℂ (Pc hU q z)
  have hc : c ∈ atlas ℂ (Cx α) := chart_mem_atlas ℂ _
  have hP := continuous_Pc hU q
  refine ⟨ball z r ∩ Pc hU q ⁻¹' c.source, isOpen_ball.inter (c.open_source.preimage hP),
    ⟨mem_ball_self hU.1, mem_chart_source ℂ _⟩, fun D hD hDm => ?_⟩
  have hi : InjOn (Pc hU q) D := (Φ_injOn hU q z).mono fun u hu => (hD hu).1
  have hm : MeasurableSet (Pc hU q '' D) := hDm.image_of_continuousOn_injOn hP.continuousOn hi
  refine ⟨hm, ?_⟩
  have hs : Pc hU q '' D ⊆ c.source := by rintro _ ⟨u, hu, rfl⟩; exact (hD hu).2
  refine (hν c (IsManifold.subset_maximalAtlas hc) _ hs hm).trans ?_
  have h1 : c '' (Pc hU q '' D) = (fun u => c (Pc hU q u)) '' D := image_image _ _ _
  rw [h1]
  have h2 : InjOn (fun u => c (Pc hU q u)) D := fun u hu v hv h =>
    hi hu hv (c.injOn (hD hu).2 (hD hv).2 h)
  have h3 : ∀ u ∈ D, ∃ G : ℂ →L[ℝ] ℂ, HasFDerivAt (fun u => c (Pc hU q u)) G u ∧
      |G.det| * ‖(om α).coeff c (c (Pc hU q u))‖ ^ 2 = 1 := fun u hu => det_Pc hU q hc (hD hu).2
  let G' : ℂ → ℂ →L[ℝ] ℂ := fun u => if hu : u ∈ D then (h3 u hu).choose else 0
  have h4 : ∀ u ∈ D, HasFDerivAt (fun u => c (Pc hU q u)) (G' u) u ∧
      |(G' u).det| * ‖(om α).coeff c (c (Pc hU q u))‖ ^ 2 = 1 := fun u hu => by
    simp only [G', dite_eq_left hu]; exact (h3 u hu).choose_spec
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hDm
    (fun u hu => (h4 u hu).1.hasFDerivWithinAt) h2, ← setLIntegral_one]
  refine setLIntegral_congr_fun hDm fun u hu => ?_
  have e := congrArg ENNReal.ofReal (h4 u hu).2
  rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_one] at e
  exact e

omit hU in
/-- **the flat area is the area of a fundamental set** -/
theorem flatArea_eq_volume (hU : Unif α r) (q : S₀) {F : Set ℂ} (hF : MeasurableSet F)
    (hi : InjOn (fun z => Φ α r z q) F) (hs : (fun z => Φ α r z q) '' F = univ) :
    flatArea α = volume F := by
  choose O hO hz h using area_piece hU q
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.countable_cover_nhds fun z => (hO z).mem_nhds (hz z)
  have hne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h] at hTu
    simp only [mem_empty_iff_false, iUnion_false, iUnion_empty] at hTu
    exact empty_ne_univ hTu
  obtain ⟨f, rfl⟩ := hT.exists_eq_range hne
  let U : ℕ → Set ℂ := fun n => O (f n)
  have hUu : ⋃ n, U n = univ := by rw [← hTu, biUnion_range]
  let D : ℕ → Set ℂ := fun n => F ∩ disjointed U n
  have hDU : ∀ n, D n ⊆ U n := fun n => inter_subset_right.trans (disjointed_subset _ n)
  have hDF : ∀ n, D n ⊆ F := fun n => inter_subset_left
  have hDm : ∀ n, MeasurableSet (D n) := fun n =>
    hF.inter (MeasurableSet.disjointed (fun n => (hO (f n)).measurableSet) n)
  have hDd : Pairwise (Function.onFun Disjoint D) := fun a b hab =>
    ((disjoint_disjointed U) hab).mono inter_subset_right inter_subset_right
  have hDu : ⋃ n, D n = F := by
    rw [← inter_iUnion, iUnion_disjointed, hUu, inter_univ]
  let ν : Measure (Cx α) := energyMeas (S₀ := S₀) α α.ω
  have hEd : Pairwise (Function.onFun Disjoint fun n => Pc hU q '' D n) := fun a b hab => by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    have h1 : w = z := hi (hDF b hw) (hDF a hz) hzw
    exact disjoint_left.1 (hDd hab) hz (h1 ▸ hw)
  have hEu : ⋃ n, Pc hU q '' D n = univ := by rw [← image_iUnion, hDu]; exact hs
  change ν univ = _
  rw [← hEu, measure_iUnion hEd fun n => (h _ _ (hDU n) (hDm n)).1, ← hDu, measure_iUnion hDd hDm]
  exact tsum_congr fun n => (h _ _ (hDU n) (hDm n)).2

end Flow

/-! ### The torus -/

lemma volume_square : volume (ZSpan.fundamentalDomain Complex.basisOneI) = 1 := by
  rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped Complex.basisOneI volume)]
  have := Complex.orthonormalBasisOneI.volume_parallelepiped
  rwa [← Complex.toBasis_orthonormalBasisOneI, OrthonormalBasis.coe_toBasis]

lemma det_basis (B : Module.Basis (Fin 2) ℝ ℂ) :
    Complex.basisOneI.det B = (B 0).re * (B 1).im - (B 1).re * (B 0).im := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, Complex.coe_basisOneI_repr]

section Torus

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **a translation surface of area one with one marked point, of order zero, is the torus of a
lattice of covolume one, marked at the origin** (tex 277–278) -/
theorem exists_isTorus (α : TranslationStructure S₀ p₀ κ) (hκ : ∀ i, κ i = 0) {q : S₀}
    (hq : range p₀ = {q}) (hA : flatArea α = 1) :
    ∃ (g : SL(2, ℝ)) (P : ℂ → S₀), P 0 = q ∧ IsTorus α (col g 0) (col g 1) P := by
  obtain ⟨r, hU⟩ := exists_unif (α := unmark α hκ) fun x ⟨i, _⟩ => i.elim0
  have hA' : flatArea (unmark α hκ) = 1 := hA
  have hrk : Module.finrank ℤ (lattice hU q) = 2 :=
    (ZLattice.rank ℝ (lattice hU q)).trans Complex.finrank_real_complex
  have := ZLattice.module_finite ℝ (lattice hU q)
  let b : Module.Basis (Fin 2) ℤ (lattice hU q) := Module.finBasisOfFinrankEq ℤ _ hrk
  let B : Module.Basis (Fin 2) ℝ ℂ := b.ofZLatticeBasis ℝ (lattice hU q)
  have hBs : Submodule.span ℤ (range B) = lattice hU q := b.ofZLatticeBasis_span ℝ (lattice hU q)
  -- the area
  have h1 : flatArea (unmark α hκ) = volume (ZSpan.fundamentalDomain B) := by
    refine flatArea_eq_volume hU q (ZSpan.fundamentalDomain_measurableSet B)
      (fun z hz w hw h => ?_) (eq_univ_of_forall fun x => ?_)
    · have h2 := (Φ_eq_iff hU q z w).1 h
      rw [← hBs, sub_eq_neg_add] at h2
      have h3 := (ZSpan.fract_eq_fract B z w).2 h2
      rwa [ZSpan.fract_eq_self.2 hz, ZSpan.fract_eq_self.2 hw] at h3
    · obtain ⟨w, rfl⟩ := surj hU q x
      refine ⟨ZSpan.fract B w, ZSpan.fract_mem_fundamentalDomain B w, ?_⟩
      refine (Φ_eq_iff hU q _ _).2 ?_
      rw [ZSpan.fract_apply, sub_sub_cancel, ← hBs]
      exact (ZSpan.floor B w).2
  rw [hA', ZSpan.measure_fundamentalDomain B volume Complex.basisOneI, volume_square, mul_one,
    det_basis, eq_comm, ENNReal.ofReal_eq_one] at h1
  -- a basis with the right orientation
  obtain ⟨u, v, huv, hm⟩ : ∃ u v : ℂ, u.re * v.im - v.re * u.im = 1 ∧ ∀ z : ℂ,
      z ∈ lattice hU q ↔ ∃ r : ℤ × ℤ, z = r.1 * u + r.2 * v := by
    have h2 : ∀ z : ℂ, z ∈ lattice hU q ↔ ∃ c : Fin 2 → ℤ, (c 0 : ℂ) * B 0 + c 1 * B 1 = z :=
      fun z => by
      rw [← hBs, Submodule.mem_span_range_iff_exists_fun]
      simp only [Fin.sum_univ_two, zsmul_eq_mul]
    rcases eq_or_eq_neg_of_abs_eq h1 with h3 | h3
    · refine ⟨B 0, B 1, h3, fun z => (h2 z).trans ⟨?_, ?_⟩⟩
      · rintro ⟨c, rfl⟩; exact ⟨(c 0, c 1), rfl⟩
      · rintro ⟨r, rfl⟩; exact ⟨![r.1, r.2], by simp⟩
    · refine ⟨B 1, B 0, by linarith, fun z => (h2 z).trans ⟨?_, ?_⟩⟩
      · rintro ⟨c, rfl⟩; exact ⟨(c 1, c 0), add_comm _ _⟩
      · rintro ⟨r, rfl⟩; exact ⟨![r.2, r.1], by simp [add_comm]⟩
  let g : SL(2, ℝ) := ⟨!![u.re, v.re; u.im, v.im], by rw [Matrix.det_fin_two_of]; exact huv⟩
  have hu : toC (col g 0) = u := by rw [toC_apply]; exact Complex.ext rfl rfl
  have hv : toC (col g 1) = v := by rw [toC_apply]; exact Complex.ext rfl rfl
  refine ⟨g, fun z => Φ (unmark α hκ) r z q, Φ_zero hU q, ?_⟩
  exact
    { det := by rw [planarBasisDet_col]; exact one_ne_zero
      cont := continuous_Φ hU q
      surj := surj hU q
      fiber := fun z w => by
        rw [Φ_eq_iff hU q, hm]
        refine exists_congr fun r => ?_
        rw [lat_eq, hu, hv, sub_eq_iff_eq_add']
      marked := by rw [hq, Φ_zero hU q]
      mdiff := fun z v t => (geo_Φ hU q z v t).diff
      vel := fun z v t => (geo_Φ hU q z v t).vel }

end Torus

end Sat19
end RationalBilliards
