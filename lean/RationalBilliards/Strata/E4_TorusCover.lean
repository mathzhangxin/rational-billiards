/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.E1_PeriodsAdditive
import RationalBilliards.Strata.C10_OneVertexSurfaces
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Every surface, 4: the cover of the torus

`a` is a structure whose relative periods are Gaussian integers (`Gauss a`).

* `q : ℂ → T` is the quotient map to the torus `ℂ/ℤ[i]`;
* **`exists_tor`**: `x ↦ q (∫ ω)`, the integral from a marked point, is a well defined map `F` to
  the torus, which vanishes at the marked points and is `q ∘ g` up to a constant for every local
  primitive `g`;
* `TorMap.cov`: `F` is a covering map off `0`; `TorMap.finite_V`: finitely many points lie over `0`;
* `TorMap.exists_lift`, `TorMap.lift_unique`: the open square `Dm` with the vertices
  `(1 ± 1)/2 + i/2`, … (it contains the closed unit square without its corners and no point of
  `ℤ[i]`) lifts to `S₀` through every point.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat20

open Sec13 Sat12Com Sat13 Sat19

set_option linter.unusedSectionVars false

/-! ### The torus -/

/-- (D) the torus `ℂ/ℤ[i]` -/
abbrev T : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- (D) the quotient map -/
def q : ℂ →+ T where
  toFun z := (z.re, z.im)
  map_zero' := by simp
  map_add' z w := by simp

lemma q_eq_zero {z : ℂ} : q z = 0 ↔ ∃ m n : ℤ, z = m + n * Complex.I := by
  have h1 : q z = 0 ↔ ((z.re : AddCircle (1 : ℝ)) = 0 ∧ (z.im : AddCircle (1 : ℝ)) = 0) := by
    change ((z.re : AddCircle (1 : ℝ)), (z.im : AddCircle (1 : ℝ))) = (0, 0) ↔ _
    exact Prod.mk_inj
  rw [h1, AddCircle.coe_eq_zero_iff, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    refine ⟨m, n, Complex.ext ?_ ?_⟩
    · simpa using hm.symm
    · simpa using hn.symm
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp⟩, n, by simp⟩

lemma q_eq {z w : ℂ} : q z = q w ↔ ∃ m n : ℤ, z = w + m + n * Complex.I := by
  rw [← sub_eq_zero, ← map_sub, q_eq_zero]
  exact exists_congr fun m => exists_congr fun n => by
    constructor <;> intro h <;> linear_combination h

lemma q_int (z : ℂ) (m n : ℤ) : q (z + m + n * Complex.I) = q z := q_eq.2 ⟨m, n, rfl⟩

lemma q_small {z : ℂ} (h : q z = 0) (hz : ‖z‖ < 1) : z = 0 := by
  obtain ⟨m, n, rfl⟩ := q_eq_zero.1 h
  have h1 := (Complex.abs_re_le_norm _).trans_lt hz
  have h2 := (Complex.abs_im_le_norm _).trans_lt hz
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at h1 h2
  have h3 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  simp [h3, h4]

lemma continuous_q : Continuous q :=
  ((AddCircle.continuous_mk' 1).comp Complex.continuous_re).prodMk
    ((AddCircle.continuous_mk' 1).comp Complex.continuous_im)

/-- the quotient map is a local homeomorphism -/
lemma exists_q (z : ℂ) : ∃ φ : OpenPartialHomeomorph ℂ T, z ∈ φ.source ∧ ∀ w, φ w = q w := by
  obtain ⟨φ, h1, e1⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) z.re
  obtain ⟨ψ, h2, e2⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) z.im
  refine ⟨Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph.trans (φ.prod ψ), ?_,
    fun w => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, h1, h2⟩
  · change (φ w.re, ψ w.im) = _
    rw [← e1, ← e2]; rfl

/-! ### The map to the torus -/

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) the relative periods are Gaussian integers -/
def Gauss (a : TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ δ, Adm p₀ δ → ∃ x y : ℤ, fP (cv a) δ = x + y * Complex.I

/-- (D) `F` is the integral of the form modulo `ℤ[i]` -/
structure TorMap (a : TranslationStructure S₀ p₀ κ) (F : S₀ → T) : Prop where
  marked : ∀ i, F (p₀ i) = 0
  loc : ∀ x, ∀ g : S₀ → ℂ, (∀ᶠ y in 𝓝 x, HD g (cv a y) y) → ∀ᶠ y in 𝓝 x, F y = F x + q (g y - g x)

/-- **the map to the torus** -/
theorem exists_tor (hm : 0 < m) {a : TranslationStructure S₀ p₀ κ} (hG : Gauss a) :
    ∃ F, TorMap a F := by
  let p : S₀ := p₀ ⟨0, hm⟩
  have hξ := isCl_cv a
  choose γ hγ using fun x => exists_path a p x
  have huni : ∀ x δ, IsC1Path p x δ → q (fP (cv a) δ) = q (fP (cv a) (γ x)) := fun x δ hδ => by
    have hr : IsC1Path x p (γ x ∘ fun t => 1 - t) := rev_path (hγ x)
    obtain ⟨ζ, hζ, hP⟩ := exists_concat_fP hδ hr
    obtain ⟨u, v, h1⟩ := hG ζ ⟨hζ.smooth, ⟨⟨0, hm⟩, hζ.left.symm⟩, ⟨⟨0, hm⟩, hζ.right.symm⟩⟩
    rw [hP _ hξ, fP_rev hξ (hγ x).smooth] at h1
    exact q_eq.2 ⟨u, v, by linear_combination h1⟩
  refine ⟨fun x => q (fP (cv a) (γ x)), fun i => ?_, fun x f hf => ?_⟩
  · obtain ⟨u, v, h1⟩ := hG _ ⟨(hγ (p₀ i)).smooth, ⟨⟨0, hm⟩, (hγ _).left.symm⟩,
      ⟨i, (hγ _).right.symm⟩⟩
    exact q_eq_zero.2 ⟨u, v, h1⟩
  · filter_upwards [exists_short x hf] with y ⟨δ, hδ, hδf⟩
    obtain ⟨ζ, hζ, hP⟩ := exists_concat_fP (hγ x) hδ
    rw [← huni y ζ hζ, hP _ hξ, fP_of_prim hξ hδ.smooth fun t _ => hδf t, hδ.left, hδ.right,
      map_add]

namespace TorMap

variable {a : TranslationStructure S₀ p₀ κ} {F : S₀ → T} (H : TorMap a F)

include H

lemma continuous : Continuous F := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨g, hg, hgd⟩ := isCl_cv a x
  have h1 : ContinuousAt (fun y => F x + q (g y - g x)) x :=
    continuousAt_const.add (continuous_q.continuousAt.comp
      (hg.continuousAt.sub continuousAt_const))
  exact h1.congr (by filter_upwards [H.loc x g hgd] with y hy using hy.symm)

lemma notMem {x : S₀} (h : F x ≠ 0) : x ∉ range p₀ := by
  rintro ⟨i, rfl⟩; exact h (H.marked i)

variable {𝓛 : FlatLoc S₀ (range p₀)} (h𝓛 : IsNatural a 𝓛)

include h𝓛

/-- near a point, in the natural coordinate -/
lemma near (x : S₀) : ∀ᶠ y in 𝓝 x, F y = F x + q (𝓛.c x y ^ (𝓛.k x + 1)) := by
  have h1 : ∀ᶠ y in 𝓝 x, 𝓛.c x y ∈ ball (0 : ℂ) (𝓛.δ x) :=
    ((𝓛.c x).continuousAt (𝓛.mem x)).eventually (isOpen_ball.mem_nhds
      (by rw [𝓛.c_self]; exact mem_ball_self (𝓛.δ_pos x)))
  have h2 : ∀ᶠ y in 𝓝 x, HD (fun y => 𝓛.c x y ^ (𝓛.k x + 1)) (cv a y) y := by
    filter_upwards [h1, (𝓛.c x).open_source.mem_nhds (𝓛.mem x)] with y b1 b2
      using hd_natural h𝓛 x b2 b1
  filter_upwards [H.loc x _ h2] with y hy
  rw [hy, 𝓛.c_self, zero_pow (Nat.succ_ne_zero _), sub_zero]

lemma near_reg {x : S₀} (hx : x ∉ range p₀) : ∀ᶠ y in 𝓝 x, F y = F x + q (𝓛.c x y) := by
  filter_upwards [H.near h𝓛 x] with y hy
  rwa [𝓛.k_zero x hx, zero_add, pow_one] at hy

/-- near a point the value determines the power of the coordinate -/
lemma near_inj (x : S₀) : ∀ᶠ y in 𝓝 x, y ∈ (𝓛.c x).source ∧ ‖𝓛.c x y‖ < 𝓛.δ x ∧
    ∀ ζ : ℂ, ‖ζ‖ < 1 / 2 → F y = F x + q ζ → 𝓛.c x y ^ (𝓛.k x + 1) = ζ := by
  have hc := (𝓛.c x).continuousAt (𝓛.mem x)
  have h1 : ∀ᶠ y in 𝓝 x, ‖𝓛.c x y ^ (𝓛.k x + 1)‖ < 1 / 2 := by
    refine (hc.pow (𝓛.k x + 1)).norm.eventually (gt_mem_nhds ?_)
    change ‖𝓛.c x x ^ (𝓛.k x + 1)‖ < _
    rw [𝓛.c_self, zero_pow (Nat.succ_ne_zero _), norm_zero]; norm_num
  have h2 : ∀ᶠ y in 𝓝 x, ‖𝓛.c x y‖ < 𝓛.δ x := hc.norm.eventually (gt_mem_nhds (by
    change ‖𝓛.c x x‖ < _
    rw [𝓛.c_self, norm_zero]; exact 𝓛.δ_pos x))
  filter_upwards [H.near h𝓛 x, h1, h2, (𝓛.c x).open_source.mem_nhds (𝓛.mem x)] with y b1 b2 b3 b4
  refine ⟨b4, b3, fun ζ hζ h => ?_⟩
  have h3 : q (𝓛.c x y ^ (𝓛.k x + 1) - ζ) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel (b1.symm.trans h)
  exact sub_eq_zero.1 (q_small h3 ((norm_sub_le _ _).trans_lt (by linarith)))

/-- off the points over `0` the map is a local homeomorphism -/
lemma locHomeo : IsLocalHomeomorphOn F (F ⁻¹' {0}ᶜ) := by
  refine IsLocalHomeomorphOn.mk F _ fun x hx => ?_
  have hx' : x ∉ range p₀ := H.notMem hx
  obtain ⟨φ, h0, hφ⟩ := exists_q 0
  let e : OpenPartialHomeomorph S₀ T := ((𝓛.c x).trans φ).trans
    (Homeomorph.addLeft (F x)).toOpenPartialHomeomorph
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.mem_nhds_iff.1 (H.near_reg h𝓛 hx')
  have hxe : x ∈ e.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨⟨𝓛.mem x, ?_⟩, mem_univ _⟩
    rw [mem_preimage, 𝓛.c_self]; exact h0
  refine ⟨e.restrOpen O hOo, by rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨hxe, hxO⟩,
    fun y hy => ?_⟩
  rw [OpenPartialHomeomorph.restrOpen_source] at hy
  change F y = F x + φ (𝓛.c x y)
  rw [hφ]; exact hO hy.2

/-- **a covering map off `0`** -/
theorem cov : IsCoveringMapOn F {0}ᶜ :=
  IsCoveringMapOn.of_isLocalHomeomorphOn H.continuous (H.locHomeo h𝓛)

/-- **finitely many points lie over `0`** -/
theorem finite_V : (F ⁻¹' {0}).Finite := by
  have hc : IsCompact (F ⁻¹' {0}) := (isClosed_singleton.preimage H.continuous).isCompact
  have h1 : ∀ x ∈ F ⁻¹' {0}, ∃ U ∈ 𝓝 x, ∀ y ∈ U, F y = 0 → y = x := fun x hx => by
    refine ⟨_, H.near_inj h𝓛 x, fun y ⟨b1, _, b3⟩ hy => ?_⟩
    have h2 := b3 0 (by simp) (by rw [map_zero, add_zero, hy]; exact (show F x = 0 from hx).symm)
    have h3 : 𝓛.c x y = 𝓛.c x x := by
      rw [𝓛.c_self]; exact pow_eq_zero_iff (Nat.succ_ne_zero _) |>.1 h2
    exact (𝓛.c x).injOn b1 (𝓛.mem x) h3
  choose! U hU hUx using h1
  obtain ⟨t, ht, htc⟩ := hc.elim_nhds_subcover U hU
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (htc hy)
  rw [hUx x (ht x hx) y hyx hy]; exact hx

end TorMap

/-! ### The square and its lifts -/

/-- (D) the open square with vertices at the midpoints of the outer sides -/
def Dm : Set ℂ := {z | |z.re - 1 / 2| + |z.im - 1 / 2| < 1}

lemma isOpen_dm : IsOpen Dm := by
  have h : Continuous fun z : ℂ => |z.re - 1 / 2| + |z.im - 1 / 2| := by fun_prop
  exact isOpen_lt h continuous_const

lemma convex_dm : Convex ℝ Dm := by
  intro z hz w hw s t hs ht hst
  simp only [Dm, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at *
  have h1 : s * z.re + t * w.re - 1 / 2 = s * (z.re - 1 / 2) + t * (w.re - 1 / 2) := by
    linear_combination (1 / 2 : ℝ) * hst
  have h2 : s * z.im + t * w.im - 1 / 2 = s * (z.im - 1 / 2) + t * (w.im - 1 / 2) := by
    linear_combination (1 / 2 : ℝ) * hst
  have h3 := abs_add_le (s * (z.re - 1 / 2)) (t * (w.re - 1 / 2))
  have h4 := abs_add_le (s * (z.im - 1 / 2)) (t * (w.im - 1 / 2))
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] at h3 h4
  rw [h1, h2]
  rcases hs.eq_or_lt with rfl | hs'
  · obtain rfl : t = 1 := by linarith
    linarith
  · have := mul_lt_mul_of_pos_left hz hs'
    have := mul_le_mul_of_nonneg_left hw.le ht
    nlinarith

lemma dm_ne {z : ℂ} (hz : z ∈ Dm) : q z ≠ 0 := fun h => by
  obtain ⟨m, n, rfl⟩ := q_eq_zero.1 h
  simp only [Dm, mem_ofPred_eq, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at hz
  have key : ∀ k : ℤ, 1 / 2 ≤ |(k : ℝ) - 1 / 2| := fun k => by
    rcases le_or_gt k 0 with hk | hk
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_neg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
  linarith [key m, key n]

namespace TorMap

variable {a : TranslationStructure S₀ p₀ κ} {F : S₀ → T} (H : TorMap a F)
  {𝓛 : FlatLoc S₀ (range p₀)} (h𝓛 : IsNatural a 𝓛)

include H h𝓛

/-- **the square lifts through every point** -/
theorem exists_lift {z₀ : ℂ} (hz₀ : z₀ ∈ Dm) {x : S₀} (hx : F x = q z₀) :
    ∃ J : ℂ → S₀, ContinuousOn J Dm ∧ (∀ z ∈ Dm, F (J z) = q z) ∧ J z₀ = x := by
  classical
  have h1 : ContractibleSpace Dm := convex_dm.contractibleSpace ⟨z₀, hz₀⟩
  have h2 : LocallyPathConnectedSpace Dm := isOpen_dm.locallyPathConnectedSpace
  obtain ⟨G, ⟨h3, h4⟩, -⟩ := (H.cov h𝓛).existsUnique_continuousMap_lifts
    (⟨fun z : Dm => q z, continuous_q.comp continuous_subtypeVal⟩ : C(Dm, T)) (a₀ := ⟨z₀, hz₀⟩)
    (e₀ := x) hx fun z => dm_ne z.2
  refine ⟨fun z => if h : z ∈ Dm then G ⟨z, h⟩ else x, ?_, fun z hz => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous.congr fun z => by simp [domRestrict]
  · simp only [hz, ↓reduceDIte]
    exact congrFun h4 ⟨z, hz⟩
  · simp only [hz₀, ↓reduceDIte]
    exact h3

/-- two lifts with the same projection that agree at a point of a connected set agree on it -/
theorem lift_unique {C : Set ℂ} (hC : IsPreconnected C) {J J' : ℂ → S₀} (hJ : ContinuousOn J C)
    (hJ' : ContinuousOn J' C) (h : ∀ z ∈ C, F (J z) = F (J' z)) (h0 : ∀ z ∈ C, F (J z) ≠ 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ C) (h1 : J z₀ = J' z₀) : ∀ z ∈ C, J z = J' z := by
  have hcC : PreconnectedSpace C := Subtype.preconnectedSpace hC
  rw [continuousOn_iff_continuous_domRestrict] at hJ hJ'
  have hcl : IsClopen {z : C | J z = J' z} := by
    refine ⟨isClosed_eq hJ hJ', isOpen_iff_mem_nhds.2 fun z (hz : J z = J' z) => ?_⟩
    obtain ⟨φ, hφ, hφF⟩ := H.locHomeo h𝓛 (J z) (h0 z z.2)
    have e1 := hJ.continuousAt.eventually (φ.open_source.mem_nhds hφ)
    have e2 := hJ'.continuousAt.eventually (φ.open_source.mem_nhds (show J' z ∈ _ from hz ▸ hφ))
    filter_upwards [e1, e2] with w b1 b2
    refine φ.injOn b1 b2 ?_
    rw [← hφF]; exact h w w.2
  have h2 := hcl.eq_univ ⟨⟨z₀, hz₀⟩, h1⟩
  exact fun z hz => (h2 ▸ mem_univ (⟨z, hz⟩ : C) : (⟨z, hz⟩ : C) ∈ {z : C | J z = J' z})

/-- the lifts are flat coordinates -/
lemma sol {J : ℂ → S₀} (hJ : ContinuousOn J Dm) (hF : ∀ z ∈ Dm, F (J z) = q z) {z : ℂ}
    (hz : z ∈ Dm) : Sol 𝓛 J (fun w => w) z := by
  have hc := hJ.continuousAt (isOpen_dm.mem_nhds hz)
  have h0 : J z ∉ range p₀ := H.notMem (by rw [hF z hz]; exact dm_ne hz)
  refine ⟨hc, h0, ?_⟩
  filter_upwards [hc.eventually (H.near_inj h𝓛 (J z)), isOpen_dm.mem_nhds hz,
    ball_mem_nhds z (half_pos one_pos)] with w ⟨_, _, b3⟩ b4 b5
  have h1 := b3 (w - z) (by simpa [dist_eq_norm] using b5) (by
    rw [hF w b4, hF z hz, ← map_add, add_sub_cancel])
  rwa [𝓛.k_zero _ h0, zero_add, pow_one] at h1

end TorMap

end Sat20
end RationalBilliards
