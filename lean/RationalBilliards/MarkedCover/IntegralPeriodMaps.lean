/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AffineStratum
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Integral period maps of a period manifold

Paper, tex 757–764, 985–990, 2184–2187.  `X` is an integral period manifold
(`Dynamics.IsIntegralPeriodManifold`: transitions in `GL_d(ℤ)`, `SL(2, ℝ)` linear in charts near
`1`).  An *integral period map near `x`* is a map which near `x` is `T ∘ e` for a period chart `e`
and `T ∈ GL_d(ℤ)` (`IsPer`): a marking of `H¹(S, Σ; ℤ)` near `x`.

* `IsPer.trans`: two of them differ near `x` by one matrix of `GL_d(ℤ)`.
* `IsPer.near_one`: `f (h y) = h f(y)` for `(h, y)` near `(1, x)`, uniformly in `y`;
* **`IsPer.act`**: `h ∘ f ∘ h⁻¹` is an integral period map near `h x`, for every `h ∈ SL(2, ℝ)`
  ("Paths in the group lift by continuation, and a full rotation by `2π` returns the original
  marking", tex 989–990: the continuation of `f` along any path from `1` to `h` is `h ∘ f ∘ h⁻¹`).
-/

open Set Filter Topology Matrix
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat19Com

open Dynamics

/-- `GL_d(ℤ)` -/
abbrev GZ (d : ℕ) : Type := Matrix.GeneralLinearGroup (Fin d) ℤ

/-- an integral matrix as a linear bijection of `ℝ^d` -/
noncomputable def gl (d : ℕ) : GZ d →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin d → ℝ)).toMonoidHom.comp
    ((Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ℝ)).toMonoidHom.comp
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)))

lemma gl_apply {d : ℕ} (T : GZ d) (v : Fin d → ℝ) :
    gl d T v = (T.map (Int.castRingHom ℝ)).val *ᵥ v := rfl

lemma gl_mul_apply {d : ℕ} (S T : GZ d) (v : Fin d → ℝ) : gl d (S * T) v = gl d S (gl d T v) := by
  rw [map_mul]; rfl

lemma gl_one_apply {d : ℕ} (v : Fin d → ℝ) : gl d 1 v = v := by rw [map_one]; rfl

lemma gl_injective {d : ℕ} {S : GZ d} (h : ∀ v, gl d S v = v) : S = 1 := by
  ext i j
  have h1 := congrFun (h (Pi.single j 1)) i
  rw [gl_apply, mulVec_single_one] at h1
  have h2 : ((S.val i j : ℤ) : ℝ) = (Pi.single j (1 : ℝ) : Fin d → ℝ) i := h1
  rw [Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; rw [Pi.single_eq_same] at h2; rw [ite_eq_left rfl]; exact_mod_cast h2
  · rw [Pi.single_eq_of_ne hij] at h2; rw [ite_eq_right hij]; exact_mod_cast h2

/-- a linear map on pairs of rows -/
def pm {d : ℕ} (L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (z : PeriodSpace d) : PeriodSpace d :=
  (L z.1, L z.2)

/-- `SL(2, ℝ)` on pairs of rows -/
noncomputable def sl {d : ℕ} (h : SL(2, ℝ)) (z : PeriodSpace d) : PeriodSpace d :=
  prodMatTwoRealAct (Fin d → ℝ) h.val z

section Lin

variable {d : ℕ}

lemma pm_one (z : PeriodSpace d) : pm (gl d 1) z = z :=
  Prod.ext (gl_one_apply _) (gl_one_apply _)

lemma pm_mul (S T : GZ d) (z : PeriodSpace d) : pm (gl d (S * T)) z = pm (gl d S) (pm (gl d T) z) :=
  Prod.ext (gl_mul_apply _ _ _) (gl_mul_apply _ _ _)

lemma sl_one (z : PeriodSpace d) : sl 1 z = z := by
  rw [sl, Matrix.SpecialLinearGroup.coe_one, prodMatTwoRealAct_one, LinearMap.id_apply]

lemma sl_mul (h k : SL(2, ℝ)) (z : PeriodSpace d) : sl (h * k) z = sl h (sl k z) := by
  rw [sl, Matrix.SpecialLinearGroup.coe_mul, prodMatTwoRealAct_mul]; rfl

lemma sl_inv_smul (h : SL(2, ℝ)) (z : PeriodSpace d) : sl h⁻¹ (sl h z) = z := by
  rw [← sl_mul, inv_mul_cancel, sl_one]

lemma sl_smul_inv (h : SL(2, ℝ)) (z : PeriodSpace d) : sl h (sl h⁻¹ z) = z := by
  rw [← sl_mul, mul_inv_cancel, sl_one]

lemma pm_sl (L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (h : SL(2, ℝ)) (z : PeriodSpace d) :
    pm L (sl h z) = sl h (pm L z) := by
  simp only [pm, sl, prodMatTwoRealAct_apply, map_add, map_smul]

/-- a linear bijection as a homeomorphism of the pairs of rows -/
noncomputable def pmH (L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : PeriodSpace d ≃ₜ PeriodSpace d :=
  L.toContinuousLinearEquiv.toHomeomorph.prodCongr L.toContinuousLinearEquiv.toHomeomorph

lemma pm_injective (L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : Function.Injective (pm L) :=
  (pmH L).injective

/-- a linear map which fixes the pairs near a pair is the identity -/
lemma eq_id_of_near {L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)} {z : PeriodSpace d}
    (h : ∀ᶠ w in 𝓝 z, pm L w = w) (v : Fin d → ℝ) : L v = v := by
  have hc : Tendsto (fun t : ℝ => (z.1 + t • v, z.2)) (𝓝 0) (𝓝 z) := by
    have : Continuous fun t : ℝ => (z.1 + t • v, z.2) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨t, ht, ht0⟩ := (((hc.eventually h).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have h1 : L (z.1 + t • v) = z.1 + t • v := congrArg Prod.fst ht
  have h2 : L z.1 = z.1 := congrArg Prod.fst h.self_of_nhds
  rw [map_add, h2, map_smul] at h1
  exact smul_right_injective _ ht0 (add_left_cancel h1)

end Lin

/-! ### A contraction of `SL(2, ℝ)` near `1` -/

/-- the path from `1` to `h` in `SL(2, ℝ)`, for `h` near `1` (junk elsewhere) -/
noncomputable def retr (τ : ℝ) (h : SL(2, ℝ)) : SL(2, ℝ) :=
  if hd : 1 + τ * (h.val 0 0 - 1) ≠ 0 then
    ⟨!![1 + τ * (h.val 0 0 - 1), τ * h.val 0 1; τ * h.val 1 0,
      (1 + τ * h.val 0 1 * (τ * h.val 1 0)) / (1 + τ * (h.val 0 0 - 1))], by
        rw [Matrix.det_fin_two_of]; field_simp; ring⟩ else 1

lemma retr_val {τ : ℝ} {h : SL(2, ℝ)} (hh : 1 + τ * (h.val 0 0 - 1) ≠ 0) :
    (retr τ h).val = !![1 + τ * (h.val 0 0 - 1), τ * h.val 0 1; τ * h.val 1 0,
      (1 + τ * h.val 0 1 * (τ * h.val 1 0)) / (1 + τ * (h.val 0 0 - 1))] :=
  congrArg (fun k : SL(2, ℝ) => k.val) (dite_eq_left hh)

lemma retr_zero (h : SL(2, ℝ)) : retr 0 h = 1 := by
  refine Subtype.ext ((retr_val (by simp)).trans ?_)
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma retr_one' {h : SL(2, ℝ)} (h0 : h.val 0 0 ≠ 0) : retr 1 h = h := by
  have hd := h.2
  rw [Matrix.det_fin_two] at hd
  have hd' : h.val 0 0 * h.val 1 1 = 1 + h.val 0 1 * h.val 1 0 := by linarith
  refine Subtype.ext ((retr_val (by simpa using h0)).trans ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  rw [← hd']; field_simp

lemma retr_id (τ : ℝ) : retr τ 1 = 1 := by
  refine Subtype.ext ((retr_val (by simp)).trans ?_)
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma continuousAt_retr (τ : ℝ) {h : SL(2, ℝ)} (hh : 1 + τ * (h.val 0 0 - 1) ≠ 0) :
    ContinuousAt (fun q : ℝ × SL(2, ℝ) => retr q.1 q.2) (τ, h) := by
  have hE : ∀ i j, Continuous fun q : ℝ × SL(2, ℝ) => q.2.val i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp
      (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.comp continuous_snd))
  have hD : Continuous fun q : ℝ × SL(2, ℝ) => 1 + q.1 * (q.2.val 0 0 - 1) :=
    continuous_const.add (continuous_fst.mul ((hE 0 0).sub continuous_const))
  have h1 : ContinuousAt (fun q : ℝ × SL(2, ℝ) => !![1 + q.1 * (q.2.val 0 0 - 1), q.1 * q.2.val 0 1;
      q.1 * q.2.val 1 0, (1 + q.1 * q.2.val 0 1 * (q.1 * q.2.val 1 0)) /
        (1 + q.1 * (q.2.val 0 0 - 1))]) (τ, h) := by
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    have h01 := (continuous_fst.mul (hE 0 1)).continuousAt (x := (τ, h))
    have h10 := (continuous_fst.mul (hE 1 0)).continuousAt (x := (τ, h))
    fin_cases i <;> fin_cases j
    · exact hD.continuousAt
    · exact h01
    · exact h10
    · exact (continuousAt_const.add (h01.mul h10)).div hD.continuousAt hh
  refine Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuousAt_iff.2 (h1.congr ?_)
  filter_upwards [hD.continuousAt.eventually_ne hh] with q hq
  exact (retr_val hq).symm

/-- **every neighbourhood of `1` contains the paths `retr` to the points near `1`** -/
lemma retr_mem {O : Set SL(2, ℝ)} (hO : O ∈ 𝓝 1) :
    ∀ᶠ h in 𝓝 (1 : SL(2, ℝ)), ∀ τ ∈ Icc (0 : ℝ) 1, retr τ h ∈ O := by
  have h1 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ᶠ q : SL(2, ℝ) × ℝ in 𝓝 (1, τ), retr q.2 q.1 ∈ O := by
    intro τ _
    rw [nhds_prod_eq]
    have h2 : ContinuousAt (fun q : ℝ × SL(2, ℝ) => retr q.1 q.2) (τ, 1) :=
      continuousAt_retr τ (by simp)
    have h3 := h2.tendsto
    rw [retr_id, nhds_prod_eq] at h3
    exact Filter.tendsto_prod_swap.eventually (h3.eventually hO)
  exact isCompact_Icc.eventually_forall_of_forall_eventually h1

/-- `SL(2, ℝ)` is connected (generated by the one-parameter groups of transvections; the argument
is PaperLib's, whose module is not compiled here) -/
theorem connectedSpace_sl2 : ConnectedSpace SL(2, ℝ) := by
  let J : Subgroup SL(2, ℝ) :=
    { carrier := {k | Joined 1 k}
      one_mem' := Joined.refl 1
      mul_mem' := fun {a b} ha hb => by simpa using Joined.mul ha hb
      inv_mem' := fun {a} ha => by simpa using Joined.inv ha }
  have hJ : J = ⊤ := by
    rw [eq_top_iff, ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field,
      Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨⟨fun s ↦ Matrix.SpecialLinearGroup.transvection t.hij ((s : ℝ) * t.c),
      Continuous.subtype_mk (continuous_const.add (by
        have : (fun s : unitInterval => Matrix.single t.i t.j ((s : ℝ) * t.c)) =
            fun s : unitInterval => (s : ℝ) • Matrix.single t.i t.j t.c := by
          funext s; rw [Matrix.smul_single, smul_eq_mul]
        have h2 : Continuous (fun s : unitInterval => Matrix.single t.i t.j ((s : ℝ) * t.c)) := by
          rw [this]; exact continuous_subtypeVal.smul continuous_const
        exact h2)) _⟩, by ext a b; simp,
      by ext a b; simp [Matrix.SpecialLinearGroup.transvection_coe,
        Matrix.TransvectionStruct.toSpecialLinearGroup]⟩⟩
  have : PathConnectedSpace SL(2, ℝ) := PathConnectedSpace.mk ⟨1⟩ fun g₁ g₂ ↦
    Joined.trans (show g₁ ∈ J from hJ ▸ Subgroup.mem_top g₁).symm
      (show g₂ ∈ J from hJ ▸ Subgroup.mem_top g₂)
  infer_instance

/-! ### Integral period maps -/

section Per

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X]

/-- **an integral period map near `x`**: near `x` it is `T ∘ e` for a period chart `e` at `x` and
`T ∈ GL_d(ℤ)` -/
def IsPer (f : X → PeriodSpace d) (x : X) : Prop :=
  ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧ ∃ T : GZ d, f =ᶠ[𝓝 x] fun y => pm (gl d T) (e y)

lemma IsPer.congr {f f' : X → PeriodSpace d} {x : X} (h : IsPer f x) (hf : f' =ᶠ[𝓝 x] f) :
    IsPer f' x := by
  obtain ⟨e, he, hx, T, hT⟩ := h
  exact ⟨e, he, hx, T, hf.trans hT⟩

lemma isPer_chart {e : OpenPartialHomeomorph X (PeriodSpace d)}
    (he : e ∈ atlas (PeriodSpace d) X) {x : X} (hx : x ∈ e.source) : IsPer e x :=
  ⟨e, he, hx, 1, Eventually.of_forall fun y => (pm_one (e y)).symm⟩

lemma IsPer.eventually {f : X → PeriodSpace d} {x : X} (h : IsPer f x) :
    ∀ᶠ y in 𝓝 x, IsPer f y := by
  obtain ⟨e, he, hx, T, hT⟩ := h
  filter_upwards [e.open_source.mem_nhds hx, hT.eventually_nhds] with y h1 h2
    using ⟨e, he, h1, T, h2⟩

lemma IsPer.smulZ {f : X → PeriodSpace d} {x : X} (h : IsPer f x) (S : GZ d) :
    IsPer (fun y => pm (gl d S) (f y)) x := by
  obtain ⟨e, he, hx, T, hT⟩ := h
  refine ⟨e, he, hx, S * T, ?_⟩
  filter_upwards [hT] with y hy
  rw [hy, pm_mul]

/-- a period map is a local homeomorphism: images of neighbourhoods -/
lemma IsPer.map_nhds {f : X → PeriodSpace d} {x : X} (h : IsPer f x) :
    Filter.map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, he, hx, T, hT⟩ := h
  rw [Filter.map_congr hT, hT.self_of_nhds]
  have h1 : (fun y => pm (gl d T) (e y)) = pmH (gl d T) ∘ e := rfl
  rw [h1, ← Filter.map_map, e.map_nhds_eq hx, (pmH (gl d T)).map_nhds_eq]
  rfl

lemma IsPer.continuousAt {f : X → PeriodSpace d} {x : X} (h : IsPer f x) : ContinuousAt f x :=
  h.map_nhds.le

/-- a period map is a local homeomorphism: injectivity -/
lemma IsPer.injOn {f : X → PeriodSpace d} {x : X} (h : IsPer f x) :
    ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨e, he, hx, T, hT⟩ := h
  refine ⟨_, inter_mem (e.open_source.mem_nhds hx) hT, ?_⟩
  rintro y ⟨h1, h2⟩ z ⟨h3, h4⟩ hyz
  have h2' : f y = pm (gl d T) (e y) := h2
  have h4' : f z = pm (gl d T) (e z) := h4
  rw [h2', h4'] at hyz
  exact e.injOn h1 h3 (pm_injective _ hyz)

/-- **the matrix between two period maps is unique** -/
lemma IsPer.eq_one {f : X → PeriodSpace d} {x : X} (h : IsPer f x) {S : GZ d}
    (hS : ∀ᶠ y in 𝓝 x, pm (gl d S) (f y) = f y) : S = 1 := by
  refine gl_injective (eq_id_of_near (z := f x) ?_)
  rw [← h.map_nhds, eventually_map]; exact hS

variable [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- **two integral period maps differ by an integral matrix** -/
lemma IsPer.trans (hP : IsIntegralPeriodManifold d X A) {f f' : X → PeriodSpace d} {x : X}
    (h : IsPer f x) (h' : IsPer f' x) : ∃ S : GZ d, f' =ᶠ[𝓝 x] fun y => pm (gl d S) (f y) := by
  obtain ⟨e, he, hx, T, hT⟩ := h
  obtain ⟨e', he', hx', T', hT'⟩ := h'
  obtain ⟨U, γ, hU, hxU, -, hγ⟩ := hP.integral_transitions e e' he he' x ⟨hx, hx'⟩
  refine ⟨T' * γ * T⁻¹, ?_⟩
  filter_upwards [hT, hT', hU.mem_nhds hxU] with y h1 h2 h3
  have h4 : e' y = pm (gl d γ) (e y) := hγ y h3
  rw [h1, h2, h4, ← pm_mul, ← pm_mul, inv_mul_cancel_right]

/-- an integral period map read in any chart -/
lemma IsPer.chart (hP : IsIntegralPeriodManifold d X A) {f : X → PeriodSpace d} {x : X}
    (h : IsPer f x) {e : OpenPartialHomeomorph X (PeriodSpace d)}
    (he : e ∈ atlas (PeriodSpace d) X) (hx : x ∈ e.source) :
    ∃ T : GZ d, f =ᶠ[𝓝 x] fun y => pm (gl d T) (e y) := (isPer_chart he hx).trans hP h

/-- **uniform linearity near `1`**: `f (h y) = h f(y)` for `(h, y)` near `(1, x)` -/
lemma IsPer.near_one (hP : IsIntegralPeriodManifold d X A) {f : X → PeriodSpace d} {x : X}
    (h : IsPer f x) : ∀ᶠ q : SL(2, ℝ) × X in 𝓝 (1, x), f (q.1 • q.2) = sl q.1 (f q.2) := by
  have hc : ContinuousSMul SL(2, ℝ) X := hP.continuousSMul_sl2
  obtain ⟨e, he, hx, T, hT⟩ := h
  have hcs : Tendsto (fun q : SL(2, ℝ) × X => q.1 • q.2) (𝓝 (1, x)) (𝓝 x) := by
    have := (continuous_smul (M := SL(2, ℝ)) (X := X)).tendsto (1, x)
    simpa only [one_smul] using this
  -- the source of the chart
  have h1 : ∀ᶠ q : SL(2, ℝ) × X in 𝓝 1 ×ˢ 𝓝 x, q.1 • q.2 ∈ e.source := by
    rw [← nhds_prod_eq]; exact hcs.eventually (e.open_source.mem_nhds hx)
  obtain ⟨O, hO, N, hN, hON⟩ := Filter.eventually_prod_iff.1 h1
  have key : ∀ᶠ q : SL(2, ℝ) × X in 𝓝 (1, x), e (q.1 • q.2) = sl q.1 (e q.2) := by
    have h00 : ∀ᶠ k : SL(2, ℝ) in 𝓝 1, k.val 0 0 ≠ 0 := by
      have : Continuous fun k : SL(2, ℝ) => k.val 0 0 :=
        (continuous_apply 0).comp ((continuous_apply 0).comp
            Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous)
      exact this.continuousAt.eventually_ne (by simp)
    have hpos : ∀ᶠ k : SL(2, ℝ) in 𝓝 1, ∀ τ ∈ Icc (0 : ℝ) 1, 1 + τ * (k.val 0 0 - 1) ≠ 0 := by
      have h2 : ∀ᶠ k : SL(2, ℝ) in 𝓝 1, (0 : ℝ) < k.val 0 0 := by
        have : Continuous fun k : SL(2, ℝ) => k.val 0 0 :=
          (continuous_apply 0).comp ((continuous_apply 0).comp
              Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous)
        exact this.continuousAt.eventually (lt_mem_nhds (by simp))
      filter_upwards [h2] with k hk τ hτ
      have h3 : 1 + τ * (k.val 0 0 - 1) = (1 - τ) + τ * k.val 0 0 := by ring
      rw [h3]
      rcases eq_or_lt_of_le hτ.1 with h4 | h4
      · rw [← h4]; norm_num
      · have := mul_pos h4 hk
        have := hτ.2
        exact ne_of_gt (by linarith)
    rw [nhds_prod_eq]
    filter_upwards [((retr_mem hO).and (h00.and hpos)).prod_mk hN] with q hq
    obtain ⟨⟨hq1, hq2, hq3⟩, hq4⟩ := hq
    obtain ⟨k, y⟩ := q
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.1
      isPreconnected_Icc
    let F : Icc (0 : ℝ) 1 → PeriodSpace d := fun τ => sl (retr τ k)⁻¹ (e (retr τ k • y))
    have hF : IsLocallyConstant F := by
      refine (IsLocallyConstant.iff_eventually_eq F).2 fun τ₀ => ?_
      have hs : retr τ₀ k • y ∈ e.source := hON (hq1 τ₀ τ₀.2) hq4
      have h5 := hP.local_sl2_linear e he _ hs
      have h6 : Tendsto (fun τ : Icc (0 : ℝ) 1 => retr τ k * (retr τ₀ k)⁻¹) (𝓝 τ₀) (𝓝 1) := by
        have h7 : ContinuousAt (fun τ : Icc (0 : ℝ) 1 => retr τ k) τ₀ :=
          (continuousAt_retr (τ₀ : ℝ) (hq3 τ₀ τ₀.2)).comp (f := fun τ : Icc (0 : ℝ) 1 =>
            ((τ : ℝ), k)) (by fun_prop)
        have h8 : Tendsto (fun τ : Icc (0 : ℝ) 1 => retr τ k * (retr τ₀ k)⁻¹) (𝓝 τ₀)
            (𝓝 (retr τ₀ k * (retr τ₀ k)⁻¹)) := h7.tendsto.mul tendsto_const_nhds
        rwa [mul_inv_cancel] at h8
      filter_upwards [h6.eventually h5] with τ hτ
      have h8 := hτ.2
      rw [smul_smul, inv_mul_cancel_right] at h8
      simp only [F]
      have h9 : e (retr τ k • y) = sl (retr τ k * (retr τ₀ k)⁻¹) (e (retr τ₀ k • y)) := h8
      rw [h9, ← sl_mul, inv_mul_cancel_left]
    have h10 := hF.apply_eq_of_preconnectedSpace ⟨1, by simp⟩ ⟨0, by simp⟩
    simp only [F, retr_zero, retr_one' hq2, inv_one, one_smul, sl_one] at h10
    show e (k • y) = sl k (e y)
    rw [← h10, sl_smul_inv]
  have hT2 : ∀ᶠ q : SL(2, ℝ) × X in 𝓝 (1, x), f q.2 = pm (gl d T) (e q.2) :=
    (continuous_snd.tendsto (1, x)).eventually hT
  filter_upwards [key, hcs.eventually hT, hT2] with q h1 h2 h3
  rw [h2, h3, h1, pm_sl]

/-- the continuation of `f` along `h`: `h ∘ f ∘ h⁻¹` -/
noncomputable def ac (h : SL(2, ℝ)) (f : X → PeriodSpace d) (z : X) : PeriodSpace d :=
  sl h (f (h⁻¹ • z))

omit [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction {r : ℝ // 0 < r} X] in
lemma ac_one (f : X → PeriodSpace d) : ac 1 f = f := by
  funext z; rw [ac, inv_one, one_smul, sl_one]

omit [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction {r : ℝ // 0 < r} X] in
lemma ac_mul (h k : SL(2, ℝ)) (f : X → PeriodSpace d) : ac (h * k) f = ac h (ac k f) := by
  funext z; rw [ac, ac, ac, _root_.mul_inv_rev, mul_smul, sl_mul]

omit [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction {r : ℝ // 0 < r} X] in
lemma ac_smul (h : SL(2, ℝ)) (f : X → PeriodSpace d) (z : X) : ac h f (h • z) = sl h (f z) := by
  rw [ac, inv_smul_smul]

/-- for `h` near `1` and `y` near `x` the continuation of `f` along `h` is `f` near `h y` -/
lemma IsPer.ac_near_one (hP : IsIntegralPeriodManifold d X A) {f : X → PeriodSpace d} {x : X}
    (h : IsPer f x) : ∀ᶠ q : SL(2, ℝ) × X in 𝓝 (1, x), ac q.1 f =ᶠ[𝓝 (q.1 • q.2)] f := by
  have hc : ContinuousSMul SL(2, ℝ) X := hP.continuousSMul_sl2
  filter_upwards [(h.near_one hP).eventually_nhds] with q hq
  obtain ⟨k, y⟩ := q
  have h1 : Tendsto (fun z : X => (k, k⁻¹ • z)) (𝓝 (k • y)) (𝓝 (k, y)) := by
    have : Continuous fun z : X => (k, k⁻¹ • z) := by fun_prop
    simpa using this.tendsto (k • y)
  filter_upwards [h1.eventually hq] with z hz
  simp only [smul_inv_smul] at hz
  rw [ac, hz]

/-- **the continuation of an integral period map along `h ∈ SL(2, ℝ)` is one** (tex 989–990) -/
theorem IsPer.act (hP : IsIntegralPeriodManifold d X A) {f : X → PeriodSpace d} {x : X}
    (hf : IsPer f x) (h : SL(2, ℝ)) : IsPer (ac h f) (h • x) := by
  have hc : ContinuousSMul SL(2, ℝ) X := hP.continuousSMul_sl2
  have hcon : ConnectedSpace SL(2, ℝ) := connectedSpace_sl2
  let H : Set SL(2, ℝ) := {k | IsPer (ac k f) (k • x)}
  have hop : IsOpen H := by
    rw [isOpen_iff_mem_nhds]
    intro k hk
    have hk' : IsPer (ac k f) (k • x) := hk
    have h1 : Tendsto (fun k' : SL(2, ℝ) => (k' * k⁻¹, k • x)) (𝓝 k) (𝓝 (1, k • x)) := by
      have : Continuous fun k' : SL(2, ℝ) => (k' * k⁻¹, k • x) := by fun_prop
      simpa using this.tendsto k
    have h2 : Tendsto (fun k' : SL(2, ℝ) => k' • x) (𝓝 k) (𝓝 (k • x)) :=
      (continuous_id.smul continuous_const).tendsto k
    filter_upwards [h1.eventually (hk'.ac_near_one hP), h2.eventually hk'.eventually]
      with k' h3 h4
    show IsPer (ac k' f) (k' • x)
    simp only [smul_smul, inv_mul_cancel_right, ← ac_mul] at h3
    exact h4.congr h3
  have hcl : IsClosed H := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro k hk
    let c := chartAt (PeriodSpace d) (k • x)
    have hcx : IsPer c (k • x) := isPer_chart (chart_mem_atlas _ _) (mem_chart_source _ _)
    -- `k = j k'` with `j = k k'⁻¹` near `1` and `k' x` near `k x`
    have h1 : Tendsto (fun k' : SL(2, ℝ) => (k * k'⁻¹, k' • x)) (𝓝 k) (𝓝 (1, k • x)) := by
      have : Continuous fun k' : SL(2, ℝ) => (k * k'⁻¹, k' • x) := by fun_prop
      simpa using this.tendsto k
    have h2 : Tendsto (fun k' : SL(2, ℝ) => k' • x) (𝓝 k) (𝓝 (k • x)) :=
      (continuous_id.smul continuous_const).tendsto k
    filter_upwards [h1.eventually (hcx.ac_near_one hP), h2.eventually hcx.eventually]
      with k' h3 h4 h5
    apply hk
    show IsPer (ac k f) (k • x)
    obtain ⟨S, hS⟩ := h4.trans hP h5
    simp only [smul_smul, inv_mul_cancel_right] at h3
    refine (hcx.smulZ S).congr ?_
    have h6 : Tendsto (fun z : X => (k * k'⁻¹)⁻¹ • z) (𝓝 (k • x)) (𝓝 (k' • x)) := by
      have := (continuous_const_smul (k * k'⁻¹)⁻¹).tendsto (k • x)
      have h10 : (k * k'⁻¹)⁻¹ • k • x = k' • x := by
        rw [smul_smul, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
      rwa [h10] at this
    filter_upwards [h6.eventually hS, h3] with z h7 h8
    have h9 : ac k f z = ac (k * k'⁻¹) (ac k' f) z := by
      rw [← ac_mul, inv_mul_cancel_right]
    rw [h9, ac, h7, ← pm_sl, ← h8, ac]
  have hne : (1 : SL(2, ℝ)) ∈ H := by
    show IsPer (ac 1 f) ((1 : SL(2, ℝ)) • x)
    rw [ac_one, one_smul]; exact hf
  have : h ∈ H := by rw [IsClopen.eq_univ ⟨hcl, hop⟩ ⟨1, hne⟩]; trivial
  exact this

end Per

end Sat19Com
end RationalBilliards
