/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.MeasureInOrbifoldCharts

/-!
# The linear charts of `M` form an orbifold atlas

Paper v14, tex 749–756: "An affine invariant manifold is the image of a proper immersion of an
orbifold into a stratum"; tex 768–777: "`M` is locally the set of pairs of rows in `V`", "unit area
means `Ω(x, y) = 1`"; tex 225–227: the "affine probability measure `μ`".

* (D) `LinearChart P ν Om`: a linear orbifold chart of `M`, that is, an open set `O` of the area-one
  locus `{Ω(x, y) = 1}` of `V × V`, a finite group `Δ` of linear bijections of `V` that preserve
  `Ω`, and a map `ψ : O → M` whose fibres are the orbits of `Δ`, linear in the period charts of the
  level cover, in which the measure `ν` of `M` is `c` times Lebesgue measure of the cone;
* `exists_transition`: if two points `q`, `q'` of the marked cover `M̃` are the same point of `M`,
  one linear bijection `L` of `V` that preserves `Ω` identifies the developed rows near `q` with
  those near `q'`;
* `card_smul_const`: the constants of two charts related by `L` satisfy
  `c · |Δ| = c' · |Δ'| · det(L)²`;
* **`orbifold_atlas`**: one row space `V = ℝ^d`, one form `Ω`, and at every point of `M` a linear
  chart, such that any two of these charts are related near a common point by a linear bijection
  of `V` that preserves `Ω`.

No `sorry`, no axiom of its own.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat22M

open Sec13 Moduli Sat19 Sat19Com Sat20U Sat21 Thm18 CoverProper

set_option linter.unusedSectionVars false

/-! ### Volumes of cones over the translates of a small set -/

section Volume

variable {d : ℕ} {Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ}

/-- a linear bijection of the rows multiplies the volume of the pairs of rows by the square of its
determinant -/
lemma volume_image_pm (L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (E : Set (PeriodSpace d)) :
    volume (pm L '' E) = ENNReal.ofReal (LinearMap.det L.toLinearMap ^ 2) * volume E := by
  have h1 : pm L '' E = (L.toLinearMap.prodMap L.toLinearMap) '' E := rfl
  rw [h1, Measure.addHaar_image_linearMap, LinearMap.det_prodMap, ← sq, abs_of_nonneg (sq_nonneg _)]

lemma coneOn_image_pm (L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (E : Set (PeriodSpace d)) :
    coneOn 0 (pm L '' E) = pm L '' coneOn 0 E := by
  have hs : ∀ (r : ℝ) (z : PeriodSpace d), pm L (r • z) = r • pm L z := fun r z =>
    Prod.ext (map_smul L r z.1) (map_smul L r z.2)
  ext w
  constructor
  · rintro ⟨r, hr, hr1, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r • y, ⟨r, hr, hr1, y, hy, rfl⟩, hs r y⟩
  · rintro ⟨_, ⟨r, hr, hr1, y, hy, rfl⟩, rfl⟩
    exact ⟨r, hr, hr1, _, ⟨y, hy, rfl⟩, hs r y⟩

/-- an element of a finite group of linear bijections has determinant `±1` -/
lemma det_sq_eq_one {Δ : Subgroup ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))} [Finite Δ]
    {B : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)} (hB : B ∈ Δ) : LinearMap.det B.toLinearMap ^ 2 = 1 := by
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨B, hB⟩ : Δ))
  have h2 : B ^ n = 1 := congrArg Subtype.val h1
  have h3 : LinearEquiv.det B ^ n = 1 := by rw [← map_pow, h2, map_one]
  have h4 : LinearMap.det B.toLinearMap ^ n = 1 := by
    have := congrArg (Units.val : ℝˣ → ℝ) h3
    rwa [Units.val_pow_eq_pow_val, LinearEquiv.coe_det, Units.val_one] at this
  have h5 : |LinearMap.det B.toLinearMap| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn.ne').1 (by rw [← abs_pow, h4, abs_one])
  rw [← sq_abs, h5, one_pow]

/-- **the cone over the translates of a set that are disjoint** -/
lemma volume_cone_orbit {Δ : Subgroup ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))} [Finite Δ]
    (hΔ : ∀ B ∈ Δ, ∀ u v, Om (B u) (B v) = Om u v) {E : Set (PeriodSpace d)}
    (hE : MeasurableSet E) (hE1 : E ⊆ {y | Om y.1 y.2 = 1})
    (hd : ∀ B ∈ Δ, B ≠ 1 → ∀ w ∈ E, ∀ w' ∈ E, pm B w ≠ w') :
    volume (coneOn 0 {y | ∃ B ∈ Δ, ∃ w ∈ E, y = pm B w}) =
      Nat.card Δ * volume (coneOn 0 E) := by
  classical
  have := Fintype.ofFinite Δ
  have hBE : ∀ B ∈ Δ, pm B '' E ⊆ {y | Om y.1 y.2 = 1} := by
    rintro B hB _ ⟨w, hw, rfl⟩
    exact (hΔ B hB _ _).trans (hE1 hw)
  have h1 : coneOn 0 {y | ∃ B ∈ Δ, ∃ w ∈ E, y = pm B w} =
      ⋃ B : Δ, coneOn 0 (pm B.1 '' E) := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨r, hr, hr1, _, ⟨B, hB, w, hw, rfl⟩, rfl⟩
      exact ⟨⟨B, hB⟩, r, hr, hr1, _, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨B, r, hr, hr1, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨r, hr, hr1, _, ⟨B.1, B.2, w, hw, rfl⟩, rfl⟩
  have hm : ∀ B : Δ, MeasurableSet (coneOn 0 (pm B.1 '' E)) := fun B =>
    measurableSet_coneOn (Om := Om) le_rfl ((pmH B.1).measurableEmbedding.measurableSet_image' hE)
      (hBE B.1 B.2)
  have hdis : Pairwise (Function.onFun Disjoint fun B : Δ => coneOn 0 (pm B.1 '' E)) := by
    intro B B' hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨r, hr, -, _, ⟨w, hw, rfl⟩, rfl⟩ ⟨r', hr', -, _, ⟨w', hw', rfl⟩, h⟩
    have e1 : Om (pm B.1 w).1 (pm B.1 w).2 = 1 := hBE _ B.2 ⟨w, hw, rfl⟩
    have e2 : Om (pm B'.1 w').1 (pm B'.1 w').2 = 1 := hBE _ B'.2 ⟨w', hw', rfl⟩
    have e3 := congrArg (fun z : PeriodSpace d => Om z.1 z.2) h
    simp only [form_smul, e1, e2, mul_one] at e3
    obtain rfl : r = r' := (sq_eq_sq₀ hr.le hr'.le).1 e3
    have e4 : pm B.1 w = pm B'.1 w' := smul_right_injective _ hr.ne' h
    refine hd (B'.1⁻¹ * B.1) (mul_mem (inv_mem B'.2) B.2) (fun h1 => hne ?_) w hw w' hw' ?_
    · exact Subtype.ext (inv_mul_eq_one.1 h1).symm
    · have e5 : pm (B'.1⁻¹ * B.1) w = pm B'.1⁻¹ (pm B.1 w) := rfl
      rw [e5, e4]
      exact Prod.ext (B'.1.symm_apply_apply w'.1) (B'.1.symm_apply_apply w'.2)
  rw [h1, measure_iUnion hdis hm, tsum_fintype]
  have h2 : ∀ B : Δ, volume (coneOn 0 (pm B.1 '' E)) = volume (coneOn 0 E) := fun B => by
    rw [coneOn_image_pm, volume_image_pm, det_sq_eq_one B.2, ENNReal.ofReal_one, one_mul]
  rw [Finset.sum_congr rfl fun B _ => h2 B, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- near a point of the area-one locus there are points that no element of a finite set of linear
bijections other than the identity fixes -/
lemma exists_moved {S : Set ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))} (hS : S.Finite) (h1 : 1 ∉ S)
    {y : PeriodSpace d} (hy : Om y.1 y.2 = 1) {Q : PeriodSpace d → Prop}
    (hQ : ∀ᶠ w in 𝓝[{y | Om y.1 y.2 = 1}] y, Q w) :
    ∃ w : PeriodSpace d, Om w.1 w.2 = 1 ∧ Q w ∧ ∀ B ∈ S, pm B w ≠ w := by
  by_contra hcon
  push Not at hcon
  have := hS.to_subtype
  obtain ⟨⟨B, hB⟩, hj⟩ := exists_le_of_near Om (W := ⊤)
    (V := fun B : S => LinearMap.ker (B.1.toLinearMap - LinearMap.id)) (z₀ := y)
    ⟨trivial, trivial⟩ hy (by
      rw [eventually_nhdsWithin_iff] at hQ
      filter_upwards [hQ] with w hw _ h2
      obtain ⟨B, hB, h3⟩ := hcon w h2 (hw h2)
      exact ⟨⟨B, hB⟩, sub_eq_zero.2 (congrArg Prod.fst h3), sub_eq_zero.2 (congrArg Prod.snd h3)⟩)
  refine h1 ?_
  have h2 : B = 1 := LinearEquiv.ext fun v => by
    have : v ∈ LinearMap.ker (B.toLinearMap - LinearMap.id) := hj trivial
    exact sub_eq_zero.1 this
  exact h2 ▸ hB

end Volume

/-! ### The constants of two charts -/

section Constants

variable {d : ℕ} {Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ}
  {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] {ν : Measure M}

/-- the measure of the image of a small set in a chart -/
lemma measure_image_small {Δ : Subgroup ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))} [Finite Δ]
    {O : Set (PeriodSpace d)} {ψ : PeriodSpace d → M} {c : ℝ≥0∞}
    (hΔ : ∀ B ∈ Δ, ∀ u v, Om (B u) (B v) = Om u v) (hO : O ⊆ {y | Om y.1 y.2 = 1})
    (hOi : ∀ B ∈ Δ, ∀ y ∈ O, pm B y ∈ O)
    (hfib : ∀ y ∈ O, ∀ y' ∈ O, ψ y = ψ y' ↔ ∃ B ∈ Δ, y' = pm B y)
    (hν : ∀ S ⊆ ψ '' O, MeasurableSet S →
      ν S = c * volume {w | ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ y ∈ O, ψ y ∈ S ∧ w = r • y})
    {E : Set (PeriodSpace d)} (hE : MeasurableSet E) (hEO : E ⊆ O)
    (hS : MeasurableSet (ψ '' E))
    (hd : ∀ B ∈ Δ, B ≠ 1 → ∀ w ∈ E, ∀ w' ∈ E, pm B w ≠ w') :
    ν (ψ '' E) = c * (Nat.card Δ * volume (coneOn 0 E)) := by
  rw [hν _ (image_mono hEO) hS, ← volume_cone_orbit hΔ hE (hEO.trans hO) hd]
  congr 2
  ext w
  constructor
  · rintro ⟨r, hr, hr1, y, hy, ⟨u, hu, huy⟩, rfl⟩
    obtain ⟨B, hB, rfl⟩ := (hfib u (hEO hu) y hy).1 huy
    exact ⟨r, hr, hr1, _, ⟨B, hB, u, hu, rfl⟩, rfl⟩
  · rintro ⟨r, hr, hr1, _, ⟨B, hB, u, hu, rfl⟩, rfl⟩
    have h1 := hOi B hB u (hEO hu)
    exact ⟨r, hr, hr1, _, h1, ⟨u, hu, (hfib u (hEO hu) _ h1).2 ⟨B, hB, rfl⟩⟩, rfl⟩

/-- **the constants of two charts of a measure that are related by a linear bijection `L`**:
`c · |Δ| = c' · |Δ'| · det(L)²`.  (`c · |Δ|` is the constant of the measure on the quotient: a small
set of `M` is the image of `|Δ|` sets of the chart with the same volume.) -/
theorem card_smul_const [IsFiniteMeasure ν] (hsupp : ν.support = univ)
    {Δ Δ' : Subgroup ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))} [Finite Δ] [Finite Δ']
    {O O' : Set (PeriodSpace d)} {ψ ψ' : PeriodSpace d → M} {c c' : ℝ≥0∞}
    (hΔ : ∀ B ∈ Δ, ∀ u v, Om (B u) (B v) = Om u v) (hO : O ⊆ {y | Om y.1 y.2 = 1})
    (hOn : ∀ y ∈ O, O ∈ 𝓝[{y | Om y.1 y.2 = 1}] y)
    (hOi : ∀ B ∈ Δ, ∀ y ∈ O, pm B y ∈ O)
    (hmap : ∀ y ∈ O, Filter.map ψ (𝓝[O] y) = 𝓝 (ψ y))
    (hfib : ∀ y ∈ O, ∀ y' ∈ O, ψ y = ψ y' ↔ ∃ B ∈ Δ, y' = pm B y) (hc : c ≠ 0)
    (hν : ∀ S ⊆ ψ '' O, MeasurableSet S →
      ν S = c * volume {w | ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ y ∈ O, ψ y ∈ S ∧ w = r • y})
    (hΔ' : ∀ B ∈ Δ', ∀ u v, Om (B u) (B v) = Om u v) (hO' : O' ⊆ {y | Om y.1 y.2 = 1})
    (hOi' : ∀ B ∈ Δ', ∀ y ∈ O', pm B y ∈ O')
    (hfib' : ∀ y ∈ O', ∀ y' ∈ O', ψ' y = ψ' y' ↔ ∃ B ∈ Δ', y' = pm B y)
    (hν' : ∀ S ⊆ ψ' '' O', MeasurableSet S →
      ν S = c' * volume {w | ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ y ∈ O', ψ' y ∈ S ∧ w = r • y})
    {L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)} {y : PeriodSpace d} (hy : y ∈ O)
    (hL : ∀ᶠ w in 𝓝[O] y, pm L w ∈ O' ∧ ψ' (pm L w) = ψ w) :
    c * Nat.card Δ = c' * Nat.card Δ' * ENNReal.ofReal (LinearMap.det L.toLinearMap ^ 2) := by
  classical
  set Lo : Set (PeriodSpace d) := {y | Om y.1 y.2 = 1} with hLo
  have hLoc : IsClosed Lo := isClosed_singleton.preimage (continuous_form Om)
  have hOL : ∀ w ∈ O, 𝓝[O] w = 𝓝[Lo] w := fun w hw =>
    le_antisymm (nhdsWithin_mono w hO) (nhdsWithin_le_iff.2 (hOn w hw))
  -- the elements of the two groups, read in the first chart
  set S : Set ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) :=
    ((Δ : Set _) \ {1}) ∪ (fun B => L⁻¹ * B * L) '' ((Δ' : Set _) \ {1}) with hSd
  have hf : ∀ Γ : Subgroup ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)), Finite Γ →
      ((Γ : Set ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) \ {1}).Finite := fun Γ h =>
    Set.Finite.subset (Set.toFinite (Γ : Set ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)))) sdiff_subset
  have hSf : S.Finite := (hf Δ inferInstance).union ((hf Δ' inferInstance).image _)
  have h1S : (1 : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) ∉ S := by
    rintro (h | ⟨B, ⟨-, hB⟩, h⟩)
    · exact h.2 rfl
    · refine hB ?_
      have h2 : B = L * (L⁻¹ * B * L) * L⁻¹ := by group
      have h3 : L⁻¹ * B * L = 1 := h
      rw [h3] at h2
      simpa using h2
  have hL' : ∀ᶠ w in 𝓝[Lo] y, w ∈ O ∧ pm L w ∈ O' ∧ ψ' (pm L w) = ψ w := by
    rw [hOL y hy] at hL
    filter_upwards [hOn y hy, hL] with w a1 a2 using ⟨a1, a2⟩
  obtain ⟨w₀, hw₀, hw₀Q, hw₀S⟩ := exists_moved hSf h1S (hO hy)
    (eventually_eventually_nhdsWithin.2 hL')
  -- a small open set around `w₀`
  have hprod : ∀ᶠ p : PeriodSpace d × PeriodSpace d in 𝓝 w₀ ×ˢ 𝓝 w₀, ∀ B ∈ S,
      pm B p.1 ≠ p.2 := by
    rw [← nhds_prod_eq]
    refine (eventually_all_finite hSf).2 fun B hB => ?_
    have t1 : ContinuousAt (fun p : PeriodSpace d × PeriodSpace d => pm B p.1) (w₀, w₀) :=
      ((Sat22M.continuous_pm B).comp continuous_fst).continuousAt
    exact (t1.ne_iff_eventually_ne continuous_snd.continuousAt).1 (hw₀S B hB)
  obtain ⟨N₁, hN₁, hN₁d⟩ := (Filter.eventually_prod_self_iff
    (r := fun a b => ∀ B ∈ S, pm B a ≠ b)).1 hprod
  rw [eventually_nhdsWithin_iff] at hw₀Q
  obtain ⟨N, hNs, hNo, hwN⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem hN₁ hw₀Q)
  set E : Set (PeriodSpace d) := N ∩ Lo with hEd
  have hEm : MeasurableSet E := hNo.measurableSet.inter hLoc.measurableSet
  have hEp : ∀ w ∈ E, w ∈ O ∧ pm L w ∈ O' ∧ ψ' (pm L w) = ψ w := fun w hw =>
    (hNs hw.1).2 hw.2
  have hEO : E ⊆ O := fun w hw => (hEp w hw).1
  have hEd1 : ∀ B ∈ S, ∀ w ∈ E, ∀ w' ∈ E, pm B w ≠ w' := fun B hB w hw w' hw' =>
    hN₁d w (hNs hw.1).1 w' (hNs hw'.1).1 B hB
  have hw₀E : w₀ ∈ E := ⟨hwN, hw₀⟩
  -- its image is open
  have hSo : IsOpen (ψ '' E) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [← hmap w (hEO hw), hOL w (hEO hw)]
    exact image_mem_map (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hNo.mem_nhds hw.1))
      self_mem_nhdsWithin)
  have hSeq : ψ' '' (pm L '' E) = ψ '' E := by
    rw [image_image]; exact image_congr fun w hw => (hEp w hw).2.2
  have hE'm : MeasurableSet (pm L '' E) := (pmH L).measurableEmbedding.measurableSet_image' hEm
  have hE'O : pm L '' E ⊆ O' := by rintro _ ⟨w, hw, rfl⟩; exact (hEp w hw).2.1
  have k1 := measure_image_small hΔ hO hOi hfib hν hEm hEO hSo.measurableSet
    fun B hB hB1 => hEd1 B (Or.inl ⟨hB, hB1⟩)
  have k2 := measure_image_small hΔ' hO' hOi' hfib' hν' hE'm hE'O
    (by rw [hSeq]; exact hSo.measurableSet) (by
      rintro B hB hB1 _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
      refine hEd1 (L⁻¹ * B * L) (Or.inr ⟨B, ⟨hB, hB1⟩, rfl⟩) w hw w' hw' ?_
      have h2 : pm (L⁻¹ * B * L) w = pm L⁻¹ (pm B (pm L w)) := rfl
      rw [h2, h]
      exact Prod.ext (L.symm_apply_apply w'.1) (L.symm_apply_apply w'.2))
  rw [hSeq, coneOn_image_pm, volume_image_pm, k1] at k2
  -- the measure of the image is positive and finite
  have h0 : ν (ψ '' E) ≠ 0 := ((Measure.mem_support_iff_forall _).1 (hsupp.ge (mem_univ (ψ w₀))) _
    (hSo.mem_nhds ⟨w₀, hw₀E, rfl⟩)).ne'
  rw [k1] at h0
  have hcard : (Nat.card Δ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Δ)).ne'
  have hv0 : volume (coneOn 0 E) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have hvt : volume (coneOn 0 E) ≠ ⊤ := by
    intro h
    have h1 : ν (ψ '' E) = ⊤ := by
      rw [k1, h, ENNReal.mul_top hcard, ENNReal.mul_top hc]
    exact measure_ne_top _ _ h1
  refine (ENNReal.mul_left_inj hv0 hvt).1 ?_
  rw [mul_assoc, k2]
  ring

end Constants

/-! ### The transition maps -/

section Transition

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {G : DevCover (g := g) (κ := κ) μ}

/-- **two points of `M̃` over one point of `M`**: a linear bijection `L` of the row space that
preserves `Ω` carries the rows of `q` to those of `q'`, and near `(q, q')` two points whose rows
correspond under `L` are the same point of `M` (tex 747–769, 985–990) -/
theorem exists_transition (H : 𝔐.CoverGeom) {q q' : G.Mt} (h : germ 𝔐 G q = germ 𝔐 G q') :
    ∃ L : (Fin G.V.dV → ℝ) ≃ₗ[ℝ] (Fin G.V.dV → ℝ),
      (∀ u v, G.V.Ωf (L u) (L v) = G.V.Ωf u v) ∧ G.dev q' = pm L (G.dev q) ∧
      ∀ᶠ r : G.Mt × G.Mt in 𝓝 (q, q'), G.dev r.2 = pm L (G.dev r.1) →
        germ 𝔐 G r.1 = germ 𝔐 G r.2 := by
  have he := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (G.pr q : X)
  have hx := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (G.pr q : X)
  set e := chartAt (PeriodSpace (abelianPeriodDim g m)) (G.pr q : X)
  have he' := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (G.pr q' : X)
  have hy := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (G.pr q' : X)
  set e' := chartAt (PeriodSpace (abelianPeriodDim g m)) (G.pr q' : X)
  obtain ⟨ι, hιi, hι⟩ := G.chart q _ he hx
  obtain ⟨ι', hι'i, hι'⟩ := G.chart q' _ he' hy
  obtain ⟨T, hT, hW⟩ := (Meets.of_le h.le).exists_good H he he' hx hy hι hι'
  choose b hb using hW
  let L₀ : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
    { toFun := b
      map_add' := fun u v => hι'i (by simp only [hb, map_add])
      map_smul' := fun c v => hι'i (by simp only [hb, map_smul, RingHom.id_apply]) }
  have hL₀ : Function.Injective L₀ := fun u v h => by
    have h1 : ι' (b u) = ι' (b v) := congrArg ι' h
    rw [hb, hb] at h1
    exact hιi (T.injective h1)
  let L := LinearEquiv.ofInjectiveEndo L₀ hL₀
  have hL : ∀ v, ι' (L v) = T (ι v) := hb
  have hpair : ∀ {r r' : G.Mt}, e (G.pr r : X) = (ι (G.dev r).1, ι (G.dev r).2) →
      e' (G.pr r' : X) = (ι' (G.dev r').1, ι' (G.dev r').2) →
      (e' (G.pr r' : X) = pm T (e (G.pr r : X)) ↔ G.dev r' = pm L (G.dev r)) := by
    intro r r' h1 h2
    rw [h1, h2]
    constructor
    · intro h
      exact Prod.ext (hι'i ((congrArg Prod.fst h).trans (hL _).symm))
        (hι'i ((congrArg Prod.snd h).trans (hL _).symm))
    · intro h
      rw [h]; exact Prod.ext (hL _) (hL _)
  have hW : ∀ v, T (ι v) ∈ LinearMap.range ι' := fun v => ⟨_, hb v⟩
  refine ⟨L, fun u v => ?_, (hpair hι.self_of_nhds hι'.self_of_nhds).1 hT.1, ?_⟩
  · refine form_eq (Om := G.V.Ωf) (Om' := G.V.Ωf.compl₁₂ L.toLinearMap L.toLinearMap)
      (z₀ := G.dev q) (G.dev_area q) ?_ u v
    rw [← map_dev, eventually_map]
    filter_upwards [step he' hx hy hT hι hι'i hι' hW hι', hι] with r ⟨r', a1, a2, _⟩ a3
    have h1 := (hpair a3 a1).1 a2
    have h2 := G.dev_area r'
    rw [h1] at h2
    exact h2
  · filter_upwards [eventually_germ rfl he he' hx hy hT hιi hι hι'i hι' hW,
      (continuous_fst.tendsto (q, q')).eventually hι,
      (continuous_snd.tendsto (q, q')).eventually hι'] with r a1 a2 a3 h
    exact a1 ((hpair a2 a3).2 h)

/-- **the transition map between two charts that are inverses of the developed rows** -/
theorem transition_of_charts {z₀ : UStr 𝔐} (H : 𝔐.CoverGeom) (hG : Setup 𝔐 G z₀)
    {O O' : Set (PeriodSpace G.V.dV)} {ψ ψ' : PeriodSpace G.V.dV → OrbitSrc 𝔐 z₀}
    (hO : O ⊆ {y | G.V.Ωf y.1 y.2 = 1})
    (hOn' : ∀ y ∈ O', O' ∈ 𝓝[{y | G.V.Ωf y.1 y.2 = 1}] y)
    {y y' : PeriodSpace G.V.dV} (hy' : y' ∈ O')
    (h : ∃ q : G.Mt, G.dev q = y ∧ ∀ᶠ r in 𝓝 q, ψ (G.dev r) = toM H hG r)
    (h' : ∃ q : G.Mt, G.dev q = y' ∧ ∀ᶠ r in 𝓝 q, ψ' (G.dev r) = toM H hG r)
    (hyy : ψ y = ψ' y') :
    ∃ L : (Fin G.V.dV → ℝ) ≃ₗ[ℝ] (Fin G.V.dV → ℝ),
      (∀ u v, G.V.Ωf (L u) (L v) = G.V.Ωf u v) ∧ y' = pm L y ∧
      ∀ᶠ w in 𝓝[O] y, pm L w ∈ O' ∧ ψ' (pm L w) = ψ w := by
  obtain ⟨q, rfl, hq⟩ := h
  obtain ⟨q', rfl, hq'⟩ := h'
  have h1 : germ 𝔐 G q = germ 𝔐 G q' :=
    (toM_eq_iff H hG).1 (hq.self_of_nhds.symm.trans (hyy.trans hq'.self_of_nhds))
  obtain ⟨L, hLΩ, hLq, hLn⟩ := exists_transition H h1
  refine ⟨L, hLΩ, hLq, ?_⟩
  rw [nhds_prod_eq] at hLn
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hLn
  -- the points near `q'` whose rows are the image of the rows near `q`
  have h2 : Tendsto (fun r : G.Mt => pm L (G.dev r)) (𝓝 q)
      (𝓝[{y | G.V.Ωf y.1 y.2 = 1}] (G.dev q')) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r =>
      (hLΩ _ _).trans (G.dev_area r)⟩
    rw [hLq]
    exact ((Sat22M.continuous_pm L).comp G.dev_cont).tendsto q
  have h3 : G.dev '' {r | Q r ∧ ψ' (G.dev r) = toM H hG r} ∈
      𝓝[{y | G.V.Ωf y.1 y.2 = 1}] (G.dev q') := by
    rw [← map_dev]; exact image_mem_map (hQ.and hq')
  have h4 : ∀ᶠ w in 𝓝[{y | G.V.Ωf y.1 y.2 = 1}] (G.dev q),
      pm L w ∈ O' ∧ ψ' (pm L w) = ψ w := by
    rw [← map_dev, eventually_map]
    filter_upwards [hP, hq, h2.eventually (hOn' _ hy'), h2.eventually h3]
      with r a1 a2 a3 ⟨r', ⟨a4, a5⟩, a6⟩
    refine ⟨a3, ?_⟩
    rw [← a6, a5, a2]
    exact ((toM_eq_iff H hG).2 (hPQ a1 a4 a6)).symm
  exact nhdsWithin_mono _ hO h4

end Transition

/-! ### The atlas -/

/-- (D) **a linear orbifold chart of `M` with its measure** (tex 225–227, 749–756, 768–777).
`P` is the surface `X_0`, `MSp P` the paper's `M`, `ν` a measure on it, `Om` a bilinear form on the
row space `V = ℝ^d`.  The conditions are those of `Sat22M.orbifold_with_measure`. -/
structure LinearChart {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ) (ν : Measure (MSp P)) {d : ℕ}
    (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ) where
  /-- (D) the centre of the chart -/
  z : PeriodSpace d
  /-- (D) the local group, linear bijections of `V` -/
  Δ : Subgroup ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
  /-- (D) the domain of the chart -/
  O : Set (PeriodSpace d)
  /-- (D) the chart; only its values on `O` matter -/
  ψ : PeriodSpace d → MSp P
  /-- (D) the constant of the measure -/
  c : ℝ≥0∞
  /-- the group is finite -/
  finite : Finite Δ
  /-- it fixes the centre and preserves `Ω` -/
  group : ∀ B ∈ Δ, pm B z = z ∧ ∀ u v, Om (B u) (B v) = Om u v
  /-- "unit area means `Ω(x, y) = 1`" (tex 777) -/
  area : O ⊆ {y | Om y.1 y.2 = 1}
  /-- `O` is open in the area-one locus -/
  isOpen : ∀ y ∈ O, O ∈ 𝓝[{y | Om y.1 y.2 = 1}] y
  mem : z ∈ O
  invariant : ∀ B ∈ Δ, ∀ y ∈ O, pm B y ∈ O
  /-- `ψ` is continuous and open on `O` -/
  map_nhds : ∀ y ∈ O, Filter.map ψ (𝓝[O] y) = 𝓝 (ψ y)
  /-- the fibres of `ψ` in `O` are the orbits of the group -/
  fibre : ∀ y ∈ O, ∀ y' ∈ O, ψ y = ψ y' ↔ ∃ B ∈ Δ, y' = pm B y
  /-- the immersion of `M` in the stratum is linear in period charts: for `y ∈ O` there is a surface
  `x` of the level cover over `ψ y` such that for every period chart `e` at `x` there is an
  injective linear map `ι` with: in every neighbourhood of `x`, for `w ∈ O` near `y`, there is a
  surface over `ψ w` in the domain of `e` with the periods `ι w` -/
  linear : ∀ y ∈ O, ∃ x : unitAreaLocus P.A, uproj P.𝔐 x = (ψ y).imm ∧
    ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) P.X, (x : P.X) ∈ e.source →
    ∃ ι : (Fin d → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ), Function.Injective ι ∧
      ∀ N ∈ 𝓝 x, ∀ᶠ w in 𝓝[O] y, ∃ x' ∈ N, (x' : P.X) ∈ e.source ∧
        uproj P.𝔐 x' = (ψ w).imm ∧ e (x' : P.X) = (ι w.1, ι w.2)
  c_ne_zero : c ≠ 0
  c_ne_top : c ≠ ⊤
  /-- in the chart `ν` is `c` times Lebesgue measure of the cone (tex 225–227; [EMM15, p. 2]) -/
  measure : ∀ S ⊆ ψ '' O, MeasurableSet S →
    ν S = c * volume {w | ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ y ∈ O, ψ y ∈ S ∧ w = r • y}

/-- **`M` is an orbifold with an atlas of linear charts, in which its measure is Lebesgue measure**
(tex 225–227, 749–756, 768–777).  There are one row space `V = ℝ^d` and one bilinear form `Ω` on it
such that every branch of the orbit closure is in every period chart a linear subspace of dimension
`d`, and there is a family of linear charts (`LinearChart`), one centred at each point `n` of `M`,
with linear transition maps: if `ψ y = ψ' y'` for two charts of the family, then there is a linear
bijection `L` of `V` that preserves `Ω`, with `y' = L y`, `L w ∈ O'` and `ψ'(L w) = ψ w` for all
`w ∈ O` near `y`.  The constants of the measure in the two charts satisfy
`c · |Δ| = c' · |Δ'| · det(L)²`; the square is the determinant of `L` on `V × V`.

`Ω` is the area: by `LinearChart.area` and `LinearChart.linear` it is one on the charts, whose
points are surfaces of area one.

Difference: that `det(L) = ±1`, so that `c · |Δ|` is the same number for all charts, is not said.
The paper does not say it either. -/
theorem orbifold_atlas {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ)
    {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ P.x μ) {ν : Measure (MSp P)}
    (hν : ν.map OrbitSrc.imm = μ.map (uproj P.𝔐)) :
    ∃ (d : ℕ) (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ),
      (∀ z 𝓕, IsBranch P.𝔐 (closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x))) z 𝓕 →
        ∀ (x : unitAreaLocus P.A), uproj P.𝔐 x = z →
        ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) P.X, (x : P.X) ∈ e.source →
          ∃ V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ), Module.finrank ℝ V = d ∧
            e (x : P.X) ∈ complexifiedSubspace V ∧ 𝓕 = sheetF P.𝔐 e V x) ∧
      ∃ χ : MSp P → LinearChart P ν Om, (∀ n, (χ n).ψ (χ n).z = n) ∧
        ∀ n n', ∀ y ∈ (χ n).O, ∀ y' ∈ (χ n').O, (χ n).ψ y = (χ n').ψ y' →
          ∃ L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ), (∀ u v, Om (L u) (L v) = Om u v) ∧ y' = pm L y ∧
            (∀ᶠ w in 𝓝[(χ n).O] y, pm L w ∈ (χ n').O ∧ (χ n').ψ (pm L w) = (χ n).ψ w) ∧
            (χ n).c * Nat.card (χ n).Δ = (χ n').c * Nat.card (χ n').Δ *
              ENNReal.ofReal (LinearMap.det L.toLinearMap ^ 2) := by
  obtain ⟨G, hG⟩ := exists_dev P hμ
  have H := P.cover.toCoverGeom
  have hp := hμ.affine.isProbabilityMeasure
  have hνp : IsProbabilityMeasure ν := isProbabilityMeasure_meas H hG hν
  refine ⟨G.V.dV, G.V.Ωf, fun z 𝓕 hb x hx e he hxe => dim_of_branch P hG hb x hx e he hxe, ?_⟩
  have key : ∀ n : MSp P, ∃ χ : LinearChart P ν G.V.Ωf, χ.ψ χ.z = n ∧
      ∀ y ∈ χ.O, ∃ q : G.Mt, G.dev q = y ∧ ∀ᶠ r in 𝓝 q, χ.ψ (G.dev r) = toM H hG r := fun n => by
    obtain ⟨z, Δ, O, ψ, c, -, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
      measure_chart H hG hμ.affine hν n
    exact ⟨⟨z, Δ, O, ψ, c, h2, h3, h4, h5, h6, h7, h9, h10, h11, h12, h13, h14⟩, h8, h15⟩
  choose χ hχ hχd using key
  refine ⟨χ, hχ, fun n n' y hy y' hy' hyy => ?_⟩
  obtain ⟨L, hLΩ, hLy, hLn⟩ := transition_of_charts H hG (χ n).area (χ n').isOpen hy' (hχd n y hy)
    (hχd n' y' hy') hyy
  have := (χ n).finite
  have := (χ n').finite
  exact ⟨L, hLΩ, hLy, hLn, card_smul_const (support_meas H hG hν)
    (fun B hB => ((χ n).group B hB).2) (χ n).area (χ n).isOpen (χ n).invariant (χ n).map_nhds
    (χ n).fibre (χ n).c_ne_zero (χ n).measure (fun B hB => ((χ n').group B hB).2) (χ n').area
    (χ n').invariant (χ n').fibre (χ n').measure hy hLn⟩

end Sat22M
end RationalBilliards
