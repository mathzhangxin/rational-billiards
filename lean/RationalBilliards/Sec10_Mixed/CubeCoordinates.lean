/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.EnlargedPlaqueLabels

/-!
# The coordinates of `D̃` in the cube of a label

Paper, tex 2937–2950, 3470–3471, 4279, 4865 (the cubes of the enlarged sections have orthogonal
directions of the length of their side).

* `basis_abs`: a vector of the span of the origin and of the directions of a cube has coordinates
  bounded by its norm, with an explicit constant `cubK`;
* `Wr_inner`: the directions of the cube of a good source are orthogonal, of length `L`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat16Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas
  Sat8Rel Centered StratumDisc2 CD2 Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
  DiscreteAssembly Sat13Disc Sat14Mix Thm18.Sat9Len MixedForecast StageMixedV6 Sat9Mix Sat15Mix
  StageGraphObjs StageTestsV4 StageDiscV7 StageIncV3 StageGoodBlocks StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Dl : Lbl I → I.CoordData dw dq} {j : ℕ} {ω : unitAreaLocus A}

/-- the constant of the coordinates: `B` a bound of the form, `C` of the rows, `L` the side, `n` the
number of directions -/
noncomputable def cubK (B C L : ℝ) (n : ℕ) : ℝ :=
  B * C + n * ((1 + B * C * (C + n * L)) * L⁻¹)

/-- **the coordinates of a vector of `D̃` in the cube of a label are bounded** (tex 3470–3471) -/
theorem basis_abs {n q : ℕ} {Ω : En n →L[ℝ] En n →L[ℝ] ℝ} {x₀ y x : En n} {w : Fin q → En n}
    {B C L : ℝ} (hL : 0 < L) (hB : ‖Ω‖ ≤ B)
    (hw : ∀ k l, ⟪w k, w l⟫_ℝ = if k = l then L ^ 2 else 0) (hxy : Ω x₀ y = 1)
    (hwy : ∀ k, Ω (w k) y = 0) (hy : ‖y‖ ≤ C) (hx : ‖x‖ ≤ C) {t : Fin q → ℝ}
    (ht : t ∈ Icc (0 : Fin q → ℝ) 1) (hr : x₀ + ∑ k, t k • w k = x) {v : En n}
    (hv : v ∈ Submodule.span ℝ (insert x₀ (range w))) :
    ∃ (a₀ : ℝ) (a : Fin q → ℝ), v = a₀ • x₀ + ∑ i, a i • w i ∧
      |a₀| + ∑ i, |a i| ≤ cubK B C L q * ‖v‖ := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg Ω) hB
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hy
  have hwn : ∀ k, ‖w k‖ = L := fun k => by
    have h1 := hw k k
    rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at h1
    exact (pow_left_inj₀ (norm_nonneg _) hL.le two_ne_zero).1 h1
  obtain ⟨a₀, z, hz, rfl⟩ := Submodule.mem_span_insert.1 hv
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
  set v := a₀ • x₀ + ∑ i, a i • w i with hvd
  have h0 : |a₀| ≤ B * C * ‖v‖ := by
    have h1 : Ω v y = a₀ := by
      simp [hvd, map_sum, hxy, hwy]
    have h2 := Ω.le_opNorm₂ v y
    rw [h1, Real.norm_eq_abs] at h2
    calc |a₀| ≤ ‖Ω‖ * ‖v‖ * ‖y‖ := h2
      _ ≤ B * ‖v‖ * C := by gcongr
      _ = _ := by ring
  have hx₀ : ‖x₀‖ ≤ C + q * L := by
    have h1 : x₀ = x - ∑ k, t k • w k := by rw [← hr, add_sub_cancel_right]
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add hx ((norm_sum_le _ _).trans ?_))
    refine (Finset.sum_le_card_nsmul _ _ L fun k _ => ?_).trans (by simp)
    rw [norm_smul, hwn, Real.norm_eq_abs, abs_of_nonneg (ht.1 k)]
    exact mul_le_of_le_one_left hL.le (ht.2 k)
  have hs : ‖∑ i, a i • w i‖ ≤ (1 + B * C * (C + q * L)) * ‖v‖ := by
    have h1 : ∑ i, a i • w i = v - a₀ • x₀ := by rw [hvd, add_sub_cancel_left]
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul h0 hx₀ (norm_nonneg _) (by positivity)
    linarith
  have hi : ∀ i, |a i| ≤ (1 + B * C * (C + q * L)) * L⁻¹ * ‖v‖ := fun i => by
    have h1 : ⟪w i, ∑ k, a k • w k⟫_ℝ = a i * L ^ 2 := by
      rw [inner_sum]
      simp [inner_smul_right, hw]
    have h2 := abs_real_inner_le_norm (w i) (∑ k, a k • w k)
    rw [h1, hwn, abs_mul, abs_of_pos (by positivity : 0 < L ^ 2)] at h2
    have h3 : |a i| * L ≤ ‖∑ k, a k • w k‖ := by
      refine le_of_mul_le_mul_left ?_ hL
      calc L * (|a i| * L) = |a i| * L ^ 2 := by ring
        _ ≤ _ := h2
    have h4 := h3.trans hs
    calc |a i| = |a i| * L * L⁻¹ := by field_simp
      _ ≤ (1 + B * C * (C + q * L)) * ‖v‖ * L⁻¹ :=
          mul_le_mul_of_nonneg_right h4 (inv_nonneg.2 hL.le)
      _ = _ := by ring
  refine ⟨a₀, a, rfl, ?_⟩
  have h5 : ∑ i, |a i| ≤ q * ((1 + B * C * (C + q * L)) * L⁻¹ * ‖v‖) :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => hi i).trans (by simp)
  rw [cubK]
  calc _ ≤ B * C * ‖v‖ + q * ((1 + B * C * (C + q * L)) * L⁻¹ * ‖v‖) := add_le_add h0 h5
    _ = _ := by ring

section Cube
variable {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {p : ℕ} {D : AtlasData I.G lab Wst p} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}
  {K : DiscreteConstants}

/-- **the directions of the enlarged cube of a good source are orthogonal, of length `L`** (tex
2937–2945, 4279); `hι` the section coordinates are isometric -/
theorem Wr_inner (hd : K.d = I.G.V.dV) (hι : Sat11Mix.SecIso I.G)
    (h : ω ∈ SrcGood Dl Dq top Wst lab j) (hp : p = dw + 1) {hme : Measurable (eMix lab Dl Dq)}
    {L : ℝ} {hL : 0 < L} (k l : Fin (p + 1)) :
    ⟪toEn I.G hd ((enlMix D Dl Dq hme hL).Wr
        ((enlMix D Dl Dq hme hL).rd (secAtJ I.G j ω)).1 k),
      toEn I.G hd ((enlMix D Dl Dq hme hL).Wr
        ((enlMix D Dl Dq hme hL).rd (secAtJ I.G j ω)).1 l)⟫_ℝ = if k = l then L ^ 2 else 0 := by
  set E := enlMix D Dl Dq hme hL with hE
  have hc : I.G.comp (secAtJ I.G j ω) ∈ I.G.completeC := h.1.2
  have hcL : EnlIn.cmpL (D := D) (E.rd (secAtJ I.G j ω)).1 = I.G.comp (secAtJ I.G j ω) :=
    cmpDec_cmpCode I.G D.hstd D.b₀ _
  have horth := frPlus_orth (D.F.orth (lab (I.G.pr (secAtJ I.G j ω))) (I.G.comp (secAtJ I.G j ω)))
    (resid_ne_src (hme := hme) (hL := hL) (D := D) h hp)
  have hpol : ∀ u v, I.G.secι (I.G.comp (secAtJ I.G j ω)) u ⬝ᵥ
      I.G.secι (I.G.comp (secAtJ I.G j ω)) v = u ⬝ᵥ v := fun u v => by
    have h1 := hι _ hc (u + v)
    have h2 := hι _ hc u
    have h3 := hι _ hc v
    rw [map_add, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct, dotProduct_add,
      dotProduct_add, h2, h3, dotProduct_comm (I.G.secι _ v), dotProduct_comm v u] at h1
    linarith
  rw [Sat14Mix.inner_toEn, EnlIn.Wr, EnlIn.Wr, hcL, smul_dotProduct, dotProduct_smul, hpol]
  have h4 := horth k l
  refine Eq.trans (congrArg (fun r => L • L • r) h4) ?_
  split_ifs <;> simp [sq]

end Cube

end Sat16Mix
end RationalBilliards
