/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_NegativeExponent

/-!
# Lemma 7.17: the critical set of a field with `r = 1`, `α < 0` is null

"Its image is null for the affine measure.  Indeed, at a fixed second row in a convex sheet the
sources have a common component and parallel `W, W⁺`.  In each `W⁺`-coset the field coefficients are
fixed, so the image occupies just one `W`-coset.  Fubini's theorem within the row and then across
rows gives the claim." (tex 2818-2822)

`CritNull` (Sat6L717Neg) is this conclusion.  Here it is deduced from the statement behind "Fubini's
theorem", which involves no stage data:

* `LeafLebesgue I`: a measurable set of complete points whose trace on every complete flat leaf
  `w ↦ Φ_b(w)` (Lemma 7.2) is Lebesgue null is null for the counting lift of the affine measure.
  It is derived from `IsAffineInvariantMeasure` in `Sat7LeafLeb`: in the period charts the affine
  measure is the volume of the area-one locus of `V × V`
  (tex 768-770), so its conditional measures on the fibres of the second row have a density.
* `critNull_of_leaf`: `LeafLebesgue I → CritNull I Pf D₀`.

The set `{e^h (B + α t) = 0}` meets each line of a leaf in the direction of the scalar generator
in at most one point (`B` is constant on the enlarged coset, `α ≠ 0`), so its translates along the
line
are disjoint and it is null (`Measure.addHaar_eq_zero_of_disjoint_translates`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported BoundedContinuousFunction
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Thm18
namespace Sat6L717

open Dynamics Moduli GeomCoords StratumInputs Sheets717ModW SheetInputs
open StageForecastV3
open LabelMeas hiding GPar
open StratumExp ExperimentCore
open Centered Units2 SectionToBox Glue18 Meas77 RaysV3 BackwardMoments
open Sheets717 In717Repair GeomIn717 Sheets717D
open Thm18.Sheets717Atlas SlicePL Sheets717PL Sheets717Stage2
open _root_.RationalBilliards.Sat6L717

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

variable (I) in
/-- **The affine measure is Lebesgue on the flat leaves** (G, tex 768-770 with Lemma 7.2, tex
2206-2217): a measurable set of the marked cover whose trace on every complete leaf is Lebesgue
null has, on the complete components, measure zero for the counting lift of `μ`.  No stage data
occur in it, and no full support of `μ` in the stratum is implied (`V` is the tangent space of the
orbit closure). -/
def LeafLebesgue : Prop :=
  ∀ N : Set I.G.Mt, MeasurableSet N →
    (∀ b ∈ I.G.completeC, (volume : Measure (Fin (I.G.V.dV - 1) → ℝ)) (I.G.Φ b ⁻¹' N) = 0) →
    I.G.lift μ (N ∩ I.G.comp ⁻¹' I.G.completeC) = 0

/-- the scalar generator of the leaf, rescaled by `e^h`, is the same at all points of a component -/
lemma scal_dir_of_comp {D₀ : I.CoordData dw dq} {p q : I.G.Mt} (hp : NFrame D₀ p)
    (hq : NFrame D₀ q) (h : I.G.comp p = I.G.comp q) :
    nrm I p = nrm I q ∧ D₀.e (Zs D₀ p) = D₀.e (Zs D₀ q) := by
  have h1 : nrm I p = nrm I q := by simp only [nrm, I.G.comp_fiber _ _ h]
  refine ⟨h1, ?_⟩
  have h2 : I.G.comp (Zs D₀ p) = I.G.comp (Zs D₀ q) := by
    rw [hp.comp_Zs, hq.comp_Zs, Z0, Z0, I.G.comp_a, I.G.comp_a, h1, h]
  have h3 := D₀.Z_eq_of_comp h2
  have h4 := congrArg (fun M => M *ᵥ cz 1 (0 : Fin dq → ℝ) (0 : Fin (dw + 1) → ℝ)) h3
  simp only [Z_cz, one_smul, Matrix.mulVec_zero, add_zero] at h4
  exact h4

/-- moving a good point by `β` in the coordinate `t` of its enlarged coset -/
lemma exists_t_shift (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {D₀ : I.CoordData dw dq} {p : I.G.Mt} (hp : GoodF D₀ Pf p) (β : ℝ) :
    ∃ q : I.G.Mt, I.G.comp q = I.G.comp p ∧ qcP Pf q = qcP Pf p ∧
      (I.G.dev q).1 = (I.G.dev p).1 + β • (Real.exp (-nrm I p) • D₀.e (Zs D₀ p)) ∧
      (coordsN D₀ q).1.1 = (coordsN D₀ p).1.1 ∧
      (coordsN D₀ q).1.2.1 = (coordsN D₀ p).1.2.1 + β := by
  set Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ) := fun _ => (0, 0, β, 0) with hFv
  refine ⟨PLglob D₀ Pf (fun y => GfFlow Fv 1 y) p, comp_PLglob (fun _ => rfl) 1 hp,
    qcP_PLglob hPc _ p, ?_, ?_, ?_⟩
  · have h := dev_PLglob_sub (D := D₀) (Pf := Pf) (Fv := Fv) (α := 0) (B := fun _ => β)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 1 hp
    rw [sub_eq_iff_eq_add'] at h
    rw [h]
    simp [hFv, xiCoord, coordsN, smul_smul, mul_comm]
  · rw [coordsN_PLglob hPc (fun y => GfFlow Fv 1 y) hp]
    simp [GfFlow, flowE_apply, gAct_fieldFlow, hFv]
  · rw [coordsN_PLglob hPc (fun y => GfFlow Fv 1 y) hp]
    simp [GfFlow, flowE_apply, gAct_fieldFlow, hFv]

/-- **The critical sets are null** (tex 2818-2822) for the counting lift of the affine measure. -/
theorem critNull_of_leaf (GD : GeomData I) (hPm : Measurable Pf)
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p') (hL : LeafLebesgue I)
    (D₀ : I.CoordData dw dq) : CritNull I Pf D₀ := by
  intro B hBm hBc α hα
  have := measurableEq_idx GD
  set N : Set I.G.Mt := {q | GoodF D₀ Pf q ∧ xiCoord D₀ B α q = 0} with hN
  have hNm : MeasurableSet N :=
    (measurableSet_goodF D₀ hPm).inter (measurable_xiCoord D₀ hBm α (measurableSet_singleton 0))
  have hsub : N ⊆ N ∩ I.G.comp ⁻¹' I.G.completeC := fun q hq => ⟨hq, hq.1.1.1⟩
  refine measure_mono_null hsub (hL N hNm fun b hb => ?_)
  by_cases hne : (I.G.Φ b ⁻¹' N).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty]
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨hι, -, -, hdev⟩ := I.G.sec_spec hb
  set v : Fin I.G.V.dV → ℝ := Real.exp (-nrm I (I.G.Φ b w₀)) • D₀.e (Zs D₀ (I.G.Φ b w₀)) with hv
  -- the direction in the leaf
  have hmove : ∀ w ∈ I.G.Φ b ⁻¹' N, ∀ β : ℝ, ∃ w', I.G.secι b w' = I.G.secι b w + β • v ∧
      qcP Pf (I.G.Φ b w') = qcP Pf (I.G.Φ b w) ∧
      (coordsN D₀ (I.G.Φ b w')).1.1 = (coordsN D₀ (I.G.Φ b w)).1.1 ∧
      (coordsN D₀ (I.G.Φ b w')).1.2.1 = (coordsN D₀ (I.G.Φ b w)).1.2.1 + β := by
    intro w hw β
    obtain ⟨q, h1, h2, h3, h4, h5⟩ := exists_t_shift hPc hw.1 β
    have hc : I.G.comp (I.G.Φ b w) = I.G.comp (I.G.Φ b w₀) := by
      rw [I.G.comp_Φ b hb, I.G.comp_Φ b hb]
    obtain ⟨w', hw'⟩ := I.G.surj_Φ b hb q (by rw [h1, I.G.comp_Φ b hb])
    obtain ⟨e1, e2⟩ := scal_dir_of_comp hw.1.1 hw₀.1.1 hc
    refine ⟨w', ?_, by rw [hw', h2], by rw [hw', h4], by rw [hw', h5]⟩
    rw [← hw', hdev, hdev, e1, e2] at h3
    simp only [add_assoc] at h3
    exact add_left_cancel h3
  obtain ⟨w₁, hw₁, -⟩ := hmove w₀ hw₀ 1
  set z := w₁ - w₀ with hz
  have hιz : I.G.secι b z = v := by
    rw [hz, map_sub, hw₁, one_smul, add_sub_cancel_left]
  have hmeas : MeasurableSet (I.G.Φ b ⁻¹' N) := I.G.measurable_Φ b hNm
  -- two points of the set on a line in the direction `z` coincide
  have hline : ∀ w ∈ I.G.Φ b ⁻¹' N, ∀ β : ℝ, w + β • z ∈ I.G.Φ b ⁻¹' N → β = 0 := by
    intro w hw β hw'
    obtain ⟨w'', h1, h2, h3, h4⟩ := hmove w hw β
    have e : w'' = w + β • z := hι (by rw [h1, map_add, map_smul, hιz])
    rw [e] at h2 h3 h4
    have x1 : xiCoord D₀ B α (I.G.Φ b w) = 0 := hw.2
    have x2 : xiCoord D₀ B α (I.G.Φ b (w + β • z)) = 0 := hw'.2
    unfold xiCoord at x1 x2
    rw [h3, h4, hBc _ _ h2] at x2
    have y1 := (mul_eq_zero.1 x1).resolve_left (Real.exp_pos _).ne'
    have y2 := (mul_eq_zero.1 x2).resolve_left (Real.exp_pos _).ne'
    have y3 : α * β = 0 := by linear_combination y2 - y1
    exact (mul_eq_zero.1 y3).resolve_left hα
  refine Measure.addHaar_eq_zero_of_disjoint_translates volume
    (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • z) ?_ ?_ hmeas
  · refine (Metric.isBounded_closedBall (x := (0 : Fin (I.G.V.dV - 1) → ℝ)) (r := ‖z‖)).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · intro n k hnk
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, w, hw, rfl⟩ ⟨a', ha', w', hw', he⟩
    obtain rfl : a = _ := ha
    obtain rfl : a' = _ := ha'
    simp only at he
    have e : w' = w + (((n : ℝ) + 1)⁻¹ - ((k : ℝ) + 1)⁻¹) • z := by
      rw [sub_smul, eq_sub_of_add_eq' he]
      abel
    have h0 := hline w hw _ (e ▸ hw')
    have h1 := inv_injective (sub_eq_zero.1 h0)
    exact hnk (Nat.cast_injective (add_right_cancel h1))

end Sat6L717
end Thm18
end RationalBilliards
