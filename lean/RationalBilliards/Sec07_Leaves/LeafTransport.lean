/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.JointDisintegration
import RationalBilliards.Sec07_Leaves.L717_ErgodicityStep

/-!
# Transport of the leaves of a fibre disintegration

"At earlier integer times the same identity follows by the linear push-forward on each coset" (tex
2609–2610). An injective map that respects the fibres almost everywhere carries leaves to positive
multiples of leaves (`MixedLeaf.ae_leaf_map_eq_smul`); the lifts of the labels of the two ends
correspond (`map_lift_of_label`); hence the statement for the joint leaves of the counting lifts
(`ae_hleaf_lcJ`) and formula (7.7) at the earlier points (`ae_h77_lcJ`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace RationalBilliards
namespace MixedLeaf

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableEq B]
  {m : Measure X} {π : X → B} {β : Measure B} {κ : B → Measure X}

open Classical in
/-- **Relabelling a disintegration**: if `ψ, φ : B → B` are measurable and `φ (ψ (π x)) = π x`
at almost every point, then `m` is disintegrated over `ψ ∘ π`, with the leaf `κ (φ c)` at every
label `c` with `ψ (φ c) = c` and the zero leaf elsewhere. -/
theorem relabel (h : IsFiberDisintegration m π β κ) {ψ φ : B → B} (hψ : Measurable ψ)
    (hφ : Measurable φ) (hinv : ∀ᵐ x ∂m, φ (ψ (π x)) = π x) :
    IsFiberDisintegration m (ψ ∘ π) ((β.restrict {b | φ (ψ b) = b}).map ψ)
      (fun c => if ψ (φ c) = c then κ (φ c) else 0) := by
  have hN : MeasurableSet {b : B | φ (ψ b) = b} := measurableSet_eq_fun (hφ.comp hψ) measurable_id
  have hC : MeasurableSet {c : B | ψ (φ c) = c} := measurableSet_eq_fun (hψ.comp hφ) measurable_id
  have happ : ∀ (c : B) (E : Set X), (if ψ (φ c) = c then κ (φ c) else 0) E =
      if ψ (φ c) = c then κ (φ c) E else 0 := fun c E => by
    split_ifs <;> simp
  have hleafm : ∀ E, MeasurableSet E → Measurable fun c =>
      (if ψ (φ c) = c then κ (φ c) else 0) E := fun E hE => by
    simp_rw [happ]
    exact Measurable.ite hC ((h.measurable_leaf E hE).comp hφ) measurable_const
  refine ⟨hψ.comp h.measurable_proj, hleafm, fun E hE => ?_, fun c A hA hc => ?_⟩
  · rw [lintegral_map (hleafm E hE) hψ]
    have h1 : ∫⁻ b in {b | φ (ψ b) = b}, (if ψ (φ (ψ b)) = ψ b then κ (φ (ψ b)) else 0) E ∂β =
        ∫⁻ b in {b | φ (ψ b) = b}, κ b E ∂β := by
      refine setLIntegral_congr_fun hN fun b hb => ?_
      have hb' : φ (ψ b) = b := hb
      simp only [hb', ↓reduceIte]
    rw [h1, h.setLIntegral_leaf hE hN]
    have h0 : m (π ⁻¹' {b | φ (ψ b) = b})ᶜ = 0 := ae_iff.1 hinv
    exact (measure_inter_conull h0).symm
  · rw [happ]
    split_ifs with hc'
    · refine h.fiber (φ c) (ψ ⁻¹' A) (hψ hA) ?_
      show ψ (φ c) ∉ A
      rw [hc']
      exact hc
    · rfl

/-- **Transport of the leaves by an injective map that respects the fibres almost everywhere.**
`(β, κ)` disintegrates `m` over `π`; `(β_Y, κ_Y)` disintegrates `m.map T` over `π`; `T` has the
measurable left inverse `T'`; the action of `T` on the labels is given almost everywhere by
measurable maps: `π (T x) = φ (π x)` and `π x = ψ (π (T x))`; `w` is a positive weight
integrable for `m.map T`.  Then, at `m`-almost every `x`, `κ_Y (π (T x)) = r • (κ (π x)).map T` with
`0 < r < ∞`. -/
theorem ae_leaf_map_eq_smul [MeasurableSpace.CountablyGenerated X]
    (h : IsFiberDisintegration m π β κ) {T T' : X → X} (hT : Measurable T) (hT' : Measurable T')
    (hinv : ∀ y, T' (T y) = y)
    {βY : Measure B} {κY : B → Measure X} (hY : IsFiberDisintegration (m.map T) π βY κY)
    {φ ψ : B → B} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hTφ : ∀ᵐ x ∂m, π (T x) = φ (π x)) (hTψ : ∀ᵐ x ∂m, π x = ψ (π (T x)))
    {w : X → ℝ≥0∞} (hw : Measurable w) (hw0 : ∀ x, w x ≠ 0) (hwtop : ∀ x, w x ≠ ∞)
    (hwm : ∫⁻ x, w x ∂(m.map T) ≠ ∞) :
    ∀ᵐ x ∂m, ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧ κY (π (T x)) = r • (κ (π x)).map T := by
  classical
  have hπ := h.measurable_proj
  -- the two relations at the points of the image measure
  have hA : ∀ᵐ y ∂(m.map T), π (T' y) = ψ (π y) ∧ φ (ψ (π y)) = π y := by
    refine (ae_map_iff hT.aemeasurable ?_).2 ?_
    · exact (measurableSet_eq_fun (hπ.comp hT') (hψ.comp hπ)).inter
        (measurableSet_eq_fun (hφ.comp (hψ.comp hπ)) hπ)
    · filter_upwards [hTφ, hTψ] with x h1 h2
      rw [hinv x]
      exact ⟨h2, by rw [← h2, h1]⟩
  have D1 := Cosets.disint_map_of_leftInverse h hT hT' hinv
  have Dψ := relabel hY hψ hφ (hA.mono fun y hy => hy.2)
  have hG : MeasurableSet {y | π (T' y) = ψ (π y)} :=
    measurableSet_eq_fun (hπ.comp hT') (hψ.comp hπ)
  have hGc : (m.map T) {y | π (T' y) = ψ (π y)}ᶜ = 0 := ae_iff.1 (hA.mono fun y hy => hy.1)
  have D2 := Thm18.CaseMeas.disint_restrict Dψ hG hGc (hπ.comp hT') (fun y hy => hy)
  have key := Thm18.CaseMeas.ae_eq_smul_pos D2 D1 hw hw0 hwtop hwm
  have hnull := Thm18.CaseMeas.ae_leaf_null hY hG.compl hGc
  have hall : ∀ᵐ y ∂(m.map T), ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
      κY (π y) = r • (κ (π (T' y))).map T := by
    filter_upwards [key, hA, hnull] with y ⟨r, hr0, hrt, hr⟩ ⟨h1, h2⟩ h3
    refine ⟨r, hr0, hrt, ?_⟩
    simp only [Function.comp_apply] at hr
    rw [h1] at hr
    simp only [↓reduceIte, h2] at hr
    have h5 : ∀ᵐ a ∂κY (π y), a ∈ {y | π (T' y) = ψ (π y)} := ae_iff.2 h3
    rw [← h1, Measure.restrict_eq_self_of_ae_mem h5] at hr
    exact hr
  have := ae_of_ae_map hT.aemeasurable hall
  filter_upwards [this] with x ⟨r, hr0, hrt, hr⟩
  exact ⟨r, hr0, hrt, by rwa [hinv x] at hr⟩

omit [MeasurableEq B] in
/-- a disintegration of `m` gives a disintegration of `c • m`, with the base measure `c • β` and
the same leaves -/
theorem smul_base (h : IsFiberDisintegration m π β κ) (c : ℝ≥0∞) :
    IsFiberDisintegration (c • m) π (c • β) κ :=
  ⟨h.measurable_proj, h.measurable_leaf, fun E hE => by
    rw [FunLike.coe_smul, Pi.smul_apply, h.measure_eq E hE, lintegral_smul_measure], h.fiber⟩

/-- **Formula (7.7) passes to a positive multiple of the leaf, with a finite constant**: if
`l = c • (Θ(l) ⊗ du).map Ψ` (formula (7.7), tex 2685–2690, with `Θ(l) = theta77 φ Ψ l`) and
`l_J = r • l`, `0 < r < ∞`, then `l_J = c • (Θ(l_J) ⊗ du).map Ψ` (`theta77` is homogeneous), and
`c ≠ ∞` as soon as `l_J ≠ 0` integrates some positive weight finitely. -/
theorem h77_of_smul {E M : Type*} [TopologicalSpace E] [MeasurableSpace E] [TopologicalSpace M]
    [MeasurableSpace M] {w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞) {Ψ : E × (Fin w → ℝ) → M}
    (hΨ : Measurable Ψ) {l lJ : Measure M} {r c : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ∞)
    (hJ : lJ = r • l)
    (h77 : l = c • ((Meas77.theta77 φ Ψ l).prod (volume : Measure (Fin w → ℝ))).map Ψ)
    {wt : M → ℝ≥0∞} (hwt : Measurable wt) (hw0 : ∀ x, wt x ≠ 0) (hfin : ∫⁻ x, wt x ∂lJ ≠ ∞)
    (hne : lJ ≠ 0) :
    c ≠ ∞ ∧ lJ = c • ((Meas77.theta77 φ Ψ lJ).prod (volume : Measure (Fin w → ℝ))).map Ψ := by
  have e1 : ((Meas77.theta77 φ Ψ lJ).prod (volume : Measure (Fin w → ℝ))).map Ψ =
      r • ((Meas77.theta77 φ Ψ l).prod (volume : Measure (Fin w → ℝ))).map Ψ := by
    rw [hJ, Thm18.CanonData.theta77_smul φ Ψ l hr, Measure.prod_smul_left,
      Measure.map_smul _ hΨ.aemeasurable]
  have e2 : lJ = c • r • ((Meas77.theta77 φ Ψ l).prod (volume : Measure (Fin w → ℝ))).map Ψ := by
    rw [smul_comm, ← h77, hJ]
  refine ⟨?_, by rw [e1]; exact e2⟩
  rintro rfl
  apply hne
  have h1 : ∫⁻ x, wt x ∂lJ = ⊤ * (r * ∫⁻ x, wt x
      ∂(((Meas77.theta77 φ Ψ l).prod (volume : Measure (Fin w → ℝ))).map Ψ)) := by
    rw [e2, lintegral_smul_measure, lintegral_smul_measure]
    rfl
  have h2 : ∫⁻ x, wt x
      ∂(((Meas77.theta77 φ Ψ l).prod (volume : Measure (Fin w → ℝ))).map Ψ) = 0 := by
    by_contra h
    exact hfin (by rw [h1, ENNReal.top_mul (mul_ne_zero hr0 h)])
  have h3 : ((Meas77.theta77 φ Ψ l).prod (volume : Measure (Fin w → ℝ))).map Ψ = 0 := by
    have h4 := (lintegral_eq_zero_iff hwt).1 h2
    refine Measure.measure_univ_eq_zero.1 (measure_mono_null (fun x _ => ?_) (ae_iff.1 h4))
    exact hw0 x
  rw [e2, h3, smul_zero, smul_zero]

section Stratum

open Dynamics Moduli Thm18 Thm18.StratumInputs Thm18.CanonData
open scoped MatrixGroups

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}
  {B : Type} [MeasurableSpace B] [MeasurableSpace.CountablyGenerated B] [MeasurableEq B]
  {qc : I.G.Mt → B}

/-- **the lifts of the labels of the two ends**: if the label of the terminal point is the image of
the label of the earlier point under `a_t` (the labels are transported by the flow, tex 2609–2610),
the counting lift of the terminal label is the image of the lift of the earlier label under
`γ ∘ a_t`, for every deck element `γ` (`Cover.lift_map_smul`; the counting lift is deck invariant,
`map_lift_deckEquiv`). -/
theorem map_lift_of_label {ηe ηY : Measure (unitAreaLocus A)} (γ : I.G.Γ) (t : ℝ)
    (hlab : ηe.map (fun x => SL2.aSL t • x) = ηY) :
    (I.G.lift ηe).map (fun q => γ • SL2.aSL t • q) = I.G.lift ηY := by
  have ha : Measurable fun q : I.G.Mt => SL2.aSL t • q :=
    I.G.act_cont.measurable.comp (measurable_const.prodMk measurable_id)
  have hγ : Measurable fun q : I.G.Mt => γ • q := (I.G.deck_cont γ).measurable
  have e : (fun q : I.G.Mt => γ • SL2.aSL t • q) =
      (fun q : I.G.Mt => γ • q) ∘ fun q => SL2.aSL t • q := rfl
  rw [e, ← Measure.map_map hγ ha, ← I.G.lift_map_smul, hlab]
  exact map_lift_deckEquiv ηY γ

/-- **The input `hleaf` of the transport rule at almost every earlier point, for the joint leaves
`lcJ`** ("equivariance of the coordinates and of the disintegrations", tex 2621–2622). For finite
labels `η_e`, `η_Y`, a deck element `γ`, a time `t`, `g = γ ∘ a_t`:
* `hlift`: `(lift η_e).map g = c • lift η_Y`, `0 < c < ∞` (for `η_Y = η_e.map a_t`:
  `map_lift_of_label`, `c = 1`);
* `hTφ`, `hTψ` (D/G): `g` and `g⁻¹` act on the index of the larger cosets through measurable maps
  `φ, ψ`, at almost every point. Conclusion: at almost every `q` of the lift of `η_e`,
  `lcJ η_Y (qc (g q)) = r • (lcJ η_e (qc q)).map g` with `0 < r < ∞`.  Uses that `lcJ η`
  disintegrates the lift of every finite label (`isFiberDisintegration_lcJ`) and the uniqueness of
  the leaves up to a factor (`CaseMeas.ae_eq_smul_pos`, through `ae_leaf_map_eq_smul`). -/
theorem ae_hleaf_lcJ (I7 : Sec7Inputs I.G) (hqc : Measurable qc)
    (ηe ηY : Measure (unitAreaLocus A)) [IsFiniteMeasure ηe] [IsFiniteMeasure ηY]
    (γ : I.G.Γ) (t : ℝ) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hlift : (I.G.lift ηe).map (fun q => γ • SL2.aSL t • q) = c • I.G.lift ηY)
    {φ ψ : B → B} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hTφ : ∀ᵐ q ∂(I.G.lift ηe), qc (γ • SL2.aSL t • q) = φ (qc q))
    (hTψ : ∀ᵐ q ∂(I.G.lift ηe), qc q = ψ (qc (γ • SL2.aSL t • q))) :
    ∀ᵐ q ∂(I.G.lift ηe), ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
      lcJ I I7 hqc ηY (qc (γ • SL2.aSL t • q)) =
        r • (lcJ I I7 hqc ηe (qc q)).map fun q => γ • SL2.aSL t • q := by
  have := I7.standardBorel
  have he := isFiberDisintegration_lcJ I7 hqc ηe
  have hY : IsFiberDisintegration ((I.G.lift ηe).map fun q => γ • SL2.aSL t • q) qc
      (c • betaLc I7 hqc ηY) (lcJ I I7 hqc ηY) := by
    rw [hlift]
    exact smul_base (isFiberDisintegration_lcJ I7 hqc ηY) c
  have hT : Measurable fun q : I.G.Mt => γ • SL2.aSL t • q :=
    (I.G.deck_cont γ).measurable.comp
      (I.G.act_cont.measurable.comp (measurable_const.prodMk measurable_id))
  have hT' : Measurable fun q : I.G.Mt => SL2.aSL (-t) • γ⁻¹ • q :=
    (I.G.act_cont.measurable.comp (measurable_const.prodMk measurable_id)).comp
      (I.G.deck_cont γ⁻¹).measurable
  have hinv : ∀ q : I.G.Mt, SL2.aSL (-t) • γ⁻¹ • γ • SL2.aSL t • q = q := fun q => by
    rw [inv_smul_smul, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  have hwm : ∫⁻ q, wJ I I7 q ∂((I.G.lift ηe).map fun q => γ • SL2.aSL t • q) ≠ ∞ := by
    rw [hlift, lintegral_smul_measure]
    exact ENNReal.mul_ne_top hc
      (ne_top_of_le_ne_top (measure_ne_top ηY univ) (lintegral_wJ_le I7 ηY))
  exact ae_leaf_map_eq_smul he hT hT' hinv hY hφ hψ hTφ hTψ (measurable_wJ I7) (wJ_ne_zero I7)
    (wJ_ne_top I7) hwm

/-- **The input `h77` of the transport rule at almost every earlier point, for the joint leaves
`lcJ`** (formula (7.7), tex 2685–2690): from the statement for the per-label leaves `lcOf`, with a
constant `c ≠ ∞` and `Θ = theta77 φ (Ψ q) (lcJ η (qc q))`, which is finite on compact sets. Uses
`CanonData.ae_lcJ_eq_smul_lcOf` and that almost every leaf is nonzero and integrates the weight
`wJ` finitely. -/
theorem ae_h77_lcJ (I7 : Sec7Inputs I.G) (hqc : Measurable qc)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞)
    {Ψ : I.G.Mt → E × (Fin w → ℝ) → I.G.Mt} (hΨ : ∀ q, Measurable (Ψ q))
    (h77S : ∀ᵐ q ∂(I.G.lift η), ∃ c : ℝ≥0∞, StratumInputs.lcOf I qc η (qc q) =
      c • ((Meas77.theta77 φ (Ψ q) (StratumInputs.lcOf I qc η (qc q))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ q)) :
    ∀ᵐ q ∂(I.G.lift η), ∃ c : ℝ≥0∞, c ≠ ∞ ∧ lcJ I I7 hqc η (qc q) =
      c • ((Meas77.theta77 φ (Ψ q) (lcJ I I7 hqc η (qc q))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ q) := by
  have hJ := isFiberDisintegration_lcJ I7 hqc η
  have hwm : ∫⁻ q, wJ I I7 q ∂(I.G.lift η) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top η univ) (lintegral_wJ_le I7 η)
  filter_upwards [h77S, ae_lcJ_eq_smul_lcOf I7 hqc η, CaseMeas.ae_leaf_ne_zero hJ,
    CaseMeas.ae_lintegral_ne_top hJ (measurable_wJ I7) hwm] with q ⟨c, hc⟩ ⟨r, hr0, hr, hrl⟩ h1 h2
  exact ⟨c, h77_of_smul φ (hΨ q) hr0 hr hrl hc (measurable_wJ I7) (wJ_ne_zero I7) h2 h1⟩

end Stratum

end MixedLeaf
end RationalBilliards
