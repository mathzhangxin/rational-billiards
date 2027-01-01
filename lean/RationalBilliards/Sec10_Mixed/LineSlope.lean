/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.EnlargedFrames

/-!
# The slope of the mixed line depends only on the larger coset

"Keep as base `b` the label, component, second row and larger coset … This line depends only on
`b`" (tex 2593–2596): a translate of a measure has the same ray stabilizer (`rayStab_map_add`), so
the line is read from the measure on the larger coset (`CoordData.rayStab_zetaU_eq_cosetMeas`).
Lemma 7.14 and Corollary 7.15 at a stage, tex 4113–4114.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace MixedVscQ

open LabelMeas Centered

section Translate

variable {T : Type*} [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T]

lemma le_rayStab_map_add (ρ : Measure T) (t : T) :
    rayStab T ρ ≤ rayStab T (ρ.map (· + t)) := by
  intro w hw
  obtain ⟨c, hc, hc', h⟩ := hw
  refine ⟨c, hc, hc', ?_⟩
  change (ρ.map (· + t)).map (fun x => w + x) = c • ρ.map (· + t)
  change ρ.map (fun x => w + x) = c • ρ at h
  rw [Measure.map_map (measurable_const_add w) (measurable_add_const t)]
  have e : ((fun x => w + x) ∘ fun x => x + t) = (fun x => x + t) ∘ fun x => w + x := by
    funext x; simp [add_assoc]
  rw [e, ← Measure.map_map (measurable_add_const t) (measurable_const_add w), h,
    Measure.map_smul _ (measurable_add_const t).aemeasurable]

/-- **A translate of a measure has the same ray stabilizer** ("translation of a measure does not
change its translation group", tex 2595). -/
theorem rayStab_map_add [SecondCountableTopology T] (ρ : Measure T) (t : T) :
    rayStab T (ρ.map (· + t)) = rayStab T ρ := by
  refine le_antisymm ?_ (le_rayStab_map_add ρ t)
  have h := le_rayStab_map_add (ρ.map (· + t)) (-t)
  rwa [Measure.map_map (measurable_add_const _) (measurable_add_const _),
    show ((fun x => x + -t) ∘ fun x => x + t) = id from funext fun x => by simp,
    Measure.map_id] at h

/-- a positive finite multiple of a measure has the same ray stabilizer -/
theorem rayStab_smul (ρ : Measure T) {a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞) :
    rayStab T (a • ρ) = rayStab T ρ := by
  ext w
  exact preservesRay_smul_iff ha ha' (measurable_const_add w)

end Translate

end MixedVscQ

/-! ## The leaf of a larger coset, read without a centre -/

namespace Thm18

open Dynamics Moduli Centered LabelMeas Thm18.StratumInputs
open scoped Matrix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

namespace StratumInputs.CoordData

variable {I : StratumInputs 𝔐 μ} {dw dq : ℕ} (D : I.CoordData dw dq)
  (η : Measure (unitAreaLocus A))

/-- the chosen larger-coset kernel is carried by the fibres of `qc`, for every index -/
lemma dis_fiber (b : I.G.Cmp × (Fin I.G.V.dV → ℝ)) {S : Set (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    (hS : MeasurableSet S) (hb : b ∉ S) : (D.dis η).2 b (D.qc ⁻¹' S) = 0 := by
  unfold dis
  split_ifs with h
  · exact h.choose_spec.choose_spec.2.2.fiber b S hS hb
  · simp

/-- the absolute coordinates `L_{p'} x_{p'}` of a point (constant frame on the component) -/
noncomputable def absCoord (p' : I.G.Mt) : Ew dw × Tq dq :=
  convL dw dq (D.Lm p' *ᵥ (I.G.dev p').1)

lemma measurable_absCoord : Measurable D.absCoord :=
  (continuous_convL dw dq).measurable.comp (measurable_mulVec_gen D.measurable_Lm
    (measurable_fst.comp I.G.dev_cont.measurable))

/-- **The leaf of the larger coset `b`, read in the coordinates (7.3) of its own component, with
no centre** ("Disintegrate over the larger cosets parallel to `W⁺`", tex 2470): the chosen leaf
`(dis η).2 b` pushed by `p' ↦ L_{p'} x_{p'}`.  It is a function of `b` alone. -/
noncomputable def cosetLeaf (b : I.G.Cmp × (Fin I.G.V.dV → ℝ)) : Measure (Ew dw × Tq dq) :=
  ((D.dis η).2 b).map D.absCoord

/-- the centred leaf at `p` is the coset leaf translated by the coordinates of `p` -/
lemma θc_eq_map_cosetLeaf (I7 : Sec7Inputs I.G) (p : I.G.Mt) :
    D.θc η p = (D.cosetLeaf η (D.qc p)).map (· + -D.absCoord p) := by
  have := measurableEq_index I7
  unfold θc cosetLeaf
  rw [Measure.map_map (measurable_add_const _) D.measurable_absCoord]
  refine Measure.map_congr ?_
  have h0 : (D.dis η).2 (D.qc p) (D.qc ⁻¹' {D.qc p}ᶜ) = 0 :=
    D.dis_fiber η _ (measurableSet_singleton _).compl (fun h => h rfl)
  have hae : ∀ᵐ p' ∂((D.dis η).2 (D.qc p)), D.qc p' = D.qc p := by
    rw [ae_iff]
    exact h0
  filter_upwards [hae] with p' hp'
  have hc : I.G.comp p' = I.G.comp p := congrArg Prod.fst hp'
  change convL dw dq (D.Lm p *ᵥ ((I.G.dev p').1 - (I.G.dev p).1)) =
    convL dw dq (D.Lm p' *ᵥ (I.G.dev p').1) + -convL dw dq (D.Lm p *ᵥ (I.G.dev p).1)
  rw [D.Lm_eq_of_comp hc, Matrix.mulVec_sub, map_sub, sub_eq_add_neg]

/-- at a good centre, the coset leaf is the centred leaf translated in the quotient coordinate
only (flat volume along `W`, `CoordData.flat_all`) -/
lemma cosetLeaf_eq_map_snd (I7 : Sec7Inputs I.G) {p : I.G.Mt} (hp : D.Good η p) :
    D.cosetLeaf η (D.qc p) = (D.θc η p).map fun z => (z.1, z.2 + (D.absCoord p).2) := by
  have h1 : (D.θc η p).map (· + D.absCoord p) = D.cosetLeaf η (D.qc p) := by
    rw [D.θc_eq_map_cosetLeaf η I7 p, Measure.map_map (measurable_add_const _)
      (measurable_add_const _)]
    have e : ((· + D.absCoord p) ∘ (· + -D.absCoord p)) = (id : Ew dw × Tq dq → Ew dw × Tq dq) :=
      funext fun z => by simp
    rw [e, Measure.map_id]
  have e2 : (· + D.absCoord p) = (fun z : Ew dw × Tq dq => (z.1, z.2 + (D.absCoord p).2)) ∘
      (· + ((D.absCoord p).1, (0 : Tq dq))) := by
    funext z
    simp only [Function.comp_apply, Prod.fst_add, Prod.snd_add, add_zero]
    rfl
  rw [← h1, e2, ← Measure.map_map (measurable_fst.prodMk (measurable_snd.add_const _))
    (measurable_add_const _), D.flat_all η hp]

/-- **The normalized measure on `W⁺/W` of the larger coset `b`** (as `CoordData.ζ₀`, but from the
coset leaf `cosetLeaf`, with no centre). -/
noncomputable def cosetQuot (b : I.G.Cmp × (Fin I.G.V.dV → ℝ)) : Measure (Tq dq) :=
  normalize (quotMeas (volume : Measure (Ew dw)) (D.cosetLeaf η b))

/-- the indices whose normalized coset measure is finite on balls -/
def cosetFin : Set (I.G.Cmp × (Fin I.G.V.dV → ℝ)) :=
  {b | ∀ n : ℕ, D.cosetQuot η b (Metric.closedBall 0 n) < ∞}

/-- **The coset measure `ρ_b`**: `cosetQuot` where it is finite on balls, the point mass at `0` (a
discrete ray) elsewhere, so that it is always Radon. -/
noncomputable def cosetMeas : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure (Tq dq) :=
  haveI := Classical.decPred (· ∈ D.cosetFin η)
  (D.cosetFin η).piecewise (D.cosetQuot η) fun _ => Measure.dirac 0

/-- **(a) The line depends only on the larger coset** (tex 2593–2596: "Keep as base `b` the
label, component, second row and larger coset … This line depends only on `b`"; tex 2595:
translation of a measure does not change its translation group): at a retained centre `p`, the
ray stabilizer of the centred measure `θ_x` is that of the coset measure `ρ_{qc p}`. -/
theorem rayStab_zetaU_eq_cosetMeas (I7 : Sec7Inputs I.G) {p : I.G.Mt} (hp : p ∈ D.GsetU η) :
    rayStab (Tq dq) (D.zetaU η p) = rayStab (Tq dq) (D.cosetMeas η (D.qc p)) := by
  classical
  have hG := D.GoodU_one η hp
  have hfin : ∀ n : ℕ, D.ζ₀ η p (Metric.closedBall 0 n) < ∞ := by simpa using (hp 1).2
  set Qp := quotMeas (volume : Measure (Ew dw)) (D.θc η p) with hQp
  set c2 := (D.absCoord p).2
  have hcosetQuot : D.cosetQuot η (D.qc p) = normalize (Qp.map (· + c2)) := by
    rw [cosetQuot, D.cosetLeaf_eq_map_snd η I7 hG, StageMixedV7.quotMeas_map_snd_add]
  obtain ⟨a, ha0, hat, ha⟩ := normalize_eq Qp
  obtain ⟨a', ha'0, ha't, ha'⟩ := normalize_eq (Qp.map (· + c2))
  have hζ : D.ζ₀ η p = a • Qp := ha
  -- `cosetQuot (qc p)` is finite on balls
  have hQfin : ∀ n : ℕ, Qp (Metric.closedBall 0 n) < ∞ := by
    intro n
    have h := hfin n
    rw [hζ, smul_apply, smul_eq_mul] at h
    rcases ENNReal.mul_lt_top_iff.1 h with h' | h' | h'
    · exact h'.2
    · exact absurd h' ha0
    · rw [h']; exact ENNReal.zero_lt_top
  have hmem : D.qc p ∈ D.cosetFin η := by
    intro n
    obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) + ‖c2‖)
    rw [hcosetQuot, ha', smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_add_const _) Metric.isClosed_closedBall.measurableSet]
    refine ENNReal.mul_lt_top ha't.lt_top ((measure_mono ?_).trans_lt (hQfin N))
    intro x hx
    rw [mem_preimage, mem_closedBall_zero_iff] at hx
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ = ‖(x + c2) - c2‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x + c2‖ + ‖c2‖ := norm_sub_le _ _
      _ ≤ N := by linarith
  rw [D.zetaU_of_mem η hp, hζ, cosetMeas, Set.piecewise_eq_of_mem _ _ _ hmem, hcosetQuot, ha',
    MixedVscQ.rayStab_smul _ ha0 hat, MixedVscQ.rayStab_smul _ ha'0 ha't,
    MixedVscQ.rayStab_map_add]

end StratumInputs.CoordData

/-! ## The scalar `vscQ` of the mixed line, constructed -/

namespace StratumInputs

variable (I : StratumInputs 𝔐 μ) {dw dq : ℕ}

/-- the point mass at `0` has no line in its ray stabilizer -/
lemma not_mixC_dirac {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [MeasurableSpace Q]
    [BorelSpace Q] [SecondCountableTopology Q] {q : Q}
    (h : lineal (rayStab (ℝ × Q) (Measure.dirac (0 : ℝ × Q))) =
      Submodule.span ℝ {((1 : ℝ), q)}) : False := by
  have hmem : ((1 : ℝ), q) ∈ lineal (rayStab (ℝ × Q) (Measure.dirac (0 : ℝ × Q))) := by
    rw [h]; exact Submodule.mem_span_singleton_self _
  have h1 : ((1 : ℝ), q) ∈ rayStab (ℝ × Q) (Measure.dirac (0 : ℝ × Q)) :=
    lineal_le _ hmem
  have h0 := eq_zero_of_preservesRay_dirac (v := ((1 : ℝ), q)) h1
  have := congrArg Prod.fst h0
  simp at this

end StratumInputs

end Thm18

end RationalBilliards
