/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.LabelNullMeasurability
import RationalBilliards.Sec07_Leaves.CoordinateData

/-!
# Measurable projections and frames of the relative stabilizer

The relative stabilizer `S(η) ⊂ K` (Definition 7.4) is a parameter of the coordinate data (7.3).
From the joint measurability of `{(z, v) | v ∈ S(f z)}` this file gets a measurable orthogonal
projection (`projS`), a Borel frame of `S(f z)` of the right rank, and with it frames of the
paper's stage planes that are Borel in the label and the centre.
-/

open MeasureTheory Set
open RationalBilliards FlatGr Matrix

namespace RationalBilliards.MeasFrames

variable {N : ℕ}

/-- a matrix whose columns lie in `S` has range in `S` -/
theorem range_le_of_cols {P : Matrix (Fin N) (Fin N) ℝ} {S : Submodule ℝ (Fin N → ℝ)}
    (h : ∀ j, Pᵀ j ∈ S) : LinearMap.range P.mulVecLin ≤ S := by
  rw [Matrix.range_mulVecLin]
  exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h j)

/-- the columns of a matrix lie in its range -/
theorem cols_mem_range (P : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    Pᵀ j ∈ LinearMap.range P.mulVecLin := by
  rw [Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- `Q P = P` when the range of `P` lies in that of the orthogonal projection `Q` -/
theorem mul_eq_of_range_le {P Q : Matrix (Fin N) (Fin N) ℝ} (hQ : IsOrthProj Q)
    (h : LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin) : Q * P = P := by
  refine mat_ext_mulVec fun v => ?_
  obtain ⟨w, hw⟩ := h ⟨v, rfl⟩
  change Q *ᵥ w = P *ᵥ v at hw
  rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, hQ.idem]

/-- two orthogonal projections with the same range are equal -/
theorem eq_of_range_eq {P Q : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (h : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin) : P = Q := by
  have h1 : Q * P = P := mul_eq_of_range_le hQ h.le
  have h2 : P * Q = Q := mul_eq_of_range_le hP h.ge
  calc P = (Q * P)ᵀ := by rw [h1, hP.symm]
    _ = P * Q := by rw [Matrix.transpose_mul, hP.symm, hQ.symm]
    _ = Q := h2

/-- every subspace is the range of an orthogonal projection of trace its dimension
(`projOf` of a basis) -/
theorem exists_grSet_range (S : Submodule ℝ (Fin N → ℝ)) :
    ∃ P, P ∈ grSet N (Module.finrank ℝ S) ∧ LinearMap.range P.mulVecLin = S := by
  set b := Module.finBasis ℝ S
  let M : Matrix (Fin N) (Fin (Module.finrank ℝ S)) ℝ :=
    Matrix.of fun i j => (b j : Fin N → ℝ) i
  have hMv : ∀ c, M *ᵥ c = ((∑ j, c j • b j : S) : Fin N → ℝ) := fun c => by
    funext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Submodule.coe_sum,
      Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hinj : Function.Injective M.mulVec := by
    intro c c' hc
    rw [hMv, hMv, ← Module.Basis.equivFun_symm_apply, ← Module.Basis.equivFun_symm_apply] at hc
    exact b.equivFun.symm.injective (Subtype.ext hc)
  have hM : 0 < gramDet M := (gramDet_pos_iff M).2 hinj
  have hmem := projOf_mem hM
  refine ⟨projOf M, hmem, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨v, rfl⟩
    change projOf M *ᵥ v ∈ S
    have : projOf M *ᵥ v = M *ᵥ (((Mᵀ * M)⁻¹ * Mᵀ) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, projOf, Matrix.mul_assoc]
    rw [this, hMv]
    exact Submodule.coe_mem _
  · exact finrank_range_of_isOrthProj hmem.1 hmem.2

/-- the orthogonal projection onto a subspace -/
noncomputable def projS (S : Submodule ℝ (Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℝ :=
  (exists_grSet_range S).choose

/-- `P_S` is an orthogonal projection of trace `dim S` -/
theorem projS_mem (S : Submodule ℝ (Fin N → ℝ)) :
    projS S ∈ grSet N (Module.finrank ℝ S) :=
  (exists_grSet_range S).choose_spec.1

/-- the range of `P_S` is `S` -/
theorem range_projS (S : Submodule ℝ (Fin N → ℝ)) :
    LinearMap.range (projS S).mulVecLin = S :=
  (exists_grSet_range S).choose_spec.2

/-- `P_S` is the orthogonal projection with range `S` -/
theorem projS_eq_of {S : Submodule ℝ (Fin N → ℝ)} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsOrthProj P) (h : LinearMap.range P.mulVecLin = S) : projS S = P :=
  eq_of_range_eq (projS_mem S).1 hP ((range_projS S).trans h.symm)

/-- characterization used for measurability -/
theorem projS_eq_iff {S : Submodule ℝ (Fin N → ℝ)} {P : Matrix (Fin N) (Fin N) ℝ} :
    projS S = P ↔ P ∈ grSet N (Module.finrank ℝ S) ∧ ∀ j, Pᵀ j ∈ S := by
  constructor
  · rintro rfl
    refine ⟨projS_mem S, fun j => ?_⟩
    have := cols_mem_range (projS S) j
    rwa [range_projS] at this
  · rintro ⟨hP, hc⟩
    refine projS_eq_of hP.1 (Submodule.eq_of_le_of_finrank_eq (range_le_of_cols hc) ?_)
    rw [finrank_range_of_isOrthProj hP.1 hP.2]

/-! ### The complement of a subspace inside a larger one -/

/-- `P_K P_S = P_S` for `S ≤ K` -/
theorem projS_mul_of_le {S K : Submodule ℝ (Fin N → ℝ)} (h : S ≤ K) :
    projS K * projS S = projS S :=
  mul_eq_of_range_le (projS_mem K).1 (by rw [range_projS, range_projS]; exact h)

/-- `P_S P_K = P_S` for `S ≤ K` -/
theorem projS_mul_of_le' {S K : Submodule ℝ (Fin N → ℝ)} (h : S ≤ K) :
    projS S * projS K = projS S := by
  have := congrArg Matrix.transpose (projS_mul_of_le h)
  rwa [Matrix.transpose_mul, (projS_mem S).1.symm, (projS_mem K).1.symm] at this

/-- `P_K - P_S` is the orthogonal projection onto the orthogonal complement of `S` in `K`:
an orthogonal projection of trace `dim K - dim S`, with range in `K` meeting `S` only in `0`. -/
theorem compl_spec {S K : Submodule ℝ (Fin N → ℝ)} (h : S ≤ K) :
    projS K - projS S ∈ grSet N (Module.finrank ℝ K - Module.finrank ℝ S) ∧
      LinearMap.range (projS K - projS S).mulVecLin ≤ K ∧
      LinearMap.range (projS K - projS S).mulVecLin ⊓ S = ⊥ := by
  have hK := projS_mem K
  have hS := projS_mem S
  have h1 := projS_mul_of_le h
  have h2 := projS_mul_of_le' h
  have hle : Module.finrank ℝ S ≤ Module.finrank ℝ K := Submodule.finrank_mono h
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [Matrix.transpose_sub, hK.1.symm, hS.1.symm]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hK.1.idem, hS.1.idem, h1, h2]
    abel
  · rw [Matrix.trace_sub, hK.2, hS.2, Nat.cast_sub hle]
  · rintro _ ⟨v, rfl⟩
    have : (projS K - projS S) *ᵥ v ∈ LinearMap.range (projS K).mulVecLin := by
      refine ⟨(projS K - projS S) *ᵥ v, ?_⟩
      change projS K *ᵥ ((projS K - projS S) *ᵥ v) = (projS K - projS S) *ᵥ v
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hK.1.idem, h1]
    rwa [range_projS] at this
  · rw [eq_bot_iff]
    rintro _ ⟨⟨v, rfl⟩, hv⟩
    change (projS K - projS S) *ᵥ v ∈ S at hv
    change (projS K - projS S) *ᵥ v = 0
    have hv' : (projS K - projS S) *ᵥ v ∈ LinearMap.range (projS S).mulVecLin := by
      rw [range_projS]; exact hv
    obtain ⟨w, hw⟩ := hv'
    change projS S *ᵥ w = (projS K - projS S) *ᵥ v at hw
    have : projS S *ᵥ ((projS K - projS S) *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, h2, hS.1.idem, sub_self, Matrix.zero_mulVec]
    rw [← hw, Matrix.mulVec_mulVec, hS.1.idem, hw] at this
    exact this

/-! ### Measurability -/

section Meas

set_option linter.unusedSectionVars false

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  (S : Z → Submodule ℝ (Fin N → ℝ))

/-- `dim S(z) ≥ k` iff some linearly independent `k`-tuple lies in `S(z)` -/
theorem le_finrank_eq_image (k : ℕ) :
    {z | k ≤ Module.finrank ℝ (S z)} = Prod.fst '' {q : Z × (Fin k → Fin N → ℝ) |
      LinearIndependent ℝ q.2 ∧ ∀ j, q.2 j ∈ S q.1} := by
  ext z
  simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  exact (LabelMeas.exists_linearIndependent_iff_le_finrank (S z) k).symm

/-- `dim S(z) ≤ N` -/
theorem finrank_le (z : Z) : Module.finrank ℝ (S z) ≤ N := by
  have := Submodule.finrank_le (S z)
  rwa [Module.finrank_fin_fun] at this

/-- the preimage of a set of matrices under `z ↦ P_{S(z)}`, through projections of sets that
are Borel as soon as the family `S` is -/
theorem preimage_projS_eq (U : Set (Matrix (Fin N) (Fin N) ℝ)) :
    (fun z => projS (S z)) ⁻¹' U = ⋃ k : Fin (N + 1), ({z | Module.finrank ℝ (S z) = k} ∩
      Prod.fst '' {q : Z × Matrix (Fin N) (Fin N) ℝ |
        q.2 ∈ grSet N k ∧ (∀ j, q.2ᵀ j ∈ S q.1) ∧ q.2 ∈ U}) := by
  ext z
  simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_image, Prod.exists,
    exists_and_right, exists_eq_right]
  constructor
  · intro hz
    refine ⟨⟨Module.finrank ℝ (S z), Nat.lt_succ_of_le (finrank_le S z)⟩, rfl, projS (S z),
      ?_⟩
    obtain ⟨h1, h2⟩ := projS_eq_iff.1 (rfl : projS (S z) = projS (S z))
    exact ⟨h1, h2, hz⟩
  · rintro ⟨k, hk, P, hP, hc, hU⟩
    have : projS (S z) = P := projS_eq_iff.2 ⟨by rw [hk]; exact hP, hc⟩
    rwa [this]

variable {S} (hS : MeasurableSet {q : Z × (Fin N → ℝ) | q.2 ∈ S q.1})
include hS

/-- the independent `k`-tuples in `S(z)` form a Borel set -/
theorem measurableSet_tuples (k : ℕ) :
    MeasurableSet {q : Z × (Fin k → Fin N → ℝ) |
      LinearIndependent ℝ q.2 ∧ ∀ j, q.2 j ∈ S q.1} := by
  have hli : MeasurableSet {q : Z × (Fin k → Fin N → ℝ) | LinearIndependent ℝ q.2} :=
    measurable_snd (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Fin N → ℝ)
      (ι := Fin k)).measurableSet
  have hall : {q : Z × (Fin k → Fin N → ℝ) | ∀ j, q.2 j ∈ S q.1} =
      ⋂ j, (fun q : Z × (Fin k → Fin N → ℝ) => (q.1, q.2 j)) ⁻¹'
        {q | q.2 ∈ S q.1} := by
    ext q; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [show {q : Z × (Fin k → Fin N → ℝ) |
      LinearIndependent ℝ q.2 ∧ ∀ j, q.2 j ∈ S q.1} =
    {q | LinearIndependent ℝ q.2} ∩ {q | ∀ j, q.2 j ∈ S q.1} from rfl, hall]
  exact hli.inter (MeasurableSet.iInter fun j => measurable_fst.prodMk
    ((measurable_pi_apply j).comp measurable_snd) hS)

/-- the matrices with columns in `S(z)` form a Borel set -/
theorem measurableSet_cols :
    MeasurableSet {q : Z × Matrix (Fin N) (Fin N) ℝ | ∀ j, q.2ᵀ j ∈ S q.1} := by
  have : {q : Z × Matrix (Fin N) (Fin N) ℝ | ∀ j, q.2ᵀ j ∈ S q.1} =
      ⋂ j, (fun q : Z × Matrix (Fin N) (Fin N) ℝ => (q.1, q.2ᵀ j)) ⁻¹'
        {q | q.2 ∈ S q.1} := by
    ext q; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [this]
  refine MeasurableSet.iInter fun j => (measurable_fst.prodMk ?_) hS
  exact Measurable.of_eval fun i =>
    (measurable_snd.eval_matrix : Measurable fun q : Z × Matrix (Fin N) (Fin N) ℝ => q.2 i j)

variable (ν : Measure Z) [IsFiniteMeasure ν]

/-- `{z | dim S(z) ≥ k}` is `ν`-null measurable (an analytic set) -/
theorem nullMeasurableSet_le_finrank (k : ℕ) :
    NullMeasurableSet {z | k ≤ Module.finrank ℝ (S z)} ν := by
  rw [le_finrank_eq_image]
  exact StratumMixed.Analytic.nullMeasurableSet_of_analyticSet
    ((measurableSet_tuples hS k).analyticSet_image measurable_fst) ν

/-- `{z | dim S(z) = k}` is `ν`-null measurable -/
theorem nullMeasurableSet_finrank_eq (k : ℕ) :
    NullMeasurableSet {z | Module.finrank ℝ (S z) = k} ν := by
  have : {z | Module.finrank ℝ (S z) = k} =
      {z | k ≤ Module.finrank ℝ (S z)} \ {z | k + 1 ≤ Module.finrank ℝ (S z)} := by
    ext z; simp only [mem_ofPred_eq, Set.mem_sdiff]; omega
  rw [this]
  exact (nullMeasurableSet_le_finrank hS ν k).diff (nullMeasurableSet_le_finrank hS ν (k + 1))

/-- **The orthogonal projection onto a Borel family of subspaces is null measurable**:
`z ↦ P_{S(z)}` has `ν`-null measurable preimages of Borel sets (for any finite `ν`). -/
theorem nullMeasurable_projS : NullMeasurable (fun z => projS (S z)) ν := by
  intro U hU
  rw [preimage_projS_eq]
  refine NullMeasurableSet.iUnion fun k => (nullMeasurableSet_finrank_eq hS ν k).inter ?_
  refine StratumMixed.Analytic.nullMeasurableSet_of_analyticSet
    (MeasurableSet.analyticSet_image ?_ measurable_fst) ν
  exact (measurable_snd (isClosed_grSet (N := N) k).measurableSet).inter
    ((measurableSet_cols hS).inter (measurable_snd hU))

/-- `z ↦ P_{S(z)}` is `ν`-a.e. measurable -/
theorem aemeasurable_projS : AEMeasurable (fun z => projS (S z)) ν :=
  (nullMeasurable_projS hS ν).aemeasurable

/-- **Borel modification.** For every finite `ν` there is a Borel map `P` with values orthogonal
projections everywhere and `P z = P_{S(z)}` for `ν`-a.e. `z`. -/
theorem exists_measurable_projS : ∃ P : Z → Matrix (Fin N) (Fin N) ℝ, Measurable P ∧
    (∀ z, IsOrthProj (P z)) ∧ ∀ᵐ z ∂ν, P z = projS (S z) := by
  classical
  obtain ⟨g, hgm, hae⟩ := aemeasurable_projS hS ν
  have hO : MeasurableSet {z | IsOrthProj (g z)} :=
    hgm (isClosed_isOrthProj (N := N)).measurableSet
  refine ⟨{z | IsOrthProj (g z)}.piecewise g 0, hgm.piecewise hO measurable_const, fun z => ?_,
    ?_⟩
  · by_cases hz : IsOrthProj (g z)
    · rw [Set.piecewise_eq_of_mem _ _ _ hz]; exact hz
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz]
      exact ⟨by simp, by simp⟩
  · filter_upwards [hae] with z hz
    have hz' : IsOrthProj (g z) := by rw [← hz]; exact (projS_mem (S z)).1
    rw [Set.piecewise_eq_of_mem _ _ _ hz', hz]

/-- the Borel version of `z ↦ P_{S(z)}` chosen for `ν` -/
noncomputable def projM : Z → Matrix (Fin N) (Fin N) ℝ :=
  (exists_measurable_projS hS ν).choose

theorem measurable_projM : Measurable (projM hS ν) :=
  (exists_measurable_projS hS ν).choose_spec.1

theorem ae_projM_eq : ∀ᵐ z ∂ν, projM hS ν z = projS (S z) :=
  (exists_measurable_projS hS ν).choose_spec.2.2

/-- **A Borel frame of `S(z)` with `k` columns**: the chosen columns (`colFrame`) of the Borel
projection. -/
noncomputable def frM (k : ℕ) (z : Z) : Matrix (Fin N) (Fin k) ℝ := colFrame k (projM hS ν z)

theorem measurable_frM (k : ℕ) : Measurable (frM hS ν k) :=
  (measurable_colFrame k).comp (measurable_projM hS ν)

/-- for `ν`-a.e. `z`: if `dim S(z) = k`, the frame spans `S(z)` and is injective -/
theorem ae_frM : ∀ᵐ z ∂ν, ∀ k, Module.finrank ℝ (S z) = k →
    LinearMap.range (frM hS ν k z).mulVecLin = S z ∧
      Function.Injective (frM hS ν k z).mulVec := by
  filter_upwards [ae_projM_eq hS ν] with z hz k hk
  have hmem : projM hS ν z ∈ grSet N k := by rw [hz, ← hk]; exact projS_mem (S z)
  refine ⟨?_, colFrame_injective hmem.1 hmem.2⟩
  have := range_colFrame (⟨projM hS ν z, hmem⟩ : Gr N k)
  simp only at this
  rw [frM, this, hz, range_projS]

/-- **A Borel frame of the complement of `S(z)` in a fixed `K ⊇ S(z)`** with `m` columns:
the chosen columns of `P_K - P`. -/
noncomputable def cfrM (K : Submodule ℝ (Fin N → ℝ)) (m : ℕ) (z : Z) :
    Matrix (Fin N) (Fin m) ℝ :=
  colFrame m (projS K - projM hS ν z)

theorem measurable_cfrM (K : Submodule ℝ (Fin N → ℝ)) (m : ℕ) :
    Measurable (cfrM hS ν K m) :=
  (measurable_colFrame m).comp (measurable_const.sub (measurable_projM hS ν))

/-- for `ν`-a.e. `z`: if `S(z) ≤ K` and `m = dim K - dim S(z)`, the complement frame is
injective, lies in `K` and meets `S(z)` only in `0` (the properties of the frame of
`Q = K ⊖ S` used in the paper) -/
theorem ae_cfrM (K : Submodule ℝ (Fin N → ℝ)) : ∀ᵐ z ∂ν, ∀ m, S z ≤ K →
    m = Module.finrank ℝ K - Module.finrank ℝ (S z) →
    Function.Injective (cfrM hS ν K m z).mulVec ∧ (∀ c, cfrM hS ν K m z *ᵥ c ∈ K) ∧
      LinearMap.range (cfrM hS ν K m z).mulVecLin ⊓ S z = ⊥ := by
  filter_upwards [ae_projM_eq hS ν] with z hz m hSK hm
  obtain ⟨hmem, hK, hbot⟩ := compl_spec hSK
  rw [← hz, ← hm] at hmem
  rw [← hz] at hK hbot
  have hsub : LinearMap.range (cfrM hS ν K m z).mulVecLin ≤
      LinearMap.range (projS K - projM hS ν z).mulVecLin := by
    rintro _ ⟨c, rfl⟩; exact colFrame_mem _ c
  refine ⟨colFrame_injective hmem.1 hmem.2, fun c => hK (hsub ⟨c, rfl⟩), ?_⟩
  exact eq_bot_iff.2 ((inf_le_inf_right _ hsub).trans hbot.le)

end Meas

end RationalBilliards.MeasFrames

/-! ## The relative stabilizer -/

namespace RationalBilliards
namespace Thm18
namespace StratumInputs

open MeasureTheory Filter Set Matrix
open scoped ENNReal MatrixGroups
open Dynamics Moduli FlatGr CD2 LabelNullMeasS MeasFrames

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)
  [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G)
  {f : unitAreaLocus A → Measure (unitAreaLocus A)} (hf : Measurable f)
  (hf1 : ∀ z, f z univ ≤ 1) (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]

/-- **A Borel frame of `S(f z)` with `s` columns** (for the finite measure `ν` on the points):
Borel in `z`, and a basis of `S(f z)` for `ν`-a.e. `z` with `dim S(f z) = s`. -/
noncomputable def SfrM (s : ℕ) : unitAreaLocus A → Matrix (Fin I.G.V.dV) (Fin s) ℝ :=
  frM (S := fun z => I.relStab (f z)) (measurableSet_relStab I I7 hf hf1) ν s

theorem measurable_SfrM (s : ℕ) : Measurable (I.SfrM I7 hf hf1 ν s) :=
  measurable_frM _ ν s

theorem ae_SfrM : ∀ᵐ z ∂ν, ∀ s, Module.finrank ℝ (I.relStab (f z)) = s →
    LinearMap.range (I.SfrM I7 hf hf1 ν s z).mulVecLin = I.relStab (f z) ∧
      Function.Injective (I.SfrM I7 hf hf1 ν s z).mulVec :=
  ae_frM (S := fun z => I.relStab (f z)) (measurableSet_relStab I I7 hf hf1) ν

/-- **A Borel frame of `Q = K ⊖ S(f z)` with `r - s` columns**. -/
noncomputable def ιQM (s : ℕ) :
    unitAreaLocus A → Matrix (Fin I.G.V.dV) (Fin (I.G.V.r - s)) ℝ :=
  cfrM (S := fun z => I.relStab (f z)) (measurableSet_relStab I I7 hf hf1) ν I.G.V.K (I.G.V.r - s)

theorem measurable_ιQM (s : ℕ) : Measurable (I.ιQM I7 hf hf1 ν s) :=
  measurable_cfrM _ ν _ _

/-- the Borel `Q` frame has, for `ν`-a.e. `z` with `dim S(f z) = s`, the properties of
`ιQr_spec` (Definition 7.4: `Q = K ⊖ S(η)`) -/
theorem ae_ιQM : ∀ᵐ z ∂ν, ∀ s, Module.finrank ℝ (I.relStab (f z)) = s →
    Function.Injective (Matrix.mulVecLin (I.ιQM I7 hf hf1 ν s z)) ∧
      (∀ q, I.ιQM I7 hf hf1 ν s z *ᵥ q ∈ I.G.V.K) ∧
      LinearMap.range (Matrix.mulVecLin (I.ιQM I7 hf hf1 ν s z)) ⊓ I.relStab (f z) = ⊥ := by
  filter_upwards [ae_cfrM (S := fun z => I.relStab (f z)) (measurableSet_relStab I I7 hf hf1)
    ν I.G.V.K] with z hz s hs
  exact hz _ (I.relStab_le_K (f z)) (by rw [I.finrank_K, hs])

/-! ### Stage frames with an arbitrary frame of `S(η)` -/

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)

/-- the positive stage frame `[F | Ê_ℓ | y]` built from any frame `F` (`WposF` is the case
`F = Sfr η s`) -/
noncomputable def WposG {s : ℕ} (F : Matrix (Fin I.G.V.dV) (Fin s) ℝ) (ℓ : ℕ) (p : I.G.Mt) :
    Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 1)) ℝ :=
  MixedCase.snocCol (appendCols F (I.ptLift FI Fl ℓ p)) (I.G.dev p).2

theorem WposG_mulVec {s : ℕ} (F : Matrix (Fin I.G.V.dV) (Fin s) ℝ) (ℓ : ℕ) (p : I.G.Mt)
    (c : Fin (s + ℓ + 1) → ℝ) :
    I.WposG FI Fl F ℓ p *ᵥ c = F *ᵥ (fun j => c (Fin.castAdd ℓ j).castSucc) +
      I.relPl FI Fl ℓ p *ᵥ
        Fin.snoc (fun j => c (Fin.natAdd s j).castSucc) (c (Fin.last _)) := by
  rw [WposG, snocCol_mulVec, appendCols_mulVec, relPl, snocCol_mulVec]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  abel

/-- `range [F | Ê_ℓ | y] = range F ⊔ (ℝy + Ê_ℓ)` -/
theorem range_WposG {s : ℕ} (F : Matrix (Fin I.G.V.dV) (Fin s) ℝ) (ℓ : ℕ) (p : I.G.Mt) :
    LinearMap.range (I.WposG FI Fl F ℓ p).mulVecLin =
      LinearMap.range F.mulVecLin ⊔ LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    change I.WposG FI Fl F ℓ p *ᵥ c ∈ _
    rw [WposG_mulVec]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  · refine sup_le ?_ ?_
    · rintro _ ⟨a, rfl⟩
      refine ⟨Fin.snoc (Fin.append a 0) 0, ?_⟩
      change I.WposG FI Fl F ℓ p *ᵥ _ = F *ᵥ a
      rw [WposG_mulVec]
      have e1 : (fun j => (Fin.snoc (Fin.append a 0) 0 : Fin (s + ℓ + 1) → ℝ)
          (Fin.castAdd ℓ j).castSucc) = a := by
        funext j; simp
      have e2 : (Fin.snoc (fun j => (Fin.snoc (Fin.append a 0) 0 : Fin (s + ℓ + 1) → ℝ)
          (Fin.natAdd s j).castSucc) ((Fin.snoc (Fin.append a 0) 0 : Fin (s + ℓ + 1) → ℝ)
            (Fin.last _)) : Fin (ℓ + 1) → ℝ) = 0 := by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Fin.snoc_last, Pi.zero_apply]
        · simp only [Fin.snoc_castSucc, Fin.append_right, Pi.zero_apply]
      rw [e1, e2, Matrix.mulVec_zero, add_zero]
    · rintro _ ⟨c, rfl⟩
      refine ⟨Fin.snoc (Fin.append 0 (fun j => c j.castSucc)) (c (Fin.last ℓ)), ?_⟩
      change I.WposG FI Fl F ℓ p *ᵥ _ = I.relPl FI Fl ℓ p *ᵥ c
      rw [WposG_mulVec]
      have e1 : (fun j => (Fin.snoc (Fin.append 0 (fun j => c j.castSucc)) (c (Fin.last ℓ)) :
          Fin (s + ℓ + 1) → ℝ) (Fin.castAdd ℓ j).castSucc) = 0 := by
        funext j; simp
      have e2 : (Fin.snoc (fun j => (Fin.snoc (Fin.append 0 (fun j => c j.castSucc))
          (c (Fin.last ℓ)) : Fin (s + ℓ + 1) → ℝ) (Fin.natAdd s j).castSucc)
          ((Fin.snoc (Fin.append 0 (fun j => c j.castSucc)) (c (Fin.last ℓ)) :
            Fin (s + ℓ + 1) → ℝ) (Fin.last _)) : Fin (ℓ + 1) → ℝ) = c := by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, Fin.append_right]
      rw [e1, e2, Matrix.mulVec_zero, zero_add]

/-- the stage frame built from any injective frame of `S(η)` has full rank over the good
locus (as `gramDet_WposF_pos`) -/
theorem gramDet_WposG_pos {s : ℕ} {F : Matrix (Fin I.G.V.dV) (Fin s) ℝ}
    {η : Measure (unitAreaLocus A)} (hF : LinearMap.range F.mulVecLin = I.relStab η)
    (hinj : Function.Injective F.mulVec) {ℓ : ℕ} (hℓ : ℓ ≤ I.G.V.N - 2) {p : I.G.Mt}
    (hp : I.G.pr p ∈ I.G.good) : 0 < gramDet (I.WposG FI Fl F ℓ p) := by
  refine (gramDet_pos_iff _).2 fun c c' hcc => ?_
  rw [← sub_eq_zero, ← Matrix.mulVec_sub, WposG_mulVec] at hcc
  set d := c - c'
  have hS : F *ᵥ (fun j => d (Fin.castAdd ℓ j).castSucc) ∈ I.G.V.K :=
    I.relStab_le_K η (by rw [← hF]; exact ⟨_, rfl⟩)
  have habs := congrArg I.G.V.absP hcc
  rw [map_add, map_zero, show I.G.V.absP _ = 0 from hS, zero_add] at habs
  have h2 := I.relPl_absP_injective FI Fl ℓ hℓ hp _ habs
  rw [h2, Matrix.mulVec_zero, add_zero] at hcc
  have h1 := hinj (hcc.trans (Matrix.mulVec_zero _).symm)
  rw [← sub_eq_zero]
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have := congrFun h2 (Fin.last ℓ)
    simp only [Fin.snoc_last, Pi.zero_apply] at this
    exact this
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact congrFun h1 j
    · have := congrFun h2 j.castSucc
      simp only [Fin.snoc_castSucc, Pi.zero_apply] at this
      exact this

/-- **The positive stage frame built from the Borel frame of `S(f z)`**, as a function of
`(z, p)` -/
noncomputable def WposFM (s ℓ : ℕ) (q : unitAreaLocus A × I.G.Mt) :
    Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 1)) ℝ :=
  I.WposG FI Fl (I.SfrM I7 hf hf1 ν s q.1) ℓ q.2

/-- **joint measurability** of the stage frame in the point `z` (through the label `f z`) and
the center `p` -/
theorem measurable_WposFM (hFl : ∀ k hk, Measurable (Fl k hk)) (s ℓ : ℕ) :
    Measurable (I.WposFM I7 hf hf1 ν FI Fl s ℓ) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [WposFM, WposG, MixedCase.snocCol_last]
    exact (measurable_pi_apply i).comp
      (measurable_snd.comp (I.G.dev_cont.measurable.comp measurable_snd))
  · simp only [WposFM, WposG, MixedCase.snocCol_castSucc, appendCols, Matrix.of_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact ((I.measurable_SfrM I7 hf hf1 ν s).comp measurable_fst).eval_matrix
    · simp only [Fin.append_right]
      exact ((I.measurable_ptLift FI Fl hFl ℓ).comp measurable_snd).eval_matrix

/-- for `ν`-a.e. `z` with `dim S(f z) = s`, at every center: the Borel stage frame spans the
same subspace as the paper's frame `WposF (f z)` (namely `S(f z) ⊔ (ℝy + Ê_ℓ)`), and it has
full rank over the good locus -/
theorem ae_WposFM : ∀ᵐ z ∂ν, ∀ s, Module.finrank ℝ (I.relStab (f z)) = s → ∀ ℓ p,
    LinearMap.range (I.WposFM I7 hf hf1 ν FI Fl s ℓ (z, p)).mulVecLin =
      LinearMap.range (I.WposF FI Fl (f z) s ℓ p).mulVecLin ∧
    (ℓ ≤ I.G.V.N - 2 → I.G.pr p ∈ I.G.good →
      0 < gramDet (I.WposFM I7 hf hf1 ν FI Fl s ℓ (z, p))) := by
  filter_upwards [I.ae_SfrM I7 hf hf1 ν] with z hz s hs ℓ p
  obtain ⟨hr, hinj⟩ := hz s hs
  refine ⟨?_, fun hℓ hp => I.gramDet_WposG_pos FI Fl hr hinj hℓ hp⟩
  rw [WposFM, range_WposG, hr, I.range_WposF FI Fl hs]

end StratumInputs
end Thm18
end RationalBilliards
