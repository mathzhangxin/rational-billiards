/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.LengthTestSources

/-!
# The numbers of the length test of the mixed case

`LenNum`: a compact set of end lifts and four numbers ("fix the compact bounds"); `LenNum.chart`:
the compact data of the length test from them (tex 4377–4404).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Mix

open Thm18 Dynamics Moduli Sat10Mix FlatGr

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- the frames with entries at most `R` and Gram determinant at least `δ` -/
def frBox (n k : ℕ) (R δ : ℝ) : Set (Fin n → Fin k → ℝ) :=
  {E | (∀ i j, |E i j| ≤ R) ∧ δ ≤ ((Matrix.of E).transpose * Matrix.of E).det}

lemma continuous_gram (n k : ℕ) :
    Continuous fun E : Fin n → Fin k → ℝ => ((Matrix.of E).transpose * Matrix.of E).det := by
  have h : Continuous fun E : Fin n → Fin k → ℝ => Matrix.of E := continuous_id
  exact (h.matrix_transpose.matrix_mul h).matrix_det

theorem isCompact_frBox (n k : ℕ) (R δ : ℝ) : IsCompact (frBox n k R δ) := by
  have h1 : IsCompact (Set.pi univ fun _ : Fin n => Set.pi univ fun _ : Fin k => Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun E hE i _ j _ => abs_le.1 (hE.1 i j)
  have h2 : IsClosed {E : Fin n → Fin k → ℝ | ∀ i j, |E i j| ≤ R} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (continuous_abs.comp ((continuous_apply j).comp (continuous_apply i)))
        continuous_const
  exact h2.inter (isClosed_le continuous_const (continuous_gram n k))

theorem frBox_inj {n k : ℕ} {R δ : ℝ} (hδ : 0 < δ) {E : Fin n → Fin k → ℝ}
    (hE : E ∈ frBox n k R δ) : Function.Injective (Matrix.of E).mulVec := by
  have hu : IsUnit ((Matrix.of E).transpose * Matrix.of E).det :=
    (hδ.trans_le hE.2).ne'.isUnit
  intro a b hab
  have h1 := congrArg (fun v => ((Matrix.of E).transpose * Matrix.of E)⁻¹ *ᵥ
    ((Matrix.of E).transpose *ᵥ v)) hab
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using h1

/-- **The numbers of the compact data of the length test** ("fix the compact bounds", tex 4402):
* `Lc, hLc` (C): a compact set of end lifts ("on compact endpoint restrictions", tex 1810–1812);
* `RE, δE, hδE` (C): the bounds of the flat frames of `F(x)`;
* `Cc` (C): the bound of the covectors; `Cq, hCq` (C): that of the factor `Ω(p̂, q_j)` and of its
  reciprocal ("This factor and its reciprocal are bounded on the retained patches", tex 4210–4213).
-/
structure LenNum (I : StratumInputs 𝔐 μ) where
  Lc : Set I.G.Mt
  hLc : IsCompact Lc
  RE : ℝ
  δE : ℝ
  hδE : 0 < δE
  Cc : ℝ
  Cq : ℝ
  hCq : 0 < Cq

/-- **The compact data of the length test** from the numbers -/
noncomputable def LenNum.chart {I : StratumInputs 𝔐 μ} (C : LenNum I) (l : ℕ) : LenChart I l where
  𝒴 := C.Lc
  pm :=
    haveI := isCompact_iff_compactSpace.1 C.hLc
    haveI : TopologicalSpace.MetrizableSpace C.Lc :=
      TopologicalSpace.metrizableSpace_of_t3_secondCountable _
    (TopologicalSpace.metrizableSpaceMetric C.Lc).toPseudoMetricSpace
  Kc := univ
  hKc := by
    have := isCompact_iff_compactSpace.1 C.hLc
    exact isCompact_univ
  Ψ := Subtype.val
  hΨ := continuous_subtypeVal.continuousOn
  KE := frBox _ _ C.RE C.δE
  hKE := isCompact_frBox _ _ _ _
  hinj := fun _ hE => frBox_inj C.hδE hE
  Cc := max C.Cc 0
  hCc := le_max_right _ _
  Cq := C.Cq
  hCq := C.hCq
  Lc := C.Lc
  hLc := C.hLc

end Sat14Mix
end RationalBilliards
