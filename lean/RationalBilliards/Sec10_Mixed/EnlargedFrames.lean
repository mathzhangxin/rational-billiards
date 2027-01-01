/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.StageTestObjects

/-!
# The projection onto the column space of a frame, and enlarged frames

`projM`: the orthogonal projection onto the column space of a frame, as a matrix; `snocCol`: a
frame with one more column, for the plane enlarged by the mixed vector (tex 2585–2609, 4119–4124).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageMixedV7

/-! ## The projection onto the column space of a frame -/

section Proj

variable {n ι κ : Type*} [Fintype n] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- the orthogonal projection onto the column space of a frame (`0` if the Gram matrix is
singular, by the convention `A⁻¹ = 0`) -/
noncomputable def projM (Z : Matrix n ι ℝ) : Matrix n n ℝ := Z * ((Zᵀ * Z)⁻¹ * Zᵀ)

lemma projM_submatrix (Z : Matrix n κ ℝ) (σ : ι ≃ κ) :
    projM (Z.submatrix id σ) = projM Z := by
  have h1 : (Z.submatrix id σ)ᵀ * Z.submatrix id σ = (Zᵀ * Z).submatrix σ σ := by
    rw [Matrix.transpose_submatrix]
    exact Matrix.submatrix_mul_equiv Zᵀ Z σ (Equiv.refl n) σ
  rw [projM, projM, h1, Matrix.inv_submatrix_equiv, Matrix.transpose_submatrix]
  rw [show ((Zᵀ * Z)⁻¹.submatrix σ σ * Zᵀ.submatrix σ id) =
      ((Zᵀ * Z)⁻¹ * Zᵀ).submatrix σ id from
    Matrix.submatrix_mul_equiv _ _ σ σ (Equiv.refl n)]
  exact Matrix.submatrix_mul_equiv Z _ id σ id

end Proj

/-! ## The coordinate data of the sections enlarged by the mixed line -/

section Enlarged

open Thm18 Thm18.StratumInputs Dynamics Moduli Centered LabelMeas Units2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

/-- a matrix with one more column `v` -/
noncomputable def snocCol {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (v : Fin r → ℝ) :
    Matrix (Fin r) (Fin (c + 1)) ℝ :=
  Matrix.of fun i => Fin.snoc (α := fun _ => ℝ) (fun k => M i k) (v i)

lemma snocCol_mulVec {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (v : Fin r → ℝ)
    (x : Fin (c + 1) → ℝ) :
    snocCol M v *ᵥ x = M *ᵥ (fun k => x k.castSucc) + x (Fin.last c) • v := by
  funext i
  simp [snocCol, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]

variable {dw dq dq' : ℕ} (Dl : I.CoordData dw dq) (lv : I.G.Cmp → Fin dq → ℝ)
  (hlv : Measurable lv) (B : Matrix (Fin dq) (Fin dq') ℝ)

variable {B lv} (hd : dq = dq' + 1)
  (hB : ∀ b, Function.Injective fun x : ℝ × (Fin dq' → ℝ) => x.1 • lv b + B *ᵥ x.2)

/-! ### The quotient measure under translations of the quotient coordinate -/

omit [hS : IsAbelianStratum g κ A] in
lemma quotMeas_map_snd_add {G T : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    [BorelSpace G] [NormedAddCommGroup T] [MeasurableSpace T] [MeasurableAdd T]
    (μG : Measure G) (θ : Measure (G × T)) (u : T) :
    quotMeas μG (θ.map fun z => (z.1, z.2 + u)) = (quotMeas μG θ).map (· + u) := by
  have hg : Measurable fun z : G × T => (z.1, z.2 + u) :=
    measurable_fst.prodMk (measurable_snd.add_const u)
  have hb : Measurable fun z : G × T => bump μG z.1 := (measurable_bump μG).comp measurable_fst
  ext B hB
  rw [Measure.map_apply (measurable_add_const u) hB, quotMeas, quotMeas,
    Measure.map_apply measurable_snd hB,
    Measure.map_apply measurable_snd (measurable_add_const u hB),
    withDensity_apply _ (measurable_snd hB),
    withDensity_apply _ (measurable_snd (measurable_add_const u hB)),
    setLIntegral_map (measurable_snd hB) hb hg]
  rfl

end Enlarged

end StageMixedV7
end RationalBilliards
