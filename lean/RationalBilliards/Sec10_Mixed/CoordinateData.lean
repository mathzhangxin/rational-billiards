/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.VectorTransport
import RationalBilliards.Sec07_Leaves.StageDataBorel

/-!
# The coordinate data of the mixed case with `Q = K ⊖ S`

For the canonical data of a label: the frame of `Q` is orthogonal to `S(η)`, that is `Q = K ⊖ S`
(`orthQ_DposC`, tex 4103), and the direction `e` has bounded length (`eucl_e_DposC_le`), at almost
every label.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat12Mix

section Mat

open MeasFrames FlatGr

variable {N : ℕ}

/-- the chosen columns are columns of the matrix, or zero -/
lemma colFrame_col (k : ℕ) (P : Matrix (Fin N) (Fin N) ℝ) (j : Fin k) :
    (∃ i, (colFrame k P).col j = P.col i) ∨ (colFrame k P).col j = 0 := by
  classical
  unfold colFrame colAt
  split
  · rename_i σ _
    exact Or.inl ⟨σ j, rfl⟩
  · exact Or.inr rfl

/-- the vectors spanned by the chosen columns are in the range -/
lemma dot_colFrame_eq_zero {P : Matrix (Fin N) (Fin N) ℝ} {v : Fin N → ℝ}
    (h : ∀ i, v ⬝ᵥ P.col i = 0) (k : ℕ) (c : Fin k → ℝ) : v ⬝ᵥ (colFrame k P *ᵥ c) = 0 := by
  have e : colFrame k P *ᵥ c = ∑ j, c j • (colFrame k P).col j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [e, dotProduct_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [dotProduct_smul]
  rcases colFrame_col k P j with ⟨i, hi⟩ | h0
  · rw [hi, h i, smul_zero]
  · rw [h0, dotProduct_zero, smul_zero]

/-- a column of an orthogonal projection has length at most one -/
lemma eucl_col_le {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P) (i : Fin N) :
    eucl (P.col i) ≤ 1 := by
  have h1 : P.col i ⬝ᵥ P.col i = P i i := by
    have h2 := congrFun (congrFun hP.idem i) i
    rw [Matrix.mul_apply] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : P i k = P k i := congrFun (congrFun hP.symm k) i
    rw [h3]; rfl
  have h4 : P i i * P i i ≤ P.col i ⬝ᵥ P.col i :=
    Finset.single_le_sum (f := fun k => P.col i k * P.col i k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [h1] at h4
  have h5 : 0 ≤ P i i := h1 ▸ Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h6 : P i i ≤ 1 := by nlinarith
  rw [eucl, h1]
  exact Real.sqrt_le_one.2 h6

/-- a vector of `S ⊆ K` is orthogonal to the columns of `P_K - P_S` -/
lemma dot_col_compl {S K : Submodule ℝ (Fin N → ℝ)} (h : S ≤ K) {v : Fin N → ℝ} (hv : v ∈ S)
    (i : Fin N) : v ⬝ᵥ (projS K - projS S).col i = 0 := by
  have h1 : ∀ {T : Submodule ℝ (Fin N → ℝ)}, v ∈ T → v ⬝ᵥ (projS T).col i = v i := fun {T} ht => by
    have h2 : projS T *ᵥ v = v := by
      rw [← range_projS T] at ht
      obtain ⟨w, rfl⟩ := ht
      show projS T *ᵥ (projS T *ᵥ w) = projS T *ᵥ w
      rw [Matrix.mulVec_mulVec, (projS_mem T).1.idem]
    have h3 := congrFun h2 i
    rw [← h3, dotProduct_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h4 : projS T i k = projS T k i := congrFun (congrFun (projS_mem T).1.symm k) i
    exact congrArg (· * v k) h4.symm
  have e : (projS K - projS S).col i = (projS K).col i - (projS S).col i := rfl
  rw [e, dotProduct_sub, h1 (h hv), h1 hv, sub_self]

end Mat

open Dynamics Moduli Thm18 Thm18.StratumInputs CaseParam Thm18.BoxFlow Sat10Mix
open CanonStage CanonData GeomCoords FlatGr CanonFr CanonStageData CaseQFree CD2 CanonPlanes
open MeasFrames

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

variable [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
  (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk))

/-- **the direction `e` of the canonical data has length at most `2`**, at every label and point: it
is a column of the difference of two orthogonal projections -/
theorem eucl_e_DposC_le (s ℓ : ℕ) (η : Measure (unitAreaLocus A)) (p : I.G.Mt) :
    eucl (((DposC I7 ρ GD FI Fl hFl s ℓ).D η).e p) ≤ 2 := by
  have key : ∀ P P' : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ, IsOrthProj P → IsOrthProj P' →
      eucl (colFrame 1 (P' - P) *ᵥ fun _ => (1 : ℝ)) ≤ 2 := fun P P' hP hP' => by
    have e : (colFrame 1 (P' - P) *ᵥ fun _ => (1 : ℝ)) = (colFrame 1 (P' - P)).col 0 := by
      ext i
      simp [Matrix.mulVec, dotProduct]
    rw [e]
    rcases colFrame_col 1 (P' - P) 0 with ⟨i, hi⟩ | h0
    · have h1 : (P' - P).col i = P'.col i + (-1 : ℝ) • P.col i := by
        ext k; simp [Matrix.col_apply, sub_eq_add_neg]
      rw [hi, h1]
      refine (Sat11Mix.eucl_add_le' _ _).trans ?_
      rw [Sat11Mix.eucl_smul, abs_neg, abs_one, one_mul]
      have := eucl_col_le hP i
      have := eucl_col_le hP' i
      linarith
    · rw [h0, eucl_eq_norm, WithLp.toLp_zero, norm_zero]
      exact zero_le_two
  exact key _ _ (isOrthProj_cnProj I7 GD measurable_id _ _)
    (isOrthProj_cnProj I7 GD measurable_id _ _)

/-- **`Q = K ⊖ S` for the canonical data** (tex 4103), at almost every label -/
theorem orthQ_DposC {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hρ : ρ = ν.map (fun z => codeL I (lab z))) (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (s ℓ : ℕ) :
    ∀ᵐ η ∂(ν.map lab), Module.finrank ℝ (I.relStab η) = s →
      OrthQ I η ((DposC I7 ρ GD FI Fl hFl s ℓ).D η) := by
  have hc : Measurable (codeL I) := measurable_codeL (I := I)
  have e : ν.map (fun z => codeL I (lab z)) = (ν.map lab).map (codeL I) :=
    (Measure.map_map hc hlab).symm
  obtain rfl : ρ = (ν.map lab).map (codeL I) := hρ.trans e
  have h1 := ae_projM_eq (S := fun x => I.relStab (decT I x)) (measurableSet_relStab_decT I7)
    ((ν.map lab).map (codeL I))
  filter_upwards [ae_of_ae_map hc.aemeasurable h1, Top38D.ae_map_SfrC I7 _ hlab hρ hP] with
    η h2 hη _ v hv z
  have := hη.1
  have he : decT I (codeL I η) = η := decT_codeL (I := I) η
  show v ⬝ᵥ (colFrame _ (projS I.G.V.K - projM _ _ (codeL I η)) *ᵥ z) = 0
  rw [h2, he]
  exact dot_colFrame_eq_zero (dot_col_compl (I.relStab_le_K _) hv) _ _

variable (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

end Sat12Mix
end RationalBilliards
