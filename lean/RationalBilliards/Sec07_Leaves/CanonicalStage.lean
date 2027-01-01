/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L716_Boxes
import RationalBilliards.Sec07_Leaves.F77_Coordinates
import RationalBilliards.Sec07_Leaves.GoodCenters

/-!
# Canonical stage objects: normalized component, normalized directions, shortest representatives

The normalized component `cn q` (tex 2673–2678), the projection off the range of a frame
(`offProj`), and the shortest representative of a direction modulo `W⁺` (`shortDir`): measurable
choices of the frames and directions of a stage, constant on the components.
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace CanonStage

open Dynamics Moduli GeomCoords

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}

/-! ## 1. The normalized component -/

variable (I) in
/-- the normalized component -/
noncomputable def cn (q : I.G.Mt) : I.G.Cmp := I.G.comp (Z0 I q)

lemma measurable_cn : Measurable (cn I) := I.G.measurable_comp.comp measurable_Z0

lemma cn_aSL (t : ℝ) (q : I.G.Mt) : cn I (SL2.aSL t • q) = cn I q := by
  rw [cn, Z0_aSL, cn]

lemma cn_Z0 (q : I.G.Mt) : cn I (Z0 I q) = cn I q := cn_aSL _ q

lemma cn_eq_of_comp {q q' : I.G.Mt} (h : I.G.comp q = I.G.comp q') : cn I q = cn I q' := by
  have hn : nrm I q = nrm I q' := by simp only [nrm, I.G.comp_fiber q q' h]
  rw [cn, cn, Z0, Z0, I.G.comp_a, I.G.comp_a, hn, h]

/-! ## 2. Flow-invariant coordinate data -/

variable {dw dq : ℕ}

/-- the diagonal rescaling of the `y` column of the frame `Z` -/
noncomputable def yScale (s : ℝ) : Matrix (StratumInputs.IZ dw dq) (StratumInputs.IZ dw dq) ℝ :=
  Matrix.diagonal fun j => Sum.elim (Sum.elim (fun _ => s) fun _ => 1) (fun _ => 1) j

lemma det_yScale (s : ℝ) : (yScale (dw := dw) (dq := dq) s).det = s := by
  rw [yScale, Matrix.det_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp

/-- **the frame at the normalized center** of data invariant under `q ↦ Z0 q` -/
lemma Z_Z0 (D : I.CoordData dw dq) (q : I.G.Mt) (hA : D.A (Z0 I q) = D.A q)
    (he : D.e (Z0 I q) = D.e q) :
    D.Z (Z0 I q) = D.Z q * yScale (Real.exp (-nrm I q)) := by
  ext i j
  rw [yScale, Matrix.mul_diagonal]
  rcases j with (u | k) | (u | k)
  · simp only [StratumInputs.CoordData.Z, Matrix.of_apply, Sum.elim_inl, dev_Z0, Pi.smul_apply,
      smul_eq_mul]
    ring
  · simp [StratumInputs.CoordData.Z, hA]
  · simp [StratumInputs.CoordData.Z, he]
  · simp [StratumInputs.CoordData.Z]

lemma gram_Z0 (D : I.CoordData dw dq) (q : I.G.Mt) (hA : D.A (Z0 I q) = D.A q)
    (he : D.e (Z0 I q) = D.e q) :
    (D.Z (Z0 I q)).transpose * D.Z (Z0 I q) =
      yScale (Real.exp (-nrm I q)) * ((D.Z q).transpose * D.Z q) *
        yScale (Real.exp (-nrm I q)) := by
  rw [Z_Z0 D q hA he, Matrix.transpose_mul, yScale, Matrix.diagonal_transpose]
  simp only [Matrix.mul_assoc]

/-- fullness of the frame does not change under normalization -/
lemma full_Z0_iff (D : I.CoordData dw dq) (q : I.G.Mt) (hA : D.A (Z0 I q) = D.A q)
    (he : D.e (Z0 I q) = D.e q) : D.Full (Z0 I q) ↔ D.Full q := by
  unfold StratumInputs.CoordData.Full
  rw [gram_Z0 D q hA he, Matrix.det_mul, Matrix.det_mul, det_yScale]
  have h : Real.exp (-nrm I q) ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · intro h1 h2; exact h1 (by rw [h2]; ring)
  · intro h1 h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h h4
      · exact h1 h4
    · exact h h3

/-- the orthogonal projection onto the range of a frame does not see an invertible change of
frame `Z ↦ Z S` -/
lemma proj_mul_unit {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (Z : Matrix n k ℝ)
    (S : Matrix k k ℝ) (hS : IsUnit S.det) :
    Z * S * ((Z * S).transpose * (Z * S))⁻¹ * (Z * S).transpose =
      Z * ((Z.transpose * Z)⁻¹ * Z.transpose) := by
  have hST : IsUnit S.transpose.det := by rwa [Matrix.det_transpose]
  rw [Matrix.transpose_mul, show S.transpose * Z.transpose * (Z * S) =
      S.transpose * (Z.transpose * Z) * S by simp only [Matrix.mul_assoc],
    Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have h1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS
  have h2 : S.transpose⁻¹ * S.transpose = 1 := Matrix.nonsing_inv_mul _ hST
  calc Z * S * (S⁻¹ * ((Z.transpose * Z)⁻¹ * S.transpose⁻¹)) * (S.transpose * Z.transpose)
      = Z * (S * S⁻¹) * (Z.transpose * Z)⁻¹ * (S.transpose⁻¹ * S.transpose) * Z.transpose := by
        simp only [Matrix.mul_assoc]
    _ = Z * ((Z.transpose * Z)⁻¹ * Z.transpose) := by
        rw [h1, h2, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]

/-- **the projection killing `W⁺` is the same at the normalized center** (data invariant under
normalization) -/
lemma Mm_Z0 (D : I.CoordData dw dq) (q : I.G.Mt) (hA : D.A (Z0 I q) = D.A q)
    (he : D.e (Z0 I q) = D.e q) : D.Mm (Z0 I q) = D.Mm q := by
  have hS : IsUnit (yScale (dw := dw) (dq := dq) (Real.exp (-nrm I q))).det := by
    rw [det_yScale]; exact isUnit_iff_ne_zero.2 (Real.exp_pos _).ne'
  have h := proj_mul_unit (D.Z q) _ hS
  unfold StratumInputs.CoordData.Mm StratumInputs.CoordData.Lm
  rw [Z_Z0 D q hA he, ← h, Matrix.mul_assoc (D.Z q * _)]

/-- `W⁺ ⊂ y^⊥` at the normalized center iff at the center -/
lemma omega_Z0_iff (D : I.CoordData dw dq) (q : I.G.Mt) (hA : D.A (Z0 I q) = D.A q)
    (he : D.e (Z0 I q) = D.e q) :
    (∀ c, I.G.V.Ωf (D.Z (Z0 I q) *ᵥ c) (I.G.dev (Z0 I q)).2 = 0) ↔
      ∀ c, I.G.V.Ωf (D.Z q *ᵥ c) (I.G.dev q).2 = 0 := by
  set s := Real.exp (-nrm I q)
  have hs : s ≠ 0 := (Real.exp_pos _).ne'
  set S := yScale (dw := dw) (dq := dq) s
  have hS : IsUnit S.det := by rw [det_yScale]; exact isUnit_iff_ne_zero.2 hs
  have key : ∀ c, I.G.V.Ωf (D.Z (Z0 I q) *ᵥ c) (I.G.dev (Z0 I q)).2 =
      s * I.G.V.Ωf (D.Z q *ᵥ (S *ᵥ c)) (I.G.dev q).2 := fun c => by
    rw [Z_Z0 D q hA he, ← Matrix.mulVec_mulVec, dev_Z0, map_smul, smul_eq_mul]
  constructor
  · intro h c
    have hc : S *ᵥ (S⁻¹ *ᵥ c) = c := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS, Matrix.one_mulVec]
    have := h (S⁻¹ *ᵥ c)
    rw [key, hc] at this
    exact (mul_eq_zero.1 this).resolve_left hs
  · intro h c
    rw [key, h, mul_zero]

/-- **`NFrame` for data invariant under normalization** reduces to conditions at the center -/
lemma nframe_iff (D : I.CoordData dw dq) (q : I.G.Mt) (hA : D.A (Z0 I q) = D.A q)
    (he : D.e (Z0 I q) = D.e q) :
    NFrame D q ↔ I.G.comp q ∈ I.G.completeC ∧ D.Full q ∧
      ∀ c, I.G.V.Ωf (D.Z q *ᵥ c) (I.G.dev q).2 = 0 := by
  rw [NFrame, full_Z0_iff D q hA he, omega_Z0_iff D q hA he]

/-! ## 3. Data read through the normalized component; `StageFrames` reduced to the center -/

variable (I) in
/-- **coordinate data read through the normalized component**: `A q = A₀(cn q)`, `e q = e₀(cn q)`
for measurable functions `A₀, e₀` of the component -/
noncomputable def ofCn (A0 : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin dw) ℝ)
    (e0 : I.G.Cmp → Fin I.G.V.dV → ℝ) (ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ)
    (hA0 : Measurable A0) (he0 : Measurable e0) : I.CoordData dw dq where
  A q := A0 (cn I q)
  e q := e0 (cn I q)
  ιQ := ιQ
  measurable_A := hA0.comp measurable_cn
  measurable_e := he0.comp measurable_cn
  const_A p p' h := by simp only [cn_eq_of_comp h]
  const_e p p' h := by simp only [cn_eq_of_comp h]

section OfCn

variable {A0 : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin dw) ℝ} {e0 : I.G.Cmp → Fin I.G.V.dV → ℝ}
  {ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ} {hA0 : Measurable A0} {he0 : Measurable e0}

lemma ofCn_A_Z0 (q : I.G.Mt) :
    (ofCn I A0 e0 ιQ hA0 he0).A (Z0 I q) = (ofCn I A0 e0 ιQ hA0 he0).A q := by
  simp only [ofCn, cn_Z0]

end OfCn

/-- a projection family read through the normalized component -/
noncomputable def pfOfCn (P0 : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (q : I.G.Mt) :
    Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  P0 (cn I q)

lemma measurable_pfOfCn {P0 : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hP0 : Measurable P0) : Measurable (pfOfCn (I := I) P0) :=
  hP0.comp measurable_cn

lemma pfOfCn_const (P0 : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) {p p' : I.G.Mt}
    (h : I.G.comp p = I.G.comp p') : pfOfCn (I := I) P0 p = pfOfCn P0 p' := by
  simp only [pfOfCn, cn_eq_of_comp h]

lemma pfOfCn_Z0 (P0 : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (q : I.G.Mt) :
    pfOfCn (I := I) P0 (Z0 I q) = pfOfCn P0 q := by
  simp only [pfOfCn, cn_Z0]

/-- **`StageFrames` for data invariant under normalization, from conditions at the center.** The
normalized-center half of `StageFrames` (`NFrame` at `Z0 p` and `Mm (Z0 p) = Mm p`) holds
automatically for data and projection families that are functions of the normalized component
(`ofCn`, `pfOfCn`): "the spaces `W`, `W⁺` and the splitting of `W⁺/W` are common to the regular
centers over the normalized component … There is no typicality requirement on the point used as
origin" (tex 2675–2679). -/
theorem stageFrames_of_center {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPm : Measurable Pf) (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hPZ : ∀ q, Pf (Z0 I q) = Pf q)
    (hDA : ∀ η q, (D η).A (Z0 I q) = (D η).A q) (hDe : ∀ η q, (D η).e (Z0 I q) = (D η).e q)
    (hatom : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ x ∂(lab z), lab x = lab z)
    (hfin : ∀ᵐ z ∂ν, lab z ∈ S → IsFiniteMeasure (lab z))
    (hF : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), I.G.comp p ∈ I.G.completeC ∧
      (D (lab z)).Full p ∧ ∀ c, I.G.V.Ωf ((D (lab z)).Z p *ᵥ c) (I.G.dev p).2 = 0)
    (hP : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), Pf p = (D (lab z)).Mm p) :
    StageFrames ν lab S D Pf where
  hPm := hPm
  hPc := hPc
  hatom := hatom
  hfin := hfin
  hF := by
    filter_upwards [hF] with z hz hS
    filter_upwards [hz hS] with p hp
    exact (nframe_iff _ p (hDA _ p) (hDe _ p)).2 hp
  hP := by
    filter_upwards [hP] with z hz hS
    filter_upwards [hz hS] with p hp
    exact ⟨by rw [hPZ, hp], Mm_Z0 _ p (hDA _ p) (hDe _ p)⟩

/-! ## 4. Normalized stage directions -/

lemma devLenD_eq' (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) {b : I.G.Cmp}
    (hb : b ∈ I.G.completeC) : devLenD e b = ‖I.G.secι b (e b)‖ :=
  devLen_eq (fun c => e c.1) (c := (b, 0)) hb

lemma measurable_devLenD (GD : GeomData I) {e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ}
    (he : Measurable e) : Measurable (devLenD e) :=
  (measurable_devLen GD (he.comp measurable_fst)).comp (measurable_id.prodMk measurable_const)

/-! ## 5. Swapping the normalized direction into the consumers -/

/-- a nonzero scalar coordinate forces a nonzero developed direction -/
lemma secι_ne_zero_of_csc (D : I.CoordData dw dq) {e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ}
    {p : I.G.Mt} (h : D.csc e p ≠ 0) : I.G.secι (I.G.comp p) (e (I.G.comp p)) ≠ 0 := by
  intro h0
  apply h
  simp only [StratumInputs.CoordData.csc, h0, Matrix.mulVec_zero, Pi.zero_apply]

/-! ## 6. The shortest representative modulo `W` -/

section OffProj

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- **the orthogonal projection killing the range of a frame** `F`: `1 - F (FᵀF)⁻¹ Fᵀ`; applied to
`v` it is the shortest (Euclidean) representative of `v` modulo `range F` (`dot_offProj_le_add`) -/
noncomputable def offProj (F : Matrix n k ℝ) : Matrix n n ℝ :=
  1 - F * ((F.transpose * F)⁻¹ * F.transpose)

lemma measurable_offProj {α : Type*} [MeasurableSpace α] {F : α → Matrix n k ℝ}
    (hF : Measurable F) : Measurable fun x => offProj (F x) :=
  measurable_const.sub (measurable_matrix_mul hF (measurable_matrix_mul
    (measurable_matrix_inv (measurable_matrix_mul (measurable_matrix_transpose hF) hF))
    (measurable_matrix_transpose hF)))

lemma offProj_mulVec (F : Matrix n k ℝ) (v : n → ℝ) :
    offProj F *ᵥ v = v - F *ᵥ ((F.transpose * F)⁻¹ *ᵥ (F.transpose *ᵥ v)) := by
  rw [offProj, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

/-- `v - P v ∈ range F` -/
lemma sub_offProj_mem (F : Matrix n k ℝ) (v : n → ℝ) :
    v - offProj F *ᵥ v ∈ LinearMap.range F.mulVecLin := by
  rw [offProj_mulVec, sub_sub_cancel]
  exact ⟨_, rfl⟩

variable {F : Matrix n k ℝ}

omit [DecidableEq n] in
lemma gram_inv_cancel (hF : IsUnit (F.transpose * F).det) (w : k → ℝ) :
    F.transpose *ᵥ (F *ᵥ ((F.transpose * F)⁻¹ *ᵥ w)) = w := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hF,
    Matrix.one_mulVec]

omit [DecidableEq n] in
lemma inv_gram_cancel (hF : IsUnit (F.transpose * F).det) (c : k → ℝ) :
    (F.transpose * F)⁻¹ *ᵥ (F.transpose *ᵥ (F *ᵥ c)) = c := by
  have h : F.transpose *ᵥ (F *ᵥ c) = (F.transpose * F) *ᵥ c := Matrix.mulVec_mulVec _ _ _
  rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hF, Matrix.one_mulVec]

/-- `Fᵀ (P v) = 0` for a frame of full rank -/
lemma transpose_offProj (hF : IsUnit (F.transpose * F).det) (v : n → ℝ) :
    F.transpose *ᵥ (offProj F *ᵥ v) = 0 := by
  rw [offProj_mulVec, Matrix.mulVec_sub, gram_inv_cancel hF, sub_self]

lemma offProj_mulVec_frame (hF : IsUnit (F.transpose * F).det) (c : k → ℝ) :
    offProj F *ᵥ (F *ᵥ c) = 0 := by
  rw [offProj_mulVec, inv_gram_cancel hF, sub_self]

/-- `P` depends only on the class modulo `range F` -/
lemma offProj_add_frame (hF : IsUnit (F.transpose * F).det) (v : n → ℝ) (c : k → ℝ) :
    offProj F *ᵥ (v + F *ᵥ c) = offProj F *ᵥ v := by
  rw [Matrix.mulVec_add, offProj_mulVec_frame hF, add_zero]

omit [DecidableEq n] [DecidableEq k] in
lemma dot_frame_eq (u : n → ℝ) (c : k → ℝ) : (F *ᵥ c) ⬝ᵥ u = (F.transpose *ᵥ u) ⬝ᵥ c := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- `P v` is orthogonal to the range of `F` -/
lemma dot_frame_offProj (hF : IsUnit (F.transpose * F).det) (v : n → ℝ) (c : k → ℝ) :
    (F *ᵥ c) ⬝ᵥ (offProj F *ᵥ v) = 0 := by
  rw [dot_frame_eq, transpose_offProj hF, zero_dotProduct]

/-- **`P v` is the shortest representative of `v` modulo `range F`** (Euclidean norm) -/
lemma dot_offProj_le_add (hF : IsUnit (F.transpose * F).det) (v : n → ℝ) (c : k → ℝ) :
    (offProj F *ᵥ v) ⬝ᵥ (offProj F *ᵥ v) ≤ (v + F *ᵥ c) ⬝ᵥ (v + F *ᵥ c) := by
  obtain ⟨c', hc'⟩ := sub_offProj_mem F v
  change F *ᵥ c' = v - offProj F *ᵥ v at hc'
  set u := offProj F *ᵥ v
  have hv : v + F *ᵥ c = u + F *ᵥ (c' + c) := by
    rw [Matrix.mulVec_add, hc']; abel
  have h0 : (F *ᵥ (c' + c)) ⬝ᵥ u = 0 := dot_frame_offProj hF v _
  have h0' : u ⬝ᵥ (F *ᵥ (c' + c)) = 0 := by rw [dotProduct_comm]; exact h0
  rw [hv]
  simp only [add_dotProduct, dotProduct_add, h0, h0']
  have : 0 ≤ (F *ᵥ (c' + c)) ⬝ᵥ (F *ᵥ (c' + c)) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

end OffProj

/-! ## 7. The canonical stage direction: shortest representative, normalized -/

variable {k : ℕ}

/-- **the shortest representative of `e(b)` modulo `W(b)`** in section coordinates: the developed
vector `ι_b e(b)` projected orthogonally off the range of a frame `WF b` of `W(b)` ("the shortest
representative of the unit class", tex 2646), read back in section coordinates -/
noncomputable def shortDir (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (b : I.G.Cmp) : Fin (I.G.V.dV - 1) → ℝ :=
  secInv I b *ᵥ (offProj (WF b) *ᵥ (secMat I b *ᵥ e b))

lemma measurable_shortDir (GD : GeomData I) {WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ}
    (hWF : Measurable WF) {e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ} (he : Measurable e) :
    Measurable (shortDir WF e) :=
  StratumInputs.CoordData.measurable_mulVec_gen (measurable_secInv GD)
    (StratumInputs.CoordData.measurable_mulVec_gen (measurable_offProj hWF)
      (StratumInputs.CoordData.measurable_mulVec_gen (measurable_secMat GD) he))

/-- the developed shortest representative: `ι_b (shortDir b) = P_{W(b)} ι_b e(b)` (when `W(b)` is
first-row, i.e. `Ω`-orthogonal to `y_b`) -/
lemma secι_shortDir {WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ}
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hWy : ∀ c, I.G.V.Ωf (WF b *ᵥ c) (I.G.secY b) = 0) :
    I.G.secι b (shortDir WF e b) = offProj (WF b) *ᵥ I.G.secι b (e b) := by
  obtain ⟨-, -, hιy, -⟩ := I.G.sec_spec hb
  have hv : I.G.V.Ωf (offProj (WF b) *ᵥ I.G.secι b (e b)) (I.G.secY b) = 0 := by
    rw [offProj_mulVec, map_sub, LinearMap.sub_apply, hιy, hWy, sub_zero]
  rw [shortDir, secMat_mulVec hb, ← secMat_mulVec hb, secMat_secInv hb hv]

/-- the shortest representative is in the class of `e(b)` modulo `W(b)` -/
lemma secι_shortDir_sub_mem {WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ}
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hWy : ∀ c, I.G.V.Ωf (WF b *ᵥ c) (I.G.secY b) = 0) :
    I.G.secι b (e b) - I.G.secι b (shortDir WF e b) ∈ LinearMap.range (WF b).mulVecLin := by
  rw [secι_shortDir e hb hWy]
  exact sub_offProj_mem _ _

end CanonStage
end Thm18
end RationalBilliards
