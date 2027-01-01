/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.PlanesOnStratum

/-!
# Section 4 on the stratum: the frame map and Proposition 4.4 at integer times

The frame of a plane of `B` is deck invariant, hence a Borel function on the flat bundle, because
images of Borel sets under a local homeomorphism are Borel
(`measurableSet_image_of_isLocalHomeomorph`). `OseledetsInput`: the growth data on `B` from the
multiplicative ergodic theorem, which is proved; `FlatBundle.hosel_of_oseledets`: the hypothesis of
Lemma 4.2.
-/

open MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ENNReal

namespace RationalBilliards

/-- **Images of Borel sets under a local homeomorphism** from a second-countable space are Borel
(countably many charts, each an open embedding). -/
theorem measurableSet_image_of_isLocalHomeomorph {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) {E : Set X}
    (hE : MeasurableSet E) : MeasurableSet (f '' E) := by
  choose e he hfe using hf
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => (e x).source)
    fun x => (e x).open_source
  have hcov : ∀ y, ∃ x ∈ T, y ∈ (e x).source := by
    intro y
    have : y ∈ ⋃ x, (e x).source := mem_iUnion.2 ⟨y, he y⟩
    rw [← hT] at this
    simpa using this
  have himg : f '' E = ⋃ x ∈ T, f '' (E ∩ (e x).source) := by
    ext y
    simp only [mem_image, mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hzx⟩ := hcov z
      exact ⟨x, hx, z, ⟨hz, hzx⟩, rfl⟩
    · rintro ⟨x, -, z, ⟨hz, -⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [himg]
  refine MeasurableSet.biUnion hTc fun x _ => ?_
  have hemb := (e x).isOpenEmbedding_restrict
  have hme := hemb.measurableEmbedding
  have h1 : f '' (E ∩ (e x).source) =
      ((e x).source.domRestrict (e x)) '' (Subtype.val ⁻¹' E) := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨z, ⟨hz, hzs⟩, rfl⟩
      exact ⟨z, hzs, hz, by rw [hfe x]; rfl⟩
    · rintro ⟨z, hzs, hz, rfl⟩
      exact ⟨z, ⟨hz, hzs⟩, by rw [hfe x]; rfl⟩
  rw [h1]
  exact hme.measurableSet_image.2 (measurable_subtypeVal hE)

/-- **A Borel section of a surjective local homeomorphism** from a second-countable space. -/
theorem exists_measurable_section_of_isLocalHomeomorph {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f)
    (hsurj : Function.Surjective f) :
    ∃ s : Y → X, Measurable s ∧ ∀ y, f (s y) = y := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have hY : IsEmpty Y := ⟨fun y => hX.false (hsurj y).choose⟩
    refine ⟨fun y => (hY.elim y : X), fun S _ => ?_, fun y => hY.elim y⟩
    rw [Set.eq_empty_of_isEmpty ((fun y => (hY.elim y : X)) ⁻¹' S)]
    exact MeasurableSet.empty
  choose e he hfe using hf
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => (e x).source)
    fun x => (e x).open_source
  have hTne : T.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have : x₀ ∈ ⋃ x, (e x).source := mem_iUnion.2 ⟨x₀, he x₀⟩
    rw [← hT] at this
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 this
    exact ⟨x, hx⟩
  obtain ⟨c, hc⟩ := hTc.exists_eq_range hTne
  have hcov : ∀ y, ∃ n, y ∈ (e (c n)).target := by
    intro y
    obtain ⟨z, rfl⟩ := hsurj y
    have : z ∈ ⋃ x, (e x).source := mem_iUnion.2 ⟨z, he z⟩
    rw [← hT] at this
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 this
    rw [hc] at hx
    obtain ⟨n, rfl⟩ := hx
    refine ⟨n, ?_⟩
    rw [hfe (c n)]
    exact (e (c n)).map_source hzx
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let g : ℕ → Y → X := fun n => (e (c n)).target.piecewise (e (c n)).symm (fun _ => x₀)
  have hg : ∀ n, Measurable (g n) := fun n =>
    (e (c n)).continuousOn_symm.measurable_piecewise continuousOn_const
      (e (c n)).open_target.measurableSet
  refine ⟨fun y => g (Nat.find (hcov y)) y, Measurable.find hg
    (fun n => (e (c n)).open_target.measurableSet) hcov, fun y => ?_⟩
  have hn := Nat.find_spec (hcov y)
  simp only [g, Set.piecewise_eq_of_mem _ _ _ hn]
  rw [hfe (c (Nat.find (hcov y)))]
  exact (e _).right_inv hn

/-- A function `x ↦ f (φ x) x` with `φ` taking countably many values on measurable level sets
and each `f γ` measurable is measurable. -/
theorem measurable_comp_countable {α Γ β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable Γ] (φ : α → Γ) (f : Γ → α → β) (hφ : ∀ γ, MeasurableSet (φ ⁻¹' {γ}))
    (hf : ∀ γ, Measurable (f γ)) : Measurable fun x => f (φ x) x := by
  intro S hS
  have e : (fun x => f (φ x) x) ⁻¹' S = ⋃ γ, φ ⁻¹' {γ} ∩ f γ ⁻¹' S := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨φ x, rfl, h⟩, fun ⟨γ, hγ, h⟩ => hγ ▸ h⟩
  rw [e]
  exact MeasurableSet.iUnion fun γ => (hφ γ).inter (hf γ hS)

/-- **The determinant pairing inequality**: for a symplectic `T` (`Tᵀ J T = J`) and an orthogonal
`J`, `det(Fᵀ J Q)² ≤ vol(T F)² · vol(T Q)²` (squared volumes `gramDet`).  This is the lower bound
of the volume growth of a plane transverse to an isotropic plane (tex 1508–1509). -/
theorem det_pair_sq_le {d l : ℕ} {J T : Matrix (Fin d) (Fin d) ℝ} (hJ : J.transpose * J = 1)
    (hT : T.transpose * J * T = J) (F Q : Matrix (Fin d) (Fin l) ℝ) :
    (F.transpose * J * Q).det ^ 2 ≤ gramDet (T * F) * gramDet (T * Q) := by
  have e : F.transpose * J * Q = (T * F).transpose * (J * (T * Q)) := by
    have h1 : T.transpose * (J * (T * Q)) = J * Q := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hT]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc Fᵀ, h1]
  rw [e, ← gramDet_orthogonal_mul hJ (T * Q)]
  exact det_transpose_mul_sq_le (J * (T * Q)) (T * F)

namespace FlatGr

variable {N : ℕ}

lemma mat_ext_mulVec {m n : Type*} [Fintype n] [DecidableEq n]
    {M M' : Matrix m n ℝ} (h : ∀ v, M *ᵥ v = M' *ᵥ v) : M = M' := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

/-- The rank of an orthogonal projection is its trace. -/
theorem finrank_range_of_isOrthProj {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P) {k : ℕ}
    (htr : P.trace = k) : Module.finrank ℝ (LinearMap.range P.mulVecLin) = k := by
  have hidem : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin * P.mulVecLin = P.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hP.idem]
  have h := ((LinearMap.isProj_range_iff_isIdempotentElem _).2 hidem).trace
  have h2 : LinearMap.trace ℝ _ P.mulVecLin = P.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin N)),
      LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]
  rw [h2, htr] at h
  exact_mod_cast h.symm

/-- An orthogonal projection of trace `k` has `k` linearly independent columns. -/
theorem exists_cols_gramDet_ne_zero {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P) {k : ℕ}
    (htr : P.trace = k) : ∃ σ : Fin k → Fin N, gramDet (P.submatrix id σ) ≠ 0 := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ P.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    rw [← finrank_span_eq_card hli, hsp, ← Matrix.range_mulVecLin,
      finrank_range_of_isOrthProj hP htr]
  let e : Fin k ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcol : (P.submatrix id (a ∘ e)).col = (P.col ∘ a) ∘ e := rfl
  have hinj : Function.Injective (P.submatrix id (a ∘ e)).mulVec := by
    rw [Matrix.mulVec_injective_iff, hcol]
    exact hli.comp e e.injective
  exact ((gramDet_pos_iff _).2 hinj).ne'

/-- Two injective frames with columns in a subspace of dimension `k` differ by an invertible
change of frame. -/
theorem exists_eq_mul_of_mem {k : ℕ} (W : Submodule ℝ (Fin N → ℝ))
    (hW : Module.finrank ℝ W = k) {F F' : Matrix (Fin N) (Fin k) ℝ}
    (hF : Function.Injective F.mulVec) (hF' : Function.Injective F'.mulVec)
    (hFW : ∀ v, F *ᵥ v ∈ W) (hF'W : ∀ v, F' *ᵥ v ∈ W) :
    ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧ F' = F * c := by
  have hrange : LinearMap.range F.mulVecLin = W := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact hFW v
    · rw [LinearMap.finrank_range_of_inj hF, Module.finrank_fin_fun, hW]
  have hcol : ∀ j : Fin k, ∃ v, F *ᵥ v = F' *ᵥ Pi.single j 1 := by
    intro j
    have h := hF'W (Pi.single j 1)
    rw [← hrange] at h
    obtain ⟨v, hv⟩ := h
    exact ⟨v, hv⟩
  choose v hv using hcol
  let c : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => v j i
  have hFc : F * c = F' := by
    ext i j
    have h := congrFun (hv j) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    simp only [Matrix.mul_apply, c, Matrix.of_apply]
    exact h
  have hcinj : Function.Injective c.mulVec := by
    intro w w' hw
    apply hF'
    rw [← hFc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw]
  refine ⟨c, (Matrix.isUnit_iff_isUnit_det c).1 (Matrix.mulVec_injective_iff_isUnit.1 hcinj),
    hFc.symm⟩

/-- the `n`-th choice of `k` column indices (`none` past the end of the enumeration) -/
noncomputable def colIdx (k n : ℕ) : Option (Fin k → Fin N) :=
  if h : n < Fintype.card (Fin k → Fin N) then some ((Fintype.equivFin _).symm ⟨n, h⟩) else none

/-- the `n`-th choice of columns is admissible for `P` (or no choice is) -/
def ColOk (k : ℕ) (P : Matrix (Fin N) (Fin N) ℝ) (n : ℕ) : Prop :=
  (∃ σ, colIdx k n = some σ ∧ gramDet (P.submatrix id σ) ≠ 0) ∨
    ∀ σ : Fin k → Fin N, gramDet (P.submatrix id σ) = 0

lemma exists_colOk (k : ℕ) (P : Matrix (Fin N) (Fin N) ℝ) : ∃ n, ColOk k P n := by
  by_cases h : ∃ σ : Fin k → Fin N, gramDet (P.submatrix id σ) ≠ 0
  · obtain ⟨σ, hσ⟩ := h
    refine ⟨Fintype.equivFin _ σ, Or.inl ⟨σ, ?_, hσ⟩⟩
    have h' := (Fintype.equivFin (Fin k → Fin N) σ).isLt
    simp only [colIdx, h', ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  · push Not at h
    exact ⟨0, Or.inr h⟩

/-- the frame given by the `n`-th choice of columns -/
noncomputable def colAt (k n : ℕ) (P : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin k) ℝ :=
  match colIdx k n with
  | some σ => P.submatrix id σ
  | none => 0

open Classical in
/-- **A measurable choice of frame of a plane**: the first `k` columns (in a fixed enumeration of
the choices of `k` column indices) of the orthogonal projection `P` that are linearly
independent. -/
noncomputable def colFrame (k : ℕ) (P : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin k) ℝ :=
  colAt k (Nat.find (exists_colOk k P)) P

lemma measurable_colFrame (k : ℕ) : Measurable (colFrame (N := N) k) := by
  classical
  have hcont : Continuous fun P : Matrix (Fin N) (Fin N) ℝ => P := continuous_id
  have hgd : ∀ σ : Fin k → Fin N,
      Continuous fun P : Matrix (Fin N) (Fin N) ℝ => gramDet (P.submatrix id σ) := fun σ =>
    ((hcont.matrix_submatrix id σ).matrix_transpose.matrix_mul
      (hcont.matrix_submatrix id σ)).matrix_det
  refine Measurable.find (f := fun n P => colAt k n P) (p := fun n P => ColOk k P n)
    (fun n => ?_) (fun n => ?_) (exists_colOk k)
  · unfold colAt
    cases colIdx (N := N) k n with
    | some σ => exact (hcont.matrix_submatrix id σ).measurable
    | none => exact measurable_const
  · have e : {P : Matrix (Fin N) (Fin N) ℝ | ColOk k P n} =
        {P | ∃ σ, colIdx k n = some σ ∧ gramDet (P.submatrix id σ) ≠ 0} ∪
          ⋂ σ : Fin k → Fin N, {P | gramDet (P.submatrix id σ) = 0} := by
      ext P
      simp [ColOk]
    rw [e]
    refine MeasurableSet.union ?_ (MeasurableSet.iInter fun σ =>
      (isClosed_eq (hgd σ) continuous_const).measurableSet)
    cases h : colIdx (N := N) k n with
    | none => simp
    | some σ =>
      simp only [Option.some.injEq, exists_eq_left']
      exact (isClosed_eq (hgd σ) continuous_const).isOpen_compl.measurableSet

lemma colFrame_spec (k : ℕ) (P : Matrix (Fin N) (Fin N) ℝ)
    (h : ∃ σ : Fin k → Fin N, gramDet (P.submatrix id σ) ≠ 0) :
    ∃ σ : Fin k → Fin N, colFrame k P = P.submatrix id σ ∧ gramDet (P.submatrix id σ) ≠ 0 := by
  classical
  have hs := Nat.find_spec (exists_colOk k P)
  rcases hs with ⟨σ, hσ, hne⟩ | hall
  · refine ⟨σ, ?_, hne⟩
    unfold colFrame colAt
    rw [hσ]
  · obtain ⟨σ, hσ⟩ := h
    exact absurd (hall σ) hσ

/-- the chosen frame lies in the plane: `colFrame P = P * M` -/
lemma exists_colFrame_eq_mul (k : ℕ) (P : Matrix (Fin N) (Fin N) ℝ) :
    ∃ M : Matrix (Fin N) (Fin k) ℝ, colFrame k P = P * M := by
  classical
  unfold colFrame colAt
  cases colIdx (N := N) k (Nat.find (exists_colOk k P)) with
  | some σ =>
    refine ⟨(1 : Matrix (Fin N) (Fin N) ℝ).submatrix id σ, ?_⟩
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  | none => exact ⟨0, by rw [Matrix.mul_zero]⟩

lemma colFrame_injective {k : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P)
    (htr : P.trace = k) : Function.Injective (colFrame k P).mulVec := by
  obtain ⟨σ, h1, h2⟩ := colFrame_spec k P (exists_cols_gramDet_ne_zero hP htr)
  rw [h1]
  exact (gramDet_pos_iff _).1 (lt_of_le_of_ne (gramDet_nonneg _) (Ne.symm h2))

lemma colFrame_mem {k : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (v : Fin k → ℝ) :
    colFrame k P *ᵥ v ∈ LinearMap.range P.mulVecLin := by
  obtain ⟨M, hM⟩ := exists_colFrame_eq_mul k P
  exact ⟨M *ᵥ v, by rw [hM, ← Matrix.mulVec_mulVec]; rfl⟩

/-- **Transport of the chosen frame**: the chosen frame of the plane `ρ P` is `ρ` applied to the
chosen frame of `P`, up to an invertible change of frame. -/
theorem colFrame_push {k : ℕ} {ρ P : Matrix (Fin N) (Fin N) ℝ} (hρ : IsUnit ρ.det)
    (hP : IsOrthProj P) (htr : P.trace = k) :
    ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧
      colFrame k (push ρ P) = ρ * colFrame k P * c := by
  have hP' := isOrthProj_push hρ hP
  have htr' : (push ρ P).trace = k := by rw [trace_push hρ hP, htr]
  have hFW : ∀ v, (ρ * colFrame k P) *ᵥ v ∈ LinearMap.range (push ρ P).mulVecLin := by
    intro v
    obtain ⟨M, hM⟩ := exists_colFrame_eq_mul k P
    refine ⟨(ρ * P * M) *ᵥ v, ?_⟩
    change push ρ P *ᵥ ((ρ * P * M) *ᵥ v) = (ρ * colFrame k P) *ᵥ v
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (push ρ P), push_mul_self hρ hP, hM, Matrix.mul_assoc]
  exact exists_eq_mul_of_mem (LinearMap.range (push ρ P).mulVecLin)
    (finrank_range_of_isOrthProj hP' htr')
    (F := ρ * colFrame k P) (F' := colFrame k (push ρ P))
    (fun v w hvw => colFrame_injective hP htr (by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hvw
      exact Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hρ) hvw))
    (colFrame_injective hP' htr') hFW (fun v => colFrame_mem _ v)

/-- **Volumes of planes from an arbitrary frame**: if the columns of `F` are independent and span
the range of the orthogonal projection `P`, then `volSq H P · gramDet F = det (Fᵀ H F)`. -/
theorem volSq_mul_gramDet {k : ℕ} (H P : Matrix (Fin N) (Fin N) ℝ) (hP : IsOrthProj P)
    {F : Matrix (Fin N) (Fin k) ℝ} (hF : Function.Injective F.mulVec) (hPF : P * F = F)
    (hrange : ∀ v, ∃ w, P *ᵥ v = F *ᵥ w) :
    volSq H P * gramDet F = (F.transpose * H * F).det := by
  have hg : IsUnit (F.transpose * F).det :=
    isUnit_iff_ne_zero.2 ((gramDet_pos_iff F).2 hF).ne'
  set G := (F.transpose * F)⁻¹ * F.transpose with hG
  have hGF : G * F = 1 := by rw [hG, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hg]
  -- `P = F G`
  have hRP : F * G * P = P := by
    refine mat_ext_mulVec fun v => ?_
    obtain ⟨w, hw⟩ := hrange v
    rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_mulVec, Matrix.mul_assoc, hGF,
      Matrix.mul_one]
  have hsymm : (F * G).transpose = F * G := by
    have hs : ((F.transpose * F)⁻¹).transpose = (F.transpose * F)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hG, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
      Matrix.mul_assoc]
  have hPR : P * (F * G) = F * G := by rw [← Matrix.mul_assoc, hPF]
  have hPeq : P = F * G := by
    calc P = (F * G * P) := hRP.symm
      _ = (P.transpose * (F * G).transpose).transpose := by
          rw [← Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = F * G := by rw [hP.symm, hsymm, hPR, hsymm]
  have e : volMat H P = 1 + F * (G * (H * P - 1)) := by
    rw [volMat]
    conv_rhs => rw [← Matrix.mul_assoc, ← hPeq]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    abel
  have e2 : 1 + G * (H * P - 1) * F = G * H * F := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hGF, Matrix.mul_assoc G,
      Matrix.mul_assoc H, hPF, ← Matrix.mul_assoc]
    abel
  rw [volSq, e, Matrix.det_one_add_mul_comm, e2, hG, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.det_mul, ← Matrix.mul_assoc, gramDet, mul_assoc, Matrix.det_nonsing_inv,
    mul_left_comm, Ring.inverse_mul_cancel _ hg, mul_one]

/-- the standard injective frame `e_1, …, e_k` of `ℝ^n` (`k ≤ n`) -/
def stdFrame (n k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = j then 1 else 0

lemma stdFrame_injective {n k : ℕ} (hk : k ≤ n) : Function.Injective (stdFrame n k).mulVec := by
  intro v w hvw
  funext j
  have h := congrFun hvw ⟨j, lt_of_lt_of_le j.isLt hk⟩
  have e : ∀ u : Fin k → ℝ, (stdFrame n k *ᵥ u) ⟨j, lt_of_lt_of_le j.isLt hk⟩ = u j := by
    intro u
    simp only [stdFrame, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have : ¬ ((j : ℕ) = (b : ℕ)) := fun h' => hb (Fin.ext h'.symm)
      simp [this]
    · simp
  rw [e, e] at h
  exact h

/-- reindexing the columns `Fin k ≃ Fin 0 ⊕ Fin k` (the format of the frames of the growth
lemma) -/
def toSum {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin 0 ⊕ Fin k) ℝ :=
  M.submatrix id (Equiv.emptySum (Fin 0) (Fin k))

lemma toSum_mul {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (c : Matrix (Fin k) (Fin k) ℝ) :
    toSum (M * c) = toSum M *
      c.submatrix (Equiv.emptySum (Fin 0) (Fin k)) (Equiv.emptySum (Fin 0) (Fin k)) := by
  ext i j
  simp only [toSum, Matrix.submatrix_apply, Matrix.mul_apply, id]
  exact Fintype.sum_equiv (Equiv.emptySum (Fin 0) (Fin k)).symm _ _ (fun x => by simp)

lemma toSum_mul_left {n n' k : ℕ} (A : Matrix (Fin n') (Fin n) ℝ) (M : Matrix (Fin n) (Fin k) ℝ) :
    toSum (A * M) = A * toSum M := by
  unfold toSum
  ext i j
  simp [Matrix.mul_apply]

lemma toSum_injective {n k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ}
    (hM : Function.Injective M.mulVec) : Function.Injective (toSum M).mulVec := by
  intro v w hvw
  have e : ∀ u : Fin 0 ⊕ Fin k → ℝ,
      (toSum M) *ᵥ u = M *ᵥ (u ∘ (Equiv.emptySum (Fin 0) (Fin k)).symm) := by
    intro u
    ext i
    simp only [toSum, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Function.comp_apply]
    exact Fintype.sum_equiv (Equiv.emptySum (Fin 0) (Fin k)) _ _ (fun x => by simp)
  rw [e, e] at hvw
  have h := hM hvw
  funext x
  have := congrFun h (Equiv.emptySum (Fin 0) (Fin k) x)
  simpa using this

/-- the inverse reindexing `Fin 0 ⊕ Fin k ≃ Fin k` -/
def fromSum {n k : ℕ} (M : Matrix (Fin n) (Fin 0 ⊕ Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  M.submatrix id (Equiv.emptySum (Fin 0) (Fin k)).symm

lemma toSum_fromSum {n k : ℕ} (M : Matrix (Fin n) (Fin 0 ⊕ Fin k) ℝ) : toSum (fromSum M) = M := by
  ext i j
  simp [toSum, fromSum]

lemma det_toSum_pair {n k : ℕ} (F Q : Matrix (Fin n) (Fin k) ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    ((toSum F).transpose * J * toSum Q).det = (F.transpose * J * Q).det := by
  have e : (toSum F).transpose * J * toSum Q = (F.transpose * J * Q).submatrix
      (Equiv.emptySum (Fin 0) (Fin k)) (Equiv.emptySum (Fin 0) (Fin k)) := by
    ext i j
    simp [toSum, Matrix.mul_apply]
  rw [e, Matrix.det_submatrix_equiv_self]

lemma fromSum_injective {n k : ℕ} {M : Matrix (Fin n) (Fin 0 ⊕ Fin k) ℝ}
    (hM : Function.Injective M.mulVec) : Function.Injective (fromSum M).mulVec := by
  intro v w hvw
  have e : ∀ u : Fin k → ℝ, (fromSum M) *ᵥ u = M *ᵥ (u ∘ Equiv.emptySum (Fin 0) (Fin k)) := by
    intro u
    ext i
    simp only [fromSum, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id,
      Function.comp_apply]
    exact (Fintype.sum_equiv (Equiv.emptySum (Fin 0) (Fin k)) _ _ (fun x => by simp)).symm
  rw [e, e] at hvw
  have h := hM hvw
  funext x
  have := congrFun h ((Equiv.emptySum (Fin 0) (Fin k)).symm x)
  simpa using this

lemma measurable_toSum {n k : ℕ} : Measurable (toSum (n := n) (k := k)) :=
  (continuous_id.matrix_submatrix id _).measurable

end FlatGr

/-! ### `a_1`-ergodicity and the extremality step of Proposition 4.4 -/

section Extremality

open Dynamics

lemma aSL_eq_sl2Geodesic (t : ℝ) : SL2.aSL t = sl2Geodesic t := by
  apply Subtype.ext
  rw [sl2Geodesic_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SL2.aSL, SL2.a]

variable {Y : Type*} [TopologicalSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

/-- **Mautner phenomenon for `a_1`-invariant sets.**  For an `SL(2, ℝ)`-invariant finite measure,
a measurable set invariant under `a_1` is invariant mod the measure under every `g ∈ SL(2, ℝ)`. -/
theorem preimage_smul_ae_eq_of_aSL_invariant (ζ : Measure Y) [IsFiniteMeasure ζ]
    [ζ.InnerRegularCompactLTTop] [SMulInvariantMeasure SL(2, ℝ) Y ζ] {C : Set Y}
    (hC : MeasurableSet C) (hinv : (fun y : Y => SL2.aSL 1 • y) ⁻¹' C = C)
    (g : SL(2, ℝ)) : (fun y : Y => g • y) ⁻¹' C =ᵐ[ζ] C := by
  set π := koopmanRep SL(2, ℝ) ζ ℝ ℝ with hπ
  set v : Lp ℝ 2 ζ := indicatorConstLp 2 hC (measure_ne_top ζ C) (1 : ℝ) with hv
  have hvae : (v : Y → ℝ) =ᵐ[ζ] C.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have hcomp : ∀ h : SL(2, ℝ), (π h v : Y → ℝ) =ᵐ[ζ]
      fun x => C.indicator (fun _ => (1 : ℝ)) (h⁻¹ • x) := fun h => by
    refine (coeFn_koopmanRep ζ h v).trans ?_
    exact (measurePreserving_smul h⁻¹ ζ).quasiMeasurePreserving.ae_eq_comp hvae
  have hfix : π (sl2Geodesic 1) v = v := by
    apply Lp.ext
    refine (hcomp _).trans (Eventually.of_forall fun x => ?_) |>.trans hvae.symm
    have hinv' : (sl2Geodesic 1)⁻¹ = SL2.aSL (-1) := by
      rw [← aSL_eq_sl2Geodesic]
      exact inv_eq_of_mul_eq_one_right (by rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero])
    have hx : SL2.aSL (-1) • x ∈ C ↔ x ∈ C := by
      have h := congrArg (fun S => SL2.aSL (-1) • x ∈ S) hinv
      simp only [mem_preimage, ← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero,
        one_smul] at h
      exact Iff.of_eq h.symm
    simp only [hinv']
    by_cases h : x ∈ C
    · rw [indicator_of_mem h, indicator_of_mem (hx.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hx.mp h'))]
  have hall := sl2_apply_eq_self_of_sl2Geodesic_eq
    (isUnitary_koopmanRep SL(2, ℝ) ζ ℝ ℝ) (isJointlyContinuous_koopmanRep SL(2, ℝ) ζ ℝ ℝ)
    one_ne_zero hfix g⁻¹
  have h1 := hcomp g⁻¹
  rw [hall] at h1
  filter_upwards [h1.symm.trans hvae] with x hx
  simp only [inv_inv] at hx
  change g • x ∈ C ↔ x ∈ C
  by_cases h : x ∈ C <;> by_cases h' : g • x ∈ C <;> simp_all

/-- **`a_1`-ergodicity** of an `SL(2, ℝ)`-ergodic invariant probability measure (Mautner). -/
theorem ergodic_aSL_one (ζ : Measure Y) [IsProbabilityMeasure ζ] [ζ.InnerRegularCompactLTTop]
    [ErgodicSMul SL(2, ℝ) Y ζ] : Ergodic (fun y : Y => SL2.aSL 1 • y) ζ := by
  have hmp : MeasurePreserving (fun y : Y => SL2.aSL 1 • y) ζ ζ :=
    measurePreserving_smul (SL2.aSL 1) ζ
  refine ⟨hmp, PreErgodic.of_preimage_eq_of_measurable hmp.measurable
    hmp.quasiMeasurePreserving fun C hC hinv => ?_⟩
  exact aeconst_of_forall_preimage_smul_ae_eq SL(2, ℝ) hC.nullMeasurableSet
    (preimage_smul_ae_eq_of_aSL_invariant ζ hC hinv)

end Extremality

namespace Thm18

open Dynamics Moduli FlatGr

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-! ### The deck element carrying the fundamental domain to a point -/

lemma exists_repElt {p : G.Mt} (hp : G.pr p ∈ G.good) : ∃ γ : G.Γ, γ • G.sec (G.pr p) = p :=
  G.fiber _ _ (G.pr_sec _ hp.2) (by rw [G.pr_sec _ hp.2]; exact hp.1)

open Classical in
/-- **The deck element of a point** `p` of the marked cover over the good locus: the unique `γ`
with `γ • s(pr p) = p` (`s = sec` the Borel fundamental domain); `1` elsewhere. -/
noncomputable def repElt (p : G.Mt) : G.Γ :=
  if hp : G.pr p ∈ G.good then (G.exists_repElt hp).choose else 1

lemma repElt_spec {p : G.Mt} (hp : G.pr p ∈ G.good) : G.repElt p • G.sec (G.pr p) = p := by
  simp only [repElt, hp, ↓reduceDIte]
  exact (G.exists_repElt hp).choose_spec

lemma repElt_unique {p : G.Mt} (hp : G.pr p ∈ G.good) {γ : G.Γ}
    (hγ : γ • G.sec (G.pr p) = p) : G.repElt p = γ := by
  have h1 : G.repElt p • G.sec (G.pr p) = γ • G.sec (G.pr p) := (G.repElt_spec hp).trans hγ.symm
  have h2 : (γ⁻¹ * G.repElt p) • G.sec (G.pr p) = G.sec (G.pr p) := by
    rw [mul_smul, h1, inv_smul_smul]
  have := G.deck_free _ _ h2
  rw [inv_mul_eq_one] at this
  exact this.symm

lemma repElt_deck (γ : G.Γ) {p : G.Mt} (hp : G.pr p ∈ G.good) :
    G.repElt (γ • p) = γ * G.repElt p := by
  have hp' : G.pr (γ • p) ∈ G.good := by rw [G.pr_deck]; exact hp
  refine G.repElt_unique hp' ?_
  rw [G.pr_deck, mul_smul, G.repElt_spec hp]

lemma repElt_smul (h : SL(2, ℝ)) {p : G.Mt} (hp : G.pr p ∈ G.good) :
    G.repElt (h • p) = G.repElt p * G.deckElt h (G.pr p) := by
  have hp' : G.pr (h • p) ∈ G.good := by
    rw [G.pr_smul]; exact (G.smul_mem_good_iff h _).2 hp
  refine G.repElt_unique hp' ?_
  rw [G.pr_smul, mul_smul, G.deckElt_spec h hp, G.deck_comm, G.repElt_spec hp]

lemma measurableSet_repElt_preimage (γ : G.Γ) : MeasurableSet (G.repElt ⁻¹' {γ}) := by
  have hgood : MeasurableSet {p : G.Mt | G.pr p ∈ G.good} :=
    G.pr_cont.measurable G.measurableSet_good
  have hf : Measurable fun p : G.Mt => γ • G.sec (G.pr p) :=
    (G.deck_cont γ).measurable.comp (G.sec_meas.comp G.pr_cont.measurable)
  have e : G.repElt ⁻¹' {γ} = ({p | G.pr p ∈ G.good} ∩ {p | γ • G.sec (G.pr p) = p}) ∪
      ({p | G.pr p ∈ G.good}ᶜ ∩ {_p | γ = 1}) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_compl_iff]
    by_cases hp : G.pr p ∈ G.good
    · simp only [hp, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun h => h ▸ G.repElt_spec hp, fun h => G.repElt_unique hp h⟩
    · simp only [hp, false_and, not_false_eq_true, true_and, false_or, repElt, ↓reduceDIte]
      exact eq_comm
  rw [e]
  exact (hgood.inter (measurableSet_eq_fun hf measurable_id)).union
    (hgood.compl.inter (MeasurableSet.const _))

/-! ### The frame map -/

/-- The plane of `z = (p, P)` transported to the base point `s(pr p)` of the fundamental domain
(the canonical representative of the class of `z` over `s(pr p)`). -/
noncomputable def canP {k : ℕ} (z : G.Mt × Gr G.V.N k) : Gr G.V.N k := (G.repElt z.1)⁻¹ • z.2

open Classical in
/-- **The frame of a plane in the Hodge frame of `B` at the base point**: for `z = (p, P)` over
the good locus, the coordinates in `bframe(s x)` (`x = pr p`) of the chosen frame (`colFrame`) of
the plane `P` transported to `s x`; a constant injective frame off the good locus (where the
cocycle `balCocycle` is `1`). -/
noncomputable def frRep (k : ℕ) (z : G.Mt × Gr G.V.N k) : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ :=
  if G.pr z.1 ∈ G.good then
    (G.bframe (G.sec (G.pr z.1))).transpose * G.hodgeG (G.sec (G.pr z.1)) *
      colFrame k (G.canP z).1
  else stdFrame (G.V.N - 2) k

lemma canP_deck {k : ℕ} (γ : G.Γ) {z : G.Mt × Gr G.V.N k} (hz : G.pr z.1 ∈ G.good) :
    G.canP (γ • z) = G.canP z := by
  simp only [canP]
  change (G.repElt (γ • z.1))⁻¹ • γ • z.2 = (G.repElt z.1)⁻¹ • z.2
  rw [G.repElt_deck γ hz, mul_inv_rev, mul_smul, inv_smul_smul]

lemma frRep_deck {k : ℕ} (γ : G.Γ) (z : G.Mt × Gr G.V.N k) : G.frRep k (γ • z) = G.frRep k z := by
  have hpr : G.pr (γ • z).1 = G.pr z.1 := G.pr_deck γ z.1
  by_cases hz : G.pr z.1 ∈ G.good
  · have hz' : G.pr (γ • z).1 ∈ G.good := hpr ▸ hz
    simp only [frRep, hz, ite_true, hpr, G.canP_deck γ hz]
  · have hz' : G.pr (γ • z).1 ∉ G.good := hpr ▸ hz
    simp only [frRep, hz, hz', ite_false]

lemma measurable_canP (k : ℕ) :
    Measurable fun z : G.Mt × Gr G.V.N k => (G.canP z).1 := by
  refine measurable_comp_countable (fun z : G.Mt × Gr G.V.N k => G.repElt z.1)
    (fun γ z => push (G.ρabs γ⁻¹) z.2.1) (fun γ => ?_) (fun γ => ?_)
  · exact measurable_fst (G.measurableSet_repElt_preimage γ)
  · exact (continuous_push (G.isUnit_ρabs γ⁻¹) k).measurable.comp measurable_snd

lemma measurable_frRep (k : ℕ) : Measurable (G.frRep k) := by
  classical
  have hgood : MeasurableSet {z : G.Mt × Gr G.V.N k | G.pr z.1 ∈ G.good} :=
    (G.pr_cont.measurable.comp measurable_fst) G.measurableSet_good
  have hs : Measurable fun z : G.Mt × Gr G.V.N k => G.sec (G.pr z.1) :=
    G.sec_meas.comp (G.pr_cont.measurable.comp measurable_fst)
  have hM : Measurable fun z : G.Mt × Gr G.V.N k =>
      (G.bframe (G.sec (G.pr z.1))).transpose * G.hodgeG (G.sec (G.pr z.1)) *
        colFrame k (G.canP z).1 :=
    measurable_matrix_mul (measurable_matrix_mul
      (measurable_matrix_transpose (G.bframe_meas.comp hs)) (G.hodgeG_cont.measurable.comp hs))
      ((measurable_colFrame k).comp (G.measurable_canP k))
  exact Measurable.ite hgood hM measurable_const

/-- On a plane of `B_q`, `Ψ_B Ψ_Bᵀ H` is the identity (matrix form of `bframe_proj`). -/
lemma bframe_proj_mul {n : ℕ} {q : G.Mt} {Q : Matrix (Fin G.V.N) (Fin G.V.N) ℝ}
    (hQ : ∀ v, G.inB q (Q *ᵥ v)) (M : Matrix (Fin G.V.N) (Fin n) ℝ) :
    G.bframe q * ((G.bframe q).transpose * G.hodgeG q * (Q * M)) = Q * M := by
  refine mat_ext_mulVec fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec (M := (G.bframe q).transpose * G.hodgeG q)
    (N := Q * M), ← Matrix.mulVec_mulVec (M := Q) (N := M)]
  exact G.bframe_proj (hQ _)

lemma planeInB_canP {k : ℕ} {z : G.Mt × Gr G.V.N k} (hz : G.pr z.1 ∈ G.good)
    (hB : G.planeInB z) : G.planeInB (G.sec (G.pr z.1), G.canP z) := by
  have e : (G.sec (G.pr z.1), G.canP z) = (G.repElt z.1)⁻¹ • z := by
    refine Prod.ext ?_ rfl
    change G.sec (G.pr z.1) = (G.repElt z.1)⁻¹ • z.1
    rw [eq_inv_smul_iff, G.repElt_spec hz]
  rw [e, G.planeInB_deck]
  exact hB

lemma canP_mem_gr {k : ℕ} (z : G.Mt × Gr G.V.N k) :
    IsOrthProj (G.canP z).1 ∧ (G.canP z).1.trace = k := (G.canP z).2

/-- the frame map is injective on planes of `B` -/
lemma frRep_injective {k : ℕ} (hk : k ≤ G.V.N - 2) {z : G.Mt × Gr G.V.N k}
    (hB : G.planeInB z) : Function.Injective (G.frRep k z).mulVec := by
  by_cases hz : G.pr z.1 ∈ G.good
  · have hB' := G.planeInB_canP hz hB
    obtain ⟨M, hM⟩ := exists_colFrame_eq_mul k (G.canP z).1
    have hproj := G.bframe_proj_mul (q := G.sec (G.pr z.1)) (Q := (G.canP z).1) hB' M
    rw [← hM] at hproj
    have hinj := colFrame_injective (G.canP_mem_gr z).1 (G.canP_mem_gr z).2
    intro v w hvw
    simp only [frRep, hz, ite_true] at hvw
    apply hinj
    rw [← hproj, ← Matrix.mulVec_mulVec, hvw, Matrix.mulVec_mulVec]
  · simp only [frRep, hz, ite_false]
    exact stdFrame_injective hk

/-- **Equivariance of the frame map**: the frame of `h • z` is the image of the frame of `z`
under the cocycle on `B`, up to an invertible change of frame (for `z` a plane of `B`). -/
theorem frRep_smul {k : ℕ} (h : SL(2, ℝ)) {p : G.Mt} {P : Gr G.V.N k}
    (hB : G.planeInB (p, P)) : ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧
      G.frRep k (h • p, P) = G.balCocycle h (G.pr p) * G.frRep k (p, P) * c := by
  by_cases hz : G.pr p ∈ G.good
  · have hz' : G.pr (h • p) ∈ G.good := by
      rw [G.pr_smul]; exact (G.smul_mem_good_iff h _).2 hz
    set d := G.deckElt h (G.pr p) with hd
    have hcan : G.canP (h • p, P) = d⁻¹ • G.canP (p, P) := by
      change (G.repElt (h • p))⁻¹ • P = d⁻¹ • (G.repElt p)⁻¹ • P
      rw [G.repElt_smul h hz, mul_inv_rev, mul_smul]
    obtain ⟨c, hc, hcf⟩ := colFrame_push (G.isUnit_ρabs d⁻¹) (G.canP_mem_gr (p, P)).1
      (G.canP_mem_gr (p, P)).2
    refine ⟨c, hc, ?_⟩
    have hB' := G.planeInB_canP (z := (p, P)) hz hB
    obtain ⟨M, hM⟩ := exists_colFrame_eq_mul k (G.canP (p, P)).1
    have hproj := G.bframe_proj_mul (q := G.sec (G.pr p)) (Q := (G.canP (p, P)).1) hB' M
    rw [← hM] at hproj
    have e1 : G.frRep k (h • p, P) = (G.bframe (G.sec (h • G.pr p))).transpose *
        G.hodgeG (G.sec (h • G.pr p)) * colFrame k (d⁻¹ • G.canP (p, P)).1 := by
      simp only [frRep, hz', ite_true]
      rw [← hcan, G.pr_smul]
    have e2 : G.frRep k (p, P) = (G.bframe (G.sec (G.pr p))).transpose *
        G.hodgeG (G.sec (G.pr p)) * colFrame k (G.canP (p, P)).1 := by
      simp only [frRep, hz, ite_true]
    rw [e1, e2, smul_gr_val, hcf]
    simp only [balCocycle, hz, ite_true]
    rw [← hd]
    calc (G.bframe (G.sec (h • G.pr p))).transpose * G.hodgeG (G.sec (h • G.pr p)) *
          (G.ρabs d⁻¹ * colFrame k (G.canP (p, P)).1 * c)
        = (G.bframe (G.sec (h • G.pr p))).transpose * G.hodgeG (G.sec (h • G.pr p)) *
          G.ρabs d⁻¹ * (G.bframe (G.sec (G.pr p)) * ((G.bframe (G.sec (G.pr p))).transpose *
            G.hodgeG (G.sec (G.pr p)) * colFrame k (G.canP (p, P)).1)) * c := by
          rw [hproj]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  · refine ⟨1, by simp, ?_⟩
    have hz' : G.pr (h • p) ∉ G.good := by
      rw [G.pr_smul]; exact fun h' => hz ((G.smul_mem_good_iff h _).1 h')
    simp only [frRep, hz, hz', ite_false, balCocycle, Matrix.one_mul, Matrix.mul_one]

/-! ### The transport on `B` in Hodge frames and the cocycle of the flat bundle -/

/-- **The transport on `B` in Hodge frames** from `p` to `h p` (flat transport is the identity in
the marked cover): `T_h(p) = Ψ_B(h p)ᵀ H(h p) Ψ_B(p)`; for `h = a_n` this is the matrix of
`StratumInputs.rates`. -/
noncomputable def trB (h : SL(2, ℝ)) (p : G.Mt) : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ :=
  (G.bframe (h • p)).transpose * G.hodgeG (h • p) * G.bframe p

lemma bframe_mul_trB (h : SL(2, ℝ)) (p : G.Mt) : G.bframe (h • p) * G.trB h p = G.bframe p := by
  refine mat_ext_mulVec fun v => ?_
  rw [trB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec (M := _ * _) (N := G.bframe p)]
  exact G.bframe_proj (G.inB_smul (G.bframe_perp p v))

/-- the transport on `B` is symplectic for `Jb` -/
lemma trB_symp (h : SL(2, ℝ)) (p : G.Mt) :
    (G.trB h p).transpose * G.V.Jb * G.trB h p = G.V.Jb := by
  calc (G.trB h p).transpose * G.V.Jb * G.trB h p
      = (G.bframe (h • p) * G.trB h p).transpose * G.V.J * (G.bframe (h • p) * G.trB h p) := by
        rw [← G.bframe_symp (h • p), Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = G.V.Jb := by rw [G.bframe_mul_trB, G.bframe_symp]

/-- the Hodge Gram matrix at `h p` of the frame `Ψ_B(p)` is `T_h(p)ᵀ T_h(p)` -/
lemma bframe_gram_trB (h : SL(2, ℝ)) (p : G.Mt) :
    (G.bframe p).transpose * G.hodgeG (h • p) * G.bframe p =
      (G.trB h p).transpose * G.trB h p := by
  have hs := G.hodgeG_symm (h • p)
  calc (G.bframe p).transpose * G.hodgeG (h • p) * G.bframe p
      = (G.bframe p).transpose * G.hodgeG (h • p) * (G.bframe (h • p) * G.trB h p) := by
        rw [G.bframe_mul_trB]
    _ = (G.trB h p).transpose * G.trB h p := by
        rw [trB, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs]
        simp only [Matrix.mul_assoc]

/-- **The cocycle of the flat bundle as a logarithmic Jacobian on `B`**: for a `k`-plane `P` of
`B_p`, `c(h, (p, P)) = logJac (T_h(p)) (Ψ_B(p)ᵀ H(p) F)`, `F` the chosen frame of `P`. -/
theorem cT_eq_logJac_trB {k : ℕ} (h : SL(2, ℝ)) {p : G.Mt} {P : Gr G.V.N k}
    (hB : G.planeInB (p, P)) :
    G.cT k h (p, P) = logJac (G.trB h p)
      ((G.bframe p).transpose * G.hodgeG p * colFrame k P.1) := by
  obtain ⟨F, hFdef⟩ : ∃ F, F = colFrame k P.1 := ⟨_, rfl⟩
  obtain ⟨Fr, hFr⟩ : ∃ Fr, Fr = (G.bframe p).transpose * G.hodgeG p * F := ⟨_, rfl⟩
  rw [← hFdef, ← hFr]
  obtain ⟨M, hM⟩ := exists_colFrame_eq_mul k P.1
  rw [← hFdef] at hM
  have hFinj : Function.Injective F.mulVec := hFdef ▸ colFrame_injective P.2.1 P.2.2
  have hPF : P.1 * F = F := by rw [hM, ← Matrix.mul_assoc, P.2.1.idem]
  have hrangeEq : LinearMap.range F.mulVecLin = LinearMap.range P.1.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      rw [hFdef]
      exact colFrame_mem _ v
    · rw [LinearMap.finrank_range_of_inj hFinj, Module.finrank_fin_fun,
        finrank_range_of_isOrthProj P.2.1 P.2.2]
  have hrange : ∀ v, ∃ w, P.1 *ᵥ v = F *ᵥ w := by
    intro v
    have hv : P.1 *ᵥ v ∈ LinearMap.range F.mulVecLin := by rw [hrangeEq]; exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, hw.symm⟩
  have hΨF : G.bframe p * Fr = F := by
    have := G.bframe_proj_mul (q := p) (Q := P.1) hB M
    rw [← hM] at this
    rw [hFr]
    exact this
  have hgF : 0 < gramDet F := (gramDet_pos_iff F).2 hFinj
  have key : ∀ H : Matrix (Fin G.V.N) (Fin G.V.N) ℝ,
      volSq H P.1 * gramDet F =
        (Fr.transpose * ((G.bframe p).transpose * H * G.bframe p) * Fr).det :=
    fun H => by
      rw [volSq_mul_gramDet H P.1 P.2.1 hFinj hPF hrange, ← hΨF, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
  have k1 := key (G.hodgeG (h • p))
  have k0 := key (G.hodgeG p)
  rw [G.bframe_gram_trB] at k1
  rw [G.bframe_orth, Matrix.mul_one] at k0
  have k1' : volSq (G.hodgeG (h • p)) P.1 * gramDet F = gramDet (G.trB h p * Fr) := by
    rw [k1, gramDet, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have k0' : volSq (G.hodgeG p) P.1 * gramDet F = gramDet Fr := k0
  have hv1 := G.volSq_hodge_ne_zero (h • p) P
  have hv0 := G.volSq_hodge_ne_zero p P
  have e1 : volSq (G.hodgeG (h • p)) P.1 = gramDet (G.trB h p * Fr) / gramDet F := by
    rw [← k1', mul_div_cancel_right₀ _ hgF.ne']
  have e0 : volSq (G.hodgeG p) P.1 = gramDet Fr / gramDet F := by
    rw [← k0', mul_div_cancel_right₀ _ hgF.ne']
  have hn1 : gramDet (G.trB h p * Fr) ≠ 0 := by
    intro h0; rw [e1, h0, zero_div] at hv1; exact hv1 rfl
  have hn0 : gramDet Fr ≠ 0 := by
    intro h0; rw [e0, h0, zero_div] at hv0; exact hv0 rfl
  simp only [cT, logJac]
  rw [e1, e0, Real.log_div hn1 hgF.ne', Real.log_div hn0 hgF.ne']
  ring

lemma inv_repElt_smul {k : ℕ} {z : G.Mt × Gr G.V.N k} (hz : G.pr z.1 ∈ G.good) :
    (G.repElt z.1)⁻¹ • z = (G.sec (G.pr z.1), G.canP z) := by
  refine Prod.ext ?_ rfl
  change (G.repElt z.1)⁻¹ • z.1 = G.sec (G.pr z.1)
  rw [inv_smul_eq_iff, G.repElt_spec hz]

lemma isUnit_det_trB (h : SL(2, ℝ)) (p : G.Mt) : IsUnit (G.trB h p).det := by
  have h1 := congrArg Matrix.det (G.trB_symp h p)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
  have hJ := isUnit_det_Jb G.V
  by_contra hne
  rw [isUnit_iff_ne_zero, not_not] at hne
  rw [hne, mul_zero] at h1
  exact hJ.ne_zero h1.symm

namespace FlatBundle

variable {G} (I : FlatInputs G) (k : ℕ)

/-- The quotient map `M̃ × Gr → (M̃ × Gr)/Γ` is a local homeomorphism (the deck group acts freely
and properly discontinuously). -/
lemma isLocalHomeomorph_mk : IsLocalHomeomorph (mk I k) := by
  have := I.properDisc
  have : ProperlyDiscontinuousSMul G.Γ (G.Mt × Gr G.V.N k) := properlyDiscontinuousSMul_prod
  have : IsCancelSMul G.Γ (G.Mt × Gr G.V.N k) :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ z hz => G.deck_free γ z.1 (congrArg Prod.fst hz)
  exact isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul

/-- **Measurability on the quotient**: a function on the flat bundle is measurable as soon as its
lift to `M̃ × Gr` is (images of Borel sets under the quotient map are Borel). -/
theorem measurable_of_comp_mk {β : Type*} [MeasurableSpace β] {φ : FlatBundle I k → β}
    (hφ : Measurable (φ ∘ mk I k)) : Measurable φ := by
  intro S hS
  have e : φ ⁻¹' S = mk I k '' ((φ ∘ mk I k) ⁻¹' S) := by
    rw [Set.preimage_comp, Set.image_preimage_eq _ (mk_surjective I k)]
  rw [e]
  exact measurableSet_image_of_isLocalHomeomorph (isLocalHomeomorph_mk I k) (hφ hS)

/-- **The frame map on the flat bundle**: the frame, in the Hodge frame `bframe` of `B` at the
base point of the fundamental domain, of the plane of a point of the bundle. -/
noncomputable def frB : FlatBundle I k → Matrix (Fin (G.V.N - 2)) (Fin 0 ⊕ Fin k) ℝ :=
  Quotient.lift (fun z => toSum (G.frRep k z)) fun a b hab => by
    obtain ⟨γ, hγ⟩ := hab
    rw [← hγ]
    exact congrArg toSum (G.frRep_deck γ b)

lemma frB_mk (z : G.Mt × Gr G.V.N k) : frB I k (mk I k z) = toSum (G.frRep k z) := rfl

lemma measurable_frB : Measurable (frB I k) :=
  measurable_of_comp_mk I k (measurable_toSum.comp (G.measurable_frRep k))

/-- **The frame map `Fr`** on the bundle of `k`-planes of `B`. -/
noncomputable def frame (z : bSub I k) : Matrix (Fin (G.V.N - 2)) (Fin 0 ⊕ Fin k) ℝ :=
  frB I k z.1

lemma measurable_frame : Measurable (frame I k) :=
  (measurable_frB I k).comp measurable_subtypeVal

lemma frame_smul (h : SL(2, ℝ)) (z : bSub I k) :
    ∃ c : Matrix (Fin 0 ⊕ Fin k) (Fin 0 ⊕ Fin k) ℝ, IsUnit c.det ∧
      frame I k (h • z) = G.balCocycle h (proj I k z.1) * frame I k z * c := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨⟨p, P⟩, rfl⟩ := mk_surjective I k z
  have hB : G.planeInB (p, P) := (mem_bSub_mk I k _).1 hz
  obtain ⟨c, hc, he⟩ := G.frRep_smul h hB
  refine ⟨c.submatrix (Equiv.emptySum (Fin 0) (Fin k)) (Equiv.emptySum (Fin 0) (Fin k)),
    by rwa [Matrix.det_submatrix_equiv_self], ?_⟩
  change frB I k (h • mk I k (p, P)) = _ * frB I k (mk I k (p, P)) * _
  rw [smul_mk, frB_mk, frB_mk, proj_mk]
  change toSum (G.frRep k (h • p, P)) = _
  rw [he, toSum_mul, toSum_mul_left]

lemma frame_injective (hk : k ≤ G.V.N - 2) (z : bSub I k) :
    Function.Injective (frame I k z).mulVec := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨⟨p, P⟩, rfl⟩ := mk_surjective I k z
  exact toSum_injective (G.frRep_injective hk ((mem_bSub_mk I k _).1 hz))

/-! ### The cocycle on `B` over the base `M̃/Γ` (towards `PlaneBundle`, item 3) -/

/-- a Borel section of the quotient map `M̃ × Gr → (M̃ × Gr)/Γ` -/
noncomputable def bsec (k : ℕ) : FlatBundle I k → G.Mt × Gr G.V.N k :=
  (exists_measurable_section_of_isLocalHomeomorph (isLocalHomeomorph_mk I k)
    (mk_surjective I k)).choose

lemma measurable_bsec (k : ℕ) : Measurable (bsec I k) :=
  (exists_measurable_section_of_isLocalHomeomorph (isLocalHomeomorph_mk I k)
    (mk_surjective I k)).choose_spec.1

lemma mk_bsec (k : ℕ) (ω : FlatBundle I k) : mk I k (bsec I k ω) = ω :=
  (exists_measurable_section_of_isLocalHomeomorph (isLocalHomeomorph_mk I k)
    (mk_surjective I k)).choose_spec.2 ω

/-- the point of `M̃` over a point of the base `M̃/Γ` (`k = 0`), along the Borel section -/
noncomputable def secB (ω : FlatBundle I 0) : G.Mt := (bsec I 0 ω).1

lemma exists_deckB (h : SL(2, ℝ)) (ω : FlatBundle I 0) :
    ∃ δ : G.Γ, δ • secB I (h • ω) = h • secB I ω := by
  have e : mk I 0 (bsec I 0 (h • ω)) = mk I 0 (h • (bsec I 0 ω).1, (bsec I 0 ω).2) := by
    rw [← smul_mk, mk_bsec, mk_bsec]
  obtain ⟨γ, hγ⟩ := Quotient.exact e
  refine ⟨γ⁻¹, ?_⟩
  have h1 : γ • h • secB I ω = secB I (h • ω) := congrArg Prod.fst hγ
  rw [← h1, inv_smul_smul]

/-- **The deck element of `h` at a point `ω` of `M̃/Γ`**: `δ σ(h ω) = h σ(ω)`; defined at
every `ω` (the fibres of `M̃ → M̃/Γ` are single deck orbits). -/
noncomputable def deckB (h : SL(2, ℝ)) (ω : FlatBundle I 0) : G.Γ :=
  (exists_deckB I h ω).choose

lemma deckB_spec (h : SL(2, ℝ)) (ω : FlatBundle I 0) :
    deckB I h ω • secB I (h • ω) = h • secB I ω := (exists_deckB I h ω).choose_spec

lemma deckB_unique {h : SL(2, ℝ)} {ω : FlatBundle I 0} {γ : G.Γ}
    (hγ : γ • secB I (h • ω) = h • secB I ω) : deckB I h ω = γ := by
  have h1 := (deckB_spec I h ω).trans hγ.symm
  have h2 : (γ⁻¹ * deckB I h ω) • secB I (h • ω) = secB I (h • ω) := by
    rw [mul_smul, h1, inv_smul_smul]
  have := G.deck_free _ _ h2
  rw [inv_mul_eq_one] at this
  exact this.symm

lemma deckB_mul (h₁ h₂ : SL(2, ℝ)) (ω : FlatBundle I 0) :
    deckB I (h₁ * h₂) ω = deckB I h₂ ω * deckB I h₁ (h₂ • ω) := by
  refine deckB_unique I ?_
  rw [mul_smul, mul_smul, deckB_spec, G.deck_comm, deckB_spec, mul_smul]

lemma deckB_one (ω : FlatBundle I 0) : deckB I 1 ω = 1 :=
  deckB_unique I (by rw [one_smul, one_smul, one_smul])

/-- **The Kontsevich–Zorich cocycle on `B` over the base `M̃/Γ`**, in the Hodge frames `bframe`
along the Borel section: `A(h, ω) = Ψ_B(σ(hω))ᵀ H(σ(hω)) ρ_abs(δ)⁻¹ Ψ_B(σω)`.  Unlike
`balCocycle` (read along the fundamental domain of `M̃ → M`), it is given by the same formula at
every point (no multiple-branch exception). -/
noncomputable def cocB (h : SL(2, ℝ)) (ω : FlatBundle I 0) :
    Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ :=
  (G.bframe (secB I (h • ω))).transpose * G.hodgeG (secB I (h • ω)) *
    G.ρabs (deckB I h ω)⁻¹ * G.bframe (secB I ω)

lemma inB_transportB (h : SL(2, ℝ)) (ω : FlatBundle I 0) (c : Fin (G.V.N - 2) → ℝ) :
    G.inB (secB I (h • ω)) (G.ρabs (deckB I h ω)⁻¹ *ᵥ (G.bframe (secB I ω) *ᵥ c)) := by
  have h1 : G.inB (h • secB I ω) (G.bframe (secB I ω) *ᵥ c) := G.inB_smul (G.bframe_perp _ c)
  rw [← deckB_spec I h ω] at h1
  rw [G.ρabs_inv]
  exact G.inB_deck h1

lemma bframe_mul_cocB (h : SL(2, ℝ)) (ω : FlatBundle I 0) :
    G.bframe (secB I (h • ω)) * cocB I h ω =
      G.ρabs (deckB I h ω)⁻¹ * G.bframe (secB I ω) := by
  refine mat_ext_mulVec fun c => ?_
  have hp := G.bframe_proj (inB_transportB I h ω c)
  simp only [Matrix.mulVec_mulVec] at hp
  rw [cocB, ← hp]
  simp only [Matrix.mul_assoc]

lemma cocB_eq_of_bframe_mul {h : SL(2, ℝ)} {ω : FlatBundle I 0}
    {M : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ}
    (hM : G.bframe (secB I (h • ω)) * M = G.bframe (secB I (h • ω)) * cocB I h ω) :
    M = cocB I h ω := by
  have e : ∀ M' : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ,
      M' = ((G.bframe (secB I (h • ω))).transpose * G.hodgeG (secB I (h • ω))) *
        (G.bframe (secB I (h • ω)) * M') := by
    intro M'
    rw [← Matrix.mul_assoc, G.bframe_orth, Matrix.one_mul]
  rw [e M, hM, ← e]

/-- the cocycle identity, at every point of the base -/
theorem cocB_mul (h₁ h₂ : SL(2, ℝ)) (ω : FlatBundle I 0) :
    cocB I (h₁ * h₂) ω = cocB I h₁ (h₂ • ω) * cocB I h₂ ω := by
  symm
  refine cocB_eq_of_bframe_mul I ?_
  rw [bframe_mul_cocB, mul_smul, ← Matrix.mul_assoc, bframe_mul_cocB, Matrix.mul_assoc,
    bframe_mul_cocB, ← Matrix.mul_assoc, ← G.ρabs_mul, ← mul_inv_rev, deckB_mul]

theorem cocB_one (ω : FlatBundle I 0) : cocB I 1 ω = 1 := by
  simp only [cocB, deckB_one, inv_one, G.ρabs_one, Matrix.mul_one, one_smul, G.bframe_orth]

/-- the cocycle is symplectic for `Jb`, at every point -/
theorem cocB_symp (h : SL(2, ℝ)) (ω : FlatBundle I 0) :
    (cocB I h ω).transpose * G.V.Jb * cocB I h ω = G.V.Jb := by
  have e := bframe_mul_cocB I h ω
  calc (cocB I h ω).transpose * G.V.Jb * cocB I h ω
      = (G.bframe (secB I (h • ω)) * cocB I h ω).transpose * G.V.J *
          (G.bframe (secB I (h • ω)) * cocB I h ω) := by
        rw [← G.bframe_symp (secB I (h • ω)), Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (G.bframe (secB I ω)).transpose *
          ((G.ρabs (deckB I h ω)⁻¹).transpose * G.V.J * G.ρabs (deckB I h ω)⁻¹) *
          G.bframe (secB I ω) := by
        rw [e, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = G.V.Jb := by rw [G.ρabs_inv_symp, G.bframe_symp]

lemma measurable_secB : Measurable (secB I) := measurable_fst.comp (measurable_bsec I 0)

lemma measurableSet_deckB_preimage (h : SL(2, ℝ)) (γ : G.Γ) :
    MeasurableSet {ω : FlatBundle I 0 | deckB I h ω = γ} := by
  have e : {ω : FlatBundle I 0 | deckB I h ω = γ} =
      {ω | γ • secB I (h • ω) = h • secB I ω} := by
    ext ω
    exact ⟨fun hω => hω ▸ deckB_spec I h ω, fun hω => deckB_unique I hω⟩
  rw [e]
  exact measurableSet_eq_fun ((G.deck_cont γ).measurable.comp ((measurable_secB I).comp
    (continuous_const_smul h).measurable)) ((G.continuous_smul_const h).measurable.comp
    (measurable_secB I))

/-- the cocycle is measurable in the base point (field `A_meas` of `PlaneBundle`) -/
theorem measurable_cocB (h : SL(2, ℝ)) : Measurable (cocB I h) := by
  have hs := measurable_secB I
  have hhs : Measurable fun ω : FlatBundle I 0 => secB I (h • ω) :=
    hs.comp (continuous_const_smul h).measurable
  have hρ : Measurable fun ω : FlatBundle I 0 => G.ρabs (deckB I h ω)⁻¹ :=
    measurable_comp_countable (fun ω => deckB I h ω) (fun γ _ => G.ρabs γ⁻¹)
      (fun γ => by simpa [Set.preimage, Set.mem_singleton_iff] using
        measurableSet_deckB_preimage I h γ) (fun γ => measurable_const)
  exact measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul
    (measurable_matrix_transpose (G.bframe_meas.comp hhs)) (G.hodgeG_cont.measurable.comp hhs))
    hρ) (G.bframe_meas.comp hs)

end FlatBundle

end Cover

/-- **The Oseledets input on the balanced space `B`** (external: Oseledets' multiplicative ergodic
theorem for the Kontsevich–Zorich cocycle on `B` in Hodge frames, in its symplectic form).

The paper uses "`L_l(X)` the sum of the forward Oseledets spaces of [`⋀^l B`] strictly below the
top exponent `Λ_l`" (tex 1327–1328) and "At an affine-regular point a simple wedge of the plane
either has forward rate `Λ_l` or lies in `L_l`" (tex 1508–1509).  Here this is encoded by the
**bottom `l`-dimensional forward Oseledets subspace** `Q x` of `B` (the sum of the Oseledets
spaces of the `l` smallest exponents `λ_{2n-l+1}, …, λ_{2n}`, `2n = dim B`): for a symplectic
cocycle with `λ_l > λ_{l+1}` a simple wedge `F` lies in `L_l` exactly when `F` is not transverse
to `Q^ω`, i.e. `det(Fᵀ J Q) = 0`.  The `l`-dimensional sum exists because the spectrum is
simple (Theorem 1.11, `kz_simple` from `SI.kzI`; for a general spectrum only at the gaps
`λ_l > λ_{l+1}`).  The frames `Q x` are read, like `balCocycle`, in the Hodge frames `bframe` at
the base points `s(x)` of the Borel fundamental domain.  The rate is tied to `StratumInputs.rates`
by the same partial sums `SI.Λ` (exponents `χ`, multiplicities `k` of `SI.kzI.spec`): by the
symmetry of the spectrum (`SI.kzI.symm`) the `l` smallest exponents on `B` sum to `-Λ_l`.

No field is stronger than the theorem: the equivariance holds on an invariant conull set `E` of
regular points only (not everywhere). -/
structure OseledetsInput [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}
    {μ : Measure (unitAreaLocus A)} (SI : StratumInputs 𝔐 μ) (l : ℕ) where
  /-- (D) a measurable choice of frame of the bottom Oseledets space at every point (an arbitrary
  isotropic injective frame off the regular set). -/
  Q : unitAreaLocus A → Matrix (Fin (SI.G.V.N - 2)) (Fin 0 ⊕ Fin l) ℝ
  /-- (D) -/
  measurable_Q : Measurable Q
  /-- (external) the bottom `l`-dimensional Oseledets space of a symplectic cocycle is isotropic
  for `l ≤ n` (Oseledets spaces of exponents `λ, λ'` with `λ + λ' ≠ 0` are `Ω`-orthogonal); off
  the regular set the choice is isotropic by construction. -/
  iso : ∀ x, Isotropic SI.G.V.Jb (Q x)
  /-- (D) `Q x` is a frame (injective). -/
  inj : ∀ x, Function.Injective (Q x).mulVec
  /-- (external) the Oseledets-regular set. -/
  E : Set (unitAreaLocus A)
  /-- (external) "affine-regular point" (tex 1508): almost every point is regular. -/
  ae_E : ∀ᵐ x ∂μ, x ∈ E
  /-- (external) the regular set is invariant under the lower triangular group (forward
  Oseledets data are invariant under `ū_s` and `a_t`, since `a_t ū_s a_{-t} → 1` as `t → ∞`). -/
  smul_E : ∀ h : SL(2, ℝ), h.1 0 1 = 0 → ∀ x ∈ E, h • x ∈ E
  /-- (external) equivariance of the forward Oseledets spaces under the lower triangular group, at
  regular points (the cocycle maps the space at `x` onto the space at `h x`). -/
  equiv : ∀ h : SL(2, ℝ), h.1 0 1 = 0 → ∀ x ∈ E, ∃ gh y gl,
    IsUnit (gh : Matrix (Fin 0) (Fin 0) ℝ).det ∧ IsUnit (gl : Matrix (Fin l) (Fin l) ℝ).det ∧
    SI.G.balCocycle h x * Q x = Q (h • x) * frameChange gh y gl
  /-- (external) Oseledets: the volume of the bottom space grows at the rate `-Λ_l` (the sum of the
  `l` smallest exponents), for the transport on `B` in Hodge frames from `s(x)` (the matrix of
  `StratumInputs.rates`). -/
  rate : ∀ x ∈ E, Tendsto (fun n : ℕ => Real.log (gramDet (SI.G.trB (SL2.aSL n) (SI.G.sec x) *
    fromSum (Q x))) / (2 * n)) atTop (𝓝 (-SI.Λ l))

namespace Cover.FlatBundle

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **The Oseledets hypothesis `hosel` of Lemma 4.2 on the stratum, derived** (tex 1508–1509: "At
an affine-regular point a simple wedge of the plane either has forward rate `Λ_l` or lies in
`L_l`"): at almost every `x`, every `k`-plane of `B_x` transverse to the bottom Oseledets space
(`det(Frᵀ J Q) ≠ 0`, `Fr` the frame map) has forward volume growth rate `Λ_k`.

Upper bound: `StratumInputs.rates` (norm of `⋀^k` of the transport, via `cT_eq_logJac_trB`).
Lower bound: the determinant pairing `det(Frᵀ J Q)² ≤ vol(T Fr)² vol(T Q)²` (`det_pair_sq_le`,
`T` symplectic) and the rate `-Λ_k` of the bottom space (`OseledetsInput.rate`). -/
theorem hosel_of_oseledets {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ)
    (FI : FlatInputs SI.G) (k : ℕ) (hk : k ≤ SI.G.V.N - 2) (O : OseledetsInput SI k) :
    ∀ᵐ x ∂μ, ∀ z : bSub FI k, proj FI k z.1 = x →
      ((frame FI k z).transpose * SI.G.V.Jb * O.Q x).det ≠ 0 →
      Tendsto (fun n : ℕ => c FI k (SL2.aSL n) z.1 / n) atTop (𝓝 (SI.Λ k)) := by
  filter_upwards [O.ae_E, SI.rates, SI.G.ae_Ωs, Measure.support_mem_ae (μ := μ)] with
    x hxE hrate hxΩ hxsupp
  intro z hzx hdet
  obtain ⟨z, hz⟩ := z
  obtain ⟨⟨p, P⟩, rfl⟩ := mk_surjective FI k z
  have hB : SI.G.planeInB (p, P) := (mem_bSub_mk FI k _).1 hz
  have hpx : SI.G.pr p = x := hzx
  have hgood : SI.G.pr p ∈ SI.G.good := by rw [hpx]; exact ⟨hxΩ, hxsupp⟩
  -- the frame at the base point `s x`
  set q := SI.G.sec x with hq
  set Fr := (SI.G.bframe q).transpose * SI.G.hodgeG q * colFrame k (SI.G.canP (p, P)).1 with hFr
  have hfr : SI.G.frRep k (p, P) = Fr := by
    simp only [Cover.frRep, hgood, ite_true]
    rw [hFr, hq, hpx]
  have hB₀ : SI.G.planeInB (q, SI.G.canP (p, P)) := by
    have := SI.G.planeInB_canP (z := (p, P)) hgood hB
    rwa [hpx] at this
  -- the cocycle along `a_n` is the log-Jacobian of the transport on `B` at `s x`
  have hc : ∀ n : ℕ, c FI k (SL2.aSL n) (mk FI k (p, P)) = logJac (SI.G.trB (SL2.aSL n) q) Fr := by
    intro n
    rw [c_mk, ← SI.G.cT_smul k _ (SI.G.repElt p)⁻¹, SI.G.inv_repElt_smul (z := (p, P)) hgood]
    simp only [hpx]
    exact SI.G.cT_eq_logJac_trB _ hB₀
  -- nondegeneracy
  have hFrinj : Function.Injective Fr.mulVec := hfr ▸ SI.G.frRep_injective hk hB
  have hQ' := fromSum_injective (O.inj x)
  set D := (Fr.transpose * SI.G.V.Jb * fromSum (O.Q x)).det with hD
  have hD0 : D ≠ 0 := by
    have h := hdet
    change ((toSum (SI.G.frRep k (p, P))).transpose * SI.G.V.Jb * O.Q x).det ≠ 0 at h
    rwa [hfr, ← toSum_fromSum (O.Q x), det_toSum_pair] at h
  have hgFr : 0 < gramDet Fr := (gramDet_pos_iff Fr).2 hFrinj
  set T : ℕ → Matrix (Fin (SI.G.V.N - 2)) (Fin (SI.G.V.N - 2)) ℝ :=
    fun n => SI.G.trB (SL2.aSL n) q with hT
  have hgT : ∀ n, 0 < gramDet (T n * Fr) := fun n =>
    gramDet_mul_left_pos (SI.G.isUnit_det_trB _ _) hFrinj
  have hgQ : ∀ n, 0 < gramDet (T n * fromSum (O.Q x)) := fun n =>
    gramDet_mul_left_pos (SI.G.isUnit_det_trB _ _) hQ'
  have hext : ∀ n, 0 < extNormSq k (T n) := by
    intro n
    have h1 := gramDet_mul_le_extNormSq (T n) Fr
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg hle hgFr.le
    linarith [hgT n]
  -- the two rates
  have hup := (hrate q (SI.G.pr_sec x hxsupp) k hk).1
  have hlow := O.rate x hxE
  -- squeeze
  have hlogD : Tendsto (fun n : ℕ => (Real.log (D ^ 2) - Real.log (gramDet Fr)) / (2 * n)) atTop
      (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat ((Real.log (D ^ 2) - Real.log (gramDet Fr)) / 2)
    refine h.congr fun n => ?_
    rw [div_div]
  have hL : Tendsto (fun n : ℕ => (Real.log (D ^ 2) - Real.log (gramDet Fr)) / (2 * n) -
      Real.log (gramDet (T n * fromSum (O.Q x))) / (2 * n)) atTop (𝓝 (SI.Λ k)) := by
    have h := hlogD.sub hlow
    rwa [zero_sub, neg_neg] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < 2 * n := by positivity
    rw [hc, logJac, div_div, ← sub_div, div_le_div_iff_of_pos_right hn']
    have hpair := det_pair_sq_le SI.G.V.Jb_orth (SI.G.trB_symp (SL2.aSL n) q) Fr (fromSum (O.Q x))
    have hD2 : 0 < D ^ 2 := by positivity
    have hlog := Real.log_le_log hD2 hpair
    rw [Real.log_mul (hgT n).ne' (hgQ n).ne'] at hlog
    change Real.log (D ^ 2) ≤ Real.log (gramDet (T n * Fr)) +
      Real.log (gramDet (T n * fromSum (O.Q x))) at hlog
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < 2 * n := by positivity
    rw [hc, logJac, div_div]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    have h1 := gramDet_mul_le_extNormSq (T n) Fr
    have hlog := Real.log_le_log (hgT n) h1
    rw [Real.log_mul (hext n).ne' hgFr.ne'] at hlog
    change Real.log (gramDet (T n * Fr)) ≤ Real.log (extNormSq k (T n)) +
      Real.log (gramDet Fr) at hlog
    have e : extNormSq k (T n) = extNormSq k ((SI.G.bframe (SL2.aSL n • q)).transpose *
        SI.G.hodgeG (SL2.aSL n • q) * SI.G.bframe q) := rfl
    rw [e] at hlog
    linarith

end Cover.FlatBundle

end Thm18

end RationalBilliards
