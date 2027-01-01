/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.StageDataFromProjections
import RationalBilliards.Sec09_Counting.GoodVisits

/-!
# The frame of the radical of the form on the source plane

Paper, tex 4502–4504, 4911–4917: "Let `R` be the radical of the form on one reference source
plane `D₀` … It has dimension `m = n + s`. … the rank of the restricted form is two, with a
uniformly nondegenerate pair `x_i, y_i`".

`radM`: a Borel orthonormal frame of the radical of an alternating form `J` on the range of a frame
`F`, from a pair `x, y` of the plane. `radM_spec`: if `Ω(x, y) = 1` and the form on the plane has
rank two, its columns are orthonormal and span the radical.

`radF`: this frame for the plane of a plaque label, with the base point of the plaque and its second
row; `RadOk`: what it satisfies at the hits of a source.
-/

open MeasureTheory Set Matrix

namespace RationalBilliards
namespace Sat14Rel

open FlatGr CanonFr MeasFrames

variable {d k m : ℕ}

/-- the two rows as the columns of a matrix -/
def pairM (x y : Fin d → ℝ) : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun i j => ![x i, y i] j

lemma pairM_mulVec (x y : Fin d → ℝ) (c : Fin 2 → ℝ) :
    pairM x y *ᵥ c = c 0 • x + c 1 • y := by
  ext i
  simp [pairM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- the frame of `P_D J x, P_D J y`: the orthogonal complement of the radical in the plane -/
noncomputable def compM (J : Matrix (Fin d) (Fin d) ℝ) (F : Matrix (Fin d) (Fin k) ℝ)
    (x y : Fin d → ℝ) : Matrix (Fin d) (Fin 2) ℝ := projOf F * (J * pairM x y)

/-- **the frame of the radical** (D; tex 4502–4504, 4911–4913) -/
noncomputable def radM (m : ℕ) (J : Matrix (Fin d) (Fin d) ℝ) (F : Matrix (Fin d) (Fin k) ℝ)
    (x y : Fin d → ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  (Matrix.of (planeFr m (projOf F - projOf (compM J F x y)))).transpose

/-- **`radM` is an orthonormal frame of the radical**, see the module docstring -/
theorem radM_spec {J : Matrix (Fin d) (Fin d) ℝ} (hJ : ∀ w, w ⬝ᵥ J *ᵥ w = 0)
    {F : Matrix (Fin d) (Fin k) ℝ} (hF : 0 < gramDet F) (hk : k = m + 2) {x y : Fin d → ℝ}
    (hx : x ∈ LinearMap.range F.mulVecLin) (hy : y ∈ LinearMap.range F.mulVecLin)
    (hxy : x ⬝ᵥ J *ᵥ y = 1)
    (hrk : ∀ u ∈ LinearMap.range F.mulVecLin, ∀ v ∈ LinearMap.range F.mulVecLin,
      (u - (u ⬝ᵥ J *ᵥ y) • x + (u ⬝ᵥ J *ᵥ x) • y) ⬝ᵥ J *ᵥ v = 0) :
    (radM m J F x y).transpose * radM m J F x y = 1 ∧
      ∀ v, v ∈ LinearMap.range (radM m J F x y).mulVecLin ↔
        v ∈ LinearMap.range F.mulVecLin ∧ ∀ u ∈ LinearMap.range F.mulVecLin, v ⬝ᵥ J *ᵥ u = 0 := by
  classical
  have hsk : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u) := fun u v => by
    have h := hJ (u + v)
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hJ, hJ] at h
    linarith
  set D := LinearMap.range F.mulVecLin with hD
  have hPm := projOf_mem hF
  have hPr : LinearMap.range (projOf F).mulVecLin = D := CanonFr.range_projOf hF
  have hfix : ∀ v ∈ D, projOf F *ᵥ v = v := fun v hv => mulVec_of_mem_range hPm.1 (hPr ▸ hv)
  have hdot : ∀ u ∈ D, ∀ w, u ⬝ᵥ (projOf F *ᵥ w) = u ⬝ᵥ w := fun u hu w => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPm.1.symm, hfix u hu]
  set C := compM J F x y with hC
  have hCv : ∀ c, C *ᵥ c = projOf F *ᵥ (c 0 • J *ᵥ x + c 1 • J *ᵥ y) := fun c => by
    rw [hC, compM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pairM_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hCD : ∀ u ∈ D, ∀ c, u ⬝ᵥ (C *ᵥ c) = c 0 * (u ⬝ᵥ J *ᵥ x) + c 1 * (u ⬝ᵥ J *ᵥ y) :=
    fun u hu c => by
      rw [hCv, hdot u hu, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
  have hyx : y ⬝ᵥ J *ᵥ x = -1 := by rw [hsk, hxy]
  have hCp : 0 < gramDet C := by
    refine (gramDet_pos_iff _).2 ((injective_iff_map_eq_zero C.mulVecLin).2 fun c hc => ?_)
    change C *ᵥ c = 0 at hc
    have h1 := hCD y hy c
    have h2 := hCD x hx c
    rw [hc, dotProduct_zero, hyx, hJ] at h1
    rw [hc, dotProduct_zero, hxy, hJ] at h2
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.zero_apply]; linarith
    · simp only [Fin.mk_one, Pi.zero_apply]; linarith
  have hQm := projOf_mem hCp
  have hQr : LinearMap.range (projOf C).mulVecLin = LinearMap.range C.mulVecLin :=
    CanonFr.range_projOf hCp
  have hle : LinearMap.range (projOf C).mulVecLin ≤ LinearMap.range (projOf F).mulVecLin := by
    rw [hQr]
    rintro _ ⟨c, rfl⟩
    exact ⟨_, (hCv c).symm⟩
  set R := projOf F - projOf C with hR
  have hRo : IsOrthProj R := isOrthProj_sub hPm.1 hQm.1 hle
  have hRt : R.trace = m := by
    rw [hR, Matrix.trace_sub, hPm.2, hQm.2, hk]; push_cast; ring
  -- the range of the difference
  have hRr : ∀ v, v ∈ LinearMap.range R.mulVecLin ↔
      v ∈ D ∧ v ⬝ᵥ J *ᵥ x = 0 ∧ v ⬝ᵥ J *ᵥ y = 0 := fun v => by
    constructor
    · intro hv
      have hvD : v ∈ D := hPr ▸ range_sub_le hle hv
      have h0 : ∀ c, v ⬝ᵥ (C *ᵥ c) = 0 := fun c => by
        have h1 : R *ᵥ (C *ᵥ c) = 0 := by
          have h2 : C *ᵥ c ∈ D := by rw [hCv, ← hPr]; exact ⟨_, rfl⟩
          rw [hR, Matrix.sub_mulVec, hfix _ h2,
            mulVec_of_mem_range hQm.1 (hQr ▸ ⟨c, rfl⟩), sub_self]
        have h3 := mulVec_of_mem_range hRo hv
        rw [← h3, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRo.symm,
          h1, zero_dotProduct]
      have e1 := h0 (Pi.single 0 1)
      have e2 := h0 (Pi.single 1 1)
      rw [hCD v hvD] at e1 e2
      simp at e1 e2
      exact ⟨hvD, e1, e2⟩
    · rintro ⟨hvD, h1, h2⟩
      refine ⟨v, ?_⟩
      change R *ᵥ v = v
      have h3 : projOf C *ᵥ v = 0 := by
        have h4 : C.transpose *ᵥ v = 0 := by
          refine dotProduct_eq_zero _ fun c => ?_
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
            hCD v hvD, h1, h2]
          ring
        rw [projOf, ← Matrix.mulVec_mulVec, h4, Matrix.mulVec_zero]
      rw [hR, Matrix.sub_mulVec, hfix v hvD, h3, sub_zero]
  have hmd : m ≤ d := by
    have h1 := LinearMap.finrank_range_of_inj (f := F.mulVecLin) ((gramDet_pos_iff F).1 hF)
    have h2 := Submodule.finrank_le (LinearMap.range F.mulVecLin)
    rw [h1, Module.finrank_fin_fun, Module.finrank_fin_fun] at h2
    omega
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    have h := planeFr_orth hmd R i j
    rw [Matrix.one_apply, ← h]
    rfl
  · have h1 : LinearMap.range (radM m J F x y).mulVecLin = LinearMap.range R.mulVecLin := by
      rw [← span_planeFr hRo hRt, Matrix.range_mulVecLin]
      rfl
    rw [h1, hRr]
    constructor
    · rintro ⟨hvD, h2, h3⟩
      refine ⟨hvD, fun u hu => ?_⟩
      have h4 := hrk v hvD u hu
      rwa [h2, h3, zero_smul, zero_smul, sub_zero, add_zero] at h4
    · rintro ⟨hvD, h2⟩
      exact ⟨hvD, h2 x hx, h2 y hy⟩

lemma measurable_pairM {α : Type*} [MeasurableSpace α] {x y : α → Fin d → ℝ}
    (hx : Measurable x) (hy : Measurable y) : Measurable fun a => pairM (x a) (y a) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · exact measurable_pi_iff.1 hx i
  · have : j = 0 := Subsingleton.elim _ _
    subst this
    exact measurable_pi_iff.1 hy i

lemma measurable_sub_matrix {α : Type*} [MeasurableSpace α] {P Q : α → Matrix (Fin d) (Fin d) ℝ}
    (hx : Measurable P) (hy : Measurable Q) : Measurable fun a => P a - Q a :=
  Measurable.of_eval_matrix _ fun i j => (hx.eval_matrix (i := i) (j := j)).sub (hy.eval_matrix)

lemma measurable_planeFr_matrix {α : Type*} [MeasurableSpace α] {P : α → Matrix (Fin d) (Fin d) ℝ}
    (hx : Measurable P) : Measurable fun a => (Matrix.of (planeFr m (P a))).transpose := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp
    ((measurable_planeFr (n := d) m).comp hx))

lemma measurable_mul_mul {α : Type*} [MeasurableSpace α] {P : α → Matrix (Fin d) (Fin d) ℝ}
    {Q : α → Matrix (Fin d) (Fin 2) ℝ} (J : Matrix (Fin d) (Fin d) ℝ)
    (hx : Measurable P) (hy : Measurable Q) : Measurable fun a => P a * (J * Q a) :=
  measurable_matrix_mul hx (measurable_matrix_mul measurable_const hy)
/-- the frame of the radical is a Borel function of the plane and the pair -/
theorem measurable_radM {α : Type*} [MeasurableSpace α] (J : Matrix (Fin d) (Fin d) ℝ)
    {F : α → Matrix (Fin d) (Fin k) ℝ} {x y : α → Fin d → ℝ} (hF : Measurable F)
    (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => radM m J (F a) (x a) (y a) :=
  measurable_planeFr_matrix (measurable_sub_matrix (measurable_projOf hF)
    (measurable_projOf (measurable_mul_mul J (measurable_projOf hF) (measurable_pairM hx hy))))

/-- "the rank of the restricted form is two" does not depend on the first row used in the pair -/
theorem rank_change {J : Matrix (Fin d) (Fin d) ℝ} (hJ : ∀ w, w ⬝ᵥ J *ᵥ w = 0)
    {D : Submodule ℝ (Fin d → ℝ)} {x x₀ y : Fin d → ℝ} (hx₀ : x₀ ∈ D) (hy : y ∈ D)
    (hxy₀ : x₀ ⬝ᵥ J *ᵥ y = 1)
    (hrk : ∀ u ∈ D, ∀ v ∈ D,
      (u - (u ⬝ᵥ J *ᵥ y) • x + (u ⬝ᵥ J *ᵥ x) • y) ⬝ᵥ J *ᵥ v = 0) :
    ∀ u ∈ D, ∀ v ∈ D,
      (u - (u ⬝ᵥ J *ᵥ y) • x₀ + (u ⬝ᵥ J *ᵥ x₀) • y) ⬝ᵥ J *ᵥ v = 0 := by
  have hsk : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u) := fun u v => by
    have h := hJ (u + v)
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hJ, hJ] at h
    linarith
  intro u hu v hv
  set w := u - (u ⬝ᵥ J *ᵥ y) • x₀ + (u ⬝ᵥ J *ᵥ x₀) • y with hw
  have hwD : w ∈ D := D.add_mem (D.sub_mem hu (D.smul_mem _ hx₀)) (D.smul_mem _ hy)
  have e : ∀ z, w ⬝ᵥ J *ᵥ z = u ⬝ᵥ J *ᵥ z - (u ⬝ᵥ J *ᵥ y) * (x₀ ⬝ᵥ J *ᵥ z) +
      (u ⬝ᵥ J *ᵥ x₀) * (y ⬝ᵥ J *ᵥ z) := fun z => by
    rw [hw, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
  have e1 : w ⬝ᵥ J *ᵥ y = 0 := by rw [e, hxy₀, hJ]; ring
  have e2 : w ⬝ᵥ J *ᵥ x₀ = 0 := by rw [e, hJ, hsk y x₀, hxy₀]; ring
  have h1 : ∀ z ∈ D, w ⬝ᵥ J *ᵥ z + (w ⬝ᵥ J *ᵥ x) * (y ⬝ᵥ J *ᵥ z) = 0 := fun z hz => by
    have h := hrk w hwD z hz
    rwa [e1, zero_smul, sub_zero, add_dotProduct, smul_dotProduct, smul_eq_mul] at h
  have h2 := h1 x₀ hx₀
  rw [e2, hsk y x₀, hxy₀] at h2
  have h3 : w ⬝ᵥ J *ᵥ x = 0 := by linarith
  have h4 := h1 v hv
  rwa [h3, zero_mul, add_zero] at h4

section Frame

open Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StageCodingV3 StageIncV3 StageGoodBlocks StageDiscV7 StageTestsV4 DiscreteAssembly
open scoped MatrixGroups

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ} (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- the first row of the base point of a plaque label, in the coordinates of the skeleton -/
noncomputable def baseRow (a : ℕ × P.𝒜) : Fin K.d → ℝ := coneMatK G P hd a *ᵥ Fin.cons 1 0

/-- **the frame of the radical of the form on the plane of a plaque label** (D; tex 4502–4504,
4911–4913) -/
noncomputable def radF (a : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin K.m) ℝ :=
  radM K.m (omK G hd) (coneMatK G P hd a) (baseRow G P hd a) (rowCast G hd (labRow G P a))

theorem measurable_radF : Measurable (radF G P hd) := by
  have h1 : Measurable (coneMatK G P hd) := measurable_coneMatK G P hd
  have h2 : Measurable fun a : ℕ × P.𝒜 => rowCast G hd (labRow G P a) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (measurable_labRow G P)
  have h3 : Measurable (baseRow G P hd) := by
    refine measurable_pi_iff.2 fun i => ?_
    have h : Measurable fun a : ℕ × P.𝒜 => ∑ l, coneMatK G P hd a i l *
        (Fin.cons 1 0 : Fin (p + 1) → ℝ) l :=
      Finset.measurable_fun_sum _ fun l _ => (h1.eval_matrix (i := i) (j := l)).mul_const _
    exact h
  exact measurable_radM (omK G hd) h1 h3 h2

/-- (D) **`radF` is an orthonormal frame of the radical of the planes of the source `ω`, on which
the
form has rank two** (tex 4911–4917), at all complete visits; proved for almost every source in
`Sec11_Relative/FormRankTwo.lean` (`radF_spec`, `ae_rankSet`) -/
def RadOk (ω : unitAreaLocus A) : Prop := ∀ j N : ℕ,
  PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
    (radF G P hd (PlaqueAtlasT.earlyPt P j ω).1).transpose *
        radF G P hd (PlaqueAtlasT.earlyPt P j ω).1 = 1 ∧
      (∀ v ∈ LinearMap.range (radF G P hd (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin,
        v ∈ EplS G P hd N j ω ∧ ∀ u ∈ EplS G P hd N j ω, v ⬝ᵥ omK G hd *ᵥ u = 0) ∧
      ∀ u ∈ EplS G P hd N j ω,
        u - (u ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G P (PlaqueAtlasT.earlyPt P j ω).1)) •
            (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone G P j ω) +
          (u ⬝ᵥ omK G hd *ᵥ (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone G P j ω)) •
            rowCast G hd (labRow G P (PlaqueAtlasT.earlyPt P j ω).1) ∈
        LinearMap.range (radF G P hd (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin

end Frame

end Sat14Rel
end RationalBilliards
