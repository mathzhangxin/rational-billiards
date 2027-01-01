/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.IncrementMeasurable
import RationalBilliards.Sec09_Counting.SuccessorTwoMeshes

/-!
# The first graph test in the absolute projection (discrete case)

Section 9.2, "The absolute plane" (tex 3871–3883): the form `Ω` descends to the absolute
projection; the first graph test at a successful partner gives the rank-one form that Lemma 9.6
needs for the projected plane `P = πD` (`stratum_rankOneAbs`), and the absolute plane of the
partner is the graph of the increment (`pplAbs_graph`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Disc38AbsTest

open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts
  StageChartsV2

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageTestsV4 StageGoodBlocks
  StageDiscV7 DiscreteBuilder23 Sat10Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV)
  {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ}
  {Bst : ℝ} (hρM : ρ (μ.support)ᶜ = 0)
  (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC) (R : ChartRestV2 P ρ W Bst)

/-- the absolute projector does not change the absolute part: `π(vec (π v) 0) = π v` -/
lemma absP_absProj_mulVec (v : Fin G.V.dV → ℝ) : G.V.absP (absProj G *ᵥ v) = G.V.absP v := by
  rw [absProj, LinearMap.toMatrix'_mulVec]
  simp [VModel.absP]

/-- **The form descends to the absolute projection** ("The form descends through all kernel
quotients here", tex 3845): `Ω(absProj v, y) = Ω(v, y)`. -/
lemma Ωf_absProj_mulVec (v y : Fin G.V.dV → ℝ) :
    G.V.Ωf (absProj G *ᵥ v) y = G.V.Ωf v y := by
  rw [VModel.Ωf_apply, VModel.Ωf_apply, absP_absProj_mulVec]

/-- **The first graph test at a successful partner gives the rank-one form in the absolute
projection** (Lemma 9.6 for `E = P`, hypothesis "`[H_*v] = Ω(v, y)[w] + 𝖤v`", tex 3842–3843,
with "`[w] ∈ G^⊥/P` of size `O(cD_j)` and `η_* ≪ e^{-10h}`", tex 3873–3874), in the coordinates
`Fin dV`.  `L` (G/D): coordinates of a complement of `S = D ∩ K` in the frame of `D`; `hκ` (G):
`π` is bounded below on this complement.  The tolerance is `τ ρ_{s,2}` with
`ρ_{s,2} = κ c D_j`. -/
theorem stratum_rankOneAbs {gq : ℕ} (Cg : ℕ × P.𝒜 → Matrix (Fin G.V.dV) (Fin gq) ℝ)
    (hCg : Measurable Cg) (T : TestPar) (hτ0 : 0 ≤ T.τ) (hc0 : 0 ≤ T.c) {j : ℕ}
    {ω : unitAreaLocus A} {a : ℕ × P.𝒜}
    (hok : OKd (stratumTestObjN G P hρM hρC R Cg hCg) T j ω a) {k₂ : ℕ}
    (L : Matrix (Fin (p + 1)) (Fin k₂) ℝ) {κ₂ : ℝ}
    (hκ : ∀ c₂ : Fin k₂ → ℝ,
      eucl (labFrame G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 *ᵥ (L *ᵥ c₂)) ≤
        κ₂ * eucl ((absProj G * labFrame G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 * L)
          *ᵥ c₂)) :
    ∃ w : Fin G.V.dV → ℝ, ∀ c₂ : Fin k₂ → ℝ,
      eucl ((absProj G * gIncL G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 a * L) *ᵥ c₂ -
        G.V.Ωf ((absProj G * labFrame G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 * L) *ᵥ c₂)
          (labRow G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1) • w) ≤
      T.τ * (κ₂ * (T.c * Real.exp (-W j ω))) *
        eucl ((absProj G * labFrame G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 * L)
          *ᵥ c₂) := by
  set src := ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 with hsrc
  obtain ⟨a₁, -, h1⟩ : ∃ a₁ : Fin gq → ℝ, ‖a₁‖ ≤ T.B ∧ ∀ c : Fin (p + 1) → ℝ,
      eucl ((absProj G * gIncL G P src a) *ᵥ c -
        G.V.Ωf (labFrame G P src *ᵥ c) (labRow G P src) • (Cg src *ᵥ a₁)) ≤
      T.τ * T.c * Real.exp (-W j ω) *
        eucl (labFrame G P src *ᵥ c) := hok.1
  refine ⟨Cg src *ᵥ a₁, fun c₂ => ?_⟩
  have h1c := h1 (L *ᵥ c₂)
  have e1 : (absProj G * gIncL G P src a * L) *ᵥ c₂ =
      (absProj G * gIncL G P src a) *ᵥ (L *ᵥ c₂) := by
    rw [Matrix.mulVec_mulVec]
  have e2 : (absProj G * labFrame G P src * L) *ᵥ c₂ =
      absProj G *ᵥ (labFrame G P src *ᵥ (L *ᵥ c₂)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have e3 : G.V.Ωf ((absProj G * labFrame G P src * L) *ᵥ c₂) (labRow G P src) =
      G.V.Ωf (labFrame G P src *ᵥ (L *ᵥ c₂)) (labRow G P src) := by
    rw [e2, Ωf_absProj_mulVec]
  rw [e1, e3]
  have h0 : 0 ≤ T.τ * T.c * Real.exp (-W j ω) :=
    mul_nonneg (mul_nonneg hτ0 hc0) (Real.exp_pos _).le
  calc eucl ((absProj G * gIncL G P src a) *ᵥ (L *ᵥ c₂) -
        G.V.Ωf (labFrame G P src *ᵥ (L *ᵥ c₂)) (labRow G P src) • (Cg src *ᵥ a₁))
      ≤ T.τ * T.c * Real.exp (-W j ω) * eucl (labFrame G P src *ᵥ (L *ᵥ c₂)) := h1c
    _ ≤ T.τ * T.c * Real.exp (-W j ω) *
        (κ₂ * eucl ((absProj G * labFrame G P src * L) *ᵥ c₂)) :=
        mul_le_mul_of_nonneg_left (hκ c₂) h0
    _ = T.τ * (κ₂ * (T.c * Real.exp (-W j ω))) *
        eucl ((absProj G * labFrame G P src * L) *ᵥ c₂) := by ring

/-- **`htest₂` of `NearTwoMesh.NearTwo` on the stratum**, in the coordinates `Fin K.d` and in the
form of the field: frame `Fr₂ = (absProj · F · L)` and increment `Gi₂ = (absProj · gIncL · L)`
(rows reindexed by `finCongr hd`), pairing `omK`, second row `rowCast (labRow)`, test scale
`ρ_{s,2} = κ c D_j` (`stratum_rankOneAbs` transported to these coordinates). -/
theorem stratum_rankOneAbsK {gq : ℕ} (Cg : ℕ × P.𝒜 → Matrix (Fin G.V.dV) (Fin gq) ℝ)
    (hCg : Measurable Cg) (T : TestPar) (hτ0 : 0 ≤ T.τ) (hc0 : 0 ≤ T.c) {j : ℕ}
    {ω : unitAreaLocus A} {a : ℕ × P.𝒜}
    (hok : OKd (stratumTestObjN G P hρM hρC R Cg hCg) T j ω a) {k₂ : ℕ}
    (L : Matrix (Fin (p + 1)) (Fin k₂) ℝ) {κ₂ : ℝ}
    (hκ : ∀ c₂ : Fin k₂ → ℝ,
      eucl (labFrame G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 *ᵥ (L *ᵥ c₂)) ≤
        κ₂ * eucl ((absProj G * labFrame G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 * L)
          *ᵥ c₂)) :
    ∃ w : Fin K.d → ℝ, ∀ c₂ : Fin k₂ → ℝ,
      eucl ((absProj G * gIncL G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 a * L).submatrix
          (finCongr hd) id *ᵥ c₂ -
        (((absProj G * labFrame G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 * L).submatrix
          (finCongr hd) id *ᵥ c₂) ⬝ᵥ
          omK G hd *ᵥ rowCast G hd (labRow G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1)) • w) ≤
      T.τ * (κ₂ * (T.c * Real.exp (-W j ω))) *
        eucl ((absProj G * labFrame G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 * L).submatrix
          (finCongr hd) id *ᵥ c₂) := by
  obtain ⟨w, hw⟩ := stratum_rankOneAbs G P hρM hρC R Cg hCg T hτ0 hc0 hok L hκ
  refine ⟨rowCast G hd w, fun c₂ => ?_⟩
  rw [submatrix_id_mulVec7 G hd, submatrix_id_mulVec7 G hd, omK_apply, ← rowCast_smul7,
    ← rowCast_sub7, eucl_rowCast7, eucl_rowCast7]
  exact hw c₂

/-- **`hsec₂` on the stratum** ("since `Ω(πx, πy) = 1`", tex 3874): if the coordinates `cx₂`
represent the source first row modulo the kernel `K` (`F (c_x − L c_{x,2}) ∈ K`), then
`Ω(Fr₂ c_{x,2}, y) = 1`. -/
theorem stratum_hsecAbs {gq : ℕ} (Cg : ℕ × P.𝒜 → Matrix (Fin G.V.dV) (Fin gq) ℝ)
    (hCg : Measurable Cg) (j : ℕ) (ω : unitAreaLocus A)
    (hω : ω ∈ (chartsROfAtlas P ρ hρM hρC R).Hs j) {k₂ : ℕ}
    (L : Matrix (Fin (p + 1)) (Fin k₂) ℝ) (cx₂ : Fin k₂ → ℝ)
    (hK : labFrame G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 *ᵥ
      (srcCone G P j ω - L *ᵥ cx₂) ∈ G.V.K) :
    ((absProj G * labFrame G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 * L).submatrix
        (finCongr hd) id *ᵥ cx₂) ⬝ᵥ
      omK G hd *ᵥ rowCast G hd (labRow G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1) = 1 := by
  set src := ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 with hsrc
  have h1 : G.V.Ωf (labFrame G P src *ᵥ srcCone G P j ω) (labRow G P src) = 1 :=
    stratum_hsec G P hρM hρC R Cg hCg j ω hω
  have h2 : G.V.Ωf (labFrame G P src *ᵥ (srcCone G P j ω - L *ᵥ cx₂)) (labRow G P src) = 0 :=
    (G.V.mem_K_iff _).1 hK _
  have e2 : (absProj G * labFrame G P src * L) *ᵥ cx₂ =
      absProj G *ᵥ (labFrame G P src *ᵥ (L *ᵥ cx₂)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [submatrix_id_mulVec7 G hd, omK_apply, e2, Ωf_absProj_mulVec]
  rw [Matrix.mulVec_sub, map_sub, LinearMap.sub_apply] at h2
  linarith

/-! ## The objects of group 2 pinned to the plaque -/

/-- the absolute projector in the coordinates `Fin K.d` -/
noncomputable def absK : Matrix (Fin K.d) (Fin K.d) ℝ :=
  (absProj G).submatrix (finCongr hd) (finCongr hd)

lemma absK_mulVec_rowCast (v : Fin G.V.dV → ℝ) :
    absK G hd *ᵥ rowCast G hd v = rowCast G hd (absProj G *ᵥ v) := by
  rw [absK, rowCast_eq_comp, Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id, rowCast_eq_comp]

/-- the absolute projector kills the kernel `K = ker π` -/
lemma absProj_mulVec_of_mem_K {v : Fin G.V.dV → ℝ} (hv : v ∈ G.V.K) : absProj G *ᵥ v = 0 := by
  have h0 : G.V.absP v = 0 := LinearMap.mem_ker.1 hv
  rw [absProj, LinearMap.toMatrix'_mulVec]
  simp [h0]

/-- **The map induced by a block matrix on the absolute space** (D; "with `A = A_a`",
tex 3872), realized on the image of the absolute projector and extended by the identity on
the kernel: `Π B Π + (1 − Π)`. -/
noncomputable def amAbs (B : Matrix (Fin K.d) (Fin K.d) ℝ) : Matrix (Fin K.d) (Fin K.d) ℝ :=
  absK G hd * B * absK G hd + (1 - absK G hd)

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
/-- two square matrices with the same bilinear form are equal -/
theorem eq_of_bilin {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ u v : Fin n → ℝ, u ⬝ᵥ M *ᵥ v = u ⬝ᵥ N *ᵥ v) : M = N := by
  ext i k
  have := h (Pi.single i 1) (Pi.single k 1)
  simpa using this

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
/-- if `J` does not see the kernel of a matrix `Π` on either side and `B` preserves `J`, then
`Π B Π + (1 − Π)` preserves `J` -/
theorem symp_proj {n : ℕ} (Pr B J : Matrix (Fin n) (Fin n) ℝ) (h1 : Pr.transpose * J = J)
    (h2 : J * Pr = J) (hB : B.transpose * J * B = J) :
    (Pr * B * Pr + (1 - Pr)).transpose * J * (Pr * B * Pr + (1 - Pr)) = J := by
  have e1 : (Pr * B * Pr + (1 - Pr)).transpose * J = Pr.transpose * B.transpose * J := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, add_mul, sub_mul, one_mul, h1, sub_self, add_zero,
      Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have e2 : J * (Pr * B * Pr + (1 - Pr)) = J * B * Pr := by
    rw [mul_add, mul_sub, mul_one, h2, sub_self, add_zero, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h2]
  calc (Pr * B * Pr + (1 - Pr)).transpose * J * (Pr * B * Pr + (1 - Pr))
      = Pr.transpose * B.transpose * (J * (Pr * B * Pr + (1 - Pr))) := by
        rw [e1, Matrix.mul_assoc]
    _ = Pr.transpose * (B.transpose * J * B) * Pr := by
        rw [e2]
        simp only [Matrix.mul_assoc]
    _ = J := by rw [hB, h1, h2]

lemma exists_rowCast_eq (u : Fin K.d → ℝ) : ∃ u' : Fin G.V.dV → ℝ, u = rowCast G hd u' :=
  ⟨u ∘ (finCongr hd).symm, by
    rw [rowCast_eq_comp, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]⟩

/-- the form does not see the kernel on the right: `J Π = J` -/
lemma omK_mul_absK : omK G hd * absK G hd = omK G hd := by
  refine eq_of_bilin _ _ fun u v => ?_
  obtain ⟨u', rfl⟩ := exists_rowCast_eq G hd u
  obtain ⟨v', rfl⟩ := exists_rowCast_eq G hd v
  rw [← Matrix.mulVec_mulVec, absK_mulVec_rowCast, omK_apply, omK_apply, VModel.Ωf_apply,
    VModel.Ωf_apply, absP_absProj_mulVec]

/-- the form does not see the kernel on the left: `Πᵀ J = J` -/
lemma absK_transpose_mul_omK : (absK G hd).transpose * omK G hd = omK G hd := by
  refine eq_of_bilin _ _ fun u v => ?_
  obtain ⟨u', rfl⟩ := exists_rowCast_eq G hd u
  obtain ⟨v', rfl⟩ := exists_rowCast_eq G hd v
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    absK_mulVec_rowCast, omK_apply, omK_apply, Ωf_absProj_mulVec]

/-- **The induced map `amAbs B` preserves the form whenever the block matrix `B` does** (the
field `hJ` of `NearTestsGrp` for the pinned group 2 follows from that of group 1: "with the
symplectic pairing preserved on the absolute projection", tex 3837). -/
theorem amAbs_symp {B : Matrix (Fin K.d) (Fin K.d) ℝ}
    (hB : B.transpose * omK G hd * B = omK G hd) :
    (amAbs G hd B).transpose * omK G hd * amAbs G hd B = omK G hd :=
  symp_proj _ B _ (absK_transpose_mul_omK G hd) (omK_mul_absK G hd) hB

/-- **The frame of the absolute plane `P = πD`** of a plaque label (D): the absolute parts of
the frame vectors of `D` with coordinates `L a` (a complement of `S = D ∩ K` in `D`). -/
noncomputable def frAbs {k₂ : ℕ} (L : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ)
    (a : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin k₂) ℝ :=
  (absProj G * labFrame G P a * L a).submatrix (finCongr hd) id

/-- **The increment `H` of the partner's absolute plane** over `P` (eq:h0, tex 3070–3073), in
the frame `frAbs` -/
noncomputable def giAbs {k₂ : ℕ} (L : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ)
    (a a' : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin k₂) ℝ :=
  (absProj G * gIncL G P a a' * L a).submatrix (finCongr hd) id

lemma frAbs_mulVec {k₂ : ℕ} (L : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ) (a : ℕ × P.𝒜)
    (c : Fin k₂ → ℝ) :
    frAbs G P hd L a *ᵥ c = rowCast G hd ((absProj G * labFrame G P a * L a) *ᵥ c) :=
  submatrix_id_mulVec7 G hd _ c

lemma giAbs_mulVec {k₂ : ℕ} (L : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ) (a a' : ℕ × P.𝒜)
    (c : Fin k₂ → ℝ) :
    giAbs G P hd L a a' *ᵥ c = rowCast G hd ((absProj G * gIncL G P a a' * L a) *ᵥ c) :=
  submatrix_id_mulVec7 G hd _ c

/-- **The absolute plane `P` of a plaque label**, spanned by its frame -/
noncomputable def eplAbs {k₂ : ℕ} (L : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ)
    (a : ℕ × P.𝒜) : Submodule ℝ (Fin K.d → ℝ) :=
  LinearMap.range (frAbs G P hd L a).mulVecLin

/-- `hE₂`: the absolute plane is spanned by its frame (by definition) -/
lemma mem_eplAbs_iff {k₂ : ℕ} (L : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ) (a : ℕ × P.𝒜)
    (v : Fin K.d → ℝ) : v ∈ eplAbs G P hd L a ↔ ∃ c, v = frAbs G P hd L a *ᵥ c := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩

/-- **The absolute plane of a partner label**: the image of its full plane under the absolute
projector -/
noncomputable def pplAbs (a' : ℕ × P.𝒜) : Submodule ℝ (Fin K.d → ℝ) :=
  (StageIncV3.planeOf G P hd a').map (absK G hd).mulVecLin

/-- the test scale of group 2: `ρ_{s,2} = κ₂ c D_j` ("`r_* = cD_j`", tex 3872) -/
noncomputable def ρsAbs (W : ℕ → unitAreaLocus A → ℝ) (T : TestPar) (κ₂ : ℝ) (_N j : ℕ)
    (ω : unitAreaLocus A) : ℝ :=
  κ₂ * (T.c * Real.exp (-W j ω))

/-- **`hP₂` from "both maps kill `S`"**: the absolute plane of the partner is the graph of
`giAbs` over the absolute plane of the source (a sufficient criterion for the field `hPg` of
`AbsData`).  Hypotheses: the full partner plane is the graph of `gIncL` over the full
source plane (`planeOf_graph`); `hLF` (G/D): `L Lr` is the identity of `D` modulo the kernel
(`F (c − L L_r c) ∈ K`); `hLG` (G): the absolute increment kills these kernel directions
("`H` factors through `π`, and both maps kill `S`", tex 3075). -/
lemma pplAbs_graph {a a' : ℕ × P.𝒜} {k₂ : ℕ}
    (L : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ) (Lr : Matrix (Fin k₂) (Fin (p + 1)) ℝ)
    (hc : P.cmp a.2 ∈ G.completeC)
    (hgr : ∀ x ∈ StageIncV3.planeOf G P hd a', ∃ c,
      x = coneMatK G P hd a *ᵥ c + gIncLK G P hd a a' *ᵥ c)
    (hLF : ∀ c : Fin (p + 1) → ℝ, labFrame G P a *ᵥ (c - L a *ᵥ (Lr *ᵥ c)) ∈ G.V.K)
    (hLG : ∀ c : Fin (p + 1) → ℝ,
      (absProj G * gIncL G P a a') *ᵥ (c - L a *ᵥ (Lr *ᵥ c)) = 0) :
    ∀ x ∈ pplAbs G P hd a', ∃ c₂, x = frAbs G P hd L a *ᵥ c₂ + giAbs G P hd L a a' *ᵥ c₂ := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨c, rfl⟩ := hgr y hy
  refine ⟨Lr *ᵥ c, ?_⟩
  have e1 : absProj G *ᵥ (labFrame G P a *ᵥ c) =
      (absProj G * labFrame G P a * L a) *ᵥ (Lr *ᵥ c) := by
    have h0 := absProj_mulVec_of_mem_K G (hLF c)
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero] at h0
    rw [h0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have e2 : absProj G *ᵥ (gIncL G P a a' *ᵥ c) =
      (absProj G * gIncL G P a a' * L a) *ᵥ (Lr *ᵥ c) := by
    have h0 := hLG c
    rw [Matrix.mulVec_sub, sub_eq_zero] at h0
    rw [Matrix.mulVec_mulVec, h0, Matrix.mulVec_mulVec]
  show absK G hd *ᵥ (coneMatK G P hd a *ᵥ c + gIncLK G P hd a a' *ᵥ c) = _
  rw [Matrix.mulVec_add, coneMatK_eq_labFrame G P hd hc, gIncLK_mulVec, absK_mulVec_rowCast,
    absK_mulVec_rowCast, frAbs_mulVec, giAbs_mulVec, e1, e2]

/-- **The data of the absolute projection in Lemma 9.6**, at the retained visits `Ret` and the
success sets `Sc` of a skeleton on the stratum:
* `k₂, L` (D): coordinates, in the frame of the plaque plane `D`, of a complement of
  `S = D ∩ K` (`k₂ = dim P`);
* `Lr` (D): a left inverse of `L` modulo the kernel;
* `κ₂, hκ` (G): `π` is bounded below on the complement, `|F L c₂| ≤ κ₂ |π F L c₂|` (compact
  patches; "Work on the compact bounds", tex 3080–3082);
* `hLF` (G/D): `F (c − L L_r c) ∈ K` for every `c`;
* `hPg` (G): the absolute plane of a successful partner is the graph of the increment over
  the absolute plane of the source ("Write `P'` as the graph of `H : P → N_a`", tex 3069).
  It follows from "both maps kill `S`" (tex 3075) by `pplAbs_graph`; that exact statement
  (`S ⊆ D'`) is the paper's for partners of the same ergodic label, whereas the success sets
  here are sets of chart labels defined by the tests alone, so the weaker graph statement is
  the field.  It holds as soon as the increment is small (`hH`, `hlate` of the test inputs)
  and the kernel part of the partner plane is not smaller than that of the source;
* `hFi` (G): the frame of `P` is injective (`π` is injective on the complement). -/
structure AbsData (W : ℕ → unitAreaLocus A → ℝ) (Ret : ℕ → ℕ → Set (unitAreaLocus A)) (h : ℕ)
    (Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)) where
  k₂ : ℕ
  L : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ
  Lr : ℕ × P.𝒜 → Matrix (Fin k₂) (Fin (p + 1)) ℝ
  κ₂ : ℝ
  hκ₂ : 0 ≤ κ₂
  hκ : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) → ∀ c₂ : Fin k₂ → ℝ,
    eucl (labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ
      (L (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c₂)) ≤
    κ₂ * eucl ((absProj G * labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *
      L (PlaqueAtlasT.earlyPt P j ω).1) *ᵥ c₂)
  hLF : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) → ∀ c : Fin (p + 1) → ℝ,
    labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ
      (c - L (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ
        (Lr (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c)) ∈ G.V.K
  hPg : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) → ∀ a ∈ Sc N j ω,
    ∀ x ∈ pplAbs G P hd a, ∃ c₂,
      x = frAbs G P hd L (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c₂ +
        giAbs G P hd L (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ c₂
  hFi : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) →
    IsUnit ((frAbs G P hd L (PlaqueAtlasT.earlyPt P j ω).1).transpose *
      frAbs G P hd L (PlaqueAtlasT.earlyPt P j ω).1).det

end Disc38AbsTest

/-! ## Two groups with the objects of both as parameters -/

namespace Disc38AbsTest

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageDiscV7 NearTwoMesh

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The inputs of Lemma 9.6 with two groups of coordinates, the objects of both groups being
parameters** (`NearTwoMesh.NearTwo` with the space, induced map, planes, frame, increment,
first-row coordinates, pairing, second row and test scale of group 2 fixed in advance).
Fields: for each group the coordinates, their place in the grid, the mesh (D) and the test
inputs (`NearTestsGrp`, classes there); `hcov` (D). -/
structure NearTwoP (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h) (Rn : ℝ)
    (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) (Ppl : S.Pt → Submodule ℝ (Fin K.d → ℝ))
    (Sc : ℕ → ℕ → S.X → Set S.Pt) {k : ℕ}
    (Fr : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin k) ℝ)
    (Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin K.d) (Fin k) ℝ)
    (cx : ℕ → ℕ → S.X → Fin k → ℝ) (J : Matrix (Fin K.d) (Fin K.d) ℝ)
    (ρs : ℕ → ℕ → S.X → ℝ) {d₂ : ℕ}
    (Am : Matrix (Fin K.d) (Fin K.d) ℝ → Matrix (Fin d₂) (Fin d₂) ℝ)
    (Epl₂ : ℕ → ℕ → S.X → Submodule ℝ (Fin d₂ → ℝ)) (Ppl₂ : S.Pt → Submodule ℝ (Fin d₂ → ℝ))
    {k₂ : ℕ} (Fr₂ : ℕ → ℕ → S.X → Matrix (Fin d₂) (Fin k₂) ℝ)
    (Gi₂ : ℕ → ℕ → S.X → S.Pt → Matrix (Fin d₂) (Fin k₂) ℝ)
    (cx₂ : ℕ → ℕ → S.X → Fin k₂ → ℝ) (J₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (yv₂ : ℕ → ℕ → S.X → Fin d₂ → ℝ) (ρs₂ : ℕ → ℕ → S.X → ℝ) where
  n₁ : ℕ
  zc₁ : Submodule ℝ (Fin K.d → ℝ) → Fin n₁ → ℝ
  e₁ : Fin n₁ → Fin G.n
  ms₁ : ℕ → G.α → ℝ
  T₁ : NearTestsGrp S G Rn (fun B => B) Epl Ppl zc₁ e₁ ms₁ Sc Fr Gi cx J
    (fun N j ω => S.y N j ω) ρs
  n₂ : ℕ
  zc₂ : Submodule ℝ (Fin d₂ → ℝ) → Fin n₂ → ℝ
  e₂ : Fin n₂ → Fin G.n
  ms₂ : ℕ → G.α → ℝ
  T₂ : NearTestsGrp S G Rn Am Epl₂ Ppl₂ zc₂ e₂ ms₂ Sc Fr₂ Gi₂ cx₂ J₂ yv₂ ρs₂
  hcov : ∀ i : Fin G.n, (∃ i₁, e₁ i₁ = i) ∨ ∃ i₂, e₂ i₂ = i

/-- the two-group inputs with fixed objects give `NearTwoMesh.NearTwo`, once the six statements
of group 2 are proved for these objects -/
def NearTwoP.toNearTwo {S : Skeleton K p₀} {h : ℕ} {G : ChartGrid S h} {Rn : ℝ}
    {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} {Ppl : S.Pt → Submodule ℝ (Fin K.d → ℝ)}
    {Sc : ℕ → ℕ → S.X → Set S.Pt} {k : ℕ}
    {Fr : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin k) ℝ}
    {Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin K.d) (Fin k) ℝ}
    {cx : ℕ → ℕ → S.X → Fin k → ℝ} {J : Matrix (Fin K.d) (Fin K.d) ℝ}
    {ρs : ℕ → ℕ → S.X → ℝ} {d₂ : ℕ}
    {Am : Matrix (Fin K.d) (Fin K.d) ℝ → Matrix (Fin d₂) (Fin d₂) ℝ}
    {Epl₂ : ℕ → ℕ → S.X → Submodule ℝ (Fin d₂ → ℝ)} {Ppl₂ : S.Pt → Submodule ℝ (Fin d₂ → ℝ)}
    {k₂ : ℕ} {Fr₂ : ℕ → ℕ → S.X → Matrix (Fin d₂) (Fin k₂) ℝ}
    {Gi₂ : ℕ → ℕ → S.X → S.Pt → Matrix (Fin d₂) (Fin k₂) ℝ}
    {cx₂ : ℕ → ℕ → S.X → Fin k₂ → ℝ} {J₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {yv₂ : ℕ → ℕ → S.X → Fin d₂ → ℝ} {ρs₂ : ℕ → ℕ → S.X → ℝ}
    (D : NearTwoP S G Rn Epl Ppl Sc Fr Gi cx J ρs Am Epl₂ Ppl₂ Fr₂ Gi₂ cx₂ J₂ yv₂ ρs₂) (τ : ℝ)
    (hρ₂ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → 0 ≤ ρs₂ N j ω)
    (hE₂ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      ∀ v, v ∈ Epl₂ N j ω ↔ ∃ c, v = Fr₂ N j ω *ᵥ c)
    (hFi₂ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      IsUnit ((Fr₂ N j ω).transpose * Fr₂ N j ω).det)
    (hP₂ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
      ∀ x ∈ Ppl₂ a, ∃ c, x = Fr₂ N j ω *ᵥ c + Gi₂ N j ω a *ᵥ c)
    (htest₂ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
      ∃ w : Fin d₂ → ℝ, ∀ c, eucl (Gi₂ N j ω a *ᵥ c -
        ((Fr₂ N j ω *ᵥ c) ⬝ᵥ J₂ *ᵥ yv₂ N j ω) • w) ≤ τ * ρs₂ N j ω * eucl (Fr₂ N j ω *ᵥ c))
    (hsec₂ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      (Fr₂ N j ω *ᵥ cx₂ N j ω) ⬝ᵥ J₂ *ᵥ yv₂ N j ω = 1) :
    NearTwo S G Rn Epl Ppl Sc Fr Gi cx J ρs τ where
  n₁ := D.n₁
  zc₁ := D.zc₁
  e₁ := D.e₁
  ms₁ := D.ms₁
  T₁ := D.T₁
  d₂ := d₂
  Am := Am
  Epl₂ := Epl₂
  Ppl₂ := Ppl₂
  n₂ := D.n₂
  zc₂ := D.zc₂
  e₂ := D.e₂
  ms₂ := D.ms₂
  k₂ := k₂
  Fr₂ := Fr₂
  Gi₂ := Gi₂
  cx₂ := cx₂
  J₂ := J₂
  yv₂ := yv₂
  ρs₂ := ρs₂
  T₂ := D.T₂
  hρ₂ := hρ₂
  hE₂ := hE₂
  hFi₂ := hFi₂
  hP₂ := hP₂
  htest₂ := htest₂
  hsec₂ := hsec₂
  hcov := D.hcov

end Disc38AbsTest
end RationalBilliards
