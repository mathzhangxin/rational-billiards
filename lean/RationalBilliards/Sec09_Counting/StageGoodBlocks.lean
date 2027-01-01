/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.GoodBlockFactor

/-!
# Good blocks and good returns from the actual Jacobians

The good blocks (tex 1391–1397, 3638–3655) for the volumes of the planes `D` under the return
matrices: the volume ratio in any frame (`sqrt_gramDet_orth_eq`), Lemma 4.2 at the returns
(`GoodBridge.ret_bad_le`, tex 3651–3655), and the frames of the planes at good candidates
(`PlaneFramesR`, tex 3792–3800).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageGoodBlocks
open StageIncV3

section LinAlg

variable {d m l : ℕ}

/-- a change of frame `M = P C` multiplies volumes by `det C` -/
lemma gramDet_mul_mul (A : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin m) ℝ) : gramDet (A * (P * C)) = C.det ^ 2 * gramDet (A * P) := by
  have e : (A * (P * C)).transpose * (A * (P * C)) =
      C.transpose * ((A * P).transpose * (A * P)) * C := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [gramDet, e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, gramDet]
  ring

/-- reindexing the columns does not change the volume -/
lemma gramDet_submatrix (M : Matrix (Fin d) (Fin l) ℝ) (e : Fin m ≃ Fin l) :
    gramDet (M.submatrix id e) = gramDet M := by
  have : (M.submatrix id e).transpose * M.submatrix id e = (M.transpose * M).submatrix e e := by
    ext i j; simp [Matrix.mul_apply]
  rw [gramDet, this, Matrix.det_submatrix_equiv_self]; rfl

/-- **Volume ratio in any frame**: for an orthonormal frame `P` and a frame `M` (`gramDet M ≠ 0`)
whose columns lie in the span of `P` (same number of columns up to `e`), the Jacobian of `A` on
the plane is `√gramDet(AP) = √gramDet(AM) / √gramDet M`. -/
theorem sqrt_gramDet_orth_eq (A : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (hP : P.transpose * P = 1) (M : Matrix (Fin d) (Fin l) ℝ) (e : Fin m ≃ Fin l)
    (hM : gramDet M ≠ 0) (hcol : ∀ c, (fun r => M r c) ∈ LinearMap.range P.mulVecLin) :
    Real.sqrt (gramDet (A * P)) =
      Real.sqrt (gramDet (A * M)) / Real.sqrt (gramDet M) := by
  set M' := M.submatrix id e
  have hPP : P * P.transpose * M' = M' := by
    ext r c
    obtain ⟨x, hx⟩ := hcol (e c)
    have hx' : P *ᵥ x = fun r => M r (e c) := hx
    have h1 : (P * P.transpose * M') r c = ((P * P.transpose) *ᵥ (fun r => M r (e c))) r := by
      simp [M', Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [h1, ← hx', Matrix.mulVec_mulVec, Matrix.mul_assoc, hP, Matrix.mul_one, hx']
    rfl
  set C := P.transpose * M'
  have hMC : M' = P * C := by rw [← hPP, Matrix.mul_assoc]
  have hg1 : gramDet (A * M) = C.det ^ 2 * gramDet (A * P) := by
    have := gramDet_mul_mul A P C
    rw [← hMC, show A * M' = (A * M).submatrix id e by ext i j; simp [M', Matrix.mul_apply],
      gramDet_submatrix] at this
    exact this
  have hg2 : gramDet M = C.det ^ 2 := by
    have := gramDet_mul_mul 1 P C
    rw [← hMC, Matrix.one_mul, Matrix.one_mul, show M' = M.submatrix id e from rfl,
      gramDet_submatrix] at this
    rw [this, gramDet, hP, Matrix.det_one, mul_one]
  have hC : C.det ≠ 0 := by
    intro h; apply hM; rw [hg2, h]; ring
  rw [hg1, hg2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    mul_div_cancel_left₀ _ (abs_pos.2 hC).ne']

end LinAlg

variable {p d : ℕ}

/-- the matrix of a linear map from the cone `ℝ^{p+1}` to `V` (columns: images of the standard
basis) -/
noncomputable def linMat (F : Ep p →ₗ[ℝ] Vd d) : Matrix (Fin d) (Fin (p + 1)) ℝ :=
  Matrix.of fun r c => F (EuclideanSpace.single c 1) r

/-- **The section Jacobian is the volume of the matrix**: for injective `F`,
`secJac F = |det (secMap F)| = √gramDet(linMat F)` (`secMap F` is `F` followed by an isometric
chart of its image, so its Gram matrix is that of `F`). -/
theorem secJac_eq_sqrt_gramDet {F : Ep p →ₗ[ℝ] Vd d} (hF : Function.Injective F) :
    secJac F = Real.sqrt (gramDet (linMat F)) := by
  set L : Ep p →ₗ[ℝ] Ep p := ((secMap F : Ep p ≃L[ℝ] Ep p) : Ep p →ₗ[ℝ] Ep p) with hL
  have hn : ∀ x, ‖L x‖ = ‖F x‖ := fun x => norm_secMap hF x
  have hinner : ∀ x y, inner ℝ (L x) (L y) = inner ℝ (F x) (F y) := by
    intro x y
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
      ← map_add, hn, hn, hn]
  set b := (EuclideanSpace.basisFun (Fin (p + 1)) ℝ).toBasis
  set Lm := LinearMap.toMatrix b b L
  have hLm : Lm.transpose * Lm = (linMat F).transpose * linMat F := by
    ext i j
    have h := hinner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    simpa [Matrix.mul_apply, Lm, LinearMap.toMatrix_apply, linMat, b, mul_comm] using h
  have hdet : secJac F = |Lm.det| := by
    rw [secJac, LinearMap.det_toMatrix]
  rw [hdet, gramDet, ← hLm, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

open Classical in
/-- off injective maps `secMap` is the identity -/
lemma secJac_of_not_injective {F : Ep p →ₗ[ℝ] Vd d} (hF : ¬ Function.Injective F) :
    secJac F = 1 := by
  simp only [secJac, secMap, hF, dite_false]
  show |LinearMap.det (LinearMap.id : Ep p →ₗ[ℝ] Ep p)| = 1
  rw [LinearMap.det_id, abs_one]

section Stratum

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p)

/-- the matrix of the plaque cone `coneV a` (columns: images of the standard basis) -/
noncomputable def coneMat (a : P.𝒜) : Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ :=
  Matrix.of fun r c => coneV G P a (EuclideanSpace.single c 1) r

/-- the developed first row of a plaque point -/
noncomputable def devPt (a : P.𝒜) (z : Fin p → ℝ) : Fin G.V.dV → ℝ :=
  (G.dev (P.plaqueEv (a, z))).1

lemma measurable_devPt (z : Fin p → ℝ) : Measurable fun a => devPt G P a z :=
  measurable_fst.comp (G.dev_cont.measurable.comp
    (P.measurable_plaqueEv.comp (measurable_id.prodMk measurable_const)))

/-- the cone matrix read from developed plaque points (measurable by construction) -/
noncomputable def devMat (a : P.𝒜) : Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ :=
  Matrix.of fun r c => Fin.cases (devPt G P a 0 r)
    (fun i => devPt G P a (Pi.single i 1) r - devPt G P a 0 r) c

lemma measurable_devMat : Measurable (devMat G P) := by
  refine Measurable.of_eval_matrix _ fun r c => ?_
  cases c using Fin.cases with
  | zero => exact (measurable_pi_apply r).comp (measurable_devPt G P 0)
  | succ i =>
    exact ((measurable_pi_apply r).comp (measurable_devPt G P _)).sub
      ((measurable_pi_apply r).comp (measurable_devPt G P 0))

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] hS in
lemma single_zero_eq_cone1 : (EuclideanSpace.single (0 : Fin (p + 1)) (1 : ℝ)) = cone1 0 := by
  ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [cone1]

lemma single_succ_eq_cone1 (i : Fin p) :
    (EuclideanSpace.single i.succ (1 : ℝ)) = cone1 (Pi.single i 1) - cone1 0 := by
  ext k; refine Fin.cases ?_ (fun k => ?_) k
  · simp [cone1]
  · by_cases h : k = i
    · subst h; simp [cone1]
    · simp [cone1, h]

lemma coneMat_eq_devMat {a : P.𝒜} (ha : P.cmp a ∈ G.completeC) :
    coneMat G P a = devMat G P a := by
  ext r c
  cases c using Fin.cases with
  | zero =>
    simp only [coneMat, devMat, devPt, Matrix.of_apply, Fin.cases_zero, single_zero_eq_cone1,
      dev_plaqueEv_fst G P ha]
  | succ i =>
    simp only [coneMat, devMat, devPt, Matrix.of_apply, Fin.cases_succ, single_succ_eq_cone1,
      map_sub, dev_plaqueEv_fst G P ha, Pi.sub_apply]

lemma coneV_eq_zero {a : P.𝒜} (ha : P.cmp a ∉ G.completeC) : coneV G P a = 0 := by
  ext e r
  simp [coneV_apply, cmpData, ha]

open Classical in
lemma measurable_coneMat : Measurable (coneMat G P) := by
  have e : coneMat G P = fun a => if P.cmp a ∈ G.completeC then devMat G P a else 0 := by
    funext a
    split_ifs with ha
    · exact coneMat_eq_devMat G P ha
    · ext r c; simp [coneMat, coneV_eq_zero G P ha]
  rw [e]
  exact Measurable.ite (P.hcmp G.measurableSet_completeC) (measurable_devMat G P)
    measurable_const

lemma linMat_Fstr (a : ℕ × P.𝒜) (T : FlatT G) :
    linMat (Fstr G P a T) = T.mat * coneMat G P a.2 := by
  ext r c
  simp [linMat, Fstr, matLin, coneMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma Fstr_eq_zero {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∉ G.completeC) (T : FlatT G) :
    Fstr G P a T = 0 := by
  ext e r
  simp [Fstr, matLin, coneV_eq_zero G P ha]

lemma not_injective_zero : ¬ Function.Injective (0 : Ep p →ₗ[ℝ] Vd G.V.dV) := by
  intro h
  have h1 := h (a₁ := EuclideanSpace.single 0 1) (a₂ := 0) (by simp)
  have h2 : (EuclideanSpace.single (0 : Fin (p + 1)) (1 : ℝ)) 0 = 0 := by rw [h1]; rfl
  simp at h2

open Classical in
/-- **The section Jacobian of the actual return on the plaque cone**, as a volume of a matrix:
`secJac (T|_D) = √gramDet(T · coneMat a)` at labels of complete components, `1` (the value of
`secJac` off injective maps) otherwise. -/
theorem secJac_Fstr (a : ℕ × P.𝒜) (T : FlatT G) :
    secJac (Fstr G P a T) = if P.cmp a.2 ∈ G.completeC then
      Real.sqrt (gramDet (T.mat * coneMat G P a.2)) else 1 := by
  split_ifs with ha
  · rw [secJac_eq_sqrt_gramDet (Fstr_injective G P ha T), linMat_Fstr]
  · refine secJac_of_not_injective ?_
    rw [Fstr_eq_zero G P ha]
    exact not_injective_zero G

open Classical in
lemma measurable_secJac_Fstr (T : FlatT G) :
    Measurable fun a : ℕ × P.𝒜 => secJac (Fstr G P a T) := by
  simp_rw [secJac_Fstr]
  refine Measurable.ite ((P.hcmp.comp measurable_snd) G.measurableSet_completeC) ?_
    measurable_const
  exact Real.continuous_sqrt.measurable.comp (measurable_matrix_det (measurable_matrix_mul
    (measurable_matrix_transpose (measurable_matrix_mul measurable_const
      ((measurable_coneMat G P).comp measurable_snd)))
    (measurable_matrix_mul measurable_const ((measurable_coneMat G P).comp measurable_snd))))

lemma coneMat_mulVec (a : P.𝒜) (v : Fin (p + 1) → ℝ) :
    coneMat G P a *ᵥ v = coneV G P a (WithLp.toLp 2 v) := by
  have hv : (WithLp.toLp 2 v : Ep p) = ∑ c, v c • EuclideanSpace.single c (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  ext r
  simp [coneMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma gramDet_coneMat_pos {a : P.𝒜} (ha : P.cmp a ∈ G.completeC) :
    0 < gramDet (coneMat G P a) := by
  refine (gramDet_pos_iff _).2 fun v w hvw => ?_
  simp only [coneMat_mulVec] at hvw
  have := coneV_injective G P ha hvw
  simpa using congrArg (WithLp.ofLp) this

variable {K : DiscreteAssembly.DiscreteConstants} (hd : K.d = G.V.dV)

/-- **A frame of the plaque plane `D_a`** in the coordinates `Fin K.d` (the cone matrix with its
rows read through `rowCast`): its columns span `planeOf a` (`coneMatK_col_mem`). -/
noncomputable def coneMatK (a : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin (p + 1)) ℝ :=
  (coneMat G P a.2).submatrix (finCongr hd) id

lemma coneMatK_col_mem (a : ℕ × P.𝒜) (c : Fin (p + 1)) :
    (fun r => coneMatK G P hd a r c) ∈ planeOf G P hd a :=
  ⟨coneV G P a.2 (EuclideanSpace.single c 1), LinearMap.mem_range_self _ _, rfl⟩

lemma gramDet_coneMatK (a : ℕ × P.𝒜) : gramDet (coneMatK G P hd a) = gramDet (coneMat G P a.2) := by
  have : (coneMatK G P hd a).transpose * coneMatK G P hd a =
      (coneMat G P a.2).transpose * coneMat G P a.2 := by
    ext i j
    simp only [coneMatK, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
    exact Equiv.sum_comp (finCongr hd) (fun r => coneMat G P a.2 r i * coneMat G P a.2 r j)
  rw [gramDet, this]; rfl

lemma measurable_coneMatK : Measurable (coneMatK G P hd) :=
  Measurable.of_eval_matrix _ fun _ _ =>
    ((measurable_coneMat G P).comp measurable_snd).eval_matrix

/-- **The Jacobian of a matrix on the plaque plane** `Jac(M|_{D_a})`: volume of the image of a
frame of `D_a` divided by the volume of the frame (independent of the frame,
`sqrt_gramDet_orth_eq`). -/
noncomputable def planeJac (M : Matrix (Fin K.d) (Fin K.d) ℝ) (a : ℕ × P.𝒜) : ℝ :=
  Real.sqrt (gramDet (M * coneMatK G P hd a)) / Real.sqrt (gramDet (coneMatK G P hd a))

lemma measurable_planeJac (M : Matrix (Fin K.d) (Fin K.d) ℝ) :
    Measurable fun a => planeJac G P hd M a := by
  have h1 := measurable_coneMatK G P hd
  refine (Real.continuous_sqrt.measurable.comp (measurable_matrix_det (measurable_matrix_mul
    (measurable_matrix_transpose (measurable_matrix_mul measurable_const h1))
    (measurable_matrix_mul measurable_const h1)))).div
    (Real.continuous_sqrt.measurable.comp (measurable_matrix_det (measurable_matrix_mul
      (measurable_matrix_transpose h1) h1)))

/-! ### The block matrices, the return matrices and the good-block events -/

/-- the hits at the visit `j` (the earlier point lies in a complete component; `= Hs j` of the
stage charts) -/
noncomputable def hitAt (j : ℕ) : Set (unitAreaLocus A) :=
  PlaqueAtlasT.earlyPt P j ⁻¹' PlaqueAtlasT.hitReg P j

lemma measurableSet_hitAt (j : ℕ) : MeasurableSet (hitAt G P j) :=
  (PlaqueAtlasT.measurable_earlyPt P j) (PlaqueAtlasT.measurableSet_hitReg P j)

/-- **The block matrix `A_i` of the visit `j`** (block `j → j + h`): the pinned packing matrix
`flatCast (flatOf δ⁻¹)` of the actual intervening deck element, i.e. the transport
`-j → -(j+h)` in the coordinates `Fin K.d` (equal to `S.A (S.out N j (j + h) ω)` on the pinned
skeleton, `A_SkG`). -/
noncomputable def blockMat (h j : ℕ) (ω : unitAreaLocus A) : Matrix (Fin K.d) (Fin K.d) ℝ :=
  flatCast G hd (flatOf G (γint G j (j + h) ω)⁻¹)

/-- **`Jac(A_i|_{D_i})`**: the Jacobian of the actual block matrix on the actual plaque plane of
the earlier point (tex 3793) -/
noncomputable def blockJac (h j : ℕ) (ω : unitAreaLocus A) : ℝ :=
  planeJac G P hd (blockMat G hd h j ω) (PlaqueAtlasT.earlyPt P j ω).1

/-- **`Jac(T|_D)` of the return** (Lemma 9.2, tex 3638–3655): the section Jacobian of the actual
pinned return matrix `T = retMat j ω` on the actual plaque cone of the earlier point -/
noncomputable def retJac (j : ℕ) (ω : unitAreaLocus A) : ℝ :=
  secJac (Fstr G P (PlaqueAtlasT.earlyPt P j ω).1 (flatOf G (γret G j ω)⁻¹))

lemma measurable_blockJac (h j : ℕ) : Measurable (blockJac G P hd h j) := by
  have ht : Measurable fun ω : unitAreaLocus A => flatOf G (γint G j (j + h) ω)⁻¹ :=
    measurable_flat_deck G _ _ fun γ => flatOf G γ⁻¹
  have hf : Measurable fun q : FlatT G × ((ℕ × P.𝒜) × (Fin p → ℝ)) =>
      planeJac G P hd (flatCast G hd q.1) q.2.1 := by
    refine measurable_from_prod_countable_right fun t => ?_
    show Measurable fun y : (ℕ × P.𝒜) × (Fin p → ℝ) => planeJac G P hd (flatCast G hd t) y.1
    exact (measurable_planeJac G P hd (flatCast G hd t)).comp measurable_fst
  have h2 := hf.comp (ht.prodMk (PlaqueAtlasT.measurable_earlyPt P j))
  exact h2

lemma measurable_retJac (j : ℕ) : Measurable (retJac G P j) := by
  have ht : Measurable fun ω : unitAreaLocus A => flatOf G (γret G j ω)⁻¹ :=
    measurable_flat_deck G _ _ fun γ => flatOf G γ⁻¹
  have hf : Measurable fun q : FlatT G × ((ℕ × P.𝒜) × (Fin p → ℝ)) =>
      secJac (Fstr G P q.2.1 q.1) :=
    by
    refine measurable_from_prod_countable_right fun t => ?_
    show Measurable fun y : (ℕ × P.𝒜) × (Fin p → ℝ) => secJac (Fstr G P y.1 t)
    exact (measurable_secJac_Fstr G P t).comp measurable_fst
  have h2 := hf.comp (ht.prodMk (PlaqueAtlasT.measurable_earlyPt P j))
  exact h2

/-- **The good blocks** (tex 3793: "Require `Jac(A_i|_{D_i}) ≪ e^{(-Λ+ε)h}` at good blocks"): at
a hit of the visit `j`, the Jacobian of the actual block matrix on the actual plaque plane is at
most `K_J e^{(-λ_J+γ)h}`. -/
def GbBlk (KJ lam γ : ℝ) (h j : ℕ) : Set (unitAreaLocus A) :=
  {ω | ω ∈ hitAt G P j → blockJac G P hd h j ω ≤ KJ * Real.exp ((-lam + γ) * h)}

/-- **The good returns** (tex 3651–3655: "`Jac(T|_D) … ≫ exp((Λ-ε)j)` on retained hits"): at a hit
of a late visit `j ≥ j_l`, the section Jacobian of the actual return on the actual plaque cone is
at least `C₁⁻¹ e^{(Λ_I-ε_I)j}`. -/
def GbRet (lamI εI C₁ : ℝ) (jl j : ℕ) : Set (unitAreaLocus A) :=
  {ω | jl ≤ j → ω ∈ hitAt G P j → Real.exp ((lamI - εI) * j) ≤ C₁ * retJac G P j ω}

/-- **The good visits**: good block and (at late visits) good return. -/
def GbS (KJ lam γ lamI εI C₁ : ℝ) (h jl j : ℕ) : Set (unitAreaLocus A) :=
  GbBlk G P hd KJ lam γ h j ∩ GbRet G P lamI εI C₁ jl j

lemma measurableSet_GbBlk (KJ lam γ : ℝ) (h j : ℕ) :
    MeasurableSet (GbBlk G P hd KJ lam γ h j) := by
  have e : GbBlk G P hd KJ lam γ h j =
      (hitAt G P j)ᶜ ∪ {ω | blockJac G P hd h j ω ≤ KJ * Real.exp ((-lam + γ) * h)} := by
    ext ω; simp only [GbBlk, mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  exact (measurableSet_hitAt G P j).compl.union
    (measurableSet_le (measurable_blockJac G P hd h j) measurable_const)

lemma measurableSet_GbRet (lamI εI C₁ : ℝ) (jl j : ℕ) :
    MeasurableSet (GbRet G P lamI εI C₁ jl j) := by
  by_cases hj : jl ≤ j
  · have e : GbRet G P lamI εI C₁ jl j =
        (hitAt G P j)ᶜ ∪ {ω | Real.exp ((lamI - εI) * j) ≤ C₁ * retJac G P j ω} := by
      ext ω; simp only [GbRet, mem_ofPred_eq, mem_union, mem_compl_iff, hj,
        imp_iff_not_or, not_true_eq_false, false_or]
    rw [e]
    exact (measurableSet_hitAt G P j).compl.union
      (measurableSet_le measurable_const ((measurable_retJac G P j).const_mul C₁))
  · have e : GbRet G P lamI εI C₁ jl j = univ := by
      ext ω; simp only [GbRet, mem_ofPred_eq, hj, false_imp_iff, mem_univ]
    rw [e]; exact MeasurableSet.univ

lemma measurableSet_GbS (KJ lam γ lamI εI C₁ : ℝ) (h jl j : ℕ) :
    MeasurableSet (GbS G P hd KJ lam γ lamI εI C₁ h jl j) :=
  (measurableSet_GbBlk G P hd KJ lam γ h j).inter (measurableSet_GbRet G P lamI εI C₁ jl j)

end Stratum

/-! ## Lemma 4.2 on the stratum with the rates of the Oseledets input, and the bridge -/

section Rates

open Dynamics Moduli Thm18 Thm18.Cover Thm18.Cover.FlatBundle StratumCharts StageChartsV2
  StageCodingV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The setting of Lemma 4.2 on the stratum** (the hypotheses of `hrate_all_of_oseledets`, with
the height bounds (4.4)): `hg, hκ, x₀, hμ, herg, hsupp` (the setting of Theorem 1.10);
`hdec, hdich, huniq` (the inputs of Lemma 2.3); `F, hF, a₀` (Lemma 2.1, regularized heights); `O`
(external: the multiplicative ergodic theorem in frame form, degrees `2b ≤ 2n`); `Cb, hCb` ((4.4),
"`sup_i ∫ f_𝒩 dρ_i < ∞`", tex 1308–1311). -/
structure RateSetting (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) where
  hg : 2 ≤ g
  hκ : ∀ i, 1 ≤ κ i
  x₀ : unitAreaLocus A
  hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ
  herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ
  hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)
  hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular
  hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀
  huniq : BackwardMoments.AffineUnique g κ A x₀ μ
  F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞
  hF : ∀ a, IsRegularHeight a.1 (F a)
  a₀ : 𝔐.excludedLoci x₀
  O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b
  Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞
  hCb : ∀ a, Cb a ≠ ∞

variable {SI : StratumInputs 𝔐 μ} {FI : FlatInputs SI.G}

/-- the logarithmic volume cocycle `c(g, F) = log Jac(A(g)|_F)` on the `k`-planes of `B` -/
noncomputable abbrev RateSetting.cB (R : RateSetting SI FI) (k : ℕ) :
    SL(2, ℝ) → bSub FI k → ℝ :=
  (bGrowthSetup FI k (fun a => a.1) R.F R.hF R.a₀).c

/-- the height bounds (4.4) for the base of a lift to `k`-planes -/
def RateSetting.LiftHeights (R : RateSetting SI FI) {k : ℕ} (ν : Measure (bSub FI k)) : Prop :=
  ∀ (s : ℕ) (a : 𝔐.excludedLoci R.x₀), ∫⁻ x, R.F a (proj FI 0 x)
    ∂((ν.map fun z => piB FI k z.1).map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ R.Cb a

/-- **Estimate (4.2) of Lemma 4.2 with the rates `Λ_k` of the Oseledets input** (no free rate):
`growth_jac_stratum` with the rate hypothesis discharged by `hrate_all_of_oseledets`.  For every
`U`-invariant lift `ν` of a measure with the height bounds (4.4), `|c(a_{-N}, z) + NΛ_k| ≤ εN`
outside `ν`-probability `C e^{-cN}`, uniformly. -/
theorem RateSetting.growth (R : RateSetting SI FI) {k : ℕ} (hk : k ≤ SI.G.V.N - 2) {ε : ℝ}
    [𝔐.CoverFacts]
    (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure (bSub FI k)), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → R.LiftHeights ν →
      ν.real {z | ε * N < |R.cB k (SL2.aSL (-(N : ℝ))) z + N * SI.Λ k|} ≤
        C * Real.exp (-c * N) := by
  have hall := hrate_all_of_oseledets SI FI R.hg R.hκ R.x₀ R.hμ R.herg R.hsupp R.hdec R.hdich
    R.huniq R.F R.hF R.a₀ R.O
  obtain ⟨C, c, hc, hb⟩ := growth_jac_stratum FI k (fun a => a.1) R.F R.hF R.a₀ hk (SI.Λ k)
    (hall k hk) hε R.Cb R.hCb
  exact ⟨C, c, hc, fun N ν hν hU hH => hb N _ inferInstance hH ν hν hU rfl⟩

variable {Wf : SI.G.Cmp → Submodule ℝ (Fin (SI.G.V.dV - 1) → ℝ)} {p : ℕ}
  {K : DiscreteAssembly.DiscreteConstants}

/-- **The geometric bridge between the actual blocks/returns and the cocycle on `B`** (all (G),
with the law of the attached planes dominated by `U`-invariant lifts; `ρ` is the source measure of
the stage).  Fields:
* `kb, kr, hkb, hkr` (D): the degrees of the planes `F ⊂ B` carrying the volumes of the blocks and
  of the returns ("Symplectic duality between `V_a/P` and `F` identifies this last volume with
  `Jac(T|_F)`", tex 3640–3641);
* `Zb j ω`, `Zr j ω` (G), `hZb`, `hZr` (D): the plane `F ⊂ B` attached to the visit `j` of the
  source `ω`, over the earlier point `a_{-j} ω` (block) and over `ω` (return: the transported
  plane `T F`);
* `νb, νr, hνb, hνr, hνbU, hνrU, hνbH, hνrH, Cz, hCz, hdomb, hdomr`: the law of the attached planes
  under the stage measure is dominated by a `U`-invariant lift of a measure with the height bounds
  (4.4) ("For any `U`-invariant lift of `ρ_i` to `l`-planes `F ⊂ B`", tex 1391–1392; the stage
  measure is the conditioned measure, `stageMeas_le`);
* `δK, Cg, hcmpb` (G): "Require `Jac(A_i|_{D_i}) ≪ e^{(-Λ+ε)h}` at good blocks, using the backward
  estimates and compact graph bounds" (tex 3793–3794): outside a set of mass `δK` (compact graph
  bounds) the Jacobian of the block on the plaque plane is at most `e^{C_g}` times the Jacobian of
  the cocycle over the block on the attached plane;
* `Cr, hcmpr` (G): "At a retained hit the determinant of `T` on `D` is comparable to
  `Jac(T|_P)`, by bounded graph slopes and the identity on `S`.  Symplectic duality between
  `V_a/P` and `F` identifies this last volume with `Jac(T|_F)`, up to compact constants"
  (tex 3638–3642): outside mass `δK`, `Jac(T|_D) ≥ e^{-C_r} Jac(T|_F)`, and
  `Jac(T|_F) = e^{-c(a_{-j}, T F)}` (the return is the inverse of the backward transport of the
  plane at time zero).

The fields `hZb`, `hZr` are asked for `ω ∈ μ.support` only: every point of the bundle projects
into `μ.support` (`Cover.FlatBundle.proj_mem_support`), so asked for every `ω` they would force
`μ.support = univ` (the structure was empty for every proper orbit closure before this was
corrected); the planes are needed only at hits of the source measure, which lie in the support
almost surely (tex 3632–3635, 3793–3794). -/
structure GoodBridge (R : RateSetting SI FI) (P : PlaqueAtlas SI.G Wf p) (hd : K.d = SI.G.V.dV)
    (ρ : Measure (unitAreaLocus A)) where
  kb : ℕ
  kr : ℕ
  hkb : kb ≤ SI.G.V.N - 2
  hkr : kr ≤ SI.G.V.N - 2
  Cz : ℝ≥0∞
  hCz : Cz ≠ ∞
  δK : ℝ≥0∞
  Zb : ℕ → unitAreaLocus A → bSub FI kb
  hZb : ∀ j, ∀ ω ∈ μ.support, proj FI kb (Zb j ω).1 = SL2.aSL (-(j : ℝ)) • ω
  νb : ℕ → Measure (bSub FI kb)
  hνb : ∀ j, IsProbabilityMeasure (νb j)
  hνbU : ∀ j (t : ℝ), (νb j).map (fun z => SL2.uSL t • z) = νb j
  hνbH : ∀ j, R.LiftHeights (νb j)
  hdomb : ∀ j (B : Set (bSub FI kb)), MeasurableSet B → ρ (Zb j ⁻¹' B) ≤ Cz * νb j B
  Cg : ℝ
  hcmpb : ∀ h j : ℕ, ∃ Kc : Set (unitAreaLocus A), ρ Kcᶜ ≤ δK ∧ ∀ ω ∈ Kc, ω ∈ hitAt SI.G P j →
    blockJac SI.G P hd h j ω ≤ Real.exp (Cg + R.cB kb (SL2.aSL (-(h : ℝ))) (Zb j ω))
  Zr : ℕ → unitAreaLocus A → bSub FI kr
  hZr : ∀ j, ∀ ω ∈ μ.support, proj FI kr (Zr j ω).1 = ω
  νr : ℕ → Measure (bSub FI kr)
  hνr : ∀ j, IsProbabilityMeasure (νr j)
  hνrU : ∀ j (t : ℝ), (νr j).map (fun z => SL2.uSL t • z) = νr j
  hνrH : ∀ j, R.LiftHeights (νr j)
  hdomr : ∀ j (B : Set (bSub FI kr)), MeasurableSet B → ρ (Zr j ⁻¹' B) ≤ Cz * νr j B
  Cr : ℝ
  hcmpr : ∀ j : ℕ, ∃ Kc : Set (unitAreaLocus A), ρ Kcᶜ ≤ δK ∧ ∀ ω ∈ Kc, ω ∈ hitAt SI.G P j →
    Real.exp (-R.cB kr (SL2.aSL (-(j : ℝ))) (Zr j ω) - Cr) ≤ retJac SI.G P j ω

variable {R : RateSetting SI FI} {P : PlaqueAtlas SI.G Wf p} {hd : K.d = SI.G.V.dV}
  {ρ : Measure (unitAreaLocus A)}

lemma measurableSet_growthBad (k : ℕ) (N : ℕ) (Λ ε : ℝ) :
    MeasurableSet {z : bSub FI k | ε * N < |R.cB k (SL2.aSL (-(N : ℝ))) z + N * Λ|} :=
  (isOpen_lt continuous_const (continuous_abs.comp
    (((bGrowthSetup FI k (fun a => a.1) R.F R.hF R.a₀).c_cont _).add
      continuous_const))).measurableSet

/-- **Lemma 4.2 at the blocks** (tex 3793): outside the compact loss `δK` and an exceptional set
of mass `C_z C e^{-ch}`, the Jacobian of the actual block on the actual plaque plane is at most
`e^{C_g} e^{(-Λ_{k_b}+ε)h}`. -/
theorem GoodBridge.block_bad_le [𝔐.CoverFacts] (B : GoodBridge R P hd ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ h j : ℕ, ρ {ω | ω ∈ hitAt SI.G P j ∧
      Real.exp (B.Cg + (-SI.Λ B.kb + ε) * h) < blockJac SI.G P hd h j ω} ≤
      B.δK + B.Cz * ENNReal.ofReal (C * Real.exp (-c * h)) := by
  obtain ⟨C, c, hc, hg⟩ := R.growth B.hkb hε
  refine ⟨C, c, hc, fun h j => ?_⟩
  obtain ⟨Kc, hK, hKc⟩ := B.hcmpb h j
  set Sk := {z : bSub FI B.kb | ε * h < |R.cB B.kb (SL2.aSL (-(h : ℝ))) z + h * SI.Λ B.kb|}
  have hsub : {ω | ω ∈ hitAt SI.G P j ∧
      Real.exp (B.Cg + (-SI.Λ B.kb + ε) * h) < blockJac SI.G P hd h j ω} ⊆
      Kcᶜ ∪ B.Zb j ⁻¹' Sk := by
    rintro ω ⟨hhit, hlt⟩
    by_contra hcon
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_preimage, Sk, mem_ofPred_eq,
      not_lt] at hcon
    have h1 := hKc ω hcon.1 hhit
    have h2 := (le_abs_self _).trans hcon.2
    have h3 : Real.exp (B.Cg + R.cB B.kb (SL2.aSL (-(h : ℝ))) (B.Zb j ω)) ≤
        Real.exp (B.Cg + (-SI.Λ B.kb + ε) * h) := Real.exp_le_exp.2 (by nlinarith)
    exact absurd (h1.trans h3) (not_le.2 hlt)
  have hνS : B.νb j Sk ≤ ENNReal.ofReal (C * Real.exp (-c * h)) := by
    have := hg h (B.νb j) (B.hνb j) (B.hνbU j) (B.hνbH j)
    have hp := B.hνb j
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal this
  calc _ ≤ ρ (Kcᶜ ∪ B.Zb j ⁻¹' Sk) := measure_mono hsub
    _ ≤ ρ Kcᶜ + ρ (B.Zb j ⁻¹' Sk) := measure_union_le _ _
    _ ≤ B.δK + B.Cz * ENNReal.ofReal (C * Real.exp (-c * h)) :=
      add_le_add hK ((B.hdomb j Sk (measurableSet_growthBad _ _ _ _)).trans
        (by gcongr))

/-- **Lemma 4.2 at the returns** (tex 3651–3655): outside the compact loss `δK` and an
exceptional set of mass `C_z C e^{-cj}`, `e^{C_r} Jac(T|_D) ≥ e^{(Λ_{k_r}-ε)j}`. -/
theorem GoodBridge.ret_bad_le [𝔐.CoverFacts] (B : GoodBridge R P hd ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ j : ℕ, ρ {ω | ω ∈ hitAt SI.G P j ∧
      Real.exp B.Cr * retJac SI.G P j ω < Real.exp ((SI.Λ B.kr - ε) * j)} ≤
      B.δK + B.Cz * ENNReal.ofReal (C * Real.exp (-c * j)) := by
  obtain ⟨C, c, hc, hg⟩ := R.growth B.hkr hε
  refine ⟨C, c, hc, fun j => ?_⟩
  obtain ⟨Kc, hK, hKc⟩ := B.hcmpr j
  set Sk := {z : bSub FI B.kr | ε * j < |R.cB B.kr (SL2.aSL (-(j : ℝ))) z + j * SI.Λ B.kr|}
  have hsub : {ω | ω ∈ hitAt SI.G P j ∧
      Real.exp B.Cr * retJac SI.G P j ω < Real.exp ((SI.Λ B.kr - ε) * j)} ⊆
      Kcᶜ ∪ B.Zr j ⁻¹' Sk := by
    rintro ω ⟨hhit, hlt⟩
    by_contra hcon
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_preimage, Sk, mem_ofPred_eq,
      not_lt] at hcon
    have h1 := hKc ω hcon.1 hhit
    have h2 := (abs_le.1 hcon.2).2
    have h3 : Real.exp ((SI.Λ B.kr - ε) * j) ≤
        Real.exp B.Cr * Real.exp (-R.cB B.kr (SL2.aSL (-(j : ℝ))) (B.Zr j ω) - B.Cr) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    exact absurd (h3.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)) (not_le.2 hlt)
  have hνS : B.νr j Sk ≤ ENNReal.ofReal (C * Real.exp (-c * j)) := by
    have := hg j (B.νr j) (B.hνr j) (B.hνrU j) (B.hνrH j)
    have hp := B.hνr j
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal this
  calc _ ≤ ρ (Kcᶜ ∪ B.Zr j ⁻¹' Sk) := measure_mono hsub
    _ ≤ ρ Kcᶜ + ρ (B.Zr j ⁻¹' Sk) := measure_union_le _ _
    _ ≤ B.δK + B.Cz * ENNReal.ofReal (C * Real.exp (-c * j)) :=
      add_le_add hK ((B.hdomr j Sk (measurableSet_growthBad _ _ _ _)).trans
        (by gcongr))

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] hS in
lemma tendsto_mul_ofReal_exp {Cz : ℝ≥0∞} (hCz : Cz ≠ ∞) {C c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Cz * ENNReal.ofReal (C * Real.exp (-c * n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.exp (-c * n)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.2 hc))
    simpa [Function.comp_def] using this
  have h2 := h1.const_mul C
  rw [mul_zero] at h2
  have h3 : Tendsto (fun n : ℕ => ENNReal.ofReal (C * Real.exp (-c * n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h2
  simpa using ENNReal.Tendsto.const_mul h3 (Or.inr hCz)

/-- **`hGb` on the stratum** (Lemma 4.2, with the rates of the Oseledets input): for every share
`ε_b` above the compact loss `2δK`, for all large block lengths `h` and all late starts `j_l ≥ j₀`,
the good visits `GbS` (good block with `λ_J := Λ_{k_b}`, `ε := γ/2`, and good return with
`Λ_I := Λ_{k_r}`, `ε_I`, `C₁ := e^{C_r}`) have loss at most `ε_b` at every visit.  The rate is not
free: it is `SI.Λ` (through `hrate_all_of_oseledets`). -/
theorem GoodBridge.eventually_loss (B : GoodBridge R P hd ρ) {KJ γ εI : ℝ} (hKJ : 0 < KJ)
    [𝔐.CoverFacts]
    (hγ : 0 < γ) (hεI : 0 < εI) {εb : ℝ≥0∞} (hεb : 2 * B.δK < εb) :
    ∃ h₀ j₀ : ℕ, ∀ h ≥ h₀, ∀ jl ≥ j₀, ∀ j, ρ (GbS SI.G P hd KJ (SI.Λ B.kb) γ (SI.Λ B.kr) εI
      (Real.exp B.Cr) h jl j)ᶜ ≤ εb := by
  obtain ⟨C₁, c₁, hc₁, hb⟩ := B.block_bad_le (half_pos hγ)
  obtain ⟨C₂, c₂, hc₂, hr⟩ := B.ret_bad_le hεI
  obtain ⟨r, hr0, hrlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hεb
  set η : ℝ≥0∞ := (r : ℝ≥0∞) / 2 with hηdef
  have hη : 0 < η := ENNReal.half_pos (by exact_mod_cast hr0.ne')
  obtain ⟨h₁, hh₁⟩ := eventually_atTop.1
    ((tendsto_mul_ofReal_exp B.hCz (C := C₁) hc₁).eventually (gt_mem_nhds hη))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1
    ((tendsto_mul_ofReal_exp B.hCz (C := C₂) hc₂).eventually (gt_mem_nhds hη))
  refine ⟨max h₁ ⌈2 * (B.Cg - Real.log KJ) / γ⌉₊, j₀, fun h hh jl hjl j => ?_⟩
  have hexp : Real.exp (B.Cg + (-SI.Λ B.kb + γ / 2) * h) ≤
      KJ * Real.exp ((-SI.Λ B.kb + γ) * h) := by
    rw [← Real.exp_log hKJ, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : 2 * (B.Cg - Real.log KJ) / γ ≤ h :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hh)
    have h2 := (div_le_iff₀ hγ).1 h1
    nlinarith
  have hB : ρ (GbBlk SI.G P hd KJ (SI.Λ B.kb) γ h j)ᶜ ≤ B.δK + η := by
    refine (measure_mono fun ω hω => ?_).trans ((hb h j).trans
      (add_le_add le_rfl (hh₁ h (le_of_max_le_left hh)).le))
    simp only [GbBlk, mem_compl_iff, mem_ofPred_eq, not_imp, not_le] at hω
    exact ⟨hω.1, hexp.trans_lt hω.2⟩
  have hR : ρ (GbRet SI.G P (SI.Λ B.kr) εI (Real.exp B.Cr) jl j)ᶜ ≤ B.δK + η := by
    by_cases hj : jl ≤ j
    · refine (measure_mono fun ω hω => ?_).trans ((hr j).trans
        (add_le_add le_rfl (hj₀ j (hjl.trans hj)).le))
      simp only [GbRet, mem_compl_iff, mem_ofPred_eq, not_imp, not_le] at hω
      exact ⟨hω.2.1, hω.2.2⟩
    · have e : (GbRet SI.G P (SI.Λ B.kr) εI (Real.exp B.Cr) jl j)ᶜ = ∅ := by
        ext ω; simp only [GbRet, mem_compl_iff, mem_ofPred_eq, hj, false_imp_iff, not_true,
          mem_empty_iff_false]
      rw [e, measure_empty]; exact zero_le
  calc ρ (GbS SI.G P hd KJ (SI.Λ B.kb) γ (SI.Λ B.kr) εI (Real.exp B.Cr) h jl j)ᶜ
      ≤ ρ (GbBlk SI.G P hd KJ (SI.Λ B.kb) γ h j)ᶜ +
        ρ (GbRet SI.G P (SI.Λ B.kr) εI (Real.exp B.Cr) jl j)ᶜ := by
        rw [GbS, compl_inter]; exact measure_union_le _ _
    _ ≤ (B.δK + η) + (B.δK + η) := add_le_add hB hR
    _ = 2 * B.δK + (η + η) := by ring
    _ = 2 * B.δK + r := by rw [hηdef, ENNReal.add_halves]
    _ ≤ εb := hrlt.le

end Rates

/-! ## The frame and incidence inputs without the Jacobian fields -/

section Reduced

open ExperimentCore StratumDisc DiscreteAssembly StageLossV4

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **`PlaneFrames` without `hjac`, with the planes pinned** (tex 3792–3800): the fields of
`StageLossV4.PlaneFrames` (same classification and quotes) except `hjac`, and `hPfD` (D/G):
"`Pf N j ω` is an orthonormal frame of the actual plane `D_i`" — here the actual plane `Dpl N j ω`
is contained in the span of the frame (with `hPf` and equal dimensions, it is the span). `hjac` is
then a consequence of the definition of the good blocks (`toPlaneFrames`). -/
structure PlaneFramesR (S : Skeleton K p₀) (h : ℕ) (Good : ℕ → ℕ → S.X → Prop)
    (Dpl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) where
  Q₀ : Matrix (Fin K.d) (Fin K.m) ℝ
  hQ₀ : Q₀.transpose * Q₀ = 1
  Pf : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin K.m) ℝ
  hPf : ∀ N j ω, Good N j ω → (Pf N j ω).transpose * Pf N j ω = 1
  hPfD : ∀ N j ω, Good N j ω → Dpl N j ω ≤ LinearMap.range (Pf N j ω).mulVecLin
  hyD : ∀ N j ω, Good N j ω → S.y N j ω ∈ LinearMap.range (Pf N j ω).mulVecLin
  Crad : ℝ
  hrad : ∀ N j ω, Good N j ω → eucl (S.y N j ω) ≤ Crad
  gm : ℕ → ℕ → S.Msg → ℝ
  hgm0 : ∀ N j m, 0 ≤ gm N j m
  hgap : ∀ N j ω ω', Good N j ω → Good N j ω' → S.msg N j ω = S.msg N j ω' →
    ∀ v ∈ LinearMap.range (Pf N j ω).mulVecLin,
      distTo (LinearMap.range (Pf N j ω').mulVecLin) v ≤ gm N j (S.msg N j ω) * eucl v
  cl : ℝ
  hlate : ∀ N j ω, Good N j ω → gm N j (S.msg N j ω) ≤ cl * K.ρb * Real.exp (-(4 * h))
  Cn : ℝ
  hCn : 0 ≤ Cn
  hA : ∀ N j ω, Good N j ω → ∀ v : Fin K.d → ℝ,
    nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ (Cn * Real.exp h) ^ 2 * nsq v
  hAi : ∀ N j ω, Good N j ω → ∀ v : Fin K.d → ℝ,
    nsq v ≤ (Cn * Real.exp h) ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v)
  hcl : cl * Crad < K.C₀
  hh1 : cl * K.ρb * Real.exp (-(4 * h)) ≤ 1 / 2
  hh2 : 2 * Cn ^ 2 * cl * K.ρb * Real.exp (-(2 * h)) ≤ 1

/-- `PlaneFrames` from the reduced inputs and the Jacobian bound at good candidates -/
def PlaneFramesR.toPlaneFrames {S : Skeleton K p₀} {h : ℕ} {Good : ℕ → ℕ → S.X → Prop}
    {Dpl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} (Fr : PlaneFramesR S h Good Dpl)
    {lamJ γ : ℝ} (hjac : ∀ N j ω, Good N j ω →
      Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Fr.Pf N j ω)) ≤
        K.KJ * Real.exp ((-lamJ + γ) * h)) : PlaneFrames S h lamJ γ Good where
  Q₀ := Fr.Q₀
  hQ₀ := Fr.hQ₀
  Pf := Fr.Pf
  hPf := Fr.hPf
  hyD := Fr.hyD
  Crad := Fr.Crad
  hrad := Fr.hrad
  gm := Fr.gm
  hgm0 := Fr.hgm0
  hgap := Fr.hgap
  cl := Fr.cl
  hlate := Fr.hlate
  Cn := Fr.Cn
  hCn := Fr.hCn
  hA := Fr.hA
  hAi := Fr.hAi
  hcl := Fr.hcl
  hh1 := Fr.hh1
  hh2 := Fr.hh2
  hjac := hjac

variable (S : Skeleton K p₀) {𝒜 : Type} [MeasurableSpace 𝒜] {p d : ℕ}

variable {S}

end Reduced

end StageGoodBlocks
end RationalBilliards
