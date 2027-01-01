/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.GenericCompactGraph
import RationalBilliards.Sec11_Relative.SectionMapInverse
import RationalBilliards.Sec11_Relative.TerminalChoice
import RationalBilliards.Sec11_Relative.ForecastConstants
import RationalBilliards.Sec11_Relative.BorelComponent

/-!
# The displacements of the rows of the relative stage

The displacement `z` of a row is the component of `H x / d` in `Q` along `D ⊕ C_j` (`rowZ_spec`,
tex 4783–4788), given by a Borel formula; `exists_rowPar`: the parameters of the rows of a patch
are Borel functions with values in a compact set.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace
namespace RationalBilliards
namespace Sat15Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58 Cor59Alg
open Sat7Rel Sat10Rel Sat14Rel Sat11Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-! ## 1. The matrix of `C_j` -/

section Cj

variable {I : StratumInputs 𝔐 μ} {n : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin n) ℝ}
  {Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ}
  {Kc : unitAreaLocus A → Matrix (Fin I.G.V.r) (Fin n) ℝ}

lemma measurable_termM (hP : Measurable PS) (hH : Measurable Hc) (hK : Measurable Kc) :
    Measurable fun Y => LinearMap.toMatrix' (Sat9Rel.termL I.G PS (Hc Y) (Kc Y) Y) := by
  refine Measurable.of_eval_matrix _ fun i k => ?_
  have h0 : ∀ Y b, Sat9Rel.termL I.G PS (Hc Y) (Kc Y) Y b =
      Fin.append (yv I.G.V.Jb (PS Y) b + PS Y *ᵥ (Hc Y *ᵥ b)) (Kc Y *ᵥ b) := fun _ _ => rfl
  simp only [LinearMap.toMatrix'_apply, h0]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp only [Fin.append_left, yv]
    exact (measurable_pi_apply a).comp ((measurable_mulVec' measurable_const
      (measurable_mulVec' hP (measurable_mulVec' (StageTestsV4.measurable_matrix_inv.comp
        (measurable_matrix_mul (measurable_matrix_transpose hP) hP)) measurable_const))).add
      (measurable_mulVec' hP (measurable_mulVec' hH measurable_const)))
  · simp only [Fin.append_right]
    exact (measurable_pi_apply a).comp (measurable_mulVec' hK measurable_const)

variable (I PS Hc Kc) in
/-- a matrix whose columns span `C_j` at the source `ω` -/
noncomputable def cjM {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (j : ℕ)
    (ω : unitAreaLocus A) : Matrix (Fin K.d) (Fin n) ℝ :=
  (matF I (SL2.aSL (-(j : ℝ)) • ω) * (I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) ω *
    LinearMap.toMatrix' (Sat9Rel.termL I.G PS (Hc ω) (Kc ω) ω))).submatrix (finCongr hd) id

lemma measurable_cjM {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (hP : Measurable PS)
    (hH : Measurable Hc) (hK : Measurable Kc) (j : ℕ) :
    Measurable (cjM I PS Hc Kc hd j) := by
  have h1 : Measurable fun ω : unitAreaLocus A => matF I (SL2.aSL (-(j : ℝ)) • ω) :=
    measurable_matF.comp (measurable_const_smul _)
  have h2 : Measurable fun ω : unitAreaLocus A => I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) ω := by
    have h := Sat8Rel.measurable_M_at (G := I.G) (W := unitAreaLocus A) (s := fun _ => (0 : ℝ))
      (x := id) measurable_const measurable_id (-(j : ℝ))
    simpa [SL2.uSL_zero] using h
  have h3 := measurable_matrix_mul h1 (measurable_matrix_mul h2 (measurable_termM hP hH hK))
  exact Measurable.of_eval_matrix _ fun i k => h3.eval_matrix

/-- the columns of `cjM` span the image of the splitting at a source with the flag property -/
theorem colSp_cjM {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {j : ℕ} {ω : unitAreaLocus A}
    (hg : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good)
    (hF : Sat9Rel.FlagAt I.G PS j (SL2.aSL (-(j : ℝ)) • ω)) :
    colSp (cjM I PS Hc Kc hd j ω) = (LinearMap.range
      (splitV I.G PS Hc Kc j (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)))).map (cst I.G hd).toLinearMap := by
  have hpr : I.G.pr (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) = SL2.aSL (-(j : ℝ)) • ω :=
    I.G.pr_sec _ hg.2
  have hb : SL2.aSL (j : ℝ) • SL2.aSL (-(j : ℝ)) • ω = ω := by
    rw [smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  have hfr : ∀ u, frV I.G (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) u =
      frS I.G (SL2.aSL (-(j : ℝ)) • ω) u := fun u => by rw [frV_sec hg]
  have hG : 0 < gramDet (GY I.G PS j ω) := by
    have h := hF.1
    rw [hb] at h
    exact GY_pos' I.G PS h j
  -- the factor of the class is onto
  have hs : Function.Surjective ((((GY I.G PS j ω)ᵀ * GY I.G PS j ω)).mulVecLin ∘ₗ
      (onz ((GY I.G PS j ω)ᵀ * GY I.G PS j ω)).mulVecLin) := by
    have h1 := onz_spec hG
    set Γ := (GY I.G PS j ω)ᵀ * GY I.G PS j ω with hΓ
    have h2 : Γ * onz Γ * (onz Γ)ᵀ = 1 := by
      rw [Matrix.mul_assoc] at h1
      exact mul_eq_one_comm.1 h1
    intro v
    refine ⟨(onz Γ)ᵀ *ᵥ v, ?_⟩
    show Γ *ᵥ (onz Γ *ᵥ ((onz Γ)ᵀ *ᵥ v)) = v
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have key : ∀ b, cst I.G hd (frS I.G (SL2.aSL (-(j : ℝ)) • ω)
      (I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) ω *ᵥ Sat9Rel.termL I.G PS (Hc ω) (Kc ω) ω b)) =
      WithLp.toLp 2 (cjM I PS Hc Kc hd j ω *ᵥ b) := fun b => by
    rw [cst_apply]
    congr 1
    funext r
    have h1 : cjM I PS Hc Kc hd j ω *ᵥ b = fun r => (matF I (SL2.aSL (-(j : ℝ)) • ω) *ᵥ
        (I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) ω *ᵥ
          (LinearMap.toMatrix' (Sat9Rel.termL I.G PS (Hc ω) (Kc ω) ω) *ᵥ b))) (finCongr hd r) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rfl
    rw [h1]
    simp only [LinearMap.toMatrix'_mulVec, matF]
    rfl
  ext v
  rw [mem_colSp]
  constructor
  · rintro ⟨b, hv⟩
    obtain ⟨θ, hθ⟩ := hs b
    refine ⟨_, ⟨θ, rfl⟩, ?_⟩
    show cst I.G hd (splitV I.G PS Hc Kc j (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) θ) = v
    have : v = WithLp.toLp 2 (cjM I PS Hc Kc hd j ω *ᵥ b) := by rw [← hv]
    rw [this, ← key b, ← hθ]
    simp only [splitV, hpr, hb]
    exact congrArg _ (hfr _)
  · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
    refine ⟨((GY I.G PS j ω)ᵀ * GY I.G PS j ω) *ᵥ (onz ((GY I.G PS j ω)ᵀ * GY I.G PS j ω) *ᵥ θ),
      ?_⟩
    have h := key (((GY I.G PS j ω)ᵀ * GY I.G PS j ω) *ᵥ
      (onz ((GY I.G PS j ω)ᵀ * GY I.G PS j ω) *ᵥ θ))
    refine (congrArg WithLp.ofLp ?_).trans (congrArg WithLp.ofLp h)
    show cst I.G hd (splitV I.G PS Hc Kc j (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) θ) = _
    simp only [splitV, hpr, hb]
    exact congrArg _ (hfr _)

end Cj

/-! ## 2. The parameter maps of the list model -/

section Par

/-- the matrix of an orthogonal projection -/
noncomputable def projMat {d : ℕ} (K : Submodule ℝ (En d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k => WithLp.ofLp (K.starProjection (EuclideanSpace.single k 1)) i

lemma mCLM_projMat {d : ℕ} (K : Submodule ℝ (En d)) (v : En d) :
    mCLM (projMat K) v = K.starProjection v := by
  have h : (mCLM (projMat K)).toLinearMap =
      (K.starProjection : En d →L[ℝ] En d).toLinearMap := by
    refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun k => ?_
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    show mCLM (projMat K) (EuclideanSpace.single k 1) = K.starProjection (EuclideanSpace.single k 1)
    rw [mCLM_apply]
    ext i
    simp [projMat]
  exact congrArg (fun L : En d →ₗ[ℝ] En d => L v) h

lemma projMat_transpose {d : ℕ} (K : Submodule ℝ (En d)) :
    (projMat K).transpose = projMat K := by
  have h1 : ∀ x y : En d, ⟪mCLM (projMat K).transpose x, y⟫_ℝ = ⟪mCLM (projMat K) x, y⟫_ℝ :=
    fun x y => by
      rw [inner_mCLM, Matrix.transpose_transpose, mCLM_projMat, mCLM_projMat]
      exact (Submodule.inner_starProjection_left_eq_right _ _ _).symm
  have h2 : ∀ x, mCLM (projMat K).transpose x = mCLM (projMat K) x := fun x =>
    ext_inner_right ℝ (h1 x)
  ext i k
  have h3 := congrArg (fun u : En d => WithLp.ofLp u i) (h2 (EuclideanSpace.single k 1))
  simpa [mCLM_apply, Matrix.mulVec_single_one] using h3

lemma inner_cst {G : Cover (g := g) (κ := κ) μ} {K : DiscreteConstants} (hd : K.d = G.V.dV)
    (u v : Fin G.V.dV → ℝ) : ⟪cst G hd u, cst G hd v⟫_ℝ =
      ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin G.V.dV)), WithLp.toLp 2 v⟫_ℝ := by
  cases K
  simp only at hd
  subst hd
  rfl

/-- the relative directions of the list model in the Euclidean model of the periods -/
noncomputable def incL {I : StratumInputs 𝔐 μ} (Fm : I.RelModelIn) {K : DiscreteConstants}
    (hd : K.d = I.G.V.dV) : EuclideanSpace ℝ (Fin Fm.dk) →ₗᵢ[ℝ] En K.d where
  toLinearMap := (cst I.G hd).toLinearMap ∘ₗ I.G.V.K.subtype ∘ₗ Fm.eK.toLinearEquiv.toLinearMap
  norm_map' w := by
    have h := Fm.heK w
    have h1 := inner_cst hd ((Fm.eK w : I.G.V.K) : Fin I.G.V.dV → ℝ)
      ((Fm.eK w : I.G.V.K) : Fin I.G.V.dV → ℝ)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

lemma incL_apply {I : StratumInputs 𝔐 μ} (Fm : I.RelModelIn) {K : DiscreteConstants}
    (hd : K.d = I.G.V.dV) (w : EuclideanSpace ℝ (Fin Fm.dk)) :
    incL Fm hd w = cst I.G hd ((Fm.eK w : I.G.V.K) : Fin I.G.V.dV → ℝ) := rfl

/-- the left inverse of `incL` -/
noncomputable def prL {I : StratumInputs 𝔐 μ} (Fm : I.RelModelIn) {K : DiscreteConstants}
    (hd : K.d = I.G.V.dV) : En K.d →L[ℝ] EuclideanSpace ℝ (Fin Fm.dk) :=
  ContinuousLinearMap.adjoint (incL Fm hd).toContinuousLinearMap

lemma prL_incL {I : StratumInputs 𝔐 μ} (Fm : I.RelModelIn) {K : DiscreteConstants}
    (hd : K.d = I.G.V.dV) (w : EuclideanSpace ℝ (Fin Fm.dk)) : prL Fm hd (incL Fm hd w) = w := by
  refine ext_inner_right ℝ fun y => ?_
  rw [prL, ContinuousLinearMap.adjoint_inner_left]
  exact (incL Fm hd).inner_map_map w y

lemma incL_prL {I : StratumInputs 𝔐 μ} (Fm : I.RelModelIn) {K : DiscreteConstants}
    (hd : K.d = I.G.V.dV) {z : En K.d} (hz : z ∈ StageGraphObjs.Kc I.G hd) :
    incL Fm hd (prL Fm hd z) = z := by
  obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hz
  have h : cst I.G hd u = incL Fm hd (Fm.eK.symm ⟨u, hu⟩) := by
    rw [incL_apply, ContinuousLinearEquiv.apply_symm_apply]
  show incL Fm hd (prL Fm hd (cst I.G hd u)) = cst I.G hd u
  rw [h, prL_incL]

lemma measurable_diagN {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {F : ℕ → α → β}
    (hF : ∀ n, Measurable (F n)) {n : α → ℕ} (hn : Measurable n) :
    Measurable fun x => F (n x) x :=
  (measurable_from_prod_countable_right (f := fun q : ℕ × α => F q.1 q.2) hF).comp
    (hn.prodMk measurable_id)

variable {I : StratumInputs 𝔐 μ} (Fm : I.RelModelIn)
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p₁ : ℕ} (P : PlaqueAtlas I.G Wf p₁)
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {nP : ℕ}
  (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ)
  (Hc : unitAreaLocus A → Matrix (Fin nP) (Fin nP) ℝ)
  (Kc : unitAreaLocus A → Matrix (Fin I.G.V.r) (Fin nP) ℝ)

/-- the first row of the marked earlier point -/
noncomputable def rowX (j : ℕ) (ω : unitAreaLocus A) : En K.d :=
  cst I.G hd (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).1

/-- the component of `H x / d` along `D ⊕ C_j` -/
noncomputable def rowZ (j : ℕ) (a a' : ℕ × P.𝒜) (ω : unitAreaLocus A) : En K.d :=
  qComp (sumM (coneMatK I.G P hd a) (cjM I PS Hc Kc hd j ω)) (projMat (StageGraphObjs.Kc I.G hd))
    (mCLM (relHm I.G P hd j a a') (rowX hd j ω))

/-- **the component is in `Q`, and the rest in `D ⊕ C_j`** (tex 4783-4788) -/
theorem rowZ_spec {s j : ℕ} {a a' : ℕ × P.𝒜} {ω : unitAreaLocus A} {M : ℝ}
    (hg : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good)
    (hF : Sat9Rel.FlagAt I.G PS j (SL2.aSL (-(j : ℝ)) • ω))
    (hs : Module.finrank ℝ (relQnat I.G P hd a) = Module.finrank ℝ I.G.V.K - s)
    (hT : Sat13Rel.Transv (colSp (coneMatK I.G P hd a)) ((LinearMap.range (splitV I.G PS Hc Kc j
      (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)))).map (cst I.G hd).toLinearMap) (relQ I.G P hd s a) M) :
    rowZ P hd PS Hc Kc j a a' ω ∈ relQ I.G P hd s a ∧
      mCLM (relHm I.G P hd j a a') (rowX hd j ω) - rowZ P hd PS Hc Kc j a a' ω ∈
        colSp (coneMatK I.G P hd a) ⊔ (LinearMap.range (splitV I.G PS Hc Kc j
          (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)))).map (cst I.G hd).toLinearMap ∧
      ‖rowZ P hd PS Hc Kc j a a' ω‖ ≤ M * ‖mCLM (relHm I.G P hd j a a') (rowX hd j ω)‖ := by
  set v := mCLM (relHm I.G P hd j a a') (rowX hd j ω) with hv
  have hW := range_sumM (coneMatK I.G P hd a) (cjM I PS Hc Kc hd j ω)
  rw [colSp_cjM hd hg hF] at hW
  have h1 : v ∈ colSp (coneMatK I.G P hd a) ⊔ ((LinearMap.range (splitV I.G PS Hc Kc j
      (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)))).map (cst I.G hd).toLinearMap ⊔ relQ I.G P hd s a) := by
    rw [hT.sum]; trivial
  rw [← sup_assoc] at h1
  obtain ⟨w, hw, q, hq, hwq⟩ := Submodule.mem_sup.1 h1
  obtain ⟨h2, h3⟩ := qComp_spec (sumM (coneMatK I.G P hd a) (cjM I PS Hc Kc hd j ω))
    (projMat (StageGraphObjs.Kc I.G hd)) (K := StageGraphObjs.Kc I.G hd)
    (S₀ := colSp (coneMatK I.G P hd a) ⊓ StageGraphObjs.Kc I.G hd) (mCLM_projMat _)
    (projMat_transpose _) inf_le_right (by rw [hW]; exact inf_le_left.trans le_sup_left)
    (by rw [hW]; exact hw) (relQ_le I.G P hd s a hq) hwq.symm
  rw [hW] at h3
  have h4 : rowZ P hd PS Hc Kc j a a' ω ∈ relQ I.G P hd s a := by
    rw [relQ_of_eq I.G P hd hs]; exact h2
  refine ⟨h4, h3, ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h3
  have h5 := (hT.bd x hx y hy _ h4).2
  have e : x + y + rowZ P hd PS Hc Kc j a a' ω = v := by rw [hxy]; exact sub_add_cancel _ _
  rwa [e] at h5

lemma measurable_rowX (j : ℕ) : Measurable (rowX (I := I) hd j) :=
  (LinearMap.continuous_of_finiteDimensional (cst I.G hd).toLinearMap).measurable.comp
    (measurable_fst.comp (I.G.dev_cont.measurable.comp (I.G.sec_meas.comp
      (measurable_const_smul _))))

variable {PS Hc Kc} in
lemma measurable_rowZ (hP : Measurable PS) (hH : Measurable Hc) (hK : Measurable Kc) (j : ℕ) :
    Measurable fun q : ((ℕ × P.𝒜) × (ℕ × P.𝒜)) × unitAreaLocus A =>
      rowZ P hd PS Hc Kc j q.1.1 q.1.2 q.2 := by
  refine measurable_qComp (measurable_sumM
    ((measurable_coneMatK I.G P hd).comp (measurable_fst.comp measurable_fst))
    ((measurable_cjM hd hP hH hK j).comp measurable_snd)) _
    (measurable_mCLM ((measurable_relHm I.G P hd j).comp measurable_fst)
      ((measurable_rowX hd j).comp measurable_snd))

/-- the parameter of a row: `(-log Ω(x, y'), z)` -/
noncomputable def rowPr (j : ℕ) (a a' : ℕ × P.𝒜) (ω : unitAreaLocus A) :
    ℝ × EuclideanSpace ℝ (Fin Fm.dk) :=
  (-Real.log (WithLp.ofLp (rowX (I := I) hd j ω) ⬝ᵥ
    omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a')), prL Fm hd (rowZ P hd PS Hc Kc j a a' ω))

variable {PS Hc Kc} in
lemma measurable_rowPr (hP : Measurable PS) (hH : Measurable Hc) (hK : Measurable Kc) (j : ℕ) :
    Measurable fun q : ((ℕ × P.𝒜) × (ℕ × P.𝒜)) × unitAreaLocus A =>
      rowPr Fm P hd PS Hc Kc j q.1.1 q.1.2 q.2 := by
  refine Measurable.prodMk (Real.measurable_log.comp ?_).neg
    ((prL Fm hd).continuous.measurable.comp (measurable_rowZ P hd hP hH hK j))
  have h1 : Measurable fun q : ((ℕ × P.𝒜) × (ℕ × P.𝒜)) × unitAreaLocus A =>
      WithLp.ofLp (rowX (I := I) hd j q.2) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp ((measurable_rowX hd j).comp measurable_snd)
  have h2 : Measurable fun q : ((ℕ × P.𝒜) × (ℕ × P.𝒜)) × unitAreaLocus A =>
      omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P q.1.2) :=
    measurable_mulVec' measurable_const ((measurable_rowCast I.G hd).comp
      ((measurable_labRow I.G P).comp (measurable_snd.comp measurable_fst)))
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp h1).mul
    ((measurable_pi_apply i).comp h2)

lemma rowPr_fst (j : ℕ) (a a' : ℕ × P.𝒜) (ω : unitAreaLocus A) :
    (rowPr Fm P hd PS Hc Kc j a a' ω).1 = -Real.log (WithLp.ofLp (rowX (I := I) hd j ω) ⬝ᵥ
      omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a')) := rfl

lemma rowPr_snd (j : ℕ) (a a' : ℕ × P.𝒜) (ω : unitAreaLocus A) :
    (rowPr Fm P hd PS Hc Kc j a a' ω).2 = prL Fm hd (rowZ P hd PS Hc Kc j a a' ω) := rfl

attribute [local irreducible] rowPr rowZ rowX

set_option maxHeartbeats 800000 in
/-- **The parameter maps of the rows exist, Borel, with values in a compact set at the rows with
bounds** (tex 4783-4788, 4799-4801, 4826-4830).  The source of a row is read from its label and its
cube coordinate by `θ`; the time of a row is the first entry of its plaque label -/
theorem exists_rowPar {s pc : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p] (hP : Measurable PS)
    (hH : Measurable Hc) (hK : Measurable Kc) {gl : 𝒜p → ℕ × P.𝒜} (hgl : Measurable gl)
    {θ : ℕ → 𝒜p × (Fin (pc + 1) → ℝ) → unitAreaLocus A} (hθ : ∀ j, Measurable (θ j))
    {Λb : ℕ × P.𝒜 → ProbabilityMeasure (unitAreaLocus A)} (hΛ : Measurable Λb) (M R : ℝ)
    (hM : 0 ≤ M)
    (b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a)) :
    ∃ RP : RowPar Fm ((ℤ × 𝒜p) × (ℕ × P.𝒜)) pc (Module.finrank ℝ I.G.V.K - s),
      (∀ l, RP.lbl l = Λb (gl l.1.2)) ∧
      ∀ (GM : GraphModel I Fm ((ℤ × 𝒜p) × (ℕ × P.𝒜)) pc (Module.finrank ℝ I.G.V.K - s)),
        GM.B = RP.B → GM.lbl = RP.lbl → GM.par = RP.par → GM.crd = RP.crd →
      ∀ (j : ℕ) (l : (ℤ × 𝒜p) × (ℕ × P.𝒜)) (t : Fin (pc + 1) → ℝ), (gl l.1.2).1 = j →
        SL2.aSL (-(j : ℝ)) • θ j (l.1.2, t) ∈ I.G.good →
        Sat9Rel.FlagAt I.G PS j (SL2.aSL (-(j : ℝ)) • θ j (l.1.2, t)) →
        Module.finrank ℝ (relQnat I.G P hd (gl l.1.2)) = Module.finrank ℝ I.G.V.K - s →
        I.relStab (Λb (gl l.1.2) : Measure (unitAreaLocus A)) ≤
          LinearMap.range (coneV I.G P (gl l.1.2).2) →
        Sat13Rel.Transv (colSp (coneMatK I.G P hd (gl l.1.2))) ((LinearMap.range
          (splitV I.G PS Hc Kc j (I.G.sec (SL2.aSL (-(j : ℝ)) • θ j (l.1.2, t))))).map
            (cst I.G hd).toLinearMap) (relQ I.G P hd s (gl l.1.2)) M →
        ‖mCLM (relHm I.G P hd j (gl l.1.2) l.2) (rowX hd j (θ j (l.1.2, t)))‖ ≤ R →
        |WithLp.ofLp (rowX (I := I) hd j (θ j (l.1.2, t))) ⬝ᵥ
          omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P l.2) - 1| ≤ 1 / 2 →
        RowAsk I Fm s P hd PS Hc Kc GM j (gl l.1.2) l.2 (b _)
          (I.G.sec (SL2.aSL (-(j : ℝ)) • θ j (l.1.2, t))) (rowX hd j (θ j (l.1.2, t))) l t := by
  refine ⟨{
    B := closedBall 0 (Real.log 2) ×ˢ closedBall 0 (M * R)
    hB := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    lbl := fun l => Λb (gl l.1.2)
    hlbl := hΛ.comp (hgl.comp (measurable_snd.comp measurable_fst))
    par := fun l t => rowPr Fm P hd PS Hc Kc (gl l.1.2).1 (gl l.1.2) l.2
      (θ (gl l.1.2).1 (l.1.2, t))
    hpar := ?_
    crd := fun l => ContinuousLinearMap.pi fun i =>
      (innerSL ℝ ((b (gl l.1.2) i : relQ I.G P hd s (gl l.1.2)) : En K.d)).comp
        (incL Fm hd).toContinuousLinearMap
    hcrd := fun l z => ?_ }, fun _ => rfl, ?_⟩
  · have hgl' : Measurable fun q : ((ℤ × 𝒜p) × (ℕ × P.𝒜)) × (Fin (pc + 1) → ℝ) =>
        gl q.1.1.2 := hgl.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
    refine measurable_diagN (F := fun j (q : ((ℤ × 𝒜p) × (ℕ × P.𝒜)) × (Fin (pc + 1) → ℝ)) =>
      rowPr Fm P hd PS Hc Kc j (gl q.1.1.2) q.1.2 (θ j (q.1.1.2, q.2))) (fun j => ?_)
      (measurable_fst.comp hgl')
    exact (measurable_rowPr Fm P hd hP hH hK j).comp ((hgl'.prodMk
      (measurable_snd.comp measurable_fst)).prodMk ((hθ j).comp
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    show ‖⟪((b (gl l.1.2) i : relQ I.G P hd s (gl l.1.2)) : En K.d), incL Fm hd z⟫_ℝ‖ ≤ ‖z‖
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖((b (gl l.1.2) i : relQ I.G P hd s (gl l.1.2)) : En K.d)‖ = 1 :=
      (b (gl l.1.2)).norm_eq_one i
    rw [(incL Fm hd).norm_map, h1, one_mul]
  · intro GM e1 e2 e3 e4 j l t hj hg hF hs hSt hT hR hlog
    obtain ⟨h1, h2, h3⟩ := rowZ_spec P hd PS Hc Kc (a' := l.2) hg hF hs hT
    set ω := θ j (l.1.2, t) with hω
    set z := rowZ P hd PS Hc Kc j (gl l.1.2) l.2 ω with hz
    have hpar : GM.par l t = rowPr Fm P hd PS Hc Kc j (gl l.1.2) l.2 ω := by
      rw [e3]; subst hj; rfl
    have hzL : incL Fm hd (GM.par l t).2 = z := by
      rw [hpar, rowPr_snd]; exact incL_prL Fm hd (relQ_le I.G P hd s _ h1)
    have hsum : ∑ i, GM.crd l (GM.par l t).2 i •
        ((b (gl l.1.2) i : relQ I.G P hd s (gl l.1.2)) : En K.d) = z := by
      have h4 := (b (gl l.1.2)).sum_repr ⟨z, h1⟩
      have h5 := congrArg (fun u : relQ I.G P hd s (gl l.1.2) => (u : En K.d)) h4
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h5
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h5
      rw [e4]
      congr 1
      show ⟪((b (gl l.1.2) i : relQ I.G P hd s (gl l.1.2)) : En K.d),
        incL Fm hd (GM.par l t).2⟫_ℝ = _
      rw [hzL, OrthonormalBasis.repr_apply_apply]
      rfl
    refine ⟨by rw [hpar, rowPr_fst], ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [e1, hpar]
      refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
      · rw [rowPr_fst, norm_neg, Real.norm_eq_abs]
        obtain ⟨k1, k2⟩ := abs_le.1 hlog
        have k3 : (1 : ℝ) / 2 ≤ WithLp.ofLp (rowX (I := I) hd j ω) ⬝ᵥ
          omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P l.2) := by linarith
        refine abs_le.2 ⟨?_, Real.log_le_log (by linarith) (by linarith)⟩
        rw [← Real.log_inv]
        exact Real.log_le_log (by norm_num) (by rw [← one_div]; exact k3)
      · rw [rowPr_snd]
        show ‖prL Fm hd z‖ ≤ _
        have h6 : ‖prL Fm hd z‖ = ‖z‖ := by
          rw [← (incL Fm hd).norm_map, incL_prL Fm hd (relQ_le I.G P hd s _ h1)]
        rw [h6]
        exact h3.trans (mul_le_mul_of_nonneg_left hR hM)
    · rw [Fm.mem_orth_iff]
      intro v hvK hv
      have h7 : (GM.lbl l : Measure (unitAreaLocus A)) = Λb (gl l.1.2) := by rw [e2]
      rw [h7] at hv
      have h8 : cst I.G hd v ∈ colSp (coneMatK I.G P hd (gl l.1.2)) := by
        rw [colSp_eq_map]; exact ⟨v, hSt hv, rfl⟩
      have h9 : cst I.G hd v ∈ StageGraphObjs.Kc I.G hd := ⟨_, ⟨v, hvK, rfl⟩, rfl⟩
      rw [← inner_cst hd, ← incL_apply, hzL]
      rw [relQ_of_eq I.G P hd hs] at h1
      exact (Submodule.mem_orthogonal _ _).1 h1.1 _ ⟨h8, h9⟩
    · rw [hsum, ← hzL]; rfl
    · rw [hsum]; exact h2

end Par

end Sat15Rel
end RationalBilliards
