/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PartnerBranches
import RationalBilliards.Sec11_Relative.RowDisplacements

/-!
# The corrected partner, constructed as a Borel function

Paper, tex 4783-4788: "project `x` to `D'` along `C_j ⊕ Q` and divide by the pairing with `y'`".

The corrected partner is given by a formula:

* `gM`: the matrix `F + n` whose columns span `D'`, the graph of `H` over `D`;
* `offM`: a matrix with range `Q = K ⊖ (D ∩ K)`;
* `cpM`: a matrix with range `C_j` at any marked point `p`; `nM`: one with range `C_j + Q`;
* `vF`: `x` minus its part in `C_j + Q` (normal equations, `partN`), i.e. `x + w`;
* `matchZ`: the section coordinate of `(x + w) / Ω(x + w, y')` on the plaque of the partner.
`matchZ_spec` is the equation, `measurable_matchZ` the measurability.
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

/-! ## 1. Linear algebra -/

/-- a matrix with range `K ⊖ (D ∩ K)`, from the projections `R` off `D` and `Pk` to `K` -/
noncomputable def offM {d : ℕ} (R Pk : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (R * Pk).transpose * (R * Pk)

lemma range_offM {d : ℕ} (R Pk : Matrix (Fin d) (Fin d) ℝ) {D K : Submodule ℝ (En d)}
    (hR : ∀ v, mCLM R v = 0 ↔ v ∈ D) (hK : ∀ v, mCLM Pk v = K.starProjection v)
    (hPt : Pk.transpose = Pk) :
    LinearMap.range (mCLM (offM R Pk)).toLinearMap = (D ⊓ K)ᗮ ⊓ K := by
  have hKK : ∀ x, x ∈ K → K.starProjection x = x := fun x hx =>
    Submodule.starProjection_eq_self_iff.2 hx
  have hs : (offM R Pk).transpose = offM R Pk := by
    rw [offM, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨(Submodule.mem_orthogonal _ _).2 fun s hs' => ?_, ?_⟩
    · show ⟪s, mCLM (offM R Pk) x⟫_ℝ = 0
      rw [real_inner_comm, offM, inner_gram, mCLM_mul R Pk s, hK s, hKK s hs'.2,
        (hR s).2 hs'.1, inner_zero_right]
    · show mCLM (offM R Pk) x ∈ K
      rw [offM, mCLM_mul, Matrix.transpose_mul, mCLM_mul, hPt, hK]
      exact Submodule.starProjection_apply_mem _ _
  · rw [← Submodule.orthogonal_orthogonal (LinearMap.range (mCLM (offM R Pk)).toLinearMap),
      Submodule.le_orthogonal_iff_le_orthogonal]
    intro y hy
    have h0 : mCLM (offM R Pk) y = 0 := by
      refine ext_inner_right ℝ fun u => ?_
      rw [inner_mCLM, hs, inner_zero_left, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hy _ ⟨u, rfl⟩
    have h1 := gram_eq_zero (T := R * Pk) h0
    rw [mCLM_mul, hK] at h1
    have h2 := (hR _).1 h1
    refine (Submodule.mem_orthogonal _ _).2 fun q hq => ?_
    have h3 := (Submodule.mem_orthogonal _ _).1 hq.1 _
      ⟨h2, Submodule.starProjection_apply_mem K y⟩
    rw [real_inner_comm, ← Submodule.inner_starProjection_left_eq_right, hKK q hq.2] at h3
    exact h3

/-- the part of `x` in the range of `N` for the solution of the normal equations of `(B, N)` -/
noncomputable def partN {d l : ℕ} (B : Matrix (Fin d) (Fin l) ℝ) (N : Matrix (Fin d) (Fin d) ℝ)
    (x : En d) : En d := mCLM (N * N.transpose) (pin (sumM B N) x)

lemma partN_spec {d l : ℕ} (B : Matrix (Fin d) (Fin l) ℝ) (N : Matrix (Fin d) (Fin d) ℝ)
    {x : En d} (hx : x ∈ colSp B ⊔ colSp N) :
    partN B N x ∈ colSp N ∧ x - partN B N x ∈ colSp B := by
  have h1 : mCLM (sumM B N) (pin (sumM B N) x) = x := by
    rw [mCLM_pin_eq]
    exact Submodule.starProjection_eq_self_iff.2 (by rw [range_sumM]; exact hx)
  refine ⟨mem_colSp.2 ⟨N.transpose *ᵥ WithLp.ofLp (pin (sumM B N) x), ?_⟩,
    mem_colSp.2 ⟨B.transpose *ᵥ WithLp.ofLp (pin (sumM B N) x), ?_⟩⟩
  · rw [partN, mCLM_apply, Matrix.mulVec_mulVec]
  · have h2 : x - partN B N x = mCLM (B * B.transpose) (pin (sumM B N) x) := by
      conv_lhs => rw [← h1]
      rw [partN]
      conv_lhs => enter [1, 1, 1]; rw [sumM]
      rw [mCLM_add, add_sub_assoc]
      have : pin (sumM B N) (mCLM (sumM B N) (pin (sumM B N) x)) = pin (sumM B N) x := by rw [h1]
      rw [this, sub_self, add_zero]
    rw [h2, mCLM_apply, Matrix.mulVec_mulVec]

lemma colSp_square {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) :
    colSp N = LinearMap.range (mCLM N).toLinearMap := by
  ext v
  rw [mem_colSp]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨WithLp.toLp 2 c, by
      show mCLM N (WithLp.toLp 2 c) = v
      rw [mCLM_apply]; exact congrArg (WithLp.toLp 2) hc.symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨WithLp.ofLp u, rfl⟩

/-- the graph matrix on a vector of the plane -/
lemma graph_apply {d k : ℕ} {F G : Matrix (Fin d) (Fin k) ℝ} (hF : IsUnit (F.transpose * F).det)
    (j : ℕ) (u : En d) (c : Fin k → ℝ) (hc : WithLp.ofLp u = F *ᵥ c) :
    Real.exp (-(j : ℝ)) • mCLM (Real.exp (j : ℝ) • StageDiscV7.graphMat F G) u =
      WithLp.toLp 2 (G *ᵥ c) := by
  rw [mCLM_apply, hc, Matrix.smul_mulVec, StageDiscV7.graphMat_mulVec _ hF, WithLp.toLp_smul,
    smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

lemma measurable_partN {Ω : Type*} [MeasurableSpace Ω] {d l : ℕ}
    {B : Ω → Matrix (Fin d) (Fin l) ℝ} (hB : Measurable B) {N : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hN : Measurable N) {x : Ω → En d} (hx : Measurable x) :
    Measurable fun ω => partN (B ω) (N ω) (x ω) := by
  have hc : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => M * M.transpose :=
    continuous_id.matrix_mul continuous_id.matrix_transpose
  exact measurable_mCLM (hc.measurable.comp hN) (measurable_pin (measurable_sumM hB hN) hx)

/-! ## 2. The matrix of `C_j` at a marked point -/

section Cp

variable {I : StratumInputs 𝔐 μ} {n : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin n) ℝ}
  {Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ}
  {Kc : unitAreaLocus A → Matrix (Fin I.G.V.r) (Fin n) ℝ}

lemma measurable_mkM : Measurable fun p : I.G.Mt =>
    LinearMap.toMatrix' (I.G.ρ (Sat10Rel.mk I.G p)).toLinearMap := by
  classical
  letI : MeasurableSpace I.G.Γ := ⊤
  have hE : ∀ γ : I.G.Γ, MeasurableSet {p : I.G.Mt | γ • I.G.sec (I.G.pr p) = p} := fun γ =>
    measurableSet_eq_fun ((I.G.deck_cont γ).measurable.comp
      (I.G.sec_meas.comp I.G.pr_cont.measurable)) measurable_id
  have huq : ∀ {p : I.G.Mt} {γ γ' : I.G.Γ}, γ • I.G.sec (I.G.pr p) = p →
      γ' • I.G.sec (I.G.pr p) = p → γ' = γ := fun {p γ γ'} h h' => by
    have h2 : (γ⁻¹ * γ') • I.G.sec (I.G.pr p) = I.G.sec (I.G.pr p) := by
      rw [mul_smul, h', inv_smul_eq_iff, h]
    have := I.G.deck_free _ _ h2
    rw [inv_mul_eq_one] at this
    exact this.symm
  have hm : Measurable fun p : I.G.Mt => Sat10Rel.mk I.G p := by
    refine measurable_to_countable' fun γ => ?_
    have e : (fun p : I.G.Mt => Sat10Rel.mk I.G p) ⁻¹' {γ} = {p | γ • I.G.sec (I.G.pr p) = p} ∪
        (if γ = 1 then (⋃ γ' : I.G.Γ, {p : I.G.Mt | γ' • I.G.sec (I.G.pr p) = p})ᶜ else ∅) := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq]
      by_cases h : ∃ γ' : I.G.Γ, γ' • I.G.sec (I.G.pr p) = p
      · have h1 : Sat10Rel.mk I.G p • I.G.sec (I.G.pr p) = p := by
          simp only [Sat10Rel.mk, h, ↓reduceDIte]; exact h.choose_spec
        constructor
        · rintro rfl; exact Or.inl h1
        · rintro (h2 | h2)
          · exact huq h2 h1
          · split_ifs at h2 with h3
            · exact absurd (mem_iUnion.2 h) h2
            · exact absurd h2 (notMem_empty _)
      · have h1 : Sat10Rel.mk I.G p = 1 := by simp only [Sat10Rel.mk, h, ↓reduceDIte]
        rw [h1]
        constructor
        · rintro rfl
          right
          rw [ite_eq_left rfl]
          exact fun h2 => h (mem_iUnion.1 h2)
        · rintro (h2 | h2)
          · exact absurd ⟨_, h2⟩ h
          · split_ifs at h2 with h3
            · exact h3.symm
            · exact absurd h2 (notMem_empty _)
    rw [e]
    refine (hE γ).union ?_
    split_ifs
    · exact (MeasurableSet.iUnion hE).compl
    · exact MeasurableSet.empty
  exact (measurable_from_top (f := fun γ : I.G.Γ =>
    LinearMap.toMatrix' (I.G.ρ γ).toLinearMap)).comp hm

variable (I PS Hc Kc) in
/-- a matrix whose columns span `C_j` at the marked point `p` -/
noncomputable def cpM (j : ℕ) (p : I.G.Mt) : Matrix (Fin I.G.V.dV) (Fin n) ℝ :=
  LinearMap.toMatrix' (I.G.ρ (Sat10Rel.mk I.G p)).toLinearMap * (matF I (I.G.pr p) *
    (I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) (SL2.aSL (j : ℝ) • I.G.pr p) *
      LinearMap.toMatrix' (Sat9Rel.termL I.G PS (Hc (SL2.aSL (j : ℝ) • I.G.pr p))
        (Kc (SL2.aSL (j : ℝ) • I.G.pr p)) (SL2.aSL (j : ℝ) • I.G.pr p))))

lemma measurable_cpM (hP : Measurable PS) (hH : Measurable Hc) (hK : Measurable Kc) (j : ℕ) :
    Measurable (cpM I PS Hc Kc j) := by
  have hY : Measurable fun p : I.G.Mt => SL2.aSL (j : ℝ) • I.G.pr p :=
    (measurable_const_smul _).comp I.G.pr_cont.measurable
  have h2 : Measurable fun ω : unitAreaLocus A => I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) ω := by
    have h := Sat8Rel.measurable_M_at (G := I.G) (W := unitAreaLocus A) (s := fun _ => (0 : ℝ))
      (x := id) measurable_const measurable_id (-(j : ℝ))
    simpa [SL2.uSL_zero] using h
  exact measurable_matrix_mul measurable_mkM (measurable_matrix_mul
    (measurable_matF.comp I.G.pr_cont.measurable) (measurable_matrix_mul (h2.comp hY)
      ((measurable_termM hP hH hK).comp hY)))

theorem colSp_cpM {j : ℕ} {p : I.G.Mt} (hF : 0 < gramDet (PS (SL2.aSL (j : ℝ) • I.G.pr p))) :
    colSp (cpM I PS Hc Kc j p) = (LinearMap.range (splitV I.G PS Hc Kc j p)).map
      (cst I.G (K := Sat13Rel.K85 I.G) rfl).toLinearMap := by
  set Y := SL2.aSL (j : ℝ) • I.G.pr p with hY
  have hG : 0 < gramDet (GY I.G PS j Y) := GY_pos' I.G PS hF j
  have hs : Function.Surjective ((((GY I.G PS j Y)ᵀ * GY I.G PS j Y)).mulVecLin ∘ₗ
      (onz ((GY I.G PS j Y)ᵀ * GY I.G PS j Y)).mulVecLin) := by
    have h1 := onz_spec hG
    set Γ := (GY I.G PS j Y)ᵀ * GY I.G PS j Y with hΓ
    have h2 : Γ * onz Γ * (onz Γ)ᵀ = 1 := by
      rw [Matrix.mul_assoc] at h1
      exact mul_eq_one_comm.1 h1
    intro v
    refine ⟨(onz Γ)ᵀ *ᵥ v, ?_⟩
    show Γ *ᵥ (onz Γ *ᵥ ((onz Γ)ᵀ *ᵥ v)) = v
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have key : ∀ b, cpM I PS Hc Kc j p *ᵥ b = frV I.G p
      (I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y *ᵥ Sat9Rel.termL I.G PS (Hc Y) (Kc Y) Y b) :=
    fun b => by
      rw [frV_apply, cpM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, matF, LinearMap.toMatrix'_mulVec]
      rfl
  ext v
  rw [mem_colSp]
  constructor
  · rintro ⟨b, hv⟩
    obtain ⟨θ, hθ⟩ := hs b
    refine ⟨_, ⟨θ, rfl⟩, ?_⟩
    have h1 : splitV I.G PS Hc Kc j p θ = cpM I PS Hc Kc j p *ᵥ b := by
      rw [key b, ← hθ]; rfl
    show cst I.G (K := Sat13Rel.K85 I.G) rfl (splitV I.G PS Hc Kc j p θ) = v
    rw [h1, ← hv]; rfl
  · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
    refine ⟨((GY I.G PS j Y)ᵀ * GY I.G PS j Y) *ᵥ (onz ((GY I.G PS j Y)ᵀ * GY I.G PS j Y) *ᵥ θ),
      ?_⟩
    rw [key]; rfl

end Cp

/-! ## 3. The corrected partner -/

section MatchZ

variable {I : StratumInputs 𝔐 μ} {n : ℕ}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p₁ : ℕ} (P : PlaqueAtlas I.G Wf p₁)

/-- the matrix whose columns span the graph of `H` over `D` -/
noncomputable def gM (a a' : ℕ × P.𝒜) : Matrix (Fin I.G.V.dV) (Fin (p₁ + 1)) ℝ :=
  coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a + gIncK I.G P (K := Sat13Rel.K85 I.G) rfl a a'

lemma gM_mulVec (a a' : ℕ × P.𝒜) (c : Fin (p₁ + 1) → ℝ) : gM P a a' *ᵥ c =
    coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a *ᵥ c +
      gIncK I.G P (K := Sat13Rel.K85 I.G) rfl a a' *ᵥ c := Matrix.add_mulVec _ _ _

lemma measurable_gM : Measurable fun q : (ℕ × P.𝒜) × (ℕ × P.𝒜) => gM P q.1 q.2 :=
  ((measurable_coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl).comp measurable_fst).add
    (measurable_gIncK I.G P (K := Sat13Rel.K85 I.G) rfl)

lemma mem_colSp_gM {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ I.G.completeC) (j : ℕ)
    {v : En I.G.V.dV} : v ∈ colSp (gM P a a') ↔
      ∃ u ∈ colSp (coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a), v = u + Real.exp (-(j : ℝ)) •
        mCLM (relHm I.G P (K := Sat13Rel.K85 I.G) rfl j a a') u := by
  have e1 : ∀ (u : En I.G.V.dV) (c : Fin (p₁ + 1) → ℝ), WithLp.ofLp u =
      coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a *ᵥ c →
      Real.exp (-(j : ℝ)) • mCLM (relHm I.G P (K := Sat13Rel.K85 I.G) rfl j a a') u =
        WithLp.toLp 2 (gIncK I.G P (K := Sat13Rel.K85 I.G) rfl a a' *ᵥ c) := fun u c hc =>
    graph_apply (isUnit_gram_coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl ha) j u c hc
  rw [mem_colSp]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨WithLp.toLp 2 (coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a *ᵥ c),
      mem_colSp.2 ⟨c, rfl⟩, ?_⟩
    have h1 := e1 (WithLp.toLp 2 (coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a *ᵥ c)) c rfl
    refine (congrArg (WithLp.toLp 2) (hc.trans (gM_mulVec P a a' c))).trans ?_
    exact congrArg (fun q => WithLp.toLp 2 (coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a *ᵥ c) + q)
      h1.symm
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨c, hc⟩ := mem_colSp.1 hu
    refine ⟨c, ?_⟩
    have h1 := congrArg WithLp.ofLp (e1 u c hc)
    refine Eq.trans ?_ (gM_mulVec P a a' c).symm
    exact (congrArg (fun q => WithLp.ofLp u + q) h1).trans (congrArg (fun q => q +
      gIncK I.G P (K := Sat13Rel.K85 I.G) rfl a a' *ᵥ c) hc)

lemma colSp_gM_le {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ I.G.completeC)
    (ha' : P.cmp a'.2 ∈ I.G.completeC)
    (htr : IsUnit ((labFrame I.G P a).transpose * labFrame I.G P a').det) :
    colSp (gM P a a') ≤ colSp (coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a') := by
  intro v hv
  obtain ⟨c, hc⟩ := mem_colSp.1 hv
  obtain ⟨c', hc'⟩ : ∃ c', labFrame I.G P a *ᵥ c + gInc I.G P a a' *ᵥ c =
      labFrame I.G P a' *ᵥ c' := by
    refine ⟨((labFrame I.G P a).transpose * labFrame I.G P a')⁻¹ *ᵥ
      (((labFrame I.G P a).transpose * labFrame I.G P a) *ᵥ c), ?_⟩
    rw [gInc, Matrix.sub_mulVec, add_sub_cancel, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  refine mem_colSp.2 ⟨c', ?_⟩
  have e1 : coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a *ᵥ c = labFrame I.G P a *ᵥ c :=
    coneMatK_eq_labFrame I.G P (K := Sat13Rel.K85 I.G) rfl ha c
  have e2 : coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a' *ᵥ c' = labFrame I.G P a' *ᵥ c' :=
    coneMatK_eq_labFrame I.G P (K := Sat13Rel.K85 I.G) rfl ha' c'
  refine (hc.trans (gM_mulVec P a a' c)).trans (Eq.trans ?_ (hc'.trans e2.symm))
  exact congrArg₂ (fun q r : Fin I.G.V.dV → ℝ => q + r) e1
    (gIncK_mulVec I.G P (K := Sat13Rel.K85 I.G) rfl a a' c)

variable (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin n) ℝ)
  (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
  (Kc : unitAreaLocus A → Matrix (Fin I.G.V.r) (Fin n) ℝ)

/-- a matrix with range `C_j ⊕ Q` at the marked source `z` -/
noncomputable def nM (j : ℕ) (a : ℕ × P.𝒜) (z : I.G.Mt) : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  sumM (cpM I PS Hc Kc j z) (offM (relPm I.G P (K := Sat13Rel.K85 I.G) rfl a)
    (projMat (StageGraphObjs.Kc I.G (K := Sat13Rel.K85 I.G) rfl)))

lemma colSp_nM {s j : ℕ} {a : ℕ × P.𝒜} {z : I.G.Mt}
    (hF : 0 < gramDet (PS (SL2.aSL (j : ℝ) • I.G.pr z)))
    (hs : Module.finrank ℝ (relQnat I.G P (K := Sat13Rel.K85 I.G) rfl a) =
      Module.finrank ℝ I.G.V.K - s) :
    colSp (nM P PS Hc Kc j a z) = (LinearMap.range (splitV I.G PS Hc Kc j z)).map
      (cst I.G (K := Sat13Rel.K85 I.G) rfl).toLinearMap ⊔
        relQ I.G P (K := Sat13Rel.K85 I.G) rfl s a := by
  rw [nM, colSp_square, range_sumM, colSp_cpM hF]
  refine congrArg (fun q => (LinearMap.range (splitV I.G PS Hc Kc j z)).map
      (cst I.G (K := Sat13Rel.K85 I.G) rfl).toLinearMap ⊔ q) ?_
  refine (colSp_square _).trans ((range_offM _ _
    (D := colSp (coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a)) (fun v => ?_) (mCLM_projMat _)
      (projMat_transpose _)).trans (relQ_of_eq I.G P (K := Sat13Rel.K85 I.G) rfl hs).symm)
  exact (mem_colSp_iff_perp (coneMatK_dich I.G P (K := Sat13Rel.K85 I.G) rfl a) v).symm

variable (I) in
/-- the first row `x` of the marked source, as a vector of the Euclidean model -/
noncomputable def xE (z : I.G.Mt) : En I.G.V.dV := cst I.G (K := Sat13Rel.K85 I.G) rfl (I.G.dev z).1

/-- the first row of the uncorrected partner's plaque point: `x + w` -/
noncomputable def vF (j : ℕ) (a a' : ℕ × P.𝒜) (z : I.G.Mt) : En I.G.V.dV :=
  xE I z - partN (gM P a a') (nM P PS Hc Kc j a z) (xE I z)

/-- **the section coordinate of the corrected partner on the plaque of the drawn label** -/
noncomputable def matchZ (j : ℕ) (a a' : ℕ × P.𝒜) (z : I.G.Mt) : Fin p₁ → ℝ := fun k =>
  (((coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a').transpose *
    coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a')⁻¹ *ᵥ
      ((coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a').transpose *ᵥ
        ((I.G.V.Ωf (WithLp.ofLp (vF P PS Hc Kc j a a' z)) (labRow I.G P a'))⁻¹ •
          WithLp.ofLp (vF P PS Hc Kc j a a' z)))) k.succ

/-- the pairing of a vector of the plane with its second row is the section functional -/
lemma pair_coneV {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ I.G.completeC) (e : Ep p₁) :
    I.G.V.Ωf (coneV I.G P a.2 e) (labRow I.G P a) = e 0 := by
  have h1 : ∀ z : Fin p₁ → ℝ, I.G.V.Ωf (coneV I.G P a.2 (cone1 z)) (labRow I.G P a) = 1 :=
    fun z => by
      rw [← dev_plaqueEv_fst I.G P ha z, ← labRow_eq I.G P ha z]; exact I.G.dev_area _
  have h2 : e = e 0 • cone1 (0 : Fin p₁ → ℝ) + (cone1 (tailE e) - cone1 0) := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [cone1]
    · simp [cone1, tailE]
  conv_lhs => rw [h2]
  rw [map_add, map_smul, map_sub, map_add, map_smul, map_sub, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, h1, h1, sub_self, add_zero, smul_eq_mul, mul_one]

/-- **the equation of the corrected partner** (tex 4783-4788) -/
theorem matchZ_spec {s j : ℕ} {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ I.G.completeC)
    (ha' : P.cmp a'.2 ∈ I.G.completeC) (haj : a'.1 = j)
    (htr : IsUnit ((labFrame I.G P a).transpose * labFrame I.G P a').det)
    (hF : ∀ Y, 0 < gramDet (PS Y))
    (hs : Module.finrank ℝ (relQnat I.G P (K := Sat13Rel.K85 I.G) rfl a) =
      Module.finrank ℝ I.G.V.K - s) (x : Fin p₁ → ℝ) :
    MatchEq P s PS Hc Kc j (a, x) a' (a', matchZ P PS Hc Kc j a a' (P.plaqueEv (a.2, x))) := by
  intro K hd w hw huq ht
  cases K
  simp only at hd
  subst hd
  set z := P.plaqueEv (a.2, x) with hz
  have hptz : ptOf P (a, x) = z := rfl
  rw [hptz] at hw huq ht ⊢
  change En I.G.V.dV at w
  set X := xE I z with hX
  have hN := colSp_nM P PS Hc Kc (s := s) (a := a) (z := z) (hF (SL2.aSL (j : ℝ) • I.G.pr z)) hs
  -- the source row is a sum
  have h1 : X ∈ colSp (gM P a a') ⊔ colSp (nM P PS Hc Kc j a z) := by
    have h2 : X = (X + w) + -w := by abel
    rw [h2]
    refine Submodule.add_mem_sup ((mem_colSp_gM P ha j).2 hw.2) (Submodule.neg_mem _ ?_)
    rw [hN]; exact hw.1
  obtain ⟨h2, h3⟩ := partN_spec _ _ h1
  have h4 : -partN (gM P a a') (nM P PS Hc Kc j a z) X = w := by
    refine huq _ ⟨?_, ?_⟩
    · have h5 := Submodule.neg_mem _ h2
      rw [hN] at h5; exact h5
    · have h5 := (mem_colSp_gM P (a' := a') ha j).1 h3
      rw [sub_eq_add_neg] at h5
      exact h5
  have hv : vF P PS Hc Kc j a a' z = X + w := by rw [vF, sub_eq_add_neg, h4]
  have hvD : X + w ∈ colSp (coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a') := by
    rw [← hv]; exact colSp_gM_le P ha ha' htr h3
  obtain ⟨c, hc⟩ := mem_colSp.1 hvD
  set F := coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a' with hFd
  set v : Fin I.G.V.dV → ℝ := (I.G.dev z).1 + (cst I.G (K := Sat13Rel.K85 I.G) rfl).symm w with hvd
  have hvv : WithLp.ofLp (X + w) = v := rfl
  have hcv : F *ᵥ c = coneV I.G P a'.2 (WithLp.toLp 2 c) :=
    coneMatK_mulVec7 I.G P (K := Sat13Rel.K85 I.G) rfl a' c
  set t := I.G.V.Ωf v (labRow I.G P a') with htd
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hc0 : c 0 = t := by
    have h6 := pair_coneV P ha' (WithLp.toLp 2 c)
    rw [← hcv, ← hc, hvv] at h6
    exact h6.symm
  have hΦ : matchZ P PS Hc Kc j a a' z = tailE (WithLp.toLp 2 (t⁻¹ • c) : Ep p₁) := by
    funext k
    show _ = (t⁻¹ • c) k.succ
    rw [matchZ, hv, hvv, ← htd, ← hFd]
    have h7 : t⁻¹ • v = F *ᵥ (t⁻¹ • c) :=
      (congrArg (fun q : Fin I.G.V.dV → ℝ => t⁻¹ • q) (hvv.symm.trans hc)).trans
        (Matrix.mulVec_smul _ _ _).symm
    have h9 : (F.transpose * F)⁻¹ *ᵥ (F.transpose *ᵥ (F *ᵥ (t⁻¹ • c))) = t⁻¹ • c := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_gram_coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl ha'),
        Matrix.one_mulVec]
    rw [h7]
    exact congrFun h9 k.succ
  refine ⟨haj, ?_, ?_⟩
  · exact P.comp_plaqueEv (y := (a'.2, _)) ha'
  · show (I.G.dev (P.plaqueEv (a'.2, matchZ P PS Hc Kc j a a' z))).1 = t⁻¹ • v
    have h8 : (WithLp.toLp 2 (t⁻¹ • c) : Ep p₁) 0 = 1 := by
      show t⁻¹ * c 0 = 1
      rw [hc0, inv_mul_cancel₀ ht0]
    rw [dev_plaqueEv_fst I.G P ha', hΦ, cone1_tailE h8, ← hvv, hc, hcv]
    rw [WithLp.toLp_smul, map_smul]

lemma measurable_gM' {Ω : Type*} [MeasurableSpace Ω] {a a' : Ω → ℕ × P.𝒜} (ha : Measurable a)
    (ha' : Measurable a') : Measurable fun q => gM P (a q) (a' q) := by
  have h := measurable_gM P
  generalize gM P = f at h ⊢
  exact h.comp (ha.prodMk ha')

/-- the normal equations of the plaque, divided by the pairing, depend measurably on the data -/
lemma measurable_solveF {Ω : Type*} [MeasurableSpace Ω] {n l : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} (hf : Continuous fun u : (Fin n → ℝ) × (Fin n → ℝ) =>
      f u.1 u.2) {F : Ω → Matrix (Fin n) (Fin l) ℝ} {v y : Ω → Fin n → ℝ} (hF : Measurable F)
    (hv : Measurable v) (hy : Measurable y) :
    Measurable fun q => ((F q).transpose * F q)⁻¹ *ᵥ ((F q).transpose *ᵥ
      ((f (v q) (y q))⁻¹ • v q)) := by
  have ht : Measurable fun q => f (v q) (y q) := hf.measurable.comp (hv.prodMk hy)
  have hFt := measurable_matrix_transpose hF
  exact measurable_mulVec' (StageTestsV4.measurable_matrix_inv.comp (measurable_matrix_mul hFt hF))
    (measurable_mulVec' hFt (ht.inv.smul hv))

lemma measurable_xE : Measurable (xE I) :=
  (LinearMap.continuous_of_finiteDimensional
    (cst I.G (K := Sat13Rel.K85 I.G) rfl).toLinearMap).measurable.comp
    (measurable_fst.comp I.G.dev_cont.measurable)

variable {PS Hc Kc} in
lemma measurable_vF (hP : Measurable PS) (hH : Measurable Hc) (hK : Measurable Kc) (j : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {a a' : Ω → ℕ × P.𝒜} {z : Ω → I.G.Mt} (ha : Measurable a)
    (ha' : Measurable a') (hz : Measurable z) :
    Measurable fun q => WithLp.ofLp (vF P PS Hc Kc j (a q) (a' q) (z q)) := by
  have hoff : Continuous fun R : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ =>
      offM R (projMat (StageGraphObjs.Kc I.G (K := Sat13Rel.K85 I.G) rfl)) :=
    ((continuous_id.matrix_mul continuous_const).matrix_transpose).matrix_mul
      (continuous_id.matrix_mul continuous_const)
  have hn : Measurable fun q => nM P PS Hc Kc j (a q) (z q) :=
    measurable_sumM ((measurable_cpM hP hH hK j).comp hz) (hoff.measurable.comp
      ((measurable_relPm I.G P (K := Sat13Rel.K85 I.G) rfl).comp ha))
  have hx : Measurable fun q => xE I (z q) := measurable_xE.comp hz
  exact (PiLp.continuous_ofLp 2 _).measurable.comp
    (hx.sub (measurable_partN (measurable_gM' P ha ha') hn hx))

variable {PS Hc Kc} in
/-- the corrected partner is Borel in the source and in the drawn label -/
theorem measurable_matchZ (hP : Measurable PS) (hH : Measurable Hc) (hK : Measurable Kc) (j : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {a a' : Ω → ℕ × P.𝒜} {z : Ω → I.G.Mt} (ha : Measurable a)
    (ha' : Measurable a') (hz : Measurable z) :
    Measurable fun q => matchZ P PS Hc Kc j (a q) (a' q) (z q) := by
  have h := measurable_solveF (f := fun u w => I.G.V.Ωf u w) (Sat7.continuous_Ωf I.G.V)
    ((measurable_coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl).comp ha')
    (measurable_vF P hP hH hK j ha ha' hz) ((measurable_labRow I.G P).comp ha')
  exact measurable_pi_iff.2 fun k => (measurable_pi_apply k.succ).comp h

end MatchZ

end Sat15Rel
end RationalBilliards
