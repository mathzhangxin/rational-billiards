/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.FlatExperiment

/-!
# The rank-one graph data of Lemma 11.6 for the test objects of a stage

Paper, Section 11 with `n = 0` (tex 4529–4530, 4795–4798, 4880–4881, Remark "Rank one", tex
4953–4957). Here the structure is constructed

* `graphData0_of_split`: for any plane `D` and any complement `Q` of a Euclidean space, with the
  coordinates of `Q` in an orthonormal basis and the displacement of a row `x` equal to the
  coordinates of `Γ(H x / d)`, `Γ` the projection to `Q` along `D`;
* `isCompl_rankOne`: for the plaque plane `D` of a stage and `Q = K ⊖ (D ∩ K)` one has `V = D ⊕ Q`
  when
  `N = 2` (rank one) and `dim (D ∩ K) = s`, `dim D = 2 + s`;
* `graphData0_of_stage`: hence for the actual test objects `relObj` of a stage in rank one.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat6RelRankOne

open StageRelV6 StageMixRelV9 CocyclePinS

section Split

variable {d qk p : ℕ}

/-- the projection `Γ` to `Q` along `D` ("the identity on `Q` and zero on `D + C_j`", `C_j = 0` for
`n = 0`, tex 4529–4530, 4797) -/
noncomputable def projQ {D Q : Submodule ℝ (En d)} (hc : IsCompl D Q) : En d →L[ℝ] En d :=
  LinearMap.toContinuousLinearMap (Q.projection D hc.symm)

lemma projQ_mem {D Q : Submodule ℝ (En d)} (hc : IsCompl D Q) (v : En d) : projQ hc v ∈ Q :=
  Submodule.projection_apply_mem hc.symm v

lemma projQ_of_mem_D {D Q : Submodule ℝ (En d)} (hc : IsCompl D Q) {v : En d} (hv : v ∈ D) :
    projQ hc v = 0 :=
  (Submodule.projection_apply_eq_zero_iff hc.symm).2 hv

lemma projQ_of_mem_Q {D Q : Submodule ℝ (En d)} (hc : IsCompl D Q) {v : En d} (hv : v ∈ Q) :
    projQ hc v = v :=
  Submodule.projection_apply_of_mem_left hc.symm hv

lemma sub_projQ_mem {D Q : Submodule ℝ (En d)} (hc : IsCompl D Q) (v : En d) :
    v - projQ hc v ∈ D :=
  Submodule.sub_projection_mem hc.symm v

/-- **The rank-one graph data for a complement `V = D ⊕ Q`** ("For `n = 0` one has `V = D + Q`",
tex 4880).  Hypotheses: `hπ` (G, compact slopes: the projection to `Q` along `D` is bounded), `hφ`
(D, `Ω(x, y) = 1` on the rows, tex 4506), `hz` (D, the displacement of a row is `Γ(H x / d)`
in an orthonormal basis of `Q`, tex 4828–4830), `hzc` (G, `z = O(c)`, tex 4842), `hbasis` (G, the
section
basis), and the order of choices `hCk, hζ, hC₁, hsG`.  All other fields are proved, with `C_e = 0`
-/
theorem graphData0_of_split {Dl C₁ c₂ Ck : ℝ} {m M₀ : ℕ} {ζ τ c Cz : ℝ}
    {Ret : Set (Fin (p + 1) → ℝ)} (hRet : Ret ⊆ Icc 0 1) {sG : ℝ≥0∞}
    {D Q : Submodule ℝ (En d)} (hc : IsCompl D Q) (b : OrthonormalBasis (Fin qk) ℝ Q)
    (H : En d →L[ℝ] En d) (φ : En d →L[ℝ] ℝ)
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin qk → ℝ)} (CL : CoverList Ret dsp M₀ ζ)
    (x₀ : En d) (w : Fin (p + 1) → En d) {Cπ Cb : ℝ} (hCπ : 0 ≤ Cπ) (hCb : 0 < Cb)
    (hπ : ∀ v, ‖projQ hc v‖ ≤ Cπ * ‖v‖)
    (hbasis : ∀ v ∈ D, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
      v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖)
    (hφ : ∀ t ∈ Ret, φ (x₀ + ∑ k, t k • w k) = 1)
    (hz : ∀ t ∈ Ret, ∀ i, (dsp t).2.2 i = ⟪(b i : En d), projQ hc (H (x₀ + ∑ k, t k • w k))⟫_ℝ)
    (hzc : ∀ t ∈ Ret, qk * ‖(dsp t).2.2‖ ≤ Cz * c)
    (hτc : 0 < τ * c) (hCk : ((qk : ℝ) + 1) * Cπ ≤ Ck)
    (hζ : ζ ≤ Real.exp (-(Dl + 2) * m)) (hC₁ : 6 * c₂ * qk ≤ C₁)
    (hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
      (τ * c / Cb)) + qk * ENNReal.ofReal (4 * Real.exp (-(m : ℝ)))) ≤ sG) :
    Nonempty (RelGraphData0 Dl C₁ c₂ Ck m p Ret sG D H φ Q τ c Cz qk CL) := by
  classical
  have hbn : ∀ i, ‖(b i : En d)‖ = 1 := fun i => by
    rw [Submodule.norm_coe]; exact b.orthonormal.1 i
  -- the expansion of a vector of `Q` in the basis
  have hexp : ∀ v ∈ Q, ∑ i, ⟪(b i : En d), v⟫_ℝ • (b i : En d) = v := fun v hv => by
    have h1 := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply, Submodule.coe_inner]
      at h1
    exact h1
  let ιQ : (Fin qk → ℝ) →L[ℝ] En d :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin qk => ℝ) i).smulRight (b i : En d)
  have hιQ : ∀ q, ιQ q = ∑ i, q i • (b i : En d) := fun q => by
    simp [ιQ]
  refine ⟨{
    hRc := hRet
    ιQ := ιQ
    Cι := qk
    hιn := fun q => ?_
    hιQ := fun q => ?_
    hdspz := hzc
    K₀ := fun i => Submodule.span ℝ ((fun j => (b j : En d)) '' {j | j ≠ i})
    cξ := fun i => (innerSL ℝ (b i : En d)).comp (projQ hc)
    e := fun i => b i
    ab := 0
    hdec := fun v => ?_
    hcD := fun i v hv => ?_
    hcK := fun i v hv => ?_
    habD := fun _ _ => rfl
    habK := fun _ _ _ => rfl
    he := fun i => (hbn i).le
    Cξ := Cπ
    hc := fun i => ?_
    hab := by rw [norm_zero]; exact hCπ
    hCk := hCk
    hτc := hτc
    x₀ := x₀
    w := w
    Cb := Cb
    hCb := hCb
    hbasis := hbasis
    hCι := Nat.cast_nonneg _
    Cφ := 1
    hφ := fun t ht => by rw [hφ t ht, abs_one]
    Ce := 0
    hlink := fun t ht => ?_
    hζ := hζ
    hCs := by linarith
    hsG := hsG }⟩
  · rw [hιQ]
    calc ‖∑ i, q i • (b i : En d)‖ ≤ ∑ i, ‖q i • (b i : En d)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin qk, ‖q‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, hbn, mul_one]; exact norm_le_pi_norm q i
      _ = qk * ‖q‖ := by simp
  · rw [hιQ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
  · have h : ∑ i, ((innerSL ℝ (b i : En d)).comp (projQ hc)) v • (b i : En d) = projQ hc v :=
      hexp _ (projQ_mem hc v)
    rw [h, _root_.zero_apply, add_zero]
    exact sub_projQ_mem hc v
  · change ⟪(b i : En d), projQ hc v⟫_ℝ = 0
    rw [projQ_of_mem_D hc hv, inner_zero_right]
  · have hsp : Submodule.span ℝ ((fun j => (b j : En d)) '' {j | j ≠ i}) ≤
        LinearMap.ker ((innerSL ℝ (b i : En d)).comp (projQ hc)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      change ⟪(b i : En d), projQ hc (b j : En d)⟫_ℝ = 0
      rw [projQ_of_mem_Q hc (b j).2, ← Submodule.coe_inner]
      exact b.orthonormal.2 (Ne.symm hj)
    exact hsp hv
  · refine ContinuousLinearMap.opNorm_le_bound _ hCπ fun v => ?_
    change ‖⟪(b i : En d), projQ hc v⟫_ℝ‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hbn, one_mul]
    exact hπ v
  · have h : ιQ (dsp t).2.2 = projQ hc (H (x₀ + ∑ k, t k • w k)) := by
      rw [hιQ]
      simp_rw [hz t ht]
      exact hexp _ (projQ_mem hc _)
    rw [hφ t ht, one_smul, h, zero_mul]
    exact (infDist_zero_of_mem (sub_projQ_mem hc _)).le

end Split

section Stage

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **`V = D ⊕ Q` in rank one** ("For `n = 0` one has `V = D + Q`", tex 4880): at a plaque label on
a
complete component, `D` the plaque plane, `dim D = p + 1 = 2 + s`, `dim (D ∩ K) = s`, `N = 2`,
`Q = K ⊖ (D ∩ K)` -/
theorem isCompl_rankOne (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s : ℕ} (P : PlaqueAtlas I.G Wf p)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (hN : I.G.V.N = 2) (hp : p = 1 + s)
    {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ I.G.completeC)
    (hs : Module.finrank ℝ (colSp (coneMatK I.G P hd a) ⊓ Kc I.G hd : Submodule ℝ (En K.d)) = s) :
    IsCompl (colSp (coneMatK I.G P hd a)) (relQ I.G P hd s a) := by
  have h1 := finrank_relQnat I.G P hd a
  have hK := I.finrank_K
  have hq : Module.finrank ℝ (relQnat I.G P hd a) = Module.finrank ℝ I.G.V.K - s := by omega
  rw [relQ_of_eq I.G P hd hq]
  have hD : Module.finrank ℝ (colSp (coneMatK I.G P hd a)) = p + 1 := by
    have hu := isUnit_gram_coneMatK I.G P hd ha
    have hpos : 0 < gramDet (coneMatK I.G P hd a) := by
      rw [gramDet_coneMatK]; exact gramDet_coneMat_pos I.G P ha
    rw [colSp, LinearEquiv.finrank_map_eq,
      LinearMap.finrank_range_of_inj ((gramDet_pos_iff _).1 hpos), Module.finrank_fin_fun]
  have hdV : I.G.V.dV = I.G.V.N + I.G.V.r := by
    have := LinearEquiv.finrank_eq I.G.V.adapt
    simpa using this
  have hdis : Disjoint (colSp (coneMatK I.G P hd a)) (relQnat I.G P hd a) := by
    rw [Submodule.disjoint_def]
    intro v hv hvQ
    have h2 := (Submodule.mem_orthogonal _ _).1 hvQ.1 v ⟨hv, hvQ.2⟩
    exact inner_self_eq_zero.1 h2
  refine ⟨hdis, codisjoint_iff.2 (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (colSp (coneMatK I.G P hd a))
    (relQnat I.G P hd a)
  rw [hdis.eq_bot, finrank_bot, add_zero] at h3
  rw [h3, finrank_euclideanSpace_fin, hD, hq]
  omega

/-- `φ = Ω(·, y)` on the plane `D` (the covector of the graph forecast is extended by zero on
`D^⊥`) -/
theorem phi_eq (G : Cover (g := g) (κ := κ) μ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
    {K : DiscreteConstants} (hd : K.d = G.V.dV) {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    {v : En K.d} (hv : v ∈ colSp (coneMatK G P hd a)) :
    dotCLM (relFv G P hd a) v = WithLp.ofLp v ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G P a) := by
  obtain ⟨c, hc⟩ := mem_colSp.1 hv
  rw [dotCLM_apply, relFv, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hc,
    projM_mulVec_frame (isUnit_gram_coneMatK G P hd ha)]

/-- **The rank-one graph data at a pair of labels of a stage** (`RelFcIn0.hGd0` at one pair, second
part), for the actual test objects `relObj`: `D` the plaque plane of the source, `Q = K ⊖ (D ∩ K)`,
`H/d` the scaled graph increment of the partner plane.  Hypotheses: (D) the source label
on a complete component with `dim (D ∩ K) = s` and `dim D = 2 + s`; (G) the slope bound `hπ` and
the section basis; (D) the rows lie in `D` with `Ω(x, y) = 1` (tex 4506) and have the displacement
`Γ(H x / d)` in an orthonormal basis of `Q` (tex 4828–4830); (G) `z = O(c)` (tex 4842); the order
of choices. The orbit closure is arbitrary -/
theorem graphData0_of_stage (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s : ℕ} (P : PlaqueAtlas I.G Wf p)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (hN : I.G.V.N = 2) (hp : p = 1 + s)
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (R : ChartRestV2 P ρ W Bst) (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) {c Cz : ℝ}
    (j : ℕ) (l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)) (ha : P.cmp l.1.2.2 ∈ I.G.completeC)
    (hs : Module.finrank ℝ
      (colSp (coneMatK I.G P hd l.1.2) ⊓ Kc I.G hd : Submodule ℝ (En K.d)) = s)
    {Dl C₁ c₂ Ck : ℝ} {mm M₀ pc : ℕ} {ζ τ : ℝ}
    {Ret : Set (Fin (pc + 1) → ℝ)} (hRet : Ret ⊆ Icc 0 1) {sG : ℝ≥0∞}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s l.1.2))
    {dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ I.G.V.K - s) → ℝ)}
    (CL : CoverList Ret dsp M₀ ζ)
    (x₀ : En K.d) (w : Fin (pc + 1) → En K.d) {Cπ Cb : ℝ} (hCπ : 0 ≤ Cπ) (hCb : 0 < Cb)
    (hπ : ∀ v, ‖projQ (isCompl_rankOne I P hd hN hp ha hs) v‖ ≤ Cπ * ‖v‖)
    (hbasis : ∀ v ∈ colSp (coneMatK I.G P hd l.1.2), ∃ (a₀ : ℝ) (a : Fin (pc + 1) → ℝ),
      v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖)
    (hrow : ∀ t ∈ Ret, x₀ + ∑ k, t k • w k ∈ colSp (coneMatK I.G P hd l.1.2) ∧
      WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
        omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P l.1.2) = 1)
    (hz : ∀ t ∈ Ret, ∀ i, (dsp t).2.2 i = ⟪(b i : En K.d),
      projQ (isCompl_rankOne I P hd hN hp ha hs)
        ((relObj I.G P hd hρM hρC R s Rf c Cz).Hd j l (x₀ + ∑ k, t k • w k))⟫_ℝ)
    (hzc : ∀ t ∈ Ret, ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) * ‖(dsp t).2.2‖ ≤ Cz * c)
    (hτc : 0 < τ * c) (hCk : (((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) + 1) * Cπ ≤ Ck)
    (hζ : ζ ≤ Real.exp (-(Dl + 2) * mm))
    (hC₁ : 6 * c₂ * ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) ≤ C₁)
    (hsG : M₀ * (ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * Real.exp (-(mm : ℝ)) /
      (τ * c / Cb)) + (Module.finrank ℝ I.G.V.K - s : ℕ) *
        ENNReal.ofReal (4 * Real.exp (-(mm : ℝ)))) ≤ sG) :
    Nonempty (RelGraphData0 Dl C₁ c₂ Ck mm pc Ret sG
      ((relObj I.G P hd hρM hρC R s Rf c Cz).Dsub j l)
      ((relObj I.G P hd hρM hρC R s Rf c Cz).Hd j l)
      ((relObj I.G P hd hρM hρC R s Rf c Cz).φ j l)
      ((relObj I.G P hd hρM hρC R s Rf c Cz).Q j l) τ c Cz
      (relObj I.G P hd hρM hρC R s Rf c Cz).Qd CL) := by
  have hDs : (relObj I.G P hd hρM hρC R s Rf c Cz).Dsub j l = colSp (coneMatK I.G P hd l.1.2) :=
    (colSp_coneMatK I.G P hd l.1.2).symm
  rw [hDs]
  exact graphData0_of_split hRet (isCompl_rankOne I P hd hN hp ha hs) b
    ((relObj I.G P hd hρM hρC R s Rf c Cz).Hd j l) (dotCLM (relFv I.G P hd l.1.2)) CL x₀ w hCπ hCb
    hπ hbasis (fun t ht => by rw [phi_eq I.G P hd ha (hrow t ht).1]; exact (hrow t ht).2) hz hzc
    hτc hCk hζ hC₁ hsG

end Stage

end Sat6RelRankOne
end RationalBilliards
