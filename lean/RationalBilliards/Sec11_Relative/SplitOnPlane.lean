/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.TestDegreeAndWedge
import RationalBilliards.Sec10_Mixed.RowListCovers
import RationalBilliards.Sec11_Relative.DegeneratePencils
import RationalBilliards.Sec10_Mixed.LargeCoefficient

/-!
# Lemma 11.6 on the plane `D`

"a linear map `𝖡` on the plane … the section origin and the direction frame form a basis with
bounded inverse" (tex 3470–3473): maps on a plane read on the whole space (`RelQ.proj_of_vanish`),
and Lemma 11.6, the graph forecast at a pair of labels where it fails
(`RelForecastTests.rel_graph_label_le_on`).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace RelQ

/-- **maps on a plane, read on the whole space**: if `H` and `φ` vanish on `Dᗮ` (they are maps
on `D` extended by zero), every vector has a vector of `D` (its orthogonal projection) of no
larger norm with the same images.  This is the hypothesis `hproj` of the restricted Lemma 11.6
(`RelForecastTests.rel_graph_label_le_on`). -/
theorem proj_of_vanish {d : ℕ} {Dp : Submodule ℝ (StageRelV6.En d)}
    {Hd : StageRelV6.En d →L[ℝ] StageRelV6.En d} {φ : StageRelV6.En d →L[ℝ] ℝ}
    (h : ∀ v ∈ Dpᗮ, Hd v = 0 ∧ φ v = 0) :
    ∀ v, ∃ u ∈ Dp, ‖u‖ ≤ ‖v‖ ∧ Hd u = Hd v ∧ φ u = φ v := fun v => by
  refine ⟨Dp.starProjection v, Dp.starProjection_apply_mem v,
    Submodule.norm_starProjection_apply_le (K := Dp) v, ?_⟩
  obtain ⟨h1, h2⟩ := h _ (Submodule.sub_starProjection_mem_orthogonal (K := Dp) v)
  rw [map_sub, sub_eq_zero] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- a vector orthogonal to the column space of a frame is killed by the transpose -/
theorem transpose_mulVec_eq_zero_of_mem_orth {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ)
    {v : StageRelV6.En d} (hv : v ∈ (StageGraphObjs.colSp F)ᗮ) :
    F.transpose *ᵥ WithLp.ofLp v = 0 := by
  funext c
  have hmem : (WithLp.toLp 2 (F *ᵥ Pi.single c 1) : StageRelV6.En d) ∈ StageGraphObjs.colSp F :=
    StageGraphObjs.mem_colSp.2 ⟨Pi.single c 1, rfl⟩
  have hk := (Submodule.mem_orthogonal _ _).1 hv _ hmem
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hk
  rw [Pi.zero_apply, ← hk]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **with `r = dim K = 0` the kernel is zero** (`V ≅ ℝ^N × ℝ^r`, `K` the second factor) -/
theorem K_eq_bot_of_r_eq_zero (V : Thm18.VModel) (hr : V.r = 0) : V.K = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  have h1 : (V.adapt v).1 = 0 := hv
  have h2 : (V.adapt v).2 = 0 := funext fun i => absurd i.2 (by omega)
  have h3 : V.adapt v = 0 := Prod.ext h1 h2
  simpa using congrArg V.adapt.symm h3

section RZero
open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **What the paper does when `r = 0`: there is no relative stage.**  Section 11.2 assumes
"`n > 0` and `r = dim K > 0`" (tex 4539), and the residual relative case of Table 1 is
"`s < dim K`" (tex 645).  Indeed, with `r = 0` every label has `S = K` (here `S = relStab η ≤ K =
0`), so the alternative `{S ≠ K}` of Proposition 11.1 is empty: its conclusion holds with no
input.  Hence the span pins of `p₀` between `Ê_n` and `Ê_n + K` (`RelGraphDataUPQ.hP0E, hP0K`, which
need a hyperplane of `K`) are asked only when `1 ≤ r`; for `r = 0` the relative builder is asked
only on stage sets where `S = K`, where the paper has no relative object. -/
theorem relStab_eq_K_of_r_eq_zero (I : StratumInputs 𝔐 μ) (hr : I.G.V.r = 0)
    (η : Measure (unitAreaLocus A)) : I.relStab η = I.G.V.K := by
  have hK := K_eq_bot_of_r_eq_zero I.G.V hr
  have h := I.relStab_le_K η
  rw [hK] at h ⊢
  exact eq_bot_iff.2 h

end RZero

end RelQ

namespace StageGraphObjs

open StageMixedV7 StageRelV6 LabelMeas
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageLossV4
  StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageMixedV6 StageGoodBlocks StageDiscV7 StratumRel
  RelForecastTests RelDirections

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The built relative test objects vanish on `D^⊥`**: `H/d = e^j · graphMat F G` with
`graphMat F G = G (FᵀF)⁻¹ Fᵀ` and `φ = (projM F)ᵀ (Ω y)` ("`φ = Ω(·, y)|_D` (extended by zero on
`D^⊥`)", the docstring of `relFv`), `F` the plaque frame whose column space is `D`
(`colSp_coneMatK`); both kill every vector orthogonal to `D`.  No inputs. -/
theorem relObjS_vanish (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {Bst : ℝ} (R : ChartRestV2 P (stageMeas ν lab S) (W0 A) Bst)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (s : ℕ)
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ) :
    ∀ j w, ∀ v ∈ ((relObjS I P ν hνM hνC lab S R hd s Rf c Cz).Dsub j w)ᗮ,
      (relObjS I P ν hνM hνC lab S R hd s Rf c Cz).Hd j w v = 0 ∧
        (relObjS I P ν hνM hνC lab S R hd s Rf c Cz).φ j w v = 0 := by
  intro j w v hv
  have e : colSp (coneMatK I.G P hd w.1.2) =
      (relObjS I P ν hνM hνC lab S R hd s Rf c Cz).Dsub j w := colSp_coneMatK I.G P hd w.1.2
  have hv' : v ∈ (colSp (coneMatK I.G P hd w.1.2))ᗮ := by rw [e]; exact hv
  have hFv := RelQ.transpose_mulVec_eq_zero_of_mem_orth _ hv'
  exact ⟨StageMixedV8.mCLM_smul_graphMat_eq_zero _ hFv, StageMixedV8.dotCLM_projM_eq_zero _ hFv⟩

end StageGraphObjs
end RationalBilliards

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace RationalBilliards
namespace RelForecastTests
open MixedCase RelDirections

section Assembly
variable {V Wq Λ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Lemma 11.6, graph forecast at a fixed pair of labels where it fails.**  "If the graph
forecast fails at a fixed relative tolerance, then `‖[𝖡_i]_{V/D}‖ ≥ σ > 0` for every `i` … Indeed,
`‖z_i‖ = O(c)` up to `O(ζ)` for centers chosen among the actual displacements"; then the graph
test for each alternative (`rel_graph_test_le`) and the sum over the list of Lemma 7.6: for
`m ≥ m₀` the retained rows have volume
`≤ M₀ ((4(p+1)+4) e^{-m}/(τc/C_b) + q M h δ)` ("After the indicated tests, the failing fraction
on this pair of labels is `O_σ(M₀ e^{-c₂ m})`").

Hypotheses: those of `rel_graph_test_le` for each alternative `𝖡_i = H/d - φ ⊗ z_i`, and
* `hfail` (D): the graph forecast fails at tolerance `τ`.
* `hzQ`, `hz` (Lemma 7.6: the alternatives are sampled displacements `Γ_j(Hx/d)`, in `Q` and of
  size `O(c)`).
* `hbasis` (G): bounded inverse of the section basis.
* `hM₀`, `hAs`, `hAsc`, `hRet` (Lemma 7.6 / D): the retained rows are covered by the rows assigned
  to the at most `M₀` alternatives. -/
theorem rel_graph_label_le_on {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L : ℕ} (hc₂ : 0 < c₂) (hCk : 0 < Ck)
    (hC₁ : 0 ≤ C₁) (hL : Dl + 2 < L * lam) (hε : 0 ≤ ε) (hεL : 2 * ε * L < 1) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ (Dsub : Submodule ℝ V) {q : ℕ} (K₀ : Fin q → Submodule ℝ V) (πD : V →L[ℝ] Wq)
      (_hquot : ∀ v, ‖πD v‖ = Metric.infDist v (Dsub : Set V))
      (_hdist : ∀ v, ∃ i, Metric.infDist v (Dsub : Set V) ≤
        Ck * Metric.infDist v ((Dsub ⊔ K₀ i : Submodule ℝ V) : Set V))
      (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ) (Q : Submodule ℝ V) {τ c Cz : ℝ} (_hτc : 0 < τ * c)
      (_hfail : ¬ RelGraphTest Hd φ πD Q τ c Cz)
      {p : ℕ} (x₀ : V) (w : Fin (p + 1) → V) {Cb : ℝ} (_hCb : 0 < Cb)
      (_hbasis : ∀ v ∈ Dsub, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
        v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖)
      (_hproj : ∀ v, ∃ u ∈ Dsub, ‖u‖ ≤ ‖v‖ ∧ Hd u = Hd v ∧ φ u = φ v)
      {ι : Type*} (alts : Finset ι) {M₀ : ℕ} (_hM₀ : alts.card ≤ M₀) (z : ι → V)
      (_hzQ : ∀ i ∈ alts, z i ∈ Q) (_hz : ∀ i ∈ alts, ‖z i‖ ≤ Cz * c)
      {h δ : ℝ} (_hh : 0 < h) (M : ℕ) (_hM : 1 ≤ M * h)
      (As : ι → Set (Fin (p + 1) → ℝ)) (_hAs : ∀ i ∈ alts, MeasurableSet (As i))
      (_hAsc : ∀ i ∈ alts, As i ⊆ Icc (0 : Fin (p + 1) → ℝ) 1)
      (Ret : Set (Fin (p + 1) → ℝ)) (_hRet : Ret ⊆ ⋃ i ∈ alts, As i)
      (pen : ι → Fin q → (Fin (p + 1) → ℝ) → Λ)
      (_hpen : ∀ i ∈ alts, ∀ k, ∀ t ∈ As i,
        c₂ * Metric.infDist ((Hd - φ.smulRight (z i)) (x₀ + ∑ k, t k • w k))
          ((Dsub ⊔ K₀ k : Submodule ℝ V) : Set V) ≤ ‖pen i k t‖)
      (_htest : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, ∃ (T : ℝ → Λ →L[ℝ] Λ) (B₁ : Λ),
        (∀ v w : Λ, ‖v‖ + ‖w‖ = 1 →
          volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧
            ‖T σ' (v + σ' • w)‖ < Real.exp (Λn * (L * m) - Dl * m)} ≤ ENNReal.ofReal δ) ∧
        ∀ s ∈ Icc (-h) h, x + s • Pi.single 0 1 ∈ As i →
          ‖T (s / h) (pen i k x + (s / h) • B₁)‖ ≤ C₁ * Real.exp ((Λn + ε) * (L * m)) *
            (Real.exp (-(lam - ε) * (L * m)) + Real.exp (-(Dl + 2) * m))),
      volume Ret ≤ M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
        (τ * c / Cb)) + q * (M * ENNReal.ofReal (h * δ))) := by
  classical
  obtain ⟨m₀, hm₀⟩ := rel_graph_test_le (V := V) (Wq := Wq) (Λ := Λ) (Λn := Λn) hc₂ hCk hC₁ hL
    hε hεL
  refine ⟨m₀, fun m hm Dsub q K₀ πD hquot hdist Hd φ Q τ c Cz hτc hfail p x₀ w Cb hCb hbasis hproj ι
    alts M₀ hM₀ z hzQ hz h δ hh M hM As hAs hAsc Ret hRet pen hpen htest => ?_⟩
  set S := ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) / (τ * c / Cb)) +
    q * (M * ENNReal.ofReal (h * δ)) with hS
  have hone : ∀ i ∈ alts, volume (As i) ≤ S := by
    intro i hi
    set Bi : V →L[ℝ] V := Hd - φ.smulRight (z i) with hBi
    -- the failing forecast makes `[𝖡_i]_{V/D}` large
    obtain ⟨v, hv⟩ : ∃ v, τ * c * ‖v‖ < ‖(πD.comp Bi) v‖ := by
      by_contra hcon
      push Not at hcon
      refine hfail ⟨z i, hzQ i hi, hz i hi, fun v => ?_⟩
      have h1 := hcon v
      simpa [hBi, ContinuousLinearMap.smulRight_apply, map_sub, map_smul] using h1
    have hpa : ∀ v, ∃ u ∈ Dsub, ‖u‖ ≤ ‖v‖ ∧ (πD.comp Bi) u = (πD.comp Bi) v := fun v => by
      obtain ⟨u, hu, hn, h1, h2⟩ := hproj v
      exact ⟨u, hu, hn, by simp [hBi, ContinuousLinearMap.smulRight_apply, h1, h2]⟩
    have hbig := MixedForecast.big_coeff_of_lt_on (πD.comp Bi) Dsub x₀ w hCb hτc hbasis
      hpa hv
    simp only [ContinuousLinearMap.comp_apply] at hbig
    exact hm₀ m hm Dsub K₀ πD hquot hdist Bi x₀ w (div_pos hτc hCb) hbig hh M hM (As i)
      (hAs i hi) (hAsc i hi) (pen i) (hpen i hi) (htest i hi)
  calc volume Ret ≤ volume (⋃ i ∈ alts, As i) := measure_mono hRet
    _ ≤ ∑ i ∈ alts, volume (As i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ alts, S := Finset.sum_le_sum hone
    _ = alts.card * S := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M₀ * S := by gcongr

end Assembly
end RelForecastTests
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Metric Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace StratumRel
open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc MixedRelCounts RelDirections
  RelForecastTests

section Forecast
variable (V Wq Λ : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- the threshold `m₀` of Lemma 11.6: it depends only on the compact constants `c₂`, `C_k`, `C₁`,
the exponents `Λ_n`, `λ_n`, the slack `ε`, the test loss `D_loss` and `L` ("First choose the
compact bounds, then `m`") -/
noncomputable def relGraphM₀Q {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L : ℕ} (hc₂ : 0 < c₂) (hCk : 0 < Ck)
    (hC₁ : 0 ≤ C₁) (hL : Dl + 2 < L * lam) (hε : 0 ≤ ε) (hεL : 2 * ε * L < 1) : ℕ :=
  Classical.choose (rel_graph_label_le_on.{0, 0, 0, 0} (V := V) (Wq := Wq) (Λ := Λ) (Λn := Λn)
    hc₂ hCk hC₁ hL hε hεL)

/-- **The data of Lemma 11.6 (graph forecast) at one pair of section labels where the graph
forecast fails** (tex 4826–4888), for the retained rows `Ret` of the source cube `[0,1]^{p+1}`, at
the scale `m`. Fields and classification (quotes in `RelForecastTests`):
* `Dsub`, `K₀ i = D + ker ξ_i` data, `πD`, `hquot` (D): the plane `D`, the hyperplanes
  `ker ξ_i ⊂ K` ("an orthonormal basis `ξ_1, …, ξ_{dim Q}` of `Q^*`, extended by zero on `S`") and
  the quotient map `V → V/D`;
* `cξ, e, ab, hdec, hcD, hcK, habD, habK, he` (D) and `Cξ, hc, hab` (G: "using compact lift
  slopes"): the bounded direct sum of `D`, `Q` and an absolute complement; from these the bound
  `dist(w, D) ≤ C max_i dist(w, D + ker ξ_i)` is **proved** (`dist_le_mul_max_dist_ker`); `hqk` (D:
  "We assume `Q ≠ 0`"), `hCk` (D: the uniform constant `C_k` of the test);
* `Hd, φ, Q, τ, c, Cz, hτc` (D) and `hfail` (D): the graph forecast `(11.6)` fails at this pair of
  labels at the relative tolerance `τ`;
* `x₀, w, Cb, hCb, hbasis` (G): "The section origin and the direction frame form a basis with
  bounded inverse";
* `alts, M₀, hM₀, z, hzQ, hz` (E, **Lemma 7.6**): "the possible pairs … are within `ζ` of at most
  `M₀` pairs `(0, z_i)` with `z_i ∈ Q`", with `‖z_i‖ = O(c)` "for centers chosen among the actual
  displacements";
* `As, hAs, hAsc, hRet` (D / E Lemma 7.6): the retained rows are assigned to the alternatives;
* `hl, M, δ, hhl, hM` (D): the chord length (horocycle length at most one) and the number of
  chords;
* `pen, hpen` (G): "At one retained center of a nonempty slice take a unit wedge `p_0` of
  `P_+ + ker ξ_i`. Then `p_0 ∧ (𝖡_a(x+ty))_𝓑` has pencil normalization at least a compact multiple
  of `e^{-m}`, by the distance formula at `t = 0`";
* `htest`: at the retained centers, the simultaneous two-interval test **(11.5) of Lemma 11.5**
  (`rel_two_interval_simultaneous`; the centers where it fails are charged to the non-retained
  rows: "The tests themselves cost `O(e^{-c₃m})` in the unrestricted experiment"), and the upper
  bound **(11.4)** (`rel_wedge_upper`) at the other assigned rows of the chord, "with their own
  `Γ_j`": "Hence (11.4) places every such retained row in the strict test at the chosen center";
* `hsG` (D, order of choices): the bound of the lemma at this pair of labels is at most the share
  `s_G` ("After the indicated tests, the failing fraction on this pair of labels is
  `O_σ(M₀ e^{-c₂m})`"). No field is the conclusion of Lemma 11.6. -/
structure RelGraphDataQ (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L m p : ℕ) (Ret : Set (Fin (p + 1) → ℝ))
    (sG : ℝ≥0∞) : Type 1 where
  Dsub : Submodule ℝ V
  qk : ℕ
  hqk : 0 < qk
  K₀ : Fin qk → Submodule ℝ V
  πD : V →L[ℝ] Wq
  hquot : ∀ v, ‖πD v‖ = infDist v (Dsub : Set V)
  cξ : Fin qk → V →L[ℝ] ℝ
  e : Fin qk → V
  ab : V →L[ℝ] V
  hdec : ∀ w, w - (∑ i, cξ i w • e i + ab w) ∈ Dsub
  hcD : ∀ i, ∀ v ∈ Dsub, cξ i v = 0
  hcK : ∀ i, ∀ v ∈ K₀ i, cξ i v = 0
  habD : ∀ v ∈ Dsub, ab v = 0
  habK : ∀ i, ∀ v ∈ K₀ i, ab v = 0
  he : ∀ i, ‖e i‖ ≤ 1
  Cξ : ℝ
  hc : ∀ i, ‖cξ i‖ ≤ Cξ
  hab : ‖ab‖ ≤ Cξ
  hCk : ((qk : ℝ) + 1) * Cξ ≤ Ck
  Hd : V →L[ℝ] V
  φ : V →L[ℝ] ℝ
  Q : Submodule ℝ V
  τ : ℝ
  c : ℝ
  Cz : ℝ
  hτc : 0 < τ * c
  hfail : ¬ RelGraphTest Hd φ πD Q τ c Cz
  x₀ : V
  w : Fin (p + 1) → V
  Cb : ℝ
  hCb : 0 < Cb
  /-- (G) **the section basis of the plane `D`**: the section origin and the direction frame form a
  basis of the plane `D = Dsub` with bounded inverse ("note that the section origin and the
  direction frame form a basis with bounded inverse", tex 3472–3473, for "a linear map `𝖡` on the
  plane", tex 3470; in Lemma 11.6 the maps `[𝖡_i]_{V/D}` and the rows `x` are on `D`, tex
  4838–4841).  Only vectors of `Dsub` are asked -/
  hbasis : ∀ v ∈ Dsub, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  /-- (D) **the test maps are read on `D`**: `H` and `φ = Ω(·, y)|_D` are maps on `D`
  ("with `φ = Ω(·, y)|_D`", tex 4819; `[H]_{V/D}`), extended to `V` through the
  orthogonal projection onto `D`: every vector has a vector of `D` of no larger norm with
  the same images (for the built objects: `StageGraphObjs.relObjS_vanish`) -/
  hproj : ∀ v, ∃ u ∈ Dsub, ‖u‖ ≤ ‖v‖ ∧ Hd u = Hd v ∧ φ u = φ v
  ι : Type
  alts : Finset ι
  M₀ : ℕ
  hM₀ : alts.card ≤ M₀
  z : ι → V
  hzQ : ∀ i ∈ alts, z i ∈ Q
  hz : ∀ i ∈ alts, ‖z i‖ ≤ Cz * c
  hl : ℝ
  δ : ℝ
  hhl : 0 < hl
  M : ℕ
  hM : 1 ≤ M * hl
  As : ι → Set (Fin (p + 1) → ℝ)
  hAs : ∀ i ∈ alts, MeasurableSet (As i)
  hAsc : ∀ i ∈ alts, As i ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  hRet : Ret ⊆ ⋃ i ∈ alts, As i
  pen : ι → Fin qk → (Fin (p + 1) → ℝ) → Λ
  hpen : ∀ i ∈ alts, ∀ k, ∀ t ∈ As i,
    c₂ * infDist ((Hd - φ.smulRight (z i)) (x₀ + ∑ k, t k • w k))
      ((Dsub ⊔ K₀ k : Submodule ℝ V) : Set V) ≤ ‖pen i k t‖
  htest : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, ∃ (T : ℝ → Λ →L[ℝ] Λ) (B₁ : Λ),
    (∀ v w : Λ, ‖v‖ + ‖w‖ = 1 →
      volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧
        ‖T σ' (v + σ' • w)‖ < Real.exp (Λn * (L * m) - Dl * m)} ≤ ENNReal.ofReal δ) ∧
    ∀ s ∈ Icc (-hl) hl, x + s • Pi.single 0 1 ∈ As i →
      ‖T (s / hl) (pen i k x + (s / hl) • B₁)‖ ≤ C₁ * Real.exp ((Λn + ε) * (L * m)) *
        (Real.exp (-(lam - ε) * (L * m)) + Real.exp (-(Dl + 2) * m))
  hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
    (τ * c / Cb)) + qk * (M * ENNReal.ofReal (hl * δ))) ≤ sG

variable {V Wq Λ}

/-- **Lemma 11.6 at one failing pair of labels**: the retained rows have volume at most `s_G`
(with the bound `dist(w, D) ≤ C max_i dist(w, D + ker ξ_i)` from `dist_le_mul_max_dist_ker`), once
`m ≥ m₀`. -/
theorem RelGraphDataQ.volume_le {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ}
    {Ret : Set (Fin (p + 1) → ℝ)} {sG : ℝ≥0∞}
    (D : RelGraphDataQ V Wq Λ Λn lam ε Dl C₁ c₂ Ck L m p Ret sG) (hc₂ : 0 < c₂) (hCk : 0 < Ck)
    (hC₁ : 0 ≤ C₁) (hL : Dl + 2 < L * lam) (hε : 0 ≤ ε) (hεL : 2 * ε * L < 1)
    (hm : relGraphM₀Q V Wq Λ (Λn := Λn) hc₂ hCk hC₁ hL hε hεL ≤ m) :
    volume Ret ≤ sG := by
  have hspec := Classical.choose_spec (rel_graph_label_le_on.{0, 0, 0, 0} (V := V) (Wq := Wq)
    (Λ := Λ) (Λn := Λn) hc₂ hCk hC₁ hL hε hεL)
  have hdist : ∀ v, ∃ i, infDist v (D.Dsub : Set V) ≤
      Ck * infDist v ((D.Dsub ⊔ D.K₀ i : Submodule ℝ V) : Set V) := by
    intro v
    obtain ⟨i, hi⟩ := dist_le_mul_max_dist_ker D.Dsub D.hqk D.K₀ D.cξ D.e D.ab D.hdec D.hcD
      D.hcK D.habD D.habK D.he D.hc D.hab v
    exact ⟨i, hi.trans (mul_le_mul_of_nonneg_right D.hCk infDist_nonneg)⟩
  exact (hspec m hm D.Dsub D.K₀ D.πD D.hquot hdist D.Hd D.φ D.Q D.hτc D.hfail D.x₀ D.w D.hCb
    D.hbasis D.hproj D.alts D.hM₀ D.z D.hzQ D.hz D.hhl D.M D.hM D.As D.hAs D.hAsc Ret D.hRet D.pen
    D.hpen D.htest).trans D.hsG

end Forecast
end StratumRel
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Metric Topology
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageRelV6
open StageChartsV2 StratumRel RelForecastTests MixedCase

section Labels
variable {V Wq : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq]

/-- **The data of Lemma 11.6 (graph forecast) at one pair of labels, with the test objects as
parameters** (`RelGraphDataQ` without the fields `Dsub, πD, hquot, Hd, φ, Q, τ, c, Cz, hfail`,
which are the **actual** test objects of the defined test, and without `qk, hqk`: the number of
hyperplanes `ker ξ_i` is the dimension `Qd` of `Q = K ⊖ S` of the stage, and `0 < Qd` is supplied
by the alternative `S ≠ K` in `toGraphData`). `x₀, w, Cb, hCb, hbasis` (G);
`alts, M₀, hM₀, z, hzQ, hz` (Lemma 7.6); `hl, δ, hhl, M, hM` (D); `As, hAs, hAsc, hRet` (D/E Lemma
7.6); `pen, hpen` (G, "by the distance formula at `t = 0`"); `hsG` (D, order of choices). The field
`htest` of `RelGraphDataQ` is **not** a field here: it is built in `toGraphData` in the pencil
space `Λ = ℝ^{dd - iP}`, the isometric model of `p₀ ∧ 𝓑` (`wedgeE`, `wedgeT`,
`htest_of_two_interval`), from
* `Mc, hMc` (G: "At one retained center … take a unit wedge `p₀` of `P₊ + ker ξ_i`": a frame of
  volume one), `Tc` (D: the transports `A(a_R u_s)` along the chord at the center);
* `h115` (E, **Lemma 11.5** at the retained center: the conclusion of
  `rel_two_interval_simultaneous`, or of `rel_two_interval_of_forward_growth` with `H3` from Lemma
  11.4, for the normalized pencils orthogonal to `p₀`; centers outside its exceptional set: "The
  tests themselves cost `O(e^{-c₃m})` in the unrestricted experiment");
* `B₁, hchord` (E, **(11.4)** = `rel_wedge_upper` at the other assigned rows of the chord, "with
  their own `Γ_j`", in the wedge model: "Hence (11.4) places every such retained row in the strict
  test at the chosen center"). -/
structure RelGraphDataPQ (dd iP : ℕ) (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L m p : ℕ)
    (Ret : Set (Fin (p + 1) → ℝ))
    (sG : ℝ≥0∞) (Dsub : Submodule ℝ V) (πD : V →L[ℝ] Wq) (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ)
    (Q : Submodule ℝ V) (τ c Cz : ℝ) (qk : ℕ) : Type 1 where
  K₀ : Fin qk → Submodule ℝ V
  cξ : Fin qk → V →L[ℝ] ℝ
  e : Fin qk → V
  ab : V →L[ℝ] V
  hdec : ∀ w, w - (∑ i, cξ i w • e i + ab w) ∈ Dsub
  hcD : ∀ i, ∀ v ∈ Dsub, cξ i v = 0
  hcK : ∀ i, ∀ v ∈ K₀ i, cξ i v = 0
  habD : ∀ v ∈ Dsub, ab v = 0
  habK : ∀ i, ∀ v ∈ K₀ i, ab v = 0
  he : ∀ i, ‖e i‖ ≤ 1
  Cξ : ℝ
  hc : ∀ i, ‖cξ i‖ ≤ Cξ
  hab : ‖ab‖ ≤ Cξ
  hCk : ((qk : ℝ) + 1) * Cξ ≤ Ck
  hτc : 0 < τ * c
  x₀ : V
  w : Fin (p + 1) → V
  Cb : ℝ
  hCb : 0 < Cb
  /-- (G) **the section basis of the plane `D`**: the section origin and the direction frame form a
  basis of the plane `D = Dsub` with bounded inverse ("note that the section origin and the
  direction frame form a basis with bounded inverse", tex 3472–3473, for "a linear map `𝖡` on the
  plane", tex 3470; in Lemma 11.6 the maps `[𝖡_i]_{V/D}` and the rows `x` are on `D`, tex
  4838–4841).  Only vectors of `Dsub` are asked -/
  hbasis : ∀ v ∈ Dsub, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  ι : Type
  alts : Finset ι
  M₀ : ℕ
  hM₀ : alts.card ≤ M₀
  z : ι → V
  hzQ : ∀ i ∈ alts, z i ∈ Q
  hz : ∀ i ∈ alts, ‖z i‖ ≤ Cz * c
  hl : ℝ
  δ : ℝ
  hhl : 0 < hl
  M : ℕ
  hM : 1 ≤ M * hl
  As : ι → Set (Fin (p + 1) → ℝ)
  hAs : ∀ i ∈ alts, MeasurableSet (As i)
  hAsc : ∀ i ∈ alts, As i ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  hRet : Ret ⊆ ⋃ i ∈ alts, As i
  pen : ι → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iP)
  hpen : ∀ i ∈ alts, ∀ k, ∀ t ∈ As i,
    c₂ * infDist ((Hd - φ.smulRight (z i)) (x₀ + ∑ k, t k • w k))
      ((Dsub ⊔ K₀ k : Submodule ℝ V) : Set V) ≤ ‖pen i k t‖
  Mc : ι → Fin qk → (Fin (p + 1) → ℝ) → Matrix (Fin dd) (Fin iP) ℝ
  hMc : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, gramDet (Mc i k x) = 1
  Tc : ι → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Matrix (Fin dd) (Fin dd) ℝ
  h115 : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, ∀ v w : Fin dd → ℝ,
    (Mc i k x).transpose *ᵥ v = 0 → (Mc i k x).transpose *ᵥ w = 0 →
    Real.sqrt (gramDet (snocCol (Mc i k x) v)) + Real.sqrt (gramDet (snocCol (Mc i k x) w)) = 1 →
    (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ Real.sqrt (gramDet (Tc i k x s *
      snocCol (Mc i k x) (v + s • w))) < Real.exp (Λn * (L * m) - Dl * m)}).toReal ≤ δ
  B₁ : ι → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iP)
  hchord : ∀ i (hi : i ∈ alts) k x (hx : x ∈ As i), ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ As i →
    Real.sqrt (gramDet (Tc i k x (s / hl) * snocCol (Mc i k x)
      (wedgeE (Mc i k x) (hMc i hi k x hx) (Tc i k x) (pen i k x + (s / hl) • B₁ i k x)))) ≤
      C₁ * Real.exp ((Λn + ε) * (L * m)) *
        (Real.exp (-(lam - ε) * (L * m)) + Real.exp (-(Dl + 2) * m))
  hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
    (τ * c / Cb)) + qk * (M * ENNReal.ofReal (hl * δ))) ≤ sG

/-- **`RelGraphDataQ` (Lemma 11.6) from the data at a pair of labels where the defined graph
forecast fails** (`hfail` is the failure of the defined test, `hqk` is `Q ≠ 0`, supplied by the
alternative through the stage dimension; `htest` is **built** in the wedge model from Lemma 11.5 at
the centers, `htest_of_two_interval`, and (11.4) along the chords). -/
noncomputable def RelGraphDataPQ.toGraphData {dd iP : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ}
    {Ret : Set (Fin (p + 1) → ℝ)} {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {πD : V →L[ℝ] Wq}
    {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V} {τ c Cz : ℝ} {qk : ℕ}
    (G : RelGraphDataPQ dd iP Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk)
    (hquot : ∀ v, ‖πD v‖ = infDist v (Dsub : Set V)) (hqk : 0 < qk)
    (hfail : ¬ RelGraphTest Hd φ πD Q τ c Cz)
    (hproj : ∀ v, ∃ u ∈ Dsub, ‖u‖ ≤ ‖v‖ ∧ Hd u = Hd v ∧ φ u = φ v) :
    RelGraphDataQ V Wq (En (dd - iP)) Λn lam ε Dl C₁ c₂ Ck L m p Ret sG where
  Dsub := Dsub
  qk := qk
  hqk := hqk
  K₀ := G.K₀
  πD := πD
  hquot := hquot
  cξ := G.cξ
  e := G.e
  ab := G.ab
  hdec := G.hdec
  hcD := G.hcD
  hcK := G.hcK
  habD := G.habD
  habK := G.habK
  he := G.he
  Cξ := G.Cξ
  hc := G.hc
  hab := G.hab
  hCk := G.hCk
  Hd := Hd
  φ := φ
  Q := Q
  τ := τ
  c := c
  Cz := Cz
  hτc := G.hτc
  hfail := hfail
  x₀ := G.x₀
  w := G.w
  Cb := G.Cb
  hCb := G.hCb
  hbasis := G.hbasis
  hproj := hproj
  ι := G.ι
  alts := G.alts
  M₀ := G.M₀
  hM₀ := G.hM₀
  z := G.z
  hzQ := G.hzQ
  hz := G.hz
  hl := G.hl
  δ := G.δ
  hhl := G.hhl
  M := G.M
  hM := G.hM
  As := G.As
  hAs := G.hAs
  hAsc := G.hAsc
  hRet := G.hRet
  pen := G.pen
  hpen := G.hpen
  htest i hi k x hx := ⟨wedgeT (G.Mc i k x) (G.hMc i hi k x hx) (G.Tc i k x), G.B₁ i k x,
    htest_of_two_interval (G.Mc i k x) (G.hMc i hi k x hx) (G.Tc i k x) (G.h115 i hi k x hx),
    fun s hs hmem => by rw [wedgeT_norm]; exact G.hchord i hi k x hx s hs hmem⟩
  hsG := G.hsG

end Labels
end StageRelV6
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal NNReal Topology MatrixGroups CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

namespace RationalBilliards
namespace StageRelV7
open Dynamics Moduli Thm18 StratumRel RelDirections StageRelV6

section GraphC
open StageChartsV2 StratumRel RelForecastTests MixedCase

variable {V Wq : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq]

/-- **The data of Lemma 11.6 (graph forecast) at one pair of labels, with the centers of the
retained rows matched to the good centers of Lemma 11.5.** `RelGraphDataPQ` with the fields `h115`
and `hchord` **replaced**:
* `h115` is derived (`toP`) from
  - `E : Exc115` (E, **Lemma 11.5**: the exceptional set of centers, built from Lemma 11.4 by
    `Exc115.ofStar`), at the loss `Dl`, the rate `Λn`, the scale `m` and the tolerance `δ`;
  - `ctr` (D): the center of Lemma 11.5 of each retained row ("At one retained center of a nonempty
    slice", tex 4867), `hTc` (D: the transports along the chord are those of the center), `hpar`
    (D/G: every normalized pencil orthogonal to the wedge `p₀` and the wedge itself are an
    admissible parameter at the center: "simultaneously for all these pencils and hyperplanes", tex
    4699), and
  - **`hgood` (D, the matching)**: the centers of the rows assigned to the alternatives lie outside
    the exceptional set; the rows whose centers lie in it are not retained, their mass is charged
    to the retention ("The tests themselves cost `O(e^{-c₃m})` in the unrestricted experiment", tex
    4884–4885; `measure_bad_centers_le`);
* `hchord` is derived from (11.4) (`RelForecast.rel_wedge_upper`) with the decomposition
  `w_𝓑 = e + z + 𝒫 S^{[j]} θ + u z_*` at the rows of the chord: `cd, σd, ud, zs, hdecw` (D), `hTz`
  (G: "using the identity on the kernel"), `hzs` (D: unit kernel vector), `hGd` (Lemma 5.5: "We
  need only the tangent degree `d₀ − 1` upper bound"), `hσd` ((5.x) + G:
  "`‖T_R S^{[j]}‖_J ≤ e^{-(λ_n - ε)R}`"), `hud` (D: "`|ξ_i Γ_j 𝖡_a(x+ty)| ≤ ζ`"), `hC₁` (D). All
  other fields as in `RelGraphDataPQ`. -/
structure RelGraphDataCQ (dd iP : ℕ) (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L m p : ℕ)
    (Ret : Set (Fin (p + 1) → ℝ))
    (sG : ℝ≥0∞) (Dsub : Submodule ℝ V) (πD : V →L[ℝ] Wq) (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ)
    (Q : Submodule ℝ V) (τ c Cz : ℝ) (qk : ℕ) : Type 1 where
  K₀ : Fin qk → Submodule ℝ V
  cξ : Fin qk → V →L[ℝ] ℝ
  e : Fin qk → V
  ab : V →L[ℝ] V
  hdec : ∀ w, w - (∑ i, cξ i w • e i + ab w) ∈ Dsub
  hcD : ∀ i, ∀ v ∈ Dsub, cξ i v = 0
  hcK : ∀ i, ∀ v ∈ K₀ i, cξ i v = 0
  habD : ∀ v ∈ Dsub, ab v = 0
  habK : ∀ i, ∀ v ∈ K₀ i, ab v = 0
  he : ∀ i, ‖e i‖ ≤ 1
  Cξ : ℝ
  hc : ∀ i, ‖cξ i‖ ≤ Cξ
  hab : ‖ab‖ ≤ Cξ
  hCk : ((qk : ℝ) + 1) * Cξ ≤ Ck
  hτc : 0 < τ * c
  x₀ : V
  w : Fin (p + 1) → V
  Cb : ℝ
  hCb : 0 < Cb
  /-- (G) **the section basis of the plane `D`**: the section origin and the direction frame form a
  basis of the plane `D = Dsub` with bounded inverse ("note that the section origin and the
  direction frame form a basis with bounded inverse", tex 3472–3473, for "a linear map `𝖡` on the
  plane", tex 3470; in Lemma 11.6 the maps `[𝖡_i]_{V/D}` and the rows `x` are on `D`, tex
  4838–4841).  Only vectors of `Dsub` are asked -/
  hbasis : ∀ v ∈ Dsub, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  ι : Type
  alts : Finset ι
  M₀ : ℕ
  hM₀ : alts.card ≤ M₀
  z : ι → V
  hzQ : ∀ i ∈ alts, z i ∈ Q
  hz : ∀ i ∈ alts, ‖z i‖ ≤ Cz * c
  hl : ℝ
  δ : ℝ
  hhl : 0 < hl
  M : ℕ
  hM : 1 ≤ M * hl
  As : ι → Set (Fin (p + 1) → ℝ)
  hAs : ∀ i ∈ alts, MeasurableSet (As i)
  hAsc : ∀ i ∈ alts, As i ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  hRet : Ret ⊆ ⋃ i ∈ alts, As i
  pen : ι → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iP)
  hpen : ∀ i ∈ alts, ∀ k, ∀ t ∈ As i,
    c₂ * infDist ((Hd - φ.smulRight (z i)) (x₀ + ∑ k, t k • w k))
      ((Dsub ⊔ K₀ k : Submodule ℝ V) : Set V) ≤ ‖pen i k t‖
  Mc : ι → Fin qk → (Fin (p + 1) → ℝ) → Matrix (Fin dd) (Fin iP) ℝ
  hMc : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, gramDet (Mc i k x) = 1
  Tc : ι → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Matrix (Fin dd) (Fin dd) ℝ
  /-- Lemma 11.5: the exceptional set of centers -/
  E : Exc115 Λn Dl δ L m dd iP
  /-- (D) the centers of the rows -/
  ctr : ι → Fin qk → (Fin (p + 1) → ℝ) → E.Z
  hTc : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, E.T (ctr i k x) = Tc i k x
  hpar : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, ∀ v w : Fin dd → ℝ,
    (Mc i k x).transpose *ᵥ v = 0 → (Mc i k x).transpose *ᵥ w = 0 →
    Real.sqrt (gramDet (snocCol (Mc i k x) v)) + Real.sqrt (gramDet (snocCol (Mc i k x) w)) = 1 →
    ∃ q ∈ E.S, E.Mf (ctr i k x) q = Mc i k x ∧ E.vf (ctr i k x) q = v ∧ E.wf (ctr i k x) q = w
  /-- (D) **the matching**: retained rows have good centers -/
  hgood : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, ctr i k x ∉ E.B
  B₁ : ι → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iP)
  /-- the decomposition (11.4) along the chords -/
  cd : ι → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin iP → ℝ
  σd : ι → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  ud : ι → Fin qk → (Fin (p + 1) → ℝ) → ℝ → ℝ
  zs : ι → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  hdecw : ∀ i (hi : i ∈ alts) k x (hx : x ∈ As i), ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ As i →
    wedgeE (Mc i k x) (hMc i hi k x hx) (Tc i k x) (pen i k x + (s / hl) • B₁ i k x) =
      Mc i k x *ᵥ cd i k x s + σd i k x s + ud i k x s • zs i k x s
  hTz : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, ∀ s ∈ Icc (-hl) hl, x + s • Pi.single 0 1 ∈ As i →
    Tc i k x (s / hl) *ᵥ zs i k x s = zs i k x s
  hzs : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, ∀ s ∈ Icc (-hl) hl, x + s • Pi.single 0 1 ∈ As i →
    eucl (zs i k x s) ≤ 1
  hGd : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, ∀ s ∈ Icc (-hl) hl, x + s • Pi.single 0 1 ∈ As i →
    gramDet (Tc i k x (s / hl) * Mc i k x) ≤ (C₁ * Real.exp ((Λn + ε) * (L * m))) ^ 2
  hσd : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, ∀ s ∈ Icc (-hl) hl, x + s • Pi.single 0 1 ∈ As i →
    eucl (Tc i k x (s / hl) *ᵥ σd i k x s) ≤ Real.exp (-(lam - ε) * (L * m))
  hud : ∀ i ∈ alts, ∀ k, ∀ x ∈ As i, ∀ s ∈ Icc (-hl) hl, x + s • Pi.single 0 1 ∈ As i →
    |ud i k x s| ≤ Real.exp (-(Dl + 2) * m)
  hC₁ : 0 ≤ C₁
  hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
    (τ * c / Cb)) + qk * (M * ENNReal.ofReal (hl * δ))) ≤ sG

/-- **`RelGraphDataPQ` from the matched centers**: `h115` from Lemma 11.5 at the good centers
(`Exc115.hoff`, `hgood`, `hTc`, `hpar`), `hchord` from (11.4) (`rel_wedge_upper`). -/
noncomputable def RelGraphDataCQ.toP {dd iP : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ}
    {Ret : Set (Fin (p + 1) → ℝ)} {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {πD : V →L[ℝ] Wq}
    {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V} {τ c Cz : ℝ} {qk : ℕ}
    (G : RelGraphDataCQ dd iP Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk) :
    RelGraphDataPQ dd iP Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk where
  K₀ := G.K₀
  cξ := G.cξ
  e := G.e
  ab := G.ab
  hdec := G.hdec
  hcD := G.hcD
  hcK := G.hcK
  habD := G.habD
  habK := G.habK
  he := G.he
  Cξ := G.Cξ
  hc := G.hc
  hab := G.hab
  hCk := G.hCk
  hτc := G.hτc
  x₀ := G.x₀
  w := G.w
  Cb := G.Cb
  hCb := G.hCb
  hbasis := G.hbasis
  ι := G.ι
  alts := G.alts
  M₀ := G.M₀
  hM₀ := G.hM₀
  z := G.z
  hzQ := G.hzQ
  hz := G.hz
  hl := G.hl
  δ := G.δ
  hhl := G.hhl
  M := G.M
  hM := G.hM
  As := G.As
  hAs := G.hAs
  hAsc := G.hAsc
  hRet := G.hRet
  pen := G.pen
  hpen := G.hpen
  Mc := G.Mc
  hMc := G.hMc
  Tc := G.Tc
  h115 i hi k x hx v w hv hw hn := by
    obtain ⟨q, hq, hM, hv', hw'⟩ := G.hpar i hi k x hx v w hv hw hn
    have h := G.E.hoff (G.ctr i k x) (G.hgood i hi k x hx) q hq
    rw [G.hTc i hi k x hx, hM, hv', hw'] at h
    exact h
  B₁ := G.B₁
  hchord i hi k x hx s hs hmem := by
    rw [G.hdecw i hi k x hx s hs hmem]
    exact RelDirections.rel_wedge_upper _ _ _ _ _ _ _ rfl (G.hTz i hi k x hx s hs hmem)
      (G.hzs i hi k x hx s hs hmem) (mul_nonneg G.hC₁ (Real.exp_pos _).le)
      (G.hGd i hi k x hx s hs hmem) (G.hσd i hi k x hx s hs hmem) (G.hud i hi k x hx s hs hmem)
  hsG := G.hsG

end GraphC
end StageRelV7
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageMixRelV9
open StageChartsV2 StageForecastV3

section RelLists
open StratumRel RelForecastTests MixedCase StageRelV6 StageRelV7

variable {V Wq : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq]

/-- **The data of Lemma 11.6 at a pair of labels with the list of Lemma 7.6 given by a
`CoverList`**. The fields of `RelGraphDataCQ` (same classification and quotes there) **except** the
list `ι, alts, M₀, hM₀, z, hzQ, hz, As, hAs, hAsc, hRet`: the list is the parameter `CL` (built
from the displacement model with its uniform bound `M₀`), the alternative `i` is
`z_i = ιQ (CL.ctr i).2.2`. The other fields:
* `hRc` (D): the retained rows are rows of the section cube;
* `ιQ, Cι, hιn, hιQ` (D): the placement of the `Q`-coordinates of the model in `V`, with values in
  `Q` ("pairs `(0, z_i)` with `z_i ∈ Q`", tex 4831);
* `hdspz` (G): "`‖z_i‖ = O(c)` up to `O(ζ)` for centers chosen among the actual displacements" (tex
  4840–4841), for the actual displacements of the retained rows. `hzQ` and `hz` of the alternatives
  are then **derived** (`toC`). -/
structure RelGraphDataLQ (dd iP : ℕ) (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L m p : ℕ)
    (Ret : Set (Fin (p + 1) → ℝ))
    (sG : ℝ≥0∞) (Dsub : Submodule ℝ V) (πD : V →L[ℝ] Wq) (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ)
    (Q : Submodule ℝ V) (τ c Cz : ℝ) (qk : ℕ) {kq M₀ : ℕ} {ζ : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList Ret dsp M₀ ζ) : Type 1
    where
  hRc : Ret ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  ιQ : (Fin kq → ℝ) →L[ℝ] V
  Cι : ℝ
  hιn : ∀ q, ‖ιQ q‖ ≤ Cι * ‖q‖
  hιQ : ∀ q, ιQ q ∈ Q
  hdspz : ∀ t ∈ Ret, Cι * ‖(dsp t).2.2‖ ≤ Cz * c
  K₀ : Fin qk → Submodule ℝ V
  cξ : Fin qk → V →L[ℝ] ℝ
  e : Fin qk → V
  ab : V →L[ℝ] V
  hdec : ∀ w, w - (∑ i, cξ i w • e i + ab w) ∈ Dsub
  hcD : ∀ i, ∀ v ∈ Dsub, cξ i v = 0
  hcK : ∀ i, ∀ v ∈ K₀ i, cξ i v = 0
  habD : ∀ v ∈ Dsub, ab v = 0
  habK : ∀ i, ∀ v ∈ K₀ i, ab v = 0
  he : ∀ i, ‖e i‖ ≤ 1
  Cξ : ℝ
  hc : ∀ i, ‖cξ i‖ ≤ Cξ
  hab : ‖ab‖ ≤ Cξ
  hCk : ((qk : ℝ) + 1) * Cξ ≤ Ck
  hτc : 0 < τ * c
  x₀ : V
  w : Fin (p + 1) → V
  Cb : ℝ
  hCb : 0 < Cb
  /-- (G) **the section basis of the plane `D`**: the section origin and the direction frame form a
  basis of the plane `D = Dsub` with bounded inverse ("note that the section origin and the
  direction frame form a basis with bounded inverse", tex 3472–3473, for "a linear map `𝖡` on the
  plane", tex 3470; in Lemma 11.6 the maps `[𝖡_i]_{V/D}` and the rows `x` are on `D`, tex
  4838–4841).  Only vectors of `Dsub` are asked -/
  hbasis : ∀ v ∈ Dsub, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  hl : ℝ
  δ : ℝ
  hhl : 0 < hl
  M : ℕ
  hM : 1 ≤ M * hl
  pen : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iP)
  hpen : ∀ i ∈ CL.alts, ∀ k, ∀ t ∈ CL.As i,
    c₂ * infDist ((Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) (x₀ + ∑ k, t k • w k))
      ((Dsub ⊔ K₀ k : Submodule ℝ V) : Set V) ≤ ‖pen i k t‖
  Mc : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → Matrix (Fin dd) (Fin iP) ℝ
  hMc : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, gramDet (Mc i k x) = 1
  Tc : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Matrix (Fin dd) (Fin dd) ℝ
  /-- Lemma 11.5: the exceptional set of centers -/
  E : Exc115 Λn Dl δ L m dd iP
  /-- (D) the centers of the rows -/
  ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z
  hTc : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, E.T (ctr i k x) = Tc i k x
  hpar : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ v w : Fin dd → ℝ,
    (Mc i k x).transpose *ᵥ v = 0 → (Mc i k x).transpose *ᵥ w = 0 →
    Real.sqrt (gramDet (snocCol (Mc i k x) v)) + Real.sqrt (gramDet (snocCol (Mc i k x) w)) = 1 →
    ∃ q ∈ E.S, E.Mf (ctr i k x) q = Mc i k x ∧ E.vf (ctr i k x) q = v ∧ E.wf (ctr i k x) q = w
  /-- (D) **the matching**: retained rows have good centers -/
  hgood : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ctr i k x ∉ E.B
  B₁ : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iP)
  /-- the decomposition (11.4) along the chords -/
  cd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin iP → ℝ
  σd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  ud : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → ℝ
  zs : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  hdecw : ∀ i (hi : i ∈ CL.alts) k x (hx : x ∈ CL.As i), ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    wedgeE (Mc i k x) (hMc i hi k x hx) (Tc i k x) (pen i k x + (s / hl) • B₁ i k x) =
      Mc i k x *ᵥ cd i k x s + σd i k x s + ud i k x s • zs i k x s
  hTz : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    Tc i k x (s / hl) *ᵥ zs i k x s = zs i k x s
  hzs : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    eucl (zs i k x s) ≤ 1
  hGd : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    gramDet (Tc i k x (s / hl) * Mc i k x) ≤ (C₁ * Real.exp ((Λn + ε) * (L * m))) ^ 2
  hσd : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    eucl (Tc i k x (s / hl) *ᵥ σd i k x s) ≤ Real.exp (-(lam - ε) * (L * m))
  hud : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    |ud i k x s| ≤ Real.exp (-(Dl + 2) * m)
  hC₁ : 0 ≤ C₁
  hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
    (τ * c / Cb)) + qk * (M * ENNReal.ofReal (hl * δ))) ≤ sG

/-- **`RelGraphDataCQ` from the list-free data and a cover list** (`hzQ`, `hz` derived from the
placement and the bound of the actual displacements; `M₀` is the bound of the cover list) -/
noncomputable def RelGraphDataLQ.toC {dd iP : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ}
    {Ret : Set (Fin (p + 1) → ℝ)} {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {πD : V →L[ℝ] Wq}
    {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V} {τ c Cz : ℝ} {qk : ℕ} {kq M₀ : ℕ}
    {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {CL : CoverList Ret dsp M₀ ζ}
    (G : RelGraphDataLQ dd iP Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL) :
    RelGraphDataCQ dd iP Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk :=
  { G with
    ι := ℝ × ℝ × (Fin kq → ℝ)
    alts := CL.alts
    M₀ := M₀
    hM₀ := CL.hM₀
    z := fun i => G.ιQ (CL.ctr i).2.2
    hzQ := fun i _ => G.hιQ _
    hz := fun i hi => by
      obtain ⟨t, ht, he⟩ := CL.hctr i hi
      rw [he]; exact (G.hιn _).trans (G.hdspz t ht)
    As := CL.As
    hAs := CL.hAs
    hAsc := fun i hi => (CL.hAsR i hi).trans G.hRc
    hRet := CL.hRet }

end RelLists
end StageMixRelV9
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

namespace RationalBilliards
namespace RelFlat
section Centers
open StageChartsV2 StageForecastV3 StratumRel RelForecastTests MixedCase StageRelV6 StageRelV7
  StageMixRelV9

variable {V Wq : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq]

/-- **The graph data with the parameters matched on nonvanishing pencils**. The main points:
* `hpar` (D/G) asks only the **non-vanishing** normalized pencils orthogonal to `p₀` to be
  admissible parameters of Lemma 11.5 at the centers. The parameters are matched only on the
  pencils that do not vanish: a pencil with `v + b₀ w = 0` gives a zero column, so the matching of
  all normalized pencils would be contradictory as soon as a cover list has a row;
* `hdim` (D): `dim p₀^⊥ ≥ 2`, used to approximate degenerate pencils by non-vanishing ones. `toL`
  (to `RelGraphDataLQ`, whose `E` is free) **derives** the strong matching
  (`PencilApprox.two_interval_all`, `StageRelV7.Exc115.ext`). -/
structure RelGraphDataMWQ (dd iP : ℕ) (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L m p : ℕ)
    (Ret : Set (Fin (p + 1) → ℝ))
    (sG : ℝ≥0∞) (Dsub : Submodule ℝ V) (πD : V →L[ℝ] Wq) (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ)
    (Q : Submodule ℝ V) (τ c Cz : ℝ) (qk : ℕ) {kq M₀ : ℕ} {ζ : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList Ret dsp M₀ ζ) (δ : ℝ)
    (E : Exc115 Λn Dl δ L m dd iP)
    (ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z) : Type 1
    where
  hRc : Ret ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  ιQ : (Fin kq → ℝ) →L[ℝ] V
  Cι : ℝ
  hιn : ∀ q, ‖ιQ q‖ ≤ Cι * ‖q‖
  hιQ : ∀ q, ιQ q ∈ Q
  hdspz : ∀ t ∈ Ret, Cι * ‖(dsp t).2.2‖ ≤ Cz * c
  K₀ : Fin qk → Submodule ℝ V
  cξ : Fin qk → V →L[ℝ] ℝ
  e : Fin qk → V
  ab : V →L[ℝ] V
  hdec : ∀ w, w - (∑ i, cξ i w • e i + ab w) ∈ Dsub
  hcD : ∀ i, ∀ v ∈ Dsub, cξ i v = 0
  hcK : ∀ i, ∀ v ∈ K₀ i, cξ i v = 0
  habD : ∀ v ∈ Dsub, ab v = 0
  habK : ∀ i, ∀ v ∈ K₀ i, ab v = 0
  he : ∀ i, ‖e i‖ ≤ 1
  Cξ : ℝ
  hc : ∀ i, ‖cξ i‖ ≤ Cξ
  hab : ‖ab‖ ≤ Cξ
  hCk : ((qk : ℝ) + 1) * Cξ ≤ Ck
  hτc : 0 < τ * c
  x₀ : V
  w : Fin (p + 1) → V
  Cb : ℝ
  hCb : 0 < Cb
  /-- (G) **the section basis of the plane `D`**: the section origin and the direction frame form a
  basis of the plane `D = Dsub` with bounded inverse ("note that the section origin and the
  direction frame form a basis with bounded inverse", tex 3472–3473, for "a linear map `𝖡` on the
  plane", tex 3470; in Lemma 11.6 the maps `[𝖡_i]_{V/D}` and the rows `x` are on `D`, tex
  4838–4841).  Only vectors of `Dsub` are asked -/
  hbasis : ∀ v ∈ Dsub, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  hl : ℝ
  hhl : 0 < hl
  M : ℕ
  hM : 1 ≤ M * hl
  pen : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iP)
  hpen : ∀ i ∈ CL.alts, ∀ k, ∀ t ∈ CL.As i,
    c₂ * infDist ((Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) (x₀ + ∑ k, t k • w k))
      ((Dsub ⊔ K₀ k : Submodule ℝ V) : Set V) ≤ ‖pen i k t‖
  Mc : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → Matrix (Fin dd) (Fin iP) ℝ
  hMc : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, gramDet (Mc i k x) = 1
  Tc : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Matrix (Fin dd) (Fin dd) ℝ
  hTc : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, E.T (ctr i k x) = Tc i k x
  /-- (D/G) **weak parameter matching**: every normalized pencil `v + s w` orthogonal to
  the wedge `p₀` **that never vanishes** (`v + b w ≠ 0` for all `b`) is an admissible
  parameter of Lemma 11.5 at the center ("Take affine pencils `W(s) = v + sw` with
  `v, w ∈ p₀ ∧ 𝓑`", tex 4688–4689; "simultaneously for all these pencils", tex 4699).
  The degenerate pencils are not asked: on them the wedge at the intermediate point is
  degenerate, which `Exc115InB.hW` excludes; (11.5) for them is **derived**
  (`PencilApprox.two_interval_all`). -/
  hpar : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ v w : Fin dd → ℝ,
    (Mc i k x).transpose *ᵥ v = 0 → (Mc i k x).transpose *ᵥ w = 0 →
    Real.sqrt (gramDet (snocCol (Mc i k x) v)) + Real.sqrt (gramDet (snocCol (Mc i k x) w)) = 1 →
    (∀ b : ℝ, v + b • w ≠ 0) →
    ∃ q ∈ E.S, E.Mf (ctr i k x) q = Mc i k x ∧ E.vf (ctr i k x) q = v ∧ E.wf (ctr i k x) q = w
  /-- (D) the pencil space `p₀ ∧ 𝓑` (orthogonal complement of `p₀`) has dimension at least
  two -/
  hdim : iP + 2 ≤ dd
  B₁ : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iP)
  /-- the decomposition (11.4) along the chords -/
  cd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin iP → ℝ
  σd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  ud : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → ℝ
  zs : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  hdecw : ∀ i (hi : i ∈ CL.alts) k x (hx : x ∈ CL.As i), ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    wedgeE (Mc i k x) (hMc i hi k x hx) (Tc i k x) (pen i k x + (s / hl) • B₁ i k x) =
      Mc i k x *ᵥ cd i k x s + σd i k x s + ud i k x s • zs i k x s
  hTz : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    Tc i k x (s / hl) *ᵥ zs i k x s = zs i k x s
  hzs : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    eucl (zs i k x s) ≤ 1
  hGd : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    gramDet (Tc i k x (s / hl) * Mc i k x) ≤ (C₁ * Real.exp ((Λn + ε) * (L * m))) ^ 2
  hσd : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    eucl (Tc i k x (s / hl) *ᵥ σd i k x s) ≤ Real.exp (-(lam - ε) * (L * m))
  hud : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    |ud i k x s| ≤ Real.exp (-(Dl + 2) * m)
  hC₁ : 0 ≤ C₁
  hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
    (τ * c / Cb)) + qk * (M * ENNReal.ofReal (hl * δ))) ≤ sG

/-- **`RelGraphDataLQ` from the data with the weak parameter matching**: the exceptional set of
the list-free data is `E.ext hS` (`StageRelV7.Exc115.ext`, same centers, transports, exceptional
set and bound as `E`), and its strong parameter matching `hpar` (every normalized pencil orthogonal
to `p₀`) is **proved**: a pencil is admissible at its own center by `Exc115.ext_inr_mem`, the
estimate there coming from `PencilApprox.two_interval_all` (the degenerate pencils as limits of the
non-vanishing ones, which are admissible parameters of `E` by the weak matching `G.hpar` and
satisfy (11.5) off `E.B` by `E.hoff`). -/
noncomputable def RelGraphDataMWQ.toL {dd iP : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ}
    {Ret : Set (Fin (p + 1) → ℝ)} {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {πD : V →L[ℝ] Wq}
    {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V} {τ c Cz : ℝ} {qk : ℕ} {kq M₀ : ℕ}
    {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {CL : CoverList Ret dsp M₀ ζ}
    {δ : ℝ} {E : Exc115 Λn Dl δ L m dd iP}
    {ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z}
    (G : RelGraphDataMWQ dd iP Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL δ E
      ctr) (hS : E.S.Nonempty)
    (hgood : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ctr i k x ∉ E.B) :
    RelGraphDataLQ dd iP Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL :=
  { G with
    δ := δ
    E := E.ext hS
    ctr := ctr
    hTc := G.hTc
    hgood := hgood
    hpar := fun i hi k x hx v w hv hw hn => by
      refine ⟨Sum.inr (ctr i k x, G.Mc i k x, v, w),
        E.ext_inr_mem hS _ _ _ _ fun hz => ?_, E.ext_frames hS _ _ _ _⟩
      refine PencilApprox.two_interval_all (G.hMc i hi k x hx) G.hdim (E.T (ctr i k x))
        (fun v' w' hv' hw' hn' hnd => ?_) v w hv hw hn
      obtain ⟨q, hq, hMq, hvq, hwq⟩ := G.hpar i hi k x hx v' w' hv' hw' hn' hnd
      have h := E.hoff (ctr i k x) hz q hq
      rw [hMq, hvq, hwq] at h
      exact h }

end Centers
end RelFlat
end RationalBilliards

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

namespace RationalBilliards
namespace RelCocyclePin
section GraphU
open StageChartsV2 StageForecastV3 StratumRel RelForecastTests MixedCase StageRelV6 StageRelV7
  StageMixRelV9 RelFlat

variable {V Wq : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq]

/-- **The graph data with the cocycle, with the parameters matched on nonvanishing pencils**.
`hpar` (D/G: only the non-vanishing normalized pencils orthogonal to `p₀`, see
`RelFlat.RelGraphDataMWQ`); `hdim` (D: `dim p₀^⊥ ≥ 2`). `toM` rebuilds `RelGraphDataMWQ` (`hGd`,
`hσd` are derived). -/
structure RelGraphDataUWQ (dd iP : ℕ) (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L m p : ℕ)
    (Ret : Set (Fin (p + 1) → ℝ))
    (sG : ℝ≥0∞) (Dsub : Submodule ℝ V) (πD : V →L[ℝ] Wq) (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ)
    (Q : Submodule ℝ V) (τ c Cz : ℝ) (qk : ℕ) {kq M₀ : ℕ} {ζ : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList Ret dsp M₀ ζ) (δ : ℝ)
    (E : Exc115 Λn Dl δ L m dd iP)
    (ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z)
    (act : SL(2, ℝ) → E.Z → E.Z) (Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ) {qS : ℕ}
    (Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ) (Cθ : ℝ) : Type 1
    where
  hRc : Ret ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  ιQ : (Fin kq → ℝ) →L[ℝ] V
  Cι : ℝ
  hιn : ∀ q, ‖ιQ q‖ ≤ Cι * ‖q‖
  hιQ : ∀ q, ιQ q ∈ Q
  hdspz : ∀ t ∈ Ret, Cι * ‖(dsp t).2.2‖ ≤ Cz * c
  K₀ : Fin qk → Submodule ℝ V
  cξ : Fin qk → V →L[ℝ] ℝ
  e : Fin qk → V
  ab : V →L[ℝ] V
  hdec : ∀ w, w - (∑ i, cξ i w • e i + ab w) ∈ Dsub
  hcD : ∀ i, ∀ v ∈ Dsub, cξ i v = 0
  hcK : ∀ i, ∀ v ∈ K₀ i, cξ i v = 0
  habD : ∀ v ∈ Dsub, ab v = 0
  habK : ∀ i, ∀ v ∈ K₀ i, ab v = 0
  he : ∀ i, ‖e i‖ ≤ 1
  Cξ : ℝ
  hc : ∀ i, ‖cξ i‖ ≤ Cξ
  hab : ‖ab‖ ≤ Cξ
  hCk : ((qk : ℝ) + 1) * Cξ ≤ Ck
  hτc : 0 < τ * c
  x₀ : V
  w : Fin (p + 1) → V
  Cb : ℝ
  hCb : 0 < Cb
  /-- (G) **the section basis of the plane `D`**: the section origin and the direction frame form a
  basis of the plane `D = Dsub` with bounded inverse ("note that the section origin and the
  direction frame form a basis with bounded inverse", tex 3472–3473, for "a linear map `𝖡` on the
  plane", tex 3470; in Lemma 11.6 the maps `[𝖡_i]_{V/D}` and the rows `x` are on `D`, tex
  4838–4841).  Only vectors of `Dsub` are asked -/
  hbasis : ∀ v ∈ Dsub, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  hl : ℝ
  hhl : 0 < hl
  M : ℕ
  hM : 1 ≤ M * hl
  pen : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iP)
  hpen : ∀ i ∈ CL.alts, ∀ k, ∀ t ∈ CL.As i,
    c₂ * infDist ((Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) (x₀ + ∑ k, t k • w k))
      ((Dsub ⊔ K₀ k : Submodule ℝ V) : Set V) ≤ ‖pen i k t‖
  Mc : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → Matrix (Fin dd) (Fin iP) ℝ
  hMc : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, gramDet (Mc i k x) = 1
  Tc : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Matrix (Fin dd) (Fin dd) ℝ
  hTc : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, E.T (ctr i k x) = Tc i k x
  /-- (D/G) **weak parameter matching**: every normalized pencil `v + s w` orthogonal to
  the wedge `p₀` **that never vanishes** (`v + b w ≠ 0` for all `b`) is an admissible
  parameter of Lemma 11.5 at the center ("Take affine pencils `W(s) = v + sw` with
  `v, w ∈ p₀ ∧ 𝓑`", tex 4688–4689; "simultaneously for all these pencils", tex 4699).
  The degenerate pencils are not asked: on them the wedge at the intermediate point is
  degenerate, which `Exc115InB.hW` excludes; (11.5) for them is **derived**
  (`PencilApprox.two_interval_all`). -/
  hpar : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ v w : Fin dd → ℝ,
    (Mc i k x).transpose *ᵥ v = 0 → (Mc i k x).transpose *ᵥ w = 0 →
    Real.sqrt (gramDet (snocCol (Mc i k x) v)) + Real.sqrt (gramDet (snocCol (Mc i k x) w)) = 1 →
    (∀ b : ℝ, v + b • w ≠ 0) →
    ∃ q ∈ E.S, E.Mf (ctr i k x) q = Mc i k x ∧ E.vf (ctr i k x) q = v ∧ E.wf (ctr i k x) q = w
  /-- (D) the pencil space `p₀ ∧ 𝓑` (orthogonal complement of `p₀`) has dimension at least
  two -/
  hdim : iP + 2 ≤ dd
  B₁ : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iP)
  /-- the decomposition (11.4) along the chords -/
  cd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin iP → ℝ
  σd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  ud : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → ℝ
  zs : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  hdecw : ∀ i (hi : i ∈ CL.alts) k x (hx : x ∈ CL.As i), ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    wedgeE (Mc i k x) (hMc i hi k x hx) (Tc i k x) (pen i k x + (s / hl) • B₁ i k x) =
      Mc i k x *ᵥ cd i k x s + σd i k x s + ud i k x s • zs i k x s
  hTz : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    Tc i k x (s / hl) *ᵥ zs i k x s = zs i k x s
  hzs : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    eucl (zs i k x s) ≤ 1
  /-- (G) the chord is a horocycle arc read at the center (tex 4866–4867) -/
  hctrU : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    ctr i k (x + s • Pi.single 0 1) = act (SL2.uSL (s / hl)) (ctr i k x)
  /-- (D) the coefficients of the `𝒫 S^{[j]}` component (tex 4766–4773) -/
  θd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin qS → ℝ
  /-- (D) "`‖θ‖ ≪ 1`" (tex 4769) -/
  hθd : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    eucl (θd i k x s) ≤ Cθ
  /-- (D/G) the `𝒫 S^{[j]}` component carried to the row's own point by the start shear is
  `Sc θ` there ("with their own `Γ_j`", tex 4872–4873) -/
  hσpin : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    Tr (SL2.uSL (s / hl)) (ctr i k x) *ᵥ σd i k x s =
      Sc (ctr i k (x + s • Pi.single 0 1)) *ᵥ θd i k x s
  hud : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    |ud i k x s| ≤ Real.exp (-(Dl + 2) * m)
  hC₁ : 0 ≤ C₁
  hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
    (τ * c / Cb)) + qk * (M * ENNReal.ofReal (hl * δ))) ≤ sG

/-- the transport at the center along the chord factors through the row's own center (`hET`, the
cocycle law `hTr` and the chord pin `hctrU`) -/
lemma RelGraphDataUWQ.Tc_eq {dd iP : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ}
    {Ret : Set (Fin (p + 1) → ℝ)} {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {πD : V →L[ℝ] Wq}
    {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V} {τ c Cz : ℝ} {qk : ℕ} {kq M₀ : ℕ}
    {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {CL : CoverList Ret dsp M₀ ζ}
    {δ : ℝ} {E : Exc115 Λn Dl δ L m dd iP}
    {ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z}
    {act : SL(2, ℝ) → E.Z → E.Z} {Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ} {qS : ℕ}
    {Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ} {Cθ : ℝ}
    (G : RelGraphDataUWQ dd iP Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL δ E
      ctr act Tr Sc Cθ) {R : ℝ}
    (hTr : ∀ g h z, Tr (g * h) z = Tr g (act h z) * Tr h z)
    (hET : ∀ z s, E.T z s = Tr (SL2.aSL R * SL2.uSL s) z)
    {i : ℝ × ℝ × (Fin kq → ℝ)} (hi : i ∈ CL.alts) (k : Fin qk) {x : Fin (p + 1) → ℝ}
    (hx : x ∈ CL.As i) {s : ℝ} (hs : s ∈ Icc (-G.hl) G.hl)
    (hmem : x + s • Pi.single 0 1 ∈ CL.As i) :
    G.Tc i k x (s / G.hl) =
      Tr (SL2.aSL R) (ctr i k (x + s • Pi.single 0 1)) * Tr (SL2.uSL (s / G.hl)) (ctr i k x) := by
  rw [← G.hTc i hi k x hx, hET, hTr, G.hctrU i hi k x hx s hs hmem]

/-- **`hGd` and `hσd` of `RelGraphDataMWQ` derived**: if the centers of the rows of the cover
list avoid a set `Bad` containing the three exceptional sets defined from the pinned cocycle
(`badA`: degree `iP` norm of `Tr(a_R)` above `thrA`, Lemma 5.5; `badU`: start shear above `thrU`,
Lemma 5.2; `badS`: `Tr(a_R) 𝒫 S^{[j]}` not contracted, Lemma 5.8) and
`thrA · thrU ≤ C₁ e^{(Λ_n + ε) L m}`, then the field data `RelGraphDataUWQ` give `RelGraphDataMWQ`.
Proof (tex 4730–4760, 4866–4876): at a row `x + s e₀` of the chord,
`Tc(s/hl) = Tr(a_R, z') Tr(u_{s/hl}, z)` with `z'` the row's own center (`Tc_eq`); the row is
retained, so `z' ∉ badA ∪ badS`, and `z ∉ badU`; Cauchy–Binet (`gramDet_mul_mul_le`) gives `hGd`,
and `hσpin` gives `Tc(s/hl) σd = Tr(a_R, z') Sc(z') θ`, which gives `hσd`. -/
noncomputable def RelGraphDataUWQ.toM {dd iP : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ}
    {Ret : Set (Fin (p + 1) → ℝ)} {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {πD : V →L[ℝ] Wq}
    {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V} {τ c Cz : ℝ} {qk : ℕ} {kq M₀ : ℕ}
    {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {CL : CoverList Ret dsp M₀ ζ}
    {δ : ℝ} {E : Exc115 Λn Dl δ L m dd iP}
    {ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z}
    {act : SL(2, ℝ) → E.Z → E.Z} {Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ} {qS : ℕ}
    {Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ} {Cθ : ℝ}
    (G : RelGraphDataUWQ dd iP Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL δ E
      ctr act Tr Sc Cθ) {thrA thrU : ℝ} (hA0 : 0 ≤ thrA) (hU0 : 0 ≤ thrU)
    (hthr : thrA * thrU ≤ C₁ * Real.exp ((Λn + ε) * (L * m)))
    (hTr : ∀ g h z, Tr (g * h) z = Tr g (act h z) * Tr h z)
    (hET : ∀ z s, E.T z s = Tr (SL2.aSL ((L : ℝ) * m) * SL2.uSL s) z) (Bad : Set E.Z)
    (hBad : badA Tr iP ((L : ℝ) * m) thrA ∪ badU Tr iP thrU ∪
      badS Tr Sc Cθ ((L : ℝ) * m) (Real.exp (-(lam - ε) * (L * m))) ⊆ Bad)
    (hgood : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ctr i k x ∉ Bad) :
    RelGraphDataMWQ dd iP Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL δ E ctr :=
  { G with
    hGd := fun i hi k x hx s hs hmem => by
      rw [G.Tc_eq hTr hET hi k hx hs hmem]
      have hz' := hgood i hi k _ hmem
      have hz := hgood i hi k x hx
      have hA : Real.sqrt (extNormSq iP (Tr (SL2.aSL ((L : ℝ) * m))
          (ctr i k (x + s • Pi.single 0 1)))) ≤ thrA :=
        not_lt.1 fun h => hz' (hBad (Or.inl (Or.inl h)))
      have hU : Real.sqrt (extNormSq iP (Tr (SL2.uSL (s / G.hl)) (ctr i k x))) ≤ thrU :=
        not_lt.1 fun h => hz (hBad (Or.inl (Or.inr ⟨_, div_mem_Icc G.hhl hs, h⟩)))
      refine (gramDet_mul_mul_le _ _ _ (G.hMc i hi k x hx) hA hU).trans ?_
      exact pow_le_pow_left₀ (mul_nonneg hA0 hU0) hthr 2
    hσd := fun i hi k x hx s hs hmem => by
      rw [G.Tc_eq hTr hET hi k hx hs hmem, ← Matrix.mulVec_mulVec,
        G.hσpin i hi k x hx s hs hmem]
      exact not_lt.1 fun h => hgood i hi k _ hmem
        (hBad (Or.inr ⟨_, G.hθd i hi k x hx s hs hmem, h⟩)) }

end GraphU
end RelCocyclePin
end RationalBilliards

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open Matrix MeasureTheory
open scoped MatrixGroups

namespace RationalBilliards
namespace RelPins
section GraphP
open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported
open StageChartsV2 StageForecastV3 StratumRel RelForecastTests MixedCase StageRelV6 StageRelV7
  StageMixRelV9 RelFlat RelCocyclePin CocyclePinS

variable {V Wq : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq]

/-- **The graph data of Lemma 11.6 with the wedge pinned**: all fields of `RelGraphDataUWQ` (same
classification and quotes there) except the free frame `Mc, hMc` and the field `hdim`. In their
place the frame of `P₊ + K₀` is a field `P0` of `𝓑` (with `d₀ - 1` columns, unit, between `Ê_n` and
`Ê_n + K` at the center), and the frame of the tests is **constructed**:
`Mc = augM eV p₀ = [x, y, p₀]`, `iP = iPpin nB r = d₀ + 1`. Consequences, proved below: `hMc`
(`gramDet_augM`), `hdim` (`hdim_pin`, from `2 ≤ nB`), the pencils of `hpar` and the wedge model
`wedgeE` lie in `𝓑`, the Gram quantities of the tests under the pinned transport `M ⊕ 1₂` are those
of `𝓑` (`gramDet_blk_snoc`), so `hW` holds on the non-vanishing pencils (`gramDet_blk_snoc_pos`)
and `hlinkJ` follows from `hlinkJ_of_read` (`hlinkJ_augM`). `toUW` rebuilds `RelGraphDataUWQ`. -/
structure RelGraphDataUPQ (dd nB r : ℕ) {nP : ℕ} (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L m p : ℕ)
    (Ret : Set (Fin (p + 1) → ℝ))
    (sG : ℝ≥0∞) (Dsub : Submodule ℝ V) (πD : V →L[ℝ] Wq) (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ)
    (Q : Submodule ℝ V) (τ c Cz : ℝ) (qk : ℕ) {kq M₀ : ℕ} {ζ : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList Ret dsp M₀ ζ) (δ : ℝ)
    (E : Exc115 Λn Dl δ L m dd (iPpin nB r))
    (ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z)
    (act : SL(2, ℝ) → E.Z → E.Z) (Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ) {qS : ℕ}
    (Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ) (Cθ : ℝ)
    (eV : Fin dd ≃ Fin (nB + r + 2)) (Eh : E.Z → Matrix (Fin (nB + r)) (Fin nP) ℝ)
    (Kv : Submodule ℝ V) : Type 1
    where
  hRc : Ret ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  ιQ : (Fin kq → ℝ) →L[ℝ] V
  Cι : ℝ
  hιn : ∀ q, ‖ιQ q‖ ≤ Cι * ‖q‖
  hιQ : ∀ q, ιQ q ∈ Q
  hdspz : ∀ t ∈ Ret, Cι * ‖(dsp t).2.2‖ ≤ Cz * c
  K₀ : Fin qk → Submodule ℝ V
  cξ : Fin qk → V →L[ℝ] ℝ
  e : Fin qk → V
  ab : V →L[ℝ] V
  hdec : ∀ w, w - (∑ i, cξ i w • e i + ab w) ∈ Dsub
  hcD : ∀ i, ∀ v ∈ Dsub, cξ i v = 0
  hcK : ∀ i, ∀ v ∈ K₀ i, cξ i v = 0
  habD : ∀ v ∈ Dsub, ab v = 0
  habK : ∀ i, ∀ v ∈ K₀ i, ab v = 0
  he : ∀ i, ‖e i‖ ≤ 1
  Cξ : ℝ
  hc : ∀ i, ‖cξ i‖ ≤ Cξ
  hab : ‖ab‖ ≤ Cξ
  hCk : ((qk : ℝ) + 1) * Cξ ≤ Ck
  hτc : 0 < τ * c
  x₀ : V
  w : Fin (p + 1) → V
  Cb : ℝ
  hCb : 0 < Cb
  /-- (G) **the section basis of the plane `D`**: the section origin and the direction frame form a
  basis of the plane `D = Dsub` with bounded inverse ("note that the section origin and the
  direction frame form a basis with bounded inverse", tex 3472–3473, for "a linear map `𝖡` on the
  plane", tex 3470; in Lemma 11.6 the maps `[𝖡_i]_{V/D}` and the rows `x` are on `D`, tex
  4838–4841).  Only vectors of `Dsub` are asked -/
  hbasis : ∀ v ∈ Dsub, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  hl : ℝ
  hhl : 0 < hl
  M : ℕ
  hM : 1 ≤ M * hl
  pen : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iPpin nB r)
  hpen : ∀ i ∈ CL.alts, ∀ k, ∀ t ∈ CL.As i,
    c₂ * infDist ((Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) (x₀ + ∑ k, t k • w k))
      ((Dsub ⊔ K₀ k : Submodule ℝ V) : Set V) ≤ ‖pen i k t‖
  /-- (D/G) **the wedge `p₀`** at the row's center, as a frame of `𝓑 = π⁻¹B` in the coordinates of
  the relative cocycle at the center ("At one retained center of a nonempty slice take a unit
  wedge `p₀` of `P₊ + ker ξ_i`", tex 4867–4868); it has `d₀ - 1 = n + r - 1` columns
  ("`P₊ = Ê_n`", "`K₀` … hyperplanes of `K`", tex 4694–4695).  The frame of the tests is
  **constructed** from it: `Mc = [x, y, p₀] = augM eV p₀` (the two tautological coordinates of
  the adapted frame `eV` adjoined), so the degree is `d₀ + 1` -/
  P0 : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → Matrix (Fin (nB + r)) (Fin (qP nB r)) ℝ
  /-- (D) "a **unit** wedge `p₀`" (tex 4868) -/
  hP0 : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, gramDet (P0 i k x) = 1
  /-- (D) `p₀` contains `P₊ = Ê_n` at the center ("At an earlier center put `P₊ = Ê_n`", tex
  4694; `Eh z` is the lifted frame of `E_n` at the base point of `z`), when `K ≠ 0` -/
  hP0E : 1 ≤ r → ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, colSpan (Eh (ctr i k x)) ≤ colSpan (P0 i k x)
  /-- (D) `p₀` lies in `P₊ + K` ("a volume wedge `p₀` of `P₊ + K₀`", `K₀ ⊂ K`, tex 4694–4695),
  when `K ≠ 0` -/
  hP0K : 1 ≤ r → ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i,
    colSpan (P0 i k x) ≤ colSpan (Eh (ctr i k x)) ⊔ Kspace nB r
  /-- (G) **the chart at the center**: the flat chart identifies the coordinates of `𝓑` at the
  center (in which `p₀` and the relative cocycle are written) with the section coordinates of
  `V` ("The wedge `p₀` is the same in flat coordinates and is bounded in the chart along the
  interval", tex 4875–4876); it is injective and carries `K` onto the relative directions `Kv`
  of `V` ("The kernel `K` is fixed in the labelled frames", tex 782) -/
  χ : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → (Fin (nB + r) → ℝ) →ₗ[ℝ] V
  hχ : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, Function.Injective (χ i k x) ∧
    (Kspace nB r).map (χ i k x) = Kv
  /-- (D) **the `K`-part of `p₀` is the hyperplane `ker ξ_k` of the row's graph data**: "take a
  unit wedge `p₀` of `P₊ + ker ξ_i`" (tex 4868), "Here the kernel is in `K`" (tex 4861),
  with `ker ξ_k = (D + K₀ k) ∩ K` (`ξ_k` extended by zero on `S = D ∩ K`, tex 4851–4852), read
  through the chart at the center; asked when `K ≠ 0` (`RelQ.relStab_eq_K_of_r_eq_zero`) -/
  hP0ξ : 1 ≤ r → ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i,
    (colSpan (P0 i k x) ⊓ Kspace nB r).map (χ i k x) = (Dsub ⊔ K₀ k) ⊓ Kv
  Tc : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Matrix (Fin dd) (Fin dd) ℝ
  hTc : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, E.T (ctr i k x) = Tc i k x
  /-- (D/G) **weak parameter matching**: every normalized pencil `v + s w` orthogonal to
  the wedge `[x, y, p₀]` **that never vanishes**
  (equivalently, by `RelPins.perp_augM_iff`, every such pencil of `p₀ ∧ 𝓑`)
  (`v + b w ≠ 0` for all `b`) is an admissible
  parameter of Lemma 11.5 at the center ("Take affine pencils `W(s) = v + sw` with
  `v, w ∈ p₀ ∧ 𝓑`", tex 4688–4689; "simultaneously for all these pencils", tex 4699).
  The degenerate pencils are not asked: on them the wedge at the intermediate point is
  degenerate, which `Exc115InB.hW` excludes; (11.5) for them is **derived**
  (`PencilApprox.two_interval_all`). -/
  hpar : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ v w : Fin dd → ℝ,
    (augM eV (P0 i k x)).transpose *ᵥ v = 0 → (augM eV (P0 i k x)).transpose *ᵥ w = 0 →
    Real.sqrt (gramDet (snocCol (augM eV (P0 i k x)) v)) +
      Real.sqrt (gramDet (snocCol (augM eV (P0 i k x)) w)) = 1 →
    (∀ b : ℝ, v + b • w ≠ 0) →
    ∃ q ∈ E.S, E.Mf (ctr i k x) q = augM eV (P0 i k x) ∧ E.vf (ctr i k x) q = v ∧
      E.wf (ctr i k x) q = w
  B₁ : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iPpin nB r)
  /-- the decomposition (11.4) along the chords -/
  cd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin (iPpin nB r) → ℝ
  σd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  ud : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → ℝ
  zs : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  hdecw : ∀ i (hi : i ∈ CL.alts) k x (hx : x ∈ CL.As i), ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    wedgeE (augM eV (P0 i k x)) ((gramDet_augM eV _).trans (hP0 i hi k x hx)) (Tc i k x)
        (pen i k x + (s / hl) • B₁ i k x) =
      augM eV (P0 i k x) *ᵥ cd i k x s + σd i k x s + ud i k x s • zs i k x s
  hTz : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    Tc i k x (s / hl) *ᵥ zs i k x s = zs i k x s
  hzs : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    eucl (zs i k x s) ≤ 1
  /-- (G) the chord is a horocycle arc read at the center (tex 4866–4867) -/
  hctrU : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    ctr i k (x + s • Pi.single 0 1) = act (SL2.uSL (s / hl)) (ctr i k x)
  /-- (D) the coefficients of the `𝒫 S^{[j]}` component (tex 4766–4773) -/
  θd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin qS → ℝ
  /-- (D) "`‖θ‖ ≪ 1`" (tex 4769) -/
  hθd : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    eucl (θd i k x s) ≤ Cθ
  /-- (D/G) the `𝒫 S^{[j]}` component carried to the row's own point by the start shear is
  `Sc θ` there ("with their own `Γ_j`", tex 4872–4873) -/
  hσpin : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    Tr (SL2.uSL (s / hl)) (ctr i k x) *ᵥ σd i k x s =
      Sc (ctr i k (x + s • Pi.single 0 1)) *ᵥ θd i k x s
  hud : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    |ud i k x s| ≤ Real.exp (-(Dl + 2) * m)
  hC₁ : 0 ≤ C₁
  hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
    (τ * c / Cb)) + qk * (M * ENNReal.ofReal (hl * δ))) ≤ sG

/-- the frame `[x, y, p₀]` of the tests at a row -/
def RelGraphDataUPQ.Mc {dd nB r nP : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ}
    {Ret : Set (Fin (p + 1) → ℝ)} {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {πD : V →L[ℝ] Wq}
    {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V} {τ c Cz : ℝ} {qk : ℕ} {kq M₀ : ℕ}
    {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {CL : CoverList Ret dsp M₀ ζ}
    {δ : ℝ} {E : Exc115 Λn Dl δ L m dd (iPpin nB r)}
    {ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z}
    {act : SL(2, ℝ) → E.Z → E.Z} {Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ} {qS : ℕ}
    {Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ} {Cθ : ℝ} {eV : Fin dd ≃ Fin (nB + r + 2)}
    {Eh : E.Z → Matrix (Fin (nB + r)) (Fin nP) ℝ} {Kv : Submodule ℝ V}
    (G : RelGraphDataUPQ dd nB r Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL δ E
      ctr act Tr Sc Cθ eV Eh Kv) (i : ℝ × ℝ × (Fin kq → ℝ)) (k : Fin qk) (x : Fin (p + 1) → ℝ) :
    Matrix (Fin dd) (Fin (iPpin nB r)) ℝ :=
  augM eV (G.P0 i k x)

/-- **`RelGraphDataUWQ` from the pinned data**: `Mc := [x, y, p₀]`, `hMc` from `gramDet_augM`,
`hdim` from `2 ≤ nB` (`hdim_pin`); every other field is copied. -/
noncomputable def RelGraphDataUPQ.toUW {dd nB r nP : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ}
    {Ret : Set (Fin (p + 1) → ℝ)} {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {πD : V →L[ℝ] Wq}
    {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V} {τ c Cz : ℝ} {qk : ℕ} {kq M₀ : ℕ}
    {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {CL : CoverList Ret dsp M₀ ζ}
    {δ : ℝ} {E : Exc115 Λn Dl δ L m dd (iPpin nB r)}
    {ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z}
    {act : SL(2, ℝ) → E.Z → E.Z} {Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ} {qS : ℕ}
    {Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ} {Cθ : ℝ} {eV : Fin dd ≃ Fin (nB + r + 2)}
    {Eh : E.Z → Matrix (Fin (nB + r)) (Fin nP) ℝ} {Kv : Submodule ℝ V}
    (G : RelGraphDataUPQ dd nB r Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL δ E
      ctr act Tr Sc Cθ eV Eh Kv) (hnB : 2 ≤ nB) :
    RelGraphDataUWQ dd (iPpin nB r) Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL δ
      E ctr act Tr Sc Cθ :=
  { G with
    Mc := G.Mc
    hMc := fun i hi k x hx => (gramDet_augM eV _).trans (G.hP0 i hi k x hx)
    hdim := hdim_pin eV hnB }

end GraphP
end RelPins
end RationalBilliards

open Matrix MeasureTheory
open scoped MatrixGroups

open Matrix MeasureTheory
open scoped MatrixGroups

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Topology
open scoped ENNReal

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups
