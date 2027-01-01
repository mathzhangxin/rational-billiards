/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Lyapunov.TopExponent

/-!
# The Kontsevich–Zorich cocycle in period charts and in the marked cover

`exists_cocycleMatrix`: in period charts at `x` and at `a_t x` the action `y ↦ a_t y` near `x` is
`M ⊗ a_t` for one matrix `M` (tex 760–763, 786), by continuation along the orbit.
`Cover.eventually_lift`: near a point where `M` has one branch every point of `M` has a lift near
the given lift (tex 1008–1012, 2184–2185). Hence the charts and the cover give comparable matrices,
and the same top exponent.
-/

open MeasureTheory Set Filter Matrix Topology
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat7

open Dynamics Moduli Ruelle79

section Flow

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X]

omit [ChartedSpace (PeriodSpace d) X] in
/-- A continuous flow which is linear in a chart for small times at each point is linear for small
times uniformly near a point. -/
theorem flow_linear_near (φ : ℝ → X → X) (L : ℝ → PeriodSpace d →ₗ[ℝ] PeriodSpace d)
    (hφc : Continuous fun q : ℝ × X => φ q.1 q.2) (hφ0 : ∀ y, φ 0 y = y)
    (hφadd : ∀ s t y, φ (s + t) y = φ s (φ t y)) (hL0 : ∀ z, L 0 z = z)
    (hLadd : ∀ s t z, L (s + t) z = L s (L t z)) (e : OpenPartialHomeomorph X (PeriodSpace d))
    (hloc : ∀ y ∈ e.source, ∀ᶠ s in 𝓝 (0 : ℝ), e (φ s y) = L s (e y)) {z : X}
    (hz : z ∈ e.source) :
    ∃ δ > 0, ∀ᶠ y in 𝓝 z, ∀ s : ℝ, |s| < δ → φ s y ∈ e.source ∧ e (φ s y) = L s (e y) := by
  have h1 : ∀ᶠ q : ℝ × X in 𝓝 ((0 : ℝ), z), φ q.1 q.2 ∈ e.source :=
    (hφc.tendsto (0, z)).eventually (e.open_source.mem_nhds (by simpa only [hφ0] using hz))
  rw [nhds_prod_eq] at h1
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hP
  refine ⟨δ, hδ, hQ.mono fun y hy => ?_⟩
  have hsrc : ∀ s : ℝ, |s| < δ → φ s y ∈ e.source := fun s hs =>
    hPQ (hball (by rwa [Real.dist_eq, sub_zero])) hy
  refine fun s hs => ⟨hsrc s hs, ?_⟩
  let I : Set ℝ := Ioo (-δ) δ
  have hI : ∀ s : I, |(s : ℝ)| < δ := fun s => abs_lt.2 s.2
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  let F : I → PeriodSpace d := fun s => L (-(s : ℝ)) (e (φ s y))
  have hF : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_eventually_eq F).2 fun s₀ => ?_
    have h2 := hloc _ (hsrc s₀ (hI s₀))
    have h3 : Tendsto (fun s : I => (s : ℝ) - s₀) (𝓝 s₀) (𝓝 0) := by
      have : Continuous fun s : I => (s : ℝ) - s₀ := by fun_prop
      simpa using this.tendsto s₀
    filter_upwards [h3.eventually h2] with s h4
    rw [← hφadd, sub_add_cancel] at h4
    simp only [F]
    rw [h4, ← hLadd]
    congr 1
    ring_nf
  have h5 := hF.apply_eq_of_preconnectedSpace ⟨s, abs_lt.1 hs⟩ ⟨0, by simp [I, hδ]⟩
  simp only [F, hφ0, neg_zero, hL0] at h5
  rw [← h5, ← hLadd, add_neg_cancel, hL0]

end Flow

section Cocycle

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

lemma prodMat_mul_apply (B C : SL(2, ℝ)) (z : PeriodSpace d) :
    prodMatTwoRealAct (Fin d → ℝ) (B * C).val z =
      prodMatTwoRealAct (Fin d → ℝ) B.val (prodMatTwoRealAct (Fin d → ℝ) C.val z) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, prodMatTwoRealAct_mul]; rfl

lemma prodMat_mulVec (B : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) :
    (M *ᵥ (prodMatTwoRealAct (Fin d → ℝ) B (u, v)).1, M *ᵥ (prodMatTwoRealAct (Fin d → ℝ) B
      (u, v)).2) = prodMatTwoRealAct (Fin d → ℝ) B (M *ᵥ u, M *ᵥ v) := by
  simp [Matrix.mulVec_add, Matrix.mulVec_smul]

/-- near a point, the action of `a_s` for small `s` is linear in a period chart -/
theorem aSL_linear_near (hP : IsIntegralPeriodManifold d X A)
    {e : OpenPartialHomeomorph X (PeriodSpace d)} (he : e ∈ atlas (PeriodSpace d) X) {z : X}
    (hz : z ∈ e.source) :
    ∃ δ > 0, ∀ᶠ y in 𝓝 z, ∀ s : ℝ, |s| < δ → SL2.aSL s • y ∈ e.source ∧
      e (SL2.aSL s • y) = prodMatTwoRealAct (Fin d → ℝ) (SL2.aSL s).val (e y) := by
  have hc : ContinuousSMul SL(2, ℝ) X := hP.continuousSMul_sl2
  have ha : Continuous SL2.aSL := SL2.continuous_aSL
  refine flow_linear_near (fun s y => SL2.aSL s • y)
    (fun s => prodMatTwoRealAct (Fin d → ℝ) (SL2.aSL s).val)
    ((ha.comp continuous_fst).smul continuous_snd) (fun y => ?_) (fun s t y => ?_) (fun z => ?_)
    (fun s t z => ?_) e (fun y hy => ?_) hz
  · simp only [SL2.aSL_zero, one_smul]
  · simp only [smul_smul, SL2.aSL_mul]
  · simp only [SL2.aSL_zero, Matrix.SpecialLinearGroup.coe_one, prodMatTwoRealAct_one,
      LinearMap.id_apply]
  · simp only [← prodMat_mul_apply, SL2.aSL_mul]
  · have h := hP.local_sl2_linear e he y hy
    have h0 : Tendsto SL2.aSL (𝓝 0) (𝓝 1) := by
      have := ha.tendsto 0; rwa [SL2.aSL_zero] at this
    exact (h0.eventually h).mono fun s hs => hs.2

open KZ in
/-- a cocycle matrix in one chart at the end point gives one in every chart -/
lemma IsCocycleMatrix.change (hP : IsIntegralPeriodManifold d X A) [ContinuousSMul SL(2, ℝ) X]
    {e e₁ e₂ : OpenPartialHomeomorph X (PeriodSpace d)} (h₁ : e₁ ∈ atlas (PeriodSpace d) X)
    (h₂ : e₂ ∈ atlas (PeriodSpace d) X) {h : SL(2, ℝ)} {x : X} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsCocycleMatrix e e₁ h x M) (hx : h • x ∈ e₂.source) :
    ∃ M', IsCocycleMatrix e e₂ h x M' := by
  obtain ⟨U, γ, hU, hxU, -, hγ⟩ := hP.integral_transitions e₁ e₂ h₁ h₂ (h • x) ⟨hM.2.1, hx⟩
  refine ⟨(γ.map (Int.castRingHom ℝ)).val * M, hM.1, hx, ?_⟩
  have hc : Tendsto (fun y : X => h • y) (𝓝 x) (𝓝 (h • x)) :=
    (continuous_const_smul h).tendsto x
  filter_upwards [hM.2.2, hc.eventually (hU.mem_nhds hxU)] with y h3 h4
  rw [hγ _ h4, h3, prodMat_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

open KZ in
/-- **Parallel transport along `a_t` is a matrix in period charts** (tex 760–763, 786): for period
charts `e` at `x` and `e'` at `a_t x`, near `x` the action of `a_t` reads `M ⊗ a_t`. -/
theorem exists_cocycleMatrix (hP : IsIntegralPeriodManifold d X A)
    {e e' : OpenPartialHomeomorph X (PeriodSpace d)} (he : e ∈ atlas (PeriodSpace d) X)
    (he' : e' ∈ atlas (PeriodSpace d) X) {x : X} (hx : x ∈ e.source) (t : ℝ)
    (hx' : SL2.aSL t • x ∈ e'.source) : ∃ M, IsCocycleMatrix e e' (SL2.aSL t) x M := by
  have hc : ContinuousSMul SL(2, ℝ) X := hP.continuousSMul_sl2
  let S : Set ℝ := {s | ∀ e'' ∈ atlas (PeriodSpace d) X, SL2.aSL s • x ∈ e''.source →
    ∃ M, IsCocycleMatrix e e'' (SL2.aSL s) x M}
  have key : ∀ s₀ : ℝ, ∃ δ > 0, ∀ s, |s - s₀| < δ → (s ∈ S ↔ s₀ ∈ S) := by
    intro s₀
    set z := SL2.aSL s₀ • x with hz
    set c := chartAt (PeriodSpace d) z
    have hcA : c ∈ atlas (PeriodSpace d) X := chart_mem_atlas _ _
    have hzc : z ∈ c.source := mem_chart_source _ _
    obtain ⟨δ, hδ, hev⟩ := aSL_linear_near hP hcA hzc
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hcon : Tendsto (fun y : X => SL2.aSL s₀ • y) (𝓝 x) (𝓝 z) :=
      (continuous_const_smul _).tendsto x
    have h1 : ∀ y : X, SL2.aSL (s - s₀) • SL2.aSL s₀ • y = SL2.aSL s • y := fun y => by
      rw [smul_smul, SL2.aSL_mul, sub_add_cancel]
    have h2 : ∀ᶠ y in 𝓝 x, c (SL2.aSL s • y) =
        prodMatTwoRealAct (Fin d → ℝ) (SL2.aSL (s - s₀)).val (c (SL2.aSL s₀ • y)) := by
      filter_upwards [hcon.eventually hev] with y hy
      have := (hy _ hs).2
      rwa [h1] at this
    have h3 : SL2.aSL s • x ∈ c.source := by
      have := (hev.self_of_nhds _ hs).1
      rwa [hz, h1] at this
    have h4 : SL2.aSL (s - s₀) * SL2.aSL s₀ = SL2.aSL s := by rw [SL2.aSL_mul, sub_add_cancel]
    constructor
    · intro h e'' he'' hx''
      obtain ⟨M, hM⟩ := h c hcA h3
      refine IsCocycleMatrix.change hP hcA he'' (M := M) ⟨hx, hzc, ?_⟩ hx''
      filter_upwards [h2, hM.2.2] with y h5 h6
      have h7 : SL2.aSL (-(s - s₀)) * SL2.aSL (s - s₀) = 1 := by
        rw [SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero]
      have h8 : SL2.aSL (-(s - s₀)) * SL2.aSL s = SL2.aSL s₀ := by
        rw [SL2.aSL_mul]; congr 1; ring
      have h9 := congrArg (prodMatTwoRealAct (Fin d → ℝ) (SL2.aSL (-(s - s₀))).val)
        (h5.symm.trans h6)
      rw [← prodMat_mul_apply, ← prodMat_mul_apply, h7, h8, Matrix.SpecialLinearGroup.coe_one,
        prodMatTwoRealAct_one, LinearMap.id_apply] at h9
      exact h9
    · intro h e'' he'' hx''
      obtain ⟨M, hM⟩ := h c hcA hzc
      refine IsCocycleMatrix.change hP hcA he'' (M := M) ⟨hx, h3, ?_⟩ hx''
      filter_upwards [h2, hM.2.2] with y h5 h6
      rw [h5, h6, ← prodMat_mul_apply, h4]
  have hclopen : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro s₀ hs₀
      obtain ⟨δ, hδ, h⟩ := key s₀
      exact ⟨δ, hδ, fun s hs hs' => hs₀ ((h s (by rwa [← Real.dist_eq])).1 hs')⟩
    · rw [Metric.isOpen_iff]
      intro s₀ hs₀
      obtain ⟨δ, hδ, h⟩ := key s₀
      exact ⟨δ, hδ, fun s hs => (h s (by rwa [← Real.dist_eq])).2 hs₀⟩
  have h0 : (0 : ℝ) ∈ S := by
    intro e'' he'' hx''
    refine IsCocycleMatrix.change hP he he'' (M := 1) ⟨hx, ?_, ?_⟩ hx''
    · rwa [SL2.aSL_zero, one_smul]
    · refine Eventually.of_forall fun y => ?_
      rw [SL2.aSL_zero, one_smul, Matrix.SpecialLinearGroup.coe_one, prodMatTwoRealAct_one,
        LinearMap.id_apply, Matrix.one_mulVec, Matrix.one_mulVec]
  have h1 : t ∈ S := by rw [hclopen.eq_univ ⟨0, h0⟩]; trivial
  exact h1 e' he' hx'

/-- near a point, scaling by `r` near `1` is linear in a period chart -/
theorem scale_linear_near (hP : IsIntegralPeriodManifold d X A)
    {e : OpenPartialHomeomorph X (PeriodSpace d)} (he : e ∈ atlas (PeriodSpace d) X) {z : X}
    (hz : z ∈ e.source) :
    ∀ᶠ q : {r : ℝ // 0 < r} × X in 𝓝 (1, z), e (q.1 • q.2) = (q.1 : ℝ) • e q.2 := by
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hc : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  let E : ℝ → {r : ℝ // 0 < r} := fun s => ⟨Real.exp s, Real.exp_pos s⟩
  have hE : Continuous E := Real.continuous_exp.subtype_mk _
  have hE0 : E 0 = 1 := Subtype.ext Real.exp_zero
  have hEadd : ∀ s t, E (s + t) = E s * E t := fun s t => Subtype.ext (Real.exp_add s t)
  obtain ⟨δ, hδ, hev⟩ := flow_linear_near (fun s y => E s • y)
    (fun s => Real.exp s • LinearMap.id) ((hE.comp continuous_fst).smul continuous_snd)
    (fun y => by simp only [hE0, one_smul]) (fun s t y => by simp only [hEadd, mul_smul])
    (fun z => by simp)
    (fun s t z => by simp only [LinearMap.smul_apply, LinearMap.id_apply, Real.exp_add, mul_smul]) e
    (fun y hy => by
      have h := hP.local_posReal_linear e he y hy
      have h0 : Tendsto E (𝓝 0) (𝓝 1) := by have := hE.tendsto 0; rwa [hE0] at this
      exact (h0.eventually h).mono fun s hs => hs.2) hz
  have h1 : Tendsto (fun r : {r : ℝ // 0 < r} => |Real.log r|) (𝓝 1) (𝓝 0) := by
    have : Continuous fun r : {r : ℝ // 0 < r} => |Real.log r| :=
      (continuous_subtypeVal.log fun r => r.2.ne').abs
    simpa using this.tendsto 1
  rw [nhds_prod_eq]
  filter_upwards [(h1.eventually (gt_mem_nhds hδ)).prod_mk hev] with q hq
  have h2 : E (Real.log q.1) = q.1 := Subtype.ext (Real.exp_log q.1.2)
  have h3 := (hq.2 _ hq.1).2
  rw [h2] at h3
  rw [h3, LinearMap.smul_apply, LinearMap.id_apply, Real.exp_log q.1.2]

end Cocycle

open Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the properness of `M̃ → M` modulo deck transformations (field `proper` of `FlatInputs`) -/
def ProperMod (G : Cover (g := g) (κ := κ) μ) : Prop :=
  ∀ K : Set (unitAreaLocus A), IsCompact K →
    ∃ L : Set G.Mt, IsCompact L ∧ ∀ p : G.Mt, G.pr p ∈ K → ∃ γ : G.Γ, γ • p ∈ L

/-- **Near a single-branch point every point of `M` has a lift near the given lift** (tex 1008–1012,
2184–2185). -/
theorem eventually_lift (G : Cover (g := g) (κ := κ) μ) (hG : ProperMod G) (p : G.Mt)
    (hp : G.pr p ∈ G.Ωs) {O : Set G.Mt} (hO : O ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 (G.pr p), y ∈ μ.support → ∃ q ∈ O, G.pr q = y := by
  by_contra hcon
  obtain ⟨y, hy, hy'⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at hy'
  choose q hq using fun n => G.pr_surj _ (hy' n).1
  obtain ⟨L, hL, hLp⟩ := hG _ hy.isCompact_insert_range
  choose γ hγ using fun n => hLp (q n) (Or.inr ⟨n, (hq n).symm⟩)
  obtain ⟨z, -, φ, hφ, hz⟩ := hL.tendsto_subseq hγ
  have h1 : G.pr z = G.pr p := by
    refine tendsto_nhds_unique ((G.pr_cont.tendsto z).comp hz) ?_
    refine (hy.comp hφ.tendsto_atTop).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [G.pr_deck, hq]
  obtain ⟨δ, hδ⟩ := G.fiber z p h1 (h1 ▸ hp)
  have h2 : Tendsto (fun n => δ • γ (φ n) • q (φ n)) atTop (𝓝 p) := by
    rw [← hδ]; exact ((G.deck_cont δ).tendsto z).comp hz
  obtain ⟨n, hn⟩ := (h2.eventually hO).exists
  exact (hy' (φ n)).2 _ hn (by rw [G.pr_deck, G.pr_deck, hq])

/-- the first rows read in a chart near a single-branch point lie in the developed row space, also
for the points of the cone over `M` -/
theorem eventually_cone_mem_range (G : Cover (g := g) (κ := κ) μ) (hG : ProperMod G) (p : G.Mt)
    (hp : G.pr p ∈ G.Ωs) {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hxe : (G.pr p : X) ∈ e.source)
    {ι : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
    (hι : ∀ᶠ q in 𝓝 p, e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2)) :
    ∀ᶠ z in 𝓝 (G.pr p : X), z ∈ radialConeMap A '' (univ ×ˢ μ.support) →
      (e z).1 ∈ LinearMap.range ι := by
  have hP := hS.periodManifold
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have h1 := eventually_lift G hG p hp hι
  let H := radialConeHomeomorph A
  have hH : ∀ q, H q = q.1 • (q.2 : X) := fun _ => rfl
  have hHx : H.symm (G.pr p : X) = (1, G.pr p) := by
    rw [Homeomorph.symm_apply_eq, hH, one_smul]
  have h2 : Tendsto H.symm (𝓝 (G.pr p : X)) (𝓝 (1, G.pr p)) := by
    have := H.symm.continuous.tendsto (G.pr p : X); rwa [hHx] at this
  have h3 : Tendsto (fun q : {r : ℝ // 0 < r} × unitAreaLocus A => (q.1, (q.2 : X)))
      (𝓝 (1, G.pr p)) (𝓝 (1, (G.pr p : X))) :=
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).tendsto (1, G.pr p)
  have h4 : Tendsto (fun q : {r : ℝ // 0 < r} × unitAreaLocus A => q.2)
      (𝓝 (1, G.pr p)) (𝓝 (G.pr p)) := continuous_snd.tendsto (1, G.pr p)
  filter_upwards [(h3.comp h2).eventually (scale_linear_near hP he hxe),
    (h4.comp h2).eventually h1] with z hz1 hz2 hz
  obtain ⟨⟨r, y⟩, ⟨-, hy⟩, rfl⟩ := hz
  have h5 : H.symm (radialConeMap A (r, y)) = (r, y) := H.symm_apply_apply (r, y)
  simp only [Function.comp_apply, h5] at hz1 hz2
  obtain ⟨q, hq, rfl⟩ := hz2 hy
  rw [radialConeMap_apply, hz1, hq]
  exact Submodule.smul_mem _ _ ⟨_, rfl⟩

/-- **The tangent space in a chart is contained in the developed row space** (tex 766–769,
2202–2203). -/
theorem tangent_le (G : Cover (g := g) (κ := κ) μ) (hG : ProperMod G) (p : G.Mt)
    (hp : G.pr p ∈ G.Ωs) {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X)
    {V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)}
    (hV : KZ.IsTangentSpace A μ.support e (G.pr p : X) V)
    {ι : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
    (hι : ∀ᶠ q in 𝓝 p, e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2)) :
    V ≤ LinearMap.range ι := by
  obtain ⟨hxe, U, hU, hxU, hUe, heq⟩ := hV
  set x : X := (G.pr p : X) with hx
  have h1 := eventually_cone_mem_range G hG p hp he hxe hι
  have hxC : x ∈ radialConeMap A '' (univ ×ˢ μ.support) :=
    ⟨(1, G.pr p), ⟨trivial, G.pr_mem p⟩, one_smul _ _⟩
  have hxV : e x ∈ (complexifiedSubspace V : Set (PeriodSpace _)) := by
    have : e x ∈ e '' (U ∩ radialConeMap A '' (univ ×ˢ μ.support)) := ⟨x, ⟨hxU, hxC⟩, rfl⟩
    rw [heq] at this
    exact this.2
  intro v hv
  let w : ℝ → PeriodSpace (abelianPeriodDim g m) := fun s => ((e x).1 + s • v, (e x).2)
  have hw : Continuous w := by fun_prop
  have hw0 : w 0 = e x := by simp [w]
  have ht : Tendsto w (𝓝 0) (𝓝 (e x)) := by have := hw.tendsto 0; rwa [hw0] at this
  have hsymm : Tendsto (fun s => e.symm (w s)) (𝓝 0) (𝓝 x) := by
    have h2 := (e.continuousAt_symm (e.map_source hxe)).tendsto
    rw [e.left_inv hxe] at h2
    exact h2.comp ht
  have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), (w s).1 ∈ LinearMap.range ι := by
    filter_upwards [ht.eventually (e.open_target.mem_nhds (e.map_source hxe)),
      hsymm.eventually (hU.mem_nhds hxU), hsymm.eventually h1] with s hs1 hs2 hs3
    have h4 : w s ∈ e '' (U ∩ radialConeMap A '' (univ ×ˢ μ.support)) := by
      rw [heq]
      refine ⟨⟨_, hs2, e.right_inv hs1⟩, ?_, hxV.2⟩
      exact V.add_mem hxV.1 (V.smul_mem _ hv)
    obtain ⟨u, ⟨huU, huC⟩, hu⟩ := h4
    have h5 : u = e.symm (w s) := by rw [← hu, e.left_inv (hUe huU)]
    have := hs3 (h5 ▸ huC)
    rwa [e.right_inv hs1] at this
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h3
  have h6 : (w (ε / 2)).1 ∈ LinearMap.range ι := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  have h7 : (w 0).1 ∈ LinearMap.range ι := h3.self_of_nhds
  have h8 : (ε / 2) • v ∈ LinearMap.range ι := by
    have := Submodule.sub_mem _ h6 h7
    simpa [w] using this
  exact (Submodule.smul_mem_iff _ (half_pos hε).ne').1 h8

/-- **The geometric facts of the chart comparison hold** for every marked cover which is proper
over `M` modulo deck transformations -/
theorem chartInputs (G : Cover (g := g) (κ := κ) μ) (hG : ProperMod G)
    (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) : G.ChartInputs Sp where
  cocycle := Eventually.of_forall fun x e he hx k hk =>
    exists_cocycleMatrix hS.periodManifold he he hx k hk
  tangent := by
    filter_upwards [G.ae_Ωs, Measure.support_mem_ae (μ := μ), Sp.filtration] with x h1 h2 h3
    intro e he hx ι hι
    have hps := G.pr_sec x h2
    refine tangent_le G hG (G.sec x) (by rwa [hps]) he ?_ hι
    rw [hps]
    exact (h3 e he hx).1
  pr_open := by
    filter_upwards [G.ae_Ωs, Measure.support_mem_ae (μ := μ)] with x h1 h2
    intro O hO
    have hps := G.pr_sec x h2
    have h3 := eventually_lift G hG (G.sec x) (by rwa [hps]) hO
    rw [hps] at h3
    obtain ⟨V, hV, hVs⟩ := mem_nhds_subtype _ _ _ |>.1 h3
    obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.1 hV
    exact ⟨U, hU, hxU, fun y hy hyU => hVs (hUV hyU) hy⟩

/-- **The frame data `KZ.HodgeFrames` of the cocycle on `𝒱_a`** (tex 785–813) from the marked cover,
the properness modulo deck transformations and the row pair in the harmonic norms. -/
noncomputable def hodgeFramesProper (G : Cover (g := g) (κ := κ) μ) (hG : ProperMod G)
    (hRS : L57R.RowSplit G) (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) :
    KZ.HodgeFrames A μ Sp := G.hodgeFramesOf Sp hRS (chartInputs G hG Sp)

/-! ### The clause `1 > λ₁` of Theorem 1.11 -/

/-- (G) **The strict Hodge inequality on `B`** along `a_1` (tex 1039–1042): "equality in the
one-step Hodge energy distortion on an absolute vector requires its harmonic form to have only one
component in flat coordinates; closedness and co-closedness then make it tautological."  Hence for
every surface and every nonzero class `a` in the symplectic complement `B` of the tautological
plane, `‖a‖²` at `a_1 p` is strictly smaller than `e²‖a‖²` at `p`.  Pointwise; no uniformity is
asked (it fails near the boundary of the stratum), and no integrated or asymptotic statement. -/
def StrictHodge (G : Cover (g := g) (κ := κ) μ) : Prop :=
  ∀ (p : G.Mt) (a : Fin G.V.N → ℝ), a ≠ 0 →
    G.V.absP (G.dev p).1 ⬝ᵥ (G.V.J *ᵥ a) = 0 → G.V.absP (G.dev p).2 ⬝ᵥ (G.V.J *ᵥ a) = 0 →
      a ⬝ᵥ (G.hodgeG (SL2.aSL 1 • p) *ᵥ a) < Real.exp 2 * (a ⬝ᵥ (G.hodgeG p *ᵥ a))

section OpNorm

variable {n : ℕ}

/-- the Euclidean operator norm of a matrix -/
noncomputable def opN (T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖

lemma eucl_eq_norm (v : Fin n → ℝ) :
    eucl v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq, eucl]
  congr 1
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun i _ => (sq (v i)).symm

lemma toEucl_apply (T : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    ‖(Matrix.toEuclideanLin T).toContinuousLinearMap c‖ = eucl (T *ᵥ c.ofLp) := by
  rw [eucl_eq_norm]; rfl

lemma eucl_mulVec_le_opN (T : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    eucl (T *ᵥ c) ≤ opN T * eucl c := by
  have h := (Matrix.toEuclideanLin T).toContinuousLinearMap.le_opNorm (WithLp.toLp 2 c)
  rw [toEucl_apply, ← eucl_eq_norm] at h
  exact h

lemma continuous_opN : Continuous (opN (n := n)) := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (Matrix.toEuclideanLin).toLinearMap
  exact (L.continuous_of_finiteDimensional).norm

/-- the operator norm is attained: a strict pointwise bound gives a strict bound of the norm -/
lemma opN_lt {T : Matrix (Fin n) (Fin n) ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ c : Fin n → ℝ, c ≠ 0 → eucl (T *ᵥ c) < C * eucl c) : opN T < C := by
  set F := (Matrix.toEuclideanLin T).toContinuousLinearMap
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_closedBall _ _
  obtain ⟨c₀, hc₀, hmax⟩ := hK.exists_isMaxOn ⟨0, by simp⟩ (F.continuous.norm.continuousOn)
  have h1 : ‖F‖ ≤ ‖F c₀‖ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun c hc => ?_
    exact hmax (by rw [mem_closedBall_zero_iff, hc])
  refine lt_of_le_of_lt h1 ?_
  rw [mem_closedBall_zero_iff] at hc₀
  by_cases h0 : c₀ = 0
  · rw [h0, map_zero, norm_zero]; exact hC
  · rw [toEucl_apply]
    have h2 := h c₀.ofLp (fun h' => h0 (by ext i; exact congrFun h' i))
    refine h2.trans_le ?_
    rw [eucl_eq_norm]
    exact mul_le_of_le_one_right hC.le hc₀

end OpNorm

/-- the one-step norm of the cocycle on `B` is `< e` at every good point -/
theorem opN_balCocycle_lt (G : Cover (g := g) (κ := κ) μ) (hG : StrictHodge G)
    {x : unitAreaLocus A} (hx : x ∈ G.good) :
    opN (G.balCocycle (SL2.aSL 1) x) < Real.exp 1 := by
  refine opN_lt (Real.exp_pos 1) fun c hc => ?_
  have h1 : (G.balCocycle (SL2.aSL 1) x *ᵥ c) ⬝ᵥ (G.balCocycle (SL2.aSL 1) x *ᵥ c) =
      (G.bframe (G.sec x) *ᵥ c) ⬝ᵥ
        (G.hodgeG (SL2.aSL 1 • G.sec x) *ᵥ (G.bframe (G.sec x) *ᵥ c)) := by
    calc _ = c ⬝ᵥ (((G.balCocycle (SL2.aSL 1) x)ᵀ * G.balCocycle (SL2.aSL 1) x) *ᵥ c) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec c, Matrix.vecMul_transpose]
      _ = _ := by
          rw [G.gram_balCocycle _ hx, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec c, Matrix.vecMul_transpose]
  have h2 : (G.bframe (G.sec x) *ᵥ c) ⬝ᵥ (G.hodgeG (G.sec x) *ᵥ (G.bframe (G.sec x) *ᵥ c)) =
      c ⬝ᵥ c := by
    calc _ = c ⬝ᵥ (((G.bframe (G.sec x))ᵀ * G.hodgeG (G.sec x) * G.bframe (G.sec x)) *ᵥ c) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec c,
            Matrix.vecMul_transpose]
      _ = c ⬝ᵥ c := by rw [G.bframe_orth, Matrix.one_mulVec]
  have h0 : G.bframe (G.sec x) *ᵥ c ≠ 0 := fun h => by
    rw [h, zero_dotProduct] at h2
    exact hc (dotProduct_self_eq_zero.1 h2.symm)
  have h3 := hG (G.sec x) _ h0 (G.bframe_perp _ c).1 (G.bframe_perp _ c).2
  rw [h2, ← h1] at h3
  unfold eucl
  rw [show Real.exp 1 = Real.sqrt (Real.exp 1 ^ 2) from (Real.sqrt_sq (Real.exp_pos _).le).symm,
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (h3.trans_eq ?_)
  rw [← Real.exp_natCast_mul]; norm_num

/-- **The largest exponent on `𝒱_a` is `1`, with multiplicity one** (the clause `1 > λ₁` of Theorem
1.11, tex 499–505; fact (b), tex 1039–1043), from the pointwise strict Hodge inequality on `B`:
"Integrate the strictly smaller logarithmic norm on `B` and use symplecticity." -/
theorem top_of_strictHodge (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (G : Cover (g := g) (κ := κ) μ)
    (hG : ProperMod G) (hRS : L57R.RowSplit G) (hst : StrictHodge G)
    (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) :
    ∃ h : 0 < Sp.p, Sp.χ ⟨0, h⟩ = 1 ∧ Sp.k ⟨0, h⟩ = 1 := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let f : unitAreaLocus A → ℝ := fun x =>
    Real.log (max 1 (opN (G.balCocycle (SL2.aSL 1) x)))
  have hfm : Measurable f :=
    Real.measurable_log.comp (measurable_const.max
      (continuous_opN.measurable.comp (G.measurable_balCocycle _)))
  have hf0 : ∀ x, 0 ≤ f x := fun x => Real.log_nonneg (le_max_left _ _)
  have hle : ∀ x, opN (G.balCocycle (SL2.aSL 1) x) ≤ Real.exp 1 := fun x => by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos 1).le fun c => ?_
    rw [toEucl_apply]
    have h := G.eucl_balCocycle_le 1 x c.ofLp
    rwa [abs_one, eucl_eq_norm c.ofLp] at h
  have hpos : ∀ x, 0 < max 1 (opN (G.balCocycle (SL2.aSL 1) x)) := fun x =>
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hf1 : ∀ x, f x ≤ 1 := fun x => by
    rw [Real.log_le_iff_le_exp (hpos x)]
    exact max_le h1e.le (hle x)
  have hflt : ∀ᵐ x ∂μ, f x < 1 := by
    filter_upwards [G.ae_Ωs, Measure.support_mem_ae (μ := μ)] with x h1 h2
    rw [Real.log_lt_iff_lt_exp (hpos x)]
    exact max_lt h1e (opN_balCocycle_lt G hst ⟨h1, h2⟩)
  have hfI : Integrable f μ := Integrable.of_bound hfm.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
  have hint : ∫ x, f x ∂μ < 1 := by
    have h2 : 0 < ∫ x, (1 - f x) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.2 (hf1 x))
        ((integrable_const 1).sub hfI)]
      have h3 : μ (Function.support fun x => 1 - f x) = μ univ := by
        refine measure_congr (eventuallyEqSet_univ.2 ?_)
        filter_upwards [hflt] with x hx
        exact (sub_pos.2 hx).ne'
      rw [h3, measure_univ]; exact one_pos
    rw [integral_sub (integrable_const 1) hfI, integral_const, probReal_univ, one_smul] at h2
    linarith
  refine TopExp.ktop_of_balanced hMET hμ G Sp
    (G.chartComparison_of Sp hRS (chartInputs G hG Sp)) hfm hf0 hf1 hint fun x c => ?_
  rw [Real.exp_log (hpos x)]
  exact (eucl_mulVec_le_opN _ c).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (eucl_nonneg c))

/-! ### The spectrum on `B` read on the chart spectrum -/

open Ruelle79.SpecBridge in
/-- **The spectrum of the cocycle on `B` is the chart spectrum on `𝒱_a` without `±1`**, counted with
multiplicities, at almost every point (tex 785–793); no simplicity is assumed. -/
theorem ae_balanced_spectrum (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (G : Cover (g := g) (κ := κ) μ)
    (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) (hc : G.ChartComparison Sp)
    (DB : METData μ (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) (G.balCocycle (SL2.aSL 1))) :
    ∀ᵐ x ∂μ, x ∈ DB.Δ ∧ ∀ φ : ℝ → ℝ, ∑ i, (Sp.k i : ℝ) * φ (Sp.χ i) =
      ∑ r ∈ Finset.range (DB.s x), (Module.finrank ℝ (DB.W x r) : ℝ) * φ (DB.lam x r) +
        φ (-1) + φ 1 := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  have hτ : MeasurePreserving (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) μ μ :=
    ⟨MeasurableEquiv.measurable _, Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  set H := G.hodgeFrames Sp hc with hH
  obtain ⟨DT⟩ := hMET (unitAreaLocus A) μ _ hτ H.n H.T H.measurable_T H.det_T
    (integrable_logPlusNorm H.measurable_T H.bound)
    (integrable_logPlusNorm (measurable_inv_comp H.measurable_T) H.bound_inv)
  have hΔT : ∀ᵐ x ∂μ, x ∈ DT.Δ := by rw [ae_iff]; exact DT.null_compl
  have hΔB : ∀ᵐ x ∂μ, x ∈ DB.Δ := by rw [ae_iff]; exact DB.null_compl
  have hmatch := KZ.match_ae hμ Sp H DT
  set e : Fin 2 ⊕ Fin (G.V.N - 2) ≃ Fin H.n := finSumFinEquiv with he
  have htie : ∀ y, H.T y = Matrix.reindex e e (Matrix.fromBlocks
      (Matrix.diagonal ![Real.exp (-1), Real.exp 1]) 0 0 (G.balCocycle (SL2.aSL 1) y)) :=
    fun _ => rfl
  have hdetA : ∀ y, IsUnit (G.balCocycle (SL2.aSL 1) y).det := fun y =>
    isUnit_det_of_symp' G.V.Jb_orth (G.balCocycle_symp _ y)
  have hP1 : ∀ y w, projB e (H.T y *ᵥ w) = G.balCocycle (SL2.aSL 1) y *ᵥ projB e w :=
    fun y w => by rw [htie]; exact projB_mulVec e _ _ w
  have hz1 : ∀ y j, H.T y *ᵥ tautVec e j = Real.exp (![-1, 1] j) • tautVec e j := by
    intro y j
    rw [htie, tautVec_mulVec]
    fin_cases j <;> simp
  have hdimn : H.n = (G.V.N - 2) + 2 := by
    show 2 + (G.V.N - 2) = _
    omega
  filter_upwards [hΔT, hΔB, hmatch] with x hxT hxB ⟨hm1, hm2⟩
  refine ⟨hxB, fun φ => ?_⟩
  have hblk := block_spectrum DT DB hxT hxB H.det_T hdetA (projB e)
    (eucl_projB_le e) hP1 (tautVec e) (tautVec_dot e) (mem_span_tautVec e) ![-1, 1] hz1
    hdimn φ
  choose rT hrT hlT hkT using hm1
  have hTsum : ∑ r ∈ Finset.range (DT.s x),
      (Module.finrank ℝ (DT.W x r) : ℝ) * φ (DT.lam x r) =
        ∑ i, (Sp.k i : ℝ) * φ (Sp.χ i) := by
    symm
    refine Finset.sum_bij (fun i _ => rT i) (fun i _ => Finset.mem_range.2 (hrT i))
      (fun i _ j _ hij => Sp.χ_anti.injective (by rw [← hlT i, ← hlT j, hij]))
      (fun r hr => ?_) (fun i _ => by rw [hkT, hlT])
    obtain ⟨i, hi⟩ := hm2 r (Finset.mem_range.1 hr)
    exact ⟨i, Finset.mem_univ _, DT.lam_injOn hxT (hrT i) (Finset.mem_range.1 hr)
      (by rw [hlT, hi])⟩
  rw [hTsum, Fin.sum_univ_two] at hblk
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hblk
  linarith

end Sat7
end RationalBilliards
