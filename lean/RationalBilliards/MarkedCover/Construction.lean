/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.CoordinatesAndDeck
import RationalBilliards.MarkedCover.MarkedCover

/-!
# The marked cover of an orbit closure

**`markedCover`** (tex 747–782, 985–1012, 2184–2204): the cover of `M = supp μ` by the surfaces
with a marking of the relative homology, constructed from the period charts of the stratum and the
definition of an affine invariant measure ([EMM15, Definition 1.1]). `stdOm` is the area form
`Ω(x, y) = Σ (x_k y_{g+k} - x_{g+k} y_k)`; every point has an integral marking in which the area is
`Ω` of the rows (`area_frame`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat19Com

open Dynamics Moduli Thm18 Sat13

/-! ### The area form -/

/-- the index of the period of the `k`-th `a`-cycle -/
def iA {g m : ℕ} (hm : 1 ≤ m) (k : Fin g) : Fin (abelianPeriodDim g m) :=
  ⟨k.val, by dsimp [abelianPeriodDim]; omega⟩

/-- the index of the period of the `k`-th `b`-cycle -/
def iB {g m : ℕ} (hm : 1 ≤ m) (k : Fin g) : Fin (abelianPeriodDim g m) :=
  ⟨g + k.val, by dsimp [abelianPeriodDim]; omega⟩

/-- **the area form** `Ω(x, y) = Σ_k (x_k y_{g+k} - x_{g+k} y_k)` (tex 774–777) -/
noncomputable def stdOm {g m : ℕ} (hm : 1 ≤ m) :
    (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ∑ k : Fin g, (u (iA hm k) * v (iB hm k) - u (iB hm k) * v (iA hm k)))
    (fun u u' v => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by
        simp only [Pi.add_apply]; ring)
    (fun c u v => by
      rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v v' => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by
        simp only [Pi.add_apply]; ring)
    (fun c u v => by
      rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma stdOm_apply {g m : ℕ} (hm : 1 ≤ m) (u v : Fin (abelianPeriodDim g m) → ℝ) :
    stdOm hm u v = ∑ k : Fin g, (u (iA hm k) * v (iB hm k) - u (iB hm k) * v (iA hm k)) := rfl

lemma stdOm_self {g m : ℕ} (hm : 1 ≤ m) (v : Fin (abelianPeriodDim g m) → ℝ) :
    stdOm hm v v = 0 := by
  rw [stdOm_apply]; exact Finset.sum_eq_zero fun k _ => by ring

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

include hS in
/-- **every point has an integral marking in which the area is `Ω` of the rows**: the matrix `P` of
the class of strata -/
theorem area_frame (𝔐 : SurfaceModel g κ A) (x : X) :
    ∃ f : X → PeriodSpace (abelianPeriodDim g m), IsPer f x ∧
      ∀ᶠ y in 𝓝 x, A y = stdOm hS.admissible.2.1 (f y).1 (f y).2 := by
  obtain ⟨U, β, γ, P, hU, hxU, hUe, -, -, -, h⟩ := 𝔐.spec.2.2.2.2.1
    (chartAt (PeriodSpace (abelianPeriodDim g m)) x) (chart_mem_atlas _ _) x (mem_chart_source _ _)
  refine ⟨fun y => pm (gl _ P) (chartAt (PeriodSpace (abelianPeriodDim g m)) x y),
    (isPer_chart (chart_mem_atlas _ _) (mem_chart_source _ _)).smulZ P, ?_⟩
  filter_upwards [hU.mem_nhds hxU] with y hy
  have h1 := (h ⟨y, hy⟩).2
  dsimp only at h1
  rw [h1, stdOm_apply, riemannBilinearArea_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [periodSpaceToComplex_apply, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp [pm, gl_apply, iA, iB]
  ring

variable {μ : Measure (unitAreaLocus A)}

/-- **the hypotheses of the construction hold for the support of an affine measure** ([EMM15,
Definition 1.1]) -/
theorem setting (𝔐 : SurfaceModel g κ A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) :
    ∃ n, Setting (abelianPeriodDim g m) μ.support n (stdOm (g := g) hS.admissible.2.1) := by
  obtain ⟨-, hc, hi, n, -, -, hl⟩ := hμ.2.2.2.1
  exact ⟨n, hS.periodManifold, hc, hi, hl, stdOm_self _, area_frame 𝔐⟩

/-! ### The marked cover -/

section Cover

variable {E : Type} [MulAction (GZ (abelianPeriodDim g m)) E]
  {k : Fr (abelianPeriodDim g m) X → E} {k₀ : E} {n : ℕ}
  {W : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)}
  {Om : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
  {R : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)}

/-- the linear model of the row tangent space `V = W`, with `K = W ∩ R` -/
def linV (L : LinModel W Om R) : Sat18Com.VModel₁ where
  N := L.N
  r := L.r
  dV := L.dV
  adapt := L.adapt
  J := L.J

/-- the projection of the marked cover of one type to the unit-area locus -/
def prM (p : MtSet μ.support W Om k k₀) : unitAreaLocus A := ⟨p.1.base, MtSet.area p.2⟩

include hS in
/-- **the marked cover of one type covers the orbit closure of the image of each of its points**
(tex 1004–1012) -/
theorem prM_surj (H : Setting (abelianPeriodDim g m) μ.support n Om)
    (hW : Module.finrank ℝ W = n) (hk : IsLocallyConstant k)
    (hks : ∀ (S : GZ (abelianPeriodDim g m)) p, k (S • p) = S • k p)
    (p₀ : MtSet μ.support W Om k k₀)
    (hsupp : μ.support ⊆ closure (MulAction.orbit SL(2, ℝ) (prM p₀))) {x : unitAreaLocus A}
    (hx : x ∈ μ.support) : ∃ p : MtSet μ.support W Om k k₀, prM p = x := by
  have h1 := isClosed_proj (k₀ := k₀) H hW hk hks
  have h2 : MulAction.orbit SL(2, ℝ) (prM p₀) ⊆
      {x : unitAreaLocus A | ∃ p ∈ MtSet μ.support W Om k k₀, p.base = (x : X)} := by
    rintro _ ⟨h, rfl⟩
    exact ⟨Fr.act H.period h p₀.1, act_mem H hk h p₀.2, Fr.base_act H.period h p₀.1⟩
  obtain ⟨p, hp, hpx⟩ := closure_minimal h2 h1 (hsupp hx)
  exact ⟨⟨p, hp⟩, Subtype.ext hpx⟩

/-- **The marked cover of an orbit closure** (tex 753–812, 985–1012, 2184–2204), constructed: every
field of `Sat13.MarkedCover` is proved -/
noncomputable def markedCover (H : Setting (abelianPeriodDim g m) μ.support n Om)
    (hW : Module.finrank ℝ W = n) (L : LinModel W Om R) (hk : IsLocallyConstant k)
    (hks : ∀ (S : GZ (abelianPeriodDim g m)) p, k (S • p) = S • k p)
    (p₀ : MtSet μ.support W Om k k₀)
    (hsupp : μ.support ⊆ closure (MulAction.orbit SL(2, ℝ) (prM p₀))) :
    MarkedCover (g := g) (κ := κ) μ where
  V₀ := linV L
  Mt := MtSet μ.support W Om k k₀
  neMt := ⟨p₀⟩
  topMt := inferInstance
  t2Mt := by
    have := Fr.t2 (d := abelianPeriodDim g m) H.period
    infer_instance
  scMt := by
    have := Fr.sc (d := abelianPeriodDim g m) H.period
    infer_instance
  actMt := actM H hk
  act_cont := ((Fr.continuous_act H.period).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  pr := prM
  pr_cont := (Fr.continuous_base.comp continuous_subtypeVal).subtype_mk _
  pr_mem := fun p => MtSet.mem p.2
  pr_surj := fun _ hx => prM_surj H hW hk hks p₀ hsupp hx
  pr_smul := fun h p => Subtype.ext (Fr.base_act H.period h p.1)
  Γ := Stab W Om k₀
  grpΓ := inferInstance
  actΓ := deckM hks
  deck_cont := fun γ => ((Fr.continuous_smulZ (γ : GZ (abelianPeriodDim g m))).comp
    continuous_subtypeVal).subtype_mk _
  deck_free := fun γ p h => Subtype.ext (Fr.free (congrArg Subtype.val h))
  pr_deck := fun γ p => Subtype.ext (Fr.base_smul _ p.1)
  branch_deck := fun p p' h hg => by
    obtain ⟨S, hS'⟩ := branch_deckM H hk hks p p' (congrArg Subtype.val h) (fun O hO => by
      have h1 : Subtype.val ⁻¹' O ∈ Filter.map prM (𝓝 p) := hO
      rw [hg] at h1
      exact h1)
    exact ⟨S, Subtype.ext hS'⟩
  dev := devM L
  dev_coord := fun p => ⟨devM_injOn L p, map_devM_nhds L hk p⟩
  ρ := rho L
  chart := fun p e he hx => by
    obtain ⟨ι, h1, h2, h3⟩ := chart_form H L hk p he hx
    refine ⟨ι, h1, h2, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact Submodule.subset_span (h3 v hv)

/-- **the marked cover is proper over `M` modulo its deck group** ("The intrinsic immersion is
proper", tex 1006–1007, [EMM15, Definitions 1.1–1.2]) -/
theorem markedCover_proper (H : Setting (abelianPeriodDim g m) μ.support n Om)
    (hW : Module.finrank ℝ W = n) (L : LinModel W Om R) (hk : IsLocallyConstant k)
    (hks : ∀ (S : GZ (abelianPeriodDim g m)) p, k (S • p) = S • k p)
    (p₀ : MtSet μ.support W Om k k₀)
    (hsupp : μ.support ⊆ closure (MulAction.orbit SL(2, ℝ) (prM p₀)))
    (K : Set (unitAreaLocus A)) (hK : IsCompact K) :
    ∃ C : Set (markedCover (κ := κ) H hW L hk hks p₀ hsupp).Mt, IsCompact C ∧
      ∀ p, (markedCover (κ := κ) H hW L hk hks p₀ hsupp).pr p ∈ K →
        ∃ γ : (markedCover (κ := κ) H hW L hk hks p₀ hsupp).Γ, γ • p ∈ C := by
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨C, hC, hCs, h⟩ := proper (k₀ := k₀) H hW hk hks hK
  refine ⟨(Subtype.val ⁻¹' C : Set (MtSet μ.support W Om k k₀)),
    Topology.IsInducing.subtypeVal.isCompact_preimage' hC (by rw [Subtype.range_coe]; exact hCs),
    fun p hp => ?_⟩
  obtain ⟨S, hS', h1⟩ := h p.1 p.2 _ hp rfl
  exact ⟨⟨S, hS'⟩, h1⟩

end Cover

end Sat19Com
end RationalBilliards
