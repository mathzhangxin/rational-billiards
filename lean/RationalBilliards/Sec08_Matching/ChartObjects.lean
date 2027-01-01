/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ExperimentSources
import RationalBilliards.Sec07_Leaves.F77_EnlargedMeasures

/-!
# The chart objects of Section 8.1 on the marked cover

`PlaqueAtlas` (Definition 8.1): a plaque is a coset of the stage subspace `W(b) = D ∩ y^⊥` in a
section, read by a label and a coordinate; `ThetaM`: the measure `Θ_q` of (7.7) at a point of the
cover; the data of Lemma 8.4 at a pair of points.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal MatrixGroups CompactlySupported

namespace RationalBilliards
namespace StratumCharts

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-! ## Plaques -/

/-- **A plaque atlas of one stage on the marked cover** (Definition 8.1, (8.section), Section
8.1 "Boxes and averages").  `Wf b` is the stage subspace `W = D ∩ y^⊥` of the complete component
`b`, in the coordinates `y^⊥ ≅ ℝ^{dV-1}` of the parametrization `Φ_b` of Lemma 7.2 (on the
stratum: `gWpos … ℓ η` / `gWneg … k η`).  Fields:
* `𝒜` (D): "Denote by `𝒜` the standard Borel space of plaque data `a` ...; one may take the
  ambient product of row, component, probability, plane and frame spaces" (tex 2885–2888);
* `cmp`, `hcmp` (D): "The plaque label `a` of a point consists of ... its marked component"
  (Definition 8.1, tex 2518–2520): the component of a plaque, measurable;
* `w₀`, `Lsec`, `hLinj` (D): the plaque is the `W`-coset through `w₀(a)` with
  coordinates `x ↦ w₀(a) + L_a x`, `L_a : ℝ^p ≃ W(b(a))`: "The plane `D` records that section at
  fixed `y` by `x ∈ D, Ω(x,y) = 1`" (tex 2510–2512), "write the old section in affine
  coordinates `x = x_*(a) + L 𝖴(a) z`" with "`𝖴(a)` an isometric frame of `D ∩ y^⊥`"
  (tex 2963–2967);
* `hev` (G): the point of a plaque at a section coordinate depends measurably on both ("the
  evaluation map `(p, w) ↦ Φ_p(w)` on it is Borel", Lemma 7.2, tex 2216);
* `rd`, `hrd` (D): the plaque reading of a point of the cover (label and coordinate), measurable;
* `hrd_ev` (G): every point of a complete component lies on its plaque at its coordinate ("Thus
  any inner point is covered", tex 2952; the plaques of a component partition it, Lemma 7.2:
  `Φ_b` is onto the component);
* `out`, `hout` (D): a junk plaque datum for points of incomplete components ("define unused
  values arbitrarily", tex 2888). -/
structure PlaqueAtlas (G : Cover (g := g) (κ := κ) μ)
    (Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)) (p : ℕ) where
  𝒜 : Type
  [m𝒜 : MeasurableSpace 𝒜]
  [t𝒜 : TopologicalSpace 𝒜]
  [p𝒜 : PolishSpace 𝒜]
  [b𝒜 : BorelSpace 𝒜]
  [n𝒜 : Nonempty 𝒜]
  cmp : 𝒜 → G.Cmp
  hcmp : Measurable cmp
  w₀ : 𝒜 → Fin (G.V.dV - 1) → ℝ
  Lsec : 𝒜 → (Fin p → ℝ) →ₗ[ℝ] (Fin (G.V.dV - 1) → ℝ)
  hLinj : ∀ a, Function.Injective (Lsec a)
  hev : Measurable fun y : 𝒜 × (Fin p → ℝ) => G.Φ (cmp y.1) (w₀ y.1 + Lsec y.1 y.2)
  rd : G.Mt → 𝒜 × (Fin p → ℝ)
  hrd : Measurable rd
  hrd_ev : ∀ q, G.comp q ∈ G.completeC →
    cmp (rd q).1 = G.comp q ∧ G.Φ (cmp (rd q).1) (w₀ (rd q).1 + Lsec (rd q).1 (rd q).2) = q
  out : 𝒜 × (Fin p → ℝ)
  hout : cmp out.1 ∉ G.completeC

attribute [instance] PlaqueAtlas.m𝒜 PlaqueAtlas.t𝒜 PlaqueAtlas.p𝒜 PlaqueAtlas.b𝒜
  PlaqueAtlas.n𝒜

/-- the good sources at time `-j`: in the support and with complete marked earlier lift -/
def goodAt (G : Cover (g := g) (κ := κ) μ) (j : ℕ) : Set (unitAreaLocus A) :=
  {ω | ω ∈ μ.support ∧ G.comp (G.sec (SL2.aSL (-(j : ℝ)) • ω)) ∈ G.completeC}

lemma measurableSet_goodAt (G : Cover (g := g) (κ := κ) μ) (j : ℕ) :
    MeasurableSet (goodAt G j) := by
  show MeasurableSet (μ.support ∩
    ((fun ω => G.comp (G.sec (SL2.aSL (-(j : ℝ)) • ω))) ⁻¹' G.completeC))
  refine (Measure.isClosed_support (μ := μ)).measurableSet.inter ?_
  have hm : Measurable fun ω : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • ω :=
    (continuous_const_smul _).measurable
  exact (G.measurable_comp.comp (G.sec_meas.comp hm)) G.measurableSet_completeC

namespace PlaqueAtlas

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ} (P : PlaqueAtlas G Wf p)

/-- the point of the cover with plaque label `a` and section coordinate `x`: `Φ_{b(a)}(w₀ + L_a x)`
(this is also the **center map** of the earlier points) -/
noncomputable def plaqueEv (y : P.𝒜 × (Fin p → ℝ)) : G.Mt :=
  G.Φ (P.cmp y.1) (P.w₀ y.1 + P.Lsec y.1 y.2)

lemma measurable_plaqueEv : Measurable P.plaqueEv := P.hev

/-- the hit region in plaque coordinates: plaque data in complete components -/
def hitReg : Set (P.𝒜 × (Fin p → ℝ)) := {y | P.cmp y.1 ∈ G.completeC}

lemma measurableSet_hitReg : MeasurableSet P.hitReg :=
  (P.hcmp.comp measurable_fst) G.measurableSet_completeC

lemma out_notMem : P.out ∉ P.hitReg := P.hout

lemma comp_plaqueEv {y : P.𝒜 × (Fin p → ℝ)} (hy : y ∈ P.hitReg) :
    G.comp (P.plaqueEv y) = P.cmp y.1 :=
  G.comp_Φ _ hy _

/-! ## Earlier points and transport to time zero -/

open Classical in
/-- **The earlier point `(a, x)` of a source at time `-j`** (tex 2910: "At a source
`ω = (a, x)`"): the plaque reading of the marked lift `sec(a_{-j} ω)`; the junk datum off the
good sources. -/
noncomputable def earlyPt (j : ℕ) (ω : unitAreaLocus A) : P.𝒜 × (Fin p → ℝ) :=
  if ω ∈ goodAt G j then P.rd (G.sec (SL2.aSL (-(j : ℝ)) • ω)) else P.out

lemma measurable_earlyPt (j : ℕ) : Measurable (P.earlyPt j) := by
  classical
  have hm : Measurable fun ω : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • ω :=
    (continuous_const_smul _).measurable
  exact Measurable.ite (measurableSet_goodAt G j) (P.hrd.comp (G.sec_meas.comp hm))
    measurable_const

/-- **Transport to time zero** (tex 2910–2911: "the trajectory ... is determined by transport to
time zero"): `θ_j(a, x) = a_j · pr(ev(a, x))`. -/
noncomputable def toZero (j : ℕ) (y : P.𝒜 × (Fin p → ℝ)) : unitAreaLocus A :=
  SL2.aSL (j : ℝ) • G.pr (P.plaqueEv y)

lemma measurable_toZero (j : ℕ) : Measurable (P.toZero j) :=
  (continuous_const_smul _).measurable.comp (G.pr_cont.measurable.comp P.measurable_plaqueEv)

lemma earlyPt_mem_iff (j : ℕ) (ω : unitAreaLocus A) :
    P.earlyPt j ω ∈ P.hitReg ↔ ω ∈ goodAt G j := by
  classical
  unfold earlyPt
  split_ifs with h
  · simp only [h, iff_true]
    show P.cmp (P.rd _).1 ∈ G.completeC
    rw [(P.hrd_ev _ h.2).1]
    exact h.2
  · simp only [h, iff_false]
    exact P.out_notMem

/-- **At a hit the center of the earlier point is the actual marked earlier point**
`sec(a_{-j} ω)`. -/
lemma plaqueEv_earlyPt {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ goodAt G j) :
    P.plaqueEv (P.earlyPt j ω) = G.sec (SL2.aSL (-(j : ℝ)) • ω) := by
  classical
  simp only [earlyPt, h, ↓reduceIte]
  exact (P.hrd_ev _ h.2).2

/-- **`θ_j ∘ ι_j = id` on the hits** (the field `hθ` of `ChartInputs`, proved). -/
theorem toZero_earlyPt (j : ℕ) (ω : unitAreaLocus A) (h : P.earlyPt j ω ∈ P.hitReg) :
    P.toZero j (P.earlyPt j ω) = ω := by
  rw [P.earlyPt_mem_iff] at h
  unfold toZero
  rw [P.plaqueEv_earlyPt h, G.pr_sec _ ((G.smul_mem_support_iff _ _).2 h.1), smul_smul,
    SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]

/-- **The hits are almost sure** (the field `hHc_ae` of `ChartInputs`, proved): if `ν` lives on
`M = supp μ` and almost every point has all its marked lifts in complete components, then almost
every source has a complete marked earlier point at time `-j` (Lemma 7.7: `a_t` maps complete
components to complete components, the field `complete_τa` of `Cover`). -/
theorem earlyPt_mem_ae (ν : Measure (unitAreaLocus A)) (hνM : ν (μ.support)ᶜ = 0)
    (hC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC) (j : ℕ) :
    ν (P.earlyPt j ⁻¹' P.hitRegᶜ) = 0 := by
  have hM : ∀ᵐ x ∂ν, x ∈ μ.support := measure_eq_zero_iff_ae_notMem.1 hνM |>.mono
    fun x hx => by simpa using hx
  rw [← compl_mem_ae_iff, preimage_compl, compl_compl]
  filter_upwards [hM, hC] with ω hω hCω
  rw [mem_preimage, P.earlyPt_mem_iff]
  refine ⟨hω, ?_⟩
  set q := G.sec (SL2.aSL (-(j : ℝ)) • ω)
  have hq : G.pr (SL2.aSL (j : ℝ) • q) = ω := by
    rw [G.pr_smul, G.pr_sec _ ((G.smul_mem_support_iff _ _).2 hω), smul_smul, SL2.aSL_mul,
      add_neg_cancel, SL2.aSL_zero, one_smul]
  have h1 := G.complete_τa (-(j : ℝ)) _ (hCω _ hq)
  rwa [← G.comp_a, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul] at h1

end PlaqueAtlas

/-! ## The enlarged centered measures: one family for all labels -/

section Theta

variable (G : Cover (g := g) (κ := κ) μ)

/-- **The label of a point is read off on the counting lift**: a property of almost every point
of `η` holds at the projection of almost every point of the counting lift `lift η` ("Measures
are lifted by counting sheets", tex 2186–2187; from the counting formula `lift_apply`). -/
theorem ae_lift_of_ae (η : Measure (unitAreaLocus A)) {Pr : unitAreaLocus A → Prop}
    (h : ∀ᵐ x ∂η, Pr x) : ∀ᵐ q ∂(G.lift η), Pr (G.pr q) := by
  obtain ⟨T, hsub, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hpre : MeasurableSet (G.pr ⁻¹' T) := G.pr_cont.measurable hTm
  have h0 : G.lift η (G.pr ⁻¹' T) = 0 := by
    rw [G.lift_apply η _ hpre]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hT0] with x hx
    have he : G.pr ⁻¹' {x} ∩ G.pr ⁻¹' T = ∅ := by
      ext q
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      intro hq hqT
      exact hx (hq ▸ hqT)
    rw [he, Set.encard_empty]
    rfl
  rw [ae_iff]
  exact measure_mono_null (fun q hq => hsub hq) h0

/-- **The label of the projection is the label itself, `lift η`-almost surely** (`hL.atom`:
"the labels are concentrated on their atoms", Definition 2.4). -/
theorem ae_lift_lab_eq (lab : unitAreaLocus A → Measure (unitAreaLocus A)) {z : unitAreaLocus A}
    (hz : ∀ᵐ x ∂(lab z), lab x = lab z) : ∀ᵐ q ∂(G.lift (lab z)), lab (G.pr q) = lab z :=
  ae_lift_of_ae G (lab z) hz

variable {B : Type*} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] {w : ℕ}

/-- **The enlarged centered measure `Θ_q` of (7.7) at a point `q` of the cover, one family for
all labels**: the bump extraction of the leaf measure of the enlarged disintegration of the
label of `q` (`lcL η` is the leaf family of `lift η`, `qc` the enlarged coset map, `Ψ q` the
coordinates of the normalized enlarged coset of `q`; Measures77 `theta77`). -/
noncomputable def ThetaM (φ : (Fin w → ℝ) → ℝ≥0∞)
    (Ψ : G.Mt → (ℝ × ℝ × Q) × (Fin w → ℝ) → G.Mt) (qc : G.Mt → B)
    (lcL : Measure (unitAreaLocus A) → B → Measure G.Mt)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (q : G.Mt) : Measure (ℝ × ℝ × Q) :=
  Meas77.theta77 φ (Ψ q) (lcL (lab (G.pr q)) (qc q))

instance (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : G.Mt → (ℝ × ℝ × Q) × (Fin w → ℝ) → G.Mt)
    (qc : G.Mt → B) (lcL : Measure (unitAreaLocus A) → B → Measure G.Mt)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (q : G.Mt) :
    IsFiniteMeasureOnCompacts (ThetaM G φ Ψ qc lcL lab q) := by
  unfold ThetaM; infer_instance

end Theta

/-! ## Degeneracy test: the remaining chart fields can be filled degenerately -/

section Degenerate

open StratumSkel StratumDisc

/-- **A configuration of Lemma 8.4 with `b_j = b_j' = 1`** (one-dimensional spaces, `G = G' = 0`,
`T = id`, `H = 0`): every field of `DepthConfig` is satisfied.  Used in the degeneracy test. -/
noncomputable def trivialDepthConfig : DepthConfig ℝ ℝ where
  T := ContinuousLinearMap.id ℝ ℝ
  H := 0
  lam := 0
  q := 1
  G := ⊥
  G' := ⊥
  LL := ⊥
  LL' := ⊥
  b := 1
  b' := 1
  hbpos := one_pos
  hq := by simp
  hb := by simp
  hb' := by simp
  hG' := fun x => by simp
  γ := 0
  η := 0
  hγ := fun g hg => by
    rw [Submodule.mem_bot] at hg
    simp [hg]
  hη := by simp
  hη0 := le_rfl
  hη1 := one_pos
  Cq := 1
  Cp := 1
  g₀ := 0
  gL := 0
  ε := 0
  κ := 0
  hg₀ := le_rfl
  hgL := le_rfl
  hκ0 := le_rfl
  hCq := by simp
  hCp := by simp
  hε := by simp
  hG₀ := fun a ha => ⟨0, Submodule.zero_mem _, by simp [(Submodule.mem_bot ℝ).1 ha]⟩
  hG₀' := fun a ha => ⟨0, Submodule.zero_mem _, by simp [(Submodule.mem_bot ℝ).1 ha]⟩
  hL := fun a ha => ⟨0, Submodule.zero_mem _, by simp [(Submodule.mem_bot ℝ).1 ha]⟩
  hL' := fun a ha => ⟨0, Submodule.zero_mem _, by simp [(Submodule.mem_bot ℝ).1 ha]⟩
  hangle := fun u hu l hl => by
    simp only [Submodule.map_bot, Submodule.mem_bot] at hu hl
    simp [hu, hl]
  hsmall₁ := by norm_num
  hsmall₂ := by simp
  hsmall := by norm_num

lemma trivialDepthConfig_b : trivialDepthConfig.b = 1 := rfl

lemma trivialDepthConfig_b' : trivialDepthConfig.b' = 1 := rfl

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ}

end Degenerate

end StratumCharts
end RationalBilliards
