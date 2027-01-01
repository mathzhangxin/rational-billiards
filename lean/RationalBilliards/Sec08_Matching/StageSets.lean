/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.RetainedRegularPoints
import RationalBilliards.Sec11_Relative.PartnerBranches
import RationalBilliards.MarkedCover.RegularSectionForLaw
import RationalBilliards.Sec09_Counting.DiscreteMessageCode
import RationalBilliards.Sec11_Relative.RetainedSourceLosses

/-!
# The sets and the indices of a discrete stage

Paper, tex 1946–1957, 2848, 2926–2957, 3101–3150, 3677–3679.

* `exists_terminal`: the terminal compact set `Ct` with an inner compact set `Ct₀` of small loss:
  the partner of a source over `Ct₀` ends in `Ct` ("the computed endpoints lie strictly inside the
  enlarged chart", tex 3146).  The multiple-branch locus is closed, so good points of the regular
  open set of the section have compact neighbourhoods of good points;
* `flatTr_eq`: the flat transport to the terminal point is the matrix `trMat` of the marked lift;
* `exists_pix_uniform`: the patch index, with one bound of its values for all constants `K`,
  refined by the cells of a bounded vector of the label;
* `exists_retReg_over`: an admissible compact restriction containing all visits over a compact set
  of marked points.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat16Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat15Disc DiscreteAssembly StageDiscV7
open StageIncV3 Disc38AbsTest Sat12Disc Sat15Com Sat10Inc Sat7DiscMsg StratumDisc2
open Thm18.Cover Thm18.Cover.FlatBundle Sat9Sec ChartRestStage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **The terminal sets** (C, constructed; tex 1951, 3146, 3677–3679): `Ct₀` of loss `< ε`, the
marked lifts of its points in the compact set `L`; `Vt` an open neighbourhood of `L`, and the points
with marked lift in `Vt` lie in the compact set `Ct` of good points -/
theorem exists_terminal {G : Cover (g := g) (κ := κ) μ} (FI : FlatInputs G)
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] (h : SecRegAt G ν)
    (hν : ∀ᵐ x ∂ν, x ∈ G.good) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (Ct Ct₀ : Set (unitAreaLocus A)) (L Vt : Set G.Mt), IsCompact Ct ∧ Ct ⊆ G.good ∧
      IsCompact Ct₀ ∧ Ct₀ ⊆ Ct ∧ IsCompact L ∧ L ⊆ interior (fdom G) ∧ IsOpen Vt ∧ L ⊆ Vt ∧
      (∀ x ∈ Ct₀, G.sec x ∈ L) ∧ ν Ct₀ᶜ < ε ∧ ∀ x ∈ μ.support, G.sec x ∈ Vt → x ∈ Ct := by
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨U, h1, -, h3, h4⟩ := h
  have hcl : IsClosed μ.support := Measure.isClosed_support (μ := μ)
  have hΩ : IsOpen G.Ωs := (G.isClosed_multBranch FI.proper).isOpen_compl
  have hU' : IsOpen (U ∩ G.Ωs) := h1.inter hΩ
  have hm : MeasurableSet (U ∩ G.Ωs ∩ μ.support) := hU'.measurableSet.inter hcl.measurableSet
  obtain ⟨Ct₀, hsub, hCt₀, hlt⟩ := hm.exists_isCompact_lt_add (measure_ne_top ν _) hε
  obtain ⟨Kn, hKn, hK1, hK2⟩ := exists_compact_between hCt₀ hU' fun x hx => (hsub hx).1
  have hsupp : Ct₀ ⊆ U ∩ μ.support := fun x hx => ⟨(hsub hx).1.1, (hsub hx).2⟩
  refine ⟨Kn ∩ μ.support, Ct₀, G.sec '' Ct₀, G.pr ⁻¹' interior Kn, hKn.inter_right hcl,
    fun x hx => ⟨(hK2 hx.1).2, hx.2⟩, hCt₀, fun x hx => ⟨interior_subset (hK1 hx), (hsub hx).2⟩,
    hCt₀.image_of_continuousOn (h4.mono hsupp), ?_, isOpen_interior.preimage G.pr_cont, ?_,
    fun x hx => mem_image_of_mem _ hx, ?_, fun x hx hV => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (fdom_mem_nhds h1 h4 (hsupp hx).1 (hsupp hx).2)
  · rintro _ ⟨x, hx, rfl⟩
    show G.pr (G.sec x) ∈ interior Kn
    rw [G.pr_sec x (hsub hx).2]; exact hK1 hx
  · have e0 : ν (U ∩ G.Ωs ∩ μ.support)ᶜ = 0 := by
      refine measure_mono_null (t := Uᶜ ∪ G.goodᶜ) (fun x hx => ?_)
        (measure_union_null h3 (ae_iff.1 hν))
      by_contra hc
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hc
      exact hx ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩
    have e1 : Ct₀ᶜ ⊆ ((U ∩ G.Ωs ∩ μ.support) \ Ct₀) ∪ (U ∩ G.Ωs ∩ μ.support)ᶜ := fun x hx => by
      by_cases h : x ∈ U ∩ G.Ωs ∩ μ.support
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr h
    calc ν Ct₀ᶜ ≤ ν ((U ∩ G.Ωs ∩ μ.support) \ Ct₀) + ν (U ∩ G.Ωs ∩ μ.support)ᶜ :=
          (measure_mono e1).trans (measure_union_le _ _)
      _ = ν (U ∩ G.Ωs ∩ μ.support) - ν Ct₀ := by
          rw [e0, add_zero, measure_sdiff hsub hCt₀.measurableSet.nullMeasurableSet
            (measure_ne_top ν _)]
      _ < ε := by
          refine ENNReal.sub_lt_of_lt_add (measure_mono hsub) ?_
          rwa [add_comm] at hlt
  · have hV' : G.pr (G.sec x) ∈ interior Kn := hV
    rw [G.pr_sec x hx] at hV'
    exact ⟨interior_subset hV', hx⟩

/-- **the flat transport to the terminal point is the matrix of the marked lift** (tex 1633,
2994–2995) -/
theorem flatTr_eq (G : Cover (g := g) (κ := κ) μ) (j : ℕ) {ω : unitAreaLocus A} (hω : ω ∈ G.good) :
    Sat8Depth.flatTr G j 0 ω =
      G.ρabs (Sat13Rel.trMat G j (G.sec (SL2.aSL (-(j : ℝ)) • ω)))⁻¹ := by
  set x := SL2.aSL (-(j : ℝ)) • ω with hx
  have hxg : x ∈ G.good := (G.smul_mem_good_iff _ _).2 hω
  have h1 : Sat13Rel.trMat G j (G.sec x) = G.deckElt (SL2.aSL (j : ℝ)) x := by
    refine (G.deckElt_unique hxg ?_).symm
    have h2 : G.pr (SL2.aSL (j : ℝ) • G.sec x) = SL2.aSL (j : ℝ) • x := by
      rw [G.pr_smul, G.pr_sec x hxg.2]
    have h3 := Sat10Rel.mk_spec (p := SL2.aSL (j : ℝ) • G.sec x)
      (by rw [h2]; exact (G.smul_mem_good_iff _ _).2 hxg)
    rw [h2] at h3
    exact h3
  rw [Sat8Depth.flatTr, h1]
  simp only [Nat.cast_zero, sub_zero]
  rfl

section Ind

variable (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p)

/-- `prD` for a bare dimension -/
noncomputable def genD {d : ℕ} (h : d = G.V.dV) (a : ℕ × P.𝒜) : Fin (d * d) → ℝ :=
  projCoord rfl (planeOf G P h a)

/-- `prA` for a bare dimension -/
noncomputable def genA {d : ℕ} (h : d = G.V.dV) (a : ℕ × P.𝒜) : Fin (d * d) → ℝ :=
  projCoord rfl ((planeOf G P h a).map
    ((absProj G).submatrix (finCongr h) (finCongr h)).mulVecLin)

lemma genD_congr {d d' : ℕ} (h : d = G.V.dV) (h' : d' = G.V.dV) {a a' : ℕ × P.𝒜} {ρ : ℝ}
    (H : ∀ i, |genD G P h a i - genD G P h a' i| ≤ ρ) :
    ∀ i, |genD G P h' a i - genD G P h' a' i| ≤ ρ := by
  subst h; subst h'; exact H

lemma genA_congr {d d' : ℕ} (h : d = G.V.dV) (h' : d' = G.V.dV) {a a' : ℕ × P.𝒜} {ρ : ℝ}
    (H : ∀ i, |genA G P h a i - genA G P h a' i| ≤ ρ) :
    ∀ i, |genA G P h' a i - genA G P h' a' i| ≤ ρ := by
  subst h; subst h'; exact H

variable {G P}

/-- the patch condition depends on `K` only through its dimension -/
lemma pixOK_congr {K K' : DiscreteConstants} {hd : K.d = G.V.dV} (hd' : K'.d = G.V.dV)
    {pG : P.𝒜 → ℕ} {𝒢 : Set (ℕ × P.𝒜)} {Rb ρ : ℝ} {pix : ℕ × P.𝒜 → ℕ}
    (h : PixOK G P hd pG 𝒢 Rb ρ pix) : PixOK G P hd' pG 𝒢 Rb ρ pix :=
  ⟨h.hpG, fun a a' e ha hr => by
    obtain ⟨h1, h2, h3, h4⟩ := h.hcl a a' e ha hr
    exact ⟨h1, genD_congr G P hd hd' h2, genA_congr G P hd hd' h3, h4⟩⟩

variable (G P)

/-- **The patch index** (C, constructed; tex 2848, 3063, 3180): finitely many values, their number
`Np` before the constants `K`; it refines the cells of side `ρ` of a Borel vector `ln` of the label
-/
theorem exists_pix_uniform {pG : P.𝒜 → ℕ} (hpG : Measurable pG) (hfin : (range pG).Finite)
    {𝒢 : Set (ℕ × P.𝒜)} (h𝒢 : MeasurableSet 𝒢) (Rb : ℝ) {n : ℕ} {ln : ℕ × P.𝒜 → Fin n → ℝ}
    (hln : Measurable ln) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (Np : ℕ) (pix : ℕ × P.𝒜 → ℕ), Measurable pix ∧ (∀ a, pix a < Np) ∧
      (∀ a a', pix a = pix a' → (∀ k, |ln a k| ≤ 1) → ∀ k, |ln a k - ln a' k| ≤ ρ) ∧
      ∀ (K : DiscreteConstants) (hd : K.d = G.V.dV), PixOK G P hd pG 𝒢 Rb ρ pix := by
  classical
  let K₀ : DiscreteConstants :=
    { d := G.V.dV, m := 0, B := 0, q := 0, ρb := 1, a₀ := 1 / 4, C := 0, C₀ := 0, KJ := 1,
      Crest := 0, Cinc := 1, Cgap := 0, hB := le_rfl, hρb := one_pos, ha₀ := by norm_num,
      ha₀' := by norm_num, hC := le_rfl, hC₀ := le_rfl, hKJ := one_pos, hCrest := le_rfl,
      hCinc := one_pos }
  obtain ⟨N₁, π₁, h1, h2, h3⟩ := exists_pix G P (K := K₀) rfl hpG hfin h𝒢 Rb hρ
  let U : Set (ℕ × P.𝒜) := {a | ∀ k, |ln a k| ≤ 1}
  have hU : MeasurableSet U := by
    have : U = ⋂ k, {a | |ln a k| ≤ 1} := by ext a; simp [U]
    rw [this]
    exact MeasurableSet.iInter fun k => measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pi_apply k).comp hln)) measurable_const
  let f : ℕ × P.𝒜 → ℕ × ℕ × (Fin n → ℤ) := fun a =>
    (π₁ a, if a ∈ U then (1, cellZ ρ (ln a)) else (0, 0))
  have hf : Measurable f := h1.prodMk (Measurable.ite hU
    (measurable_const.prodMk (measurable_cellZ ρ hln)) measurable_const)
  have hrf : (range f).Finite := by
    have e1 := finite_cells (r := n) (ρ := ρ) (R := 1)
    refine ((Set.finite_Iio N₁).prod (((Set.finite_singleton 1).prod e1).union
      (Set.finite_singleton (0, 0)))).subset ?_
    rintro _ ⟨a, rfl⟩
    refine ⟨h2 a, ?_⟩
    show (if a ∈ U then (1, cellZ ρ (ln a)) else (0, 0)) ∈ _
    split_ifs with h
    · exact Or.inl ⟨rfl, _, h, rfl⟩
    · exact Or.inr rfl
  obtain ⟨Np, pix, k1, k2, k3⟩ := exists_finIdx hf hrf
  have key : PixOK G P (K := K₀) rfl pG 𝒢 Rb ρ pix :=
    ⟨fun a a' h => h3.hpG a a' (congrArg Prod.fst (k3 a a' h)),
      fun a a' h => h3.hcl a a' (congrArg Prod.fst (k3 a a' h))⟩
  refine ⟨Np, pix, k1, k2, fun a a' h ha => ?_, fun K hd => pixOK_congr hd key⟩
  have h4 : (if a ∈ U then (1, cellZ ρ (ln a)) else (0, 0)) =
      if a' ∈ U then (1, cellZ ρ (ln a')) else (0, 0) := congrArg Prod.snd (k3 a a' h)
  rw [ite_eq_left (show a ∈ U from ha)] at h4
  by_cases h5 : a' ∈ U
  · rw [ite_eq_left h5] at h4
    exact abs_sub_le_of_cellZ hρ (congrArg Prod.snd h4)
  · rw [ite_eq_right h5] at h4
    exact absurd (congrArg Prod.fst h4) one_ne_zero

end Ind

section Vis

variable {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the sources whose visit `j` keeps the margin `η` in its cube, if the cube is full -/
def marG (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (η : ℝ) (j : ℕ) : Set (unitAreaLocus A) :=
  {ω | PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ hitD D Wf (cubeReadD D).full (fun _ => univ) j →
    (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 ∈ Sat15Rel.marSet p η}

/-- **the loss of the margin at one visit** (tex 2945, 3678–3679) -/
theorem measure_marG_le (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (I7 : Sec7Inputs I.G) (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))) (η : ℝ) (j : ℕ) :
    stageMeas ν lab S (marG D Wf η j)ᶜ ≤ ENNReal.ofReal (2 * p * η) := by
  have h := Sat15Rel.margin_loss_le D Wf (S := S) (Gd := fun _ : ℕ =>
      (univ : Set (unitAreaLocus A)))
    I7 (cubeReadD D).measurableSet_full subset_rfl
    (fun _ => Eventually.of_forall fun _ => trivial) (fun _ => MeasurableSet.univ) hL hSm
    hfacts η j
  refine le_trans (measure_mono ?_) h
  intro ω hω
  simp only [marG, mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at hω
  exact hω

/-- **an admissible compact restriction that contains all visits over a compact set `Kb` of
interior points of the fundamental domain** (tex 2943–2957) -/
theorem exists_retReg_over (GD : GeomData I) (hΦb : PhiLocBdd I.G) (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {Kb : Set I.G.Mt} (hK : IsCompact Kb)
    (hKf : Kb ⊆ interior (fdom I.G)) :
    ∃ Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)), RetReg (atl D Wf) Kr ∧
      ∀ j ω, ω ∈ goodAt I.G j → I.G.sec (SL2.aSL (-(j : ℝ)) • ω) ∈ Kb →
        PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kr := by
  obtain ⟨K₀, hK₀, h⟩ := D.plaqueProper hΦb GD.sec_bdd Wf _ (hK.image I.G.pr_cont)
  refine ⟨_, ⟨K₀, Kb, hK₀, hK, hKf, rfl⟩, fun j ω hg hb => ?_⟩
  have hs : SL2.aSL (-(j : ℝ)) • ω ∈ μ.support := (I.G.smul_mem_support_iff _ _).2 hg.1
  have hp : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.pr '' Kb := ⟨_, hb, I.G.pr_sec _ hs⟩
  have e : (atl D Wf).earlyPt j ω = (atl D Wf).rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
    simp [PlaqueAtlas.earlyPt, hg]
  refine ⟨?_, ?_⟩
  · show (atl D Wf).earlyPt j ω ∈ K₀
    rw [e]; exact h _ hp hs hg.2
  · show I.G.pr ((atl D Wf).plaqueEv ((atl D Wf).earlyPt j ω)) ∈ I.G.pr '' Kb
    rw [(atl D Wf).plaqueEv_earlyPt hg, I.G.pr_sec _ hs]; exact hp

end Vis

end Sat16Com
end RationalBilliards
