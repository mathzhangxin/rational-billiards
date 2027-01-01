/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.LocallyBoundedEvaluation
import RationalBilliards.MarkedCover.RegularBorelSection
import RationalBilliards.MarkedCover.RegularSectionForLaw
import RationalBilliards.Sec07_Leaves.ComponentConsequences

/-!
# The components, the section and the lifts of the marked cover

From the developing map and the deck group of the marked cover: the Borel index of the components
(tex 2355–2362), the complete components as "a Borel union of entire components" (tex 2249–2257),
the parametrization of a complete component by its section (Lemma 7.2, tex 2207–2216), the action
of `a_t` on the components (tex 2392–2393), and a Borel section (tex 2524, 2937–2955). Together
they form the structure `Thm18.Cover`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Sat9Top

open Dynamics Moduli Thm18 SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- **The geometry of the marked cover of `M = supp μ`**: the fields of `Thm18.Cover` that are not
constructed here (same text, classes and tex lines).  "(G)" geometric input, "(D)" definition. -/
structure CoverCore [hS : IsAbelianStratum g κ A] (μ : Measure (unitAreaLocus A)) where
  /-- (D) The linear model of the row tangent space `V`, of `K` and of `Ω` (`VModel`). -/
  V : VModel
  /-- (G) The marked cover `M̃`: "for disintegration, a connected marked covering with globally
  defined period rows, for example a universal cover" (tex 2184–2186).  **The example is excluded
  here**: with the action `actMt` of `SL(2, ℝ)` itself, `M̃` is not simply connected (the closed
  path `θ ↦ r_θ p`, `0 ≤ θ ≤ 2π`, winds once in the tautological plane; checked in Lean when
  `V.N = 2`, read in general).  The cover meant is the one with trivial flat holonomy on
  `H¹(S, Σ; ℝ)`: marked surfaces of the finite cover, modulo change of marking acting trivially
  on `H¹(S, Σ)`.  There "a full rotation by `2π` returns the original marking" (tex 990), and the
  period rows are globally defined. -/
  Mt : Type
  /-- (D) `M̃` is not empty ("a connected marked covering", tex 2184–2185). -/
  [neMt : Nonempty Mt]
  /-- (D) -/
  [topMt : TopologicalSpace Mt]
  /-- (G) `M̃` is Hausdorff (used in the proof of Lemma 7.2, tex 2240: "by the Hausdorff
  property"). -/
  [t2Mt : T2Space Mt]
  /-- (G) `M̃` is second countable (countable atlas and countable deck group, tex 2184–2187). -/
  [scMt : SecondCountableTopology Mt]
  /-- (D) the Borel σ-algebra. -/
  [measMt : MeasurableSpace Mt]
  /-- (D) -/
  [borelMt : BorelSpace Mt]
  /-- (G) The lifted action of `SL(2, ℝ)` on `M̃`: "Paths in the group lift by continuation, and a
  full rotation by `2π` returns the original marking" (tex 989–990).  This is a condition on the
  cover: on a universal cover only the universal covering group of `SL(2, ℝ)` acts (see `Mt`). -/
  [actMt : MulAction SL(2, ℝ) Mt]
  /-- (G) the lifted action is jointly continuous. -/
  act_cont : Continuous fun q : SL(2, ℝ) × Mt => q.1 • q.2
  /-- (D) the covering projection `M̃ → M` (into the unit-area locus). -/
  pr : Mt → unitAreaLocus A
  /-- (D) -/
  pr_cont : Continuous pr
  /-- (D) `M̃` lies over `M = supp μ`. -/
  pr_mem : ∀ p, pr p ∈ μ.support
  /-- (D) `M̃` covers all of `M`. -/
  pr_surj : ∀ x ∈ μ.support, ∃ p, pr p = x
  /-- (G) the lifted action lifts the action downstairs (tex 989). -/
  pr_smul : ∀ (h : SL(2, ℝ)) (p : Mt), pr (h • p) = h • pr p
  /-- (D) the deck group: "Deck matrices form a countable system" (tex 2187). -/
  Γ : Type
  /-- (D) -/
  [grpΓ : Group Γ]
  /-- (G) countability of the deck group (tex 2187). -/
  [countΓ : Countable Γ]
  /-- (D) -/
  [actΓ : MulAction Γ Mt]
  /-- (D) deck transformations are homeomorphisms. -/
  deck_cont : ∀ γ : Γ, Continuous fun p : Mt => γ • p
  /-- (G) the deck group acts freely (torsion-free level structure with labelled zeros, tex 753,
  986). -/
  deck_free : ∀ (γ : Γ) (p : Mt), γ • p = p → γ = 1
  /-- (D) deck transformations preserve the projection. -/
  pr_deck : ∀ (γ : Γ) (p : Mt), pr (γ • p) = pr p
  /-- (G) deck transformations commute with the lifted action (both are induced by
  post-composition of charts, resp. change of marking). -/
  deck_comm : ∀ (γ : Γ) (h : SL(2, ℝ)) (p : Mt), γ • h • p = h • γ • p
  /-- (G)/(external) **Almost every point of `M` has a single branch, and the cover is normal**:
  the lifts of `μ`-almost every point form one deck orbit.  This contains two facts.  (i) Single
  branch: "Its multiple-branch set can be discarded on every limit considered here.  Indeed, this
  set is closed, invariant, and locally a finite union of proper intersections in the period
  charts" (tex 1008–1011); proper affine loci are `μ`-null [EMM15]. (ii) Over a single-branch point
  the deck group is transitive on the fibre, that is, `M̃` is a normal cover of the branch; the
  field fails for every proper subgroup of the deck group.  Tex 2184–2187 does not say this; tex
  753 and 985 take the finite level structure normal, and the cover meant here (see `Mt`), the
  kernel of the flat holonomy on `H¹(S, Σ)`, is normal with `Γ` its full deck group over the
  branch. The single-branch locus `Ωs` is *defined* below as the complement of the multiple-branch
  set (`Cover.multBranch`, `Cover.Ωs`); its measurability, its invariance and the statement on
  fibres are theorems (`Cover.measurableSet_Ωs`, `Cover.smul_Ωs`, `Cover.fiber`), and so is the
  closedness of the multiple-branch set in `M` (`Cover.isClosed_multBranch`, from the properness of
  `M̃ → M` modulo deck transformations). -/
  ae_single : ∀ᵐ x ∂μ, ∀ p p' : Mt, pr p = x → pr p' = x → ∃ γ : Γ, γ • p = p'
  /-- (G) The developed rows `(x, y) ∈ V × V` in the coordinates of `V`: "In the marked cover the
  row
  tangent space is the same vector space `V` throughout, by flatness" (tex 2202–2203). -/
  dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)
  /-- (D) "Unit area means `Ω(x, y) = 1`" (tex 777). -/
  dev_area : ∀ p, V.Ωf (dev p).1 (dev p).2 = 1
  /-- (G) period coordinates: `dev` is a local homeomorphism onto the area-one locus of `V × V`
  ("`M` is locally the set of pairs of rows in `V`", tex 768–769). -/
  dev_local : IsLocalHomeomorph fun p : Mt =>
    (⟨dev p, dev_area p⟩ : {q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) // V.Ωf q.1 q.2 = 1})
  /-- (G) `G` acts on the rows by matrix multiplication: "`a_t(x, y) = (e^t x, e^{-t} y)` and
  `u_s(x, y) = (x + s y, y)`" (tex 763–764); in the marked cover transport is the identity of `V`.
-/
  dev_smul : ∀ (h : SL(2, ℝ)) (p : Mt), dev (h • p) = prodMatTwoRealAct (Fin V.dV → ℝ) h.val (dev p)
  /-- (G) the deck matrices (tex 2187), a representation of `Γ` on `V`. -/
  ρ : Γ →* ((Fin V.dV → ℝ) ≃ₗ[ℝ] (Fin V.dV → ℝ))
  /-- (G) developed rows of deck translates. -/
  dev_deck : ∀ (γ : Γ) (p : Mt), dev (γ • p) = (ρ γ (dev p).1, ρ γ (dev p).2)
  /-- (G) "The kernel `K` is fixed in the labelled frames" (tex 782; labelled zeros, tex 986). -/
  ρ_K : ∀ (γ : Γ) (v : Fin V.dV → ℝ), v ∈ V.K → ρ γ v = v
  /-- (G) "Pairing is preserved by flat transport" (proof of Lemma 7.11, tex 2554). -/
  ρ_symp : ∀ (γ : Γ) (v w : Fin V.dV → ℝ), V.Ωf (ρ γ v) (ρ γ w) = V.Ωf v w
  /-- (G) Tie with PaperLib's period charts: near `p`, the chart `e` reads the developed rows
  through an injective linear map `ι : V → H¹(S, Σ; ℝ)`, and `ι K` is the kernel of
  `H¹(S, Σ; ℝ) → H¹(S; ℝ)` inside `ι V` (`K = ker π`, tex 770–772; "Local charts below are
  restrictions of conical period charts", tex 2187–2188). -/
  chart : ∀ p : Mt, ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, ((pr p : X)) ∈ e.source →
    ∃ ι : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ), Function.Injective ι ∧
      (∀ᶠ q in 𝓝 p, e (pr q : X) = (ι (dev q).1, ι (dev q).2)) ∧
      V.K.map ι = LinearMap.range ι ⊓ KZ.relDirections A e (pr p : X)
  /-- (G) The Hodge inner product on `𝒱_a = V / K` at `p` (Gram matrix in the absolute coordinates;
  "Unless a flat chart norm is specified, norms on absolute cohomology are Hodge norms",
  tex 799–800). -/
  hodgeG : Mt → Matrix (Fin V.N) (Fin V.N) ℝ
  /-- (G) the Hodge norm is continuous ("On compact sets all comparisons between flat and Hodge
  norms are uniform", tex 812). -/
  hodgeG_cont : Continuous hodgeG
  /-- (D) a measurable Hodge-orthonormal symplectic frame of `𝒱_a` (exists since the Hodge star
  preserves `𝒱_a` [Fi16a, Thm 1.3], tex 801–806, so the Hodge inner product is compatible with
  `Ω`; a measurable choice is symplectic Gram–Schmidt). -/
  hframe : Mt → Matrix (Fin V.N) (Fin V.N) ℝ
  /-- (D) -/
  hframe_meas : Measurable hframe
  /-- (D) -/
  hframe_orth : ∀ p, (hframe p).transpose * hodgeG p * hframe p = 1
  /-- (D) -/
  hframe_symp : ∀ p, (hframe p).transpose * V.J * hframe p = V.J
  /-- (D) a measurable Hodge-orthonormal symplectic frame of the balanced space
  `B_Z = span(πx, πy)^⊥` (tex 778–780; "The tautological plane and `B` are Hodge-orthogonal,
  symplectic, flat-invariant summands of `𝒱_a`", tex 800–801). -/
  bframe : Mt → Matrix (Fin V.N) (Fin (V.N - 2)) ℝ
  /-- (D) -/
  bframe_meas : Measurable bframe
  /-- (D) -/
  bframe_orth : ∀ p, (bframe p).transpose * hodgeG p * bframe p = 1
  /-- (D) -/
  bframe_symp : ∀ p, (bframe p).transpose * V.J * bframe p = V.Jb
  /-- (D) the columns lie in `B = span(πx, πy)^⊥` (symplectic complement). -/
  bframe_perp : ∀ p (c : Fin (V.N - 2) → ℝ),
    V.absP (dev p).1 ⬝ᵥ (V.J *ᵥ (bframe p *ᵥ c)) = 0 ∧
      V.absP (dev p).2 ⬝ᵥ (V.J *ᵥ (bframe p *ᵥ c)) = 0
  /-- (G) the Hodge norm is a function of the surface: it is invariant under change of marking. -/
  hodge_deck : ∀ (γ : Γ) (p : Mt) (v : Fin V.dV → ℝ),
    V.quad (hodgeG (γ • p)) (ρ γ v) = V.quad (hodgeG p) v
  /-- (external) [Fo02]: "`‖A_a(a_t, Z)|_B‖ ≤ e^{|t|}`" (tex 809–810), and (G) on the tautological
  plane (Hodge-orthonormal in area one, tex 806–807); stated as the squared norm. -/
  forni : ∀ (t : ℝ) (p : Mt) (v : Fin V.dV → ℝ),
    V.quad (hodgeG (SL2.aSL t • p)) v ≤ Real.exp (2 * |t|) * V.quad (hodgeG p) v
  /-- (G) "the isometric action of rotations" (Section 3, fact (c), tex 1045–1047).  With
  `forni` this gives bounded distortion on compact subsets of `G` (fact (c)). -/
  hodge_rot : ∀ (θ : ℝ) (p : Mt) (v : Fin V.dV → ℝ),
    V.quad (hodgeG (SL2.rSL θ • p)) v = V.quad (hodgeG p) v
  /-- (G) The harmonic splitting at `p`: "We use the harmonic splitting obtained by integrating the
  harmonic representative over relative paths" (tex 1645–1646); the harmonic lift of the absolute
  class `a` is `vec a (hs p *ᵥ a)`.  The paper integrates over relative paths in the whole relative
  bundle; that the harmonic lift of a class of `𝒱_a` lies in `V` is not said there.  Where it does
  not, read `vec a (hs p *ᵥ a)` as its projection to `V` along a flat complement of `K` in the full
  kernel; the estimates used (`shear`) are upper bounds and pass to the projection. -/
  hs : Mt → Matrix (Fin V.r) (Fin V.N) ℝ
  /-- (G) -/
  hs_cont : Continuous hs
  /-- (G) the harmonic representative is natural: a deck image of a harmonic lift is a harmonic
  lift. -/
  hs_deck : ∀ (γ : Γ) (p : Mt) (a : Fin V.N → ℝ), ∃ a' : Fin V.N → ℝ,
    ρ γ (V.vec a (hs p *ᵥ a)) = V.vec a' (hs (γ • p) *ᵥ a')
  /-- (D) a parameter of the construction of the Borel section, no condition: the section is chosen
  with jumps that are null for `μ` and for this measure (tex 2926–2955).  For Theorem 1.10 it is the
  law `ν` of the terminal points (`Inputs38XBase.forLaw`). -/
  reg : Measure (unitAreaLocus A) := 0

attribute [instance] CoverCore.neMt CoverCore.topMt CoverCore.t2Mt CoverCore.scMt
  CoverCore.measMt CoverCore.borelMt CoverCore.actMt CoverCore.grpΓ CoverCore.countΓ
  CoverCore.actΓ

namespace CoverCore

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : CoverCore (g := g) (κ := κ) μ)

/-- the developing map is continuous (`dev_local`) -/
theorem dev_cont : Continuous G.dev :=
  continuous_subtypeVal.comp G.dev_local.continuous

theorem isDev : IsDev G.V G.dev := ⟨G.dev_cont, G.dev_area, G.dev_local⟩

/-- the marked cover is locally compact (`dev_local`) -/
theorem locallyCompactSpace_Mt : LocallyCompactSpace G.Mt := by
  have hcl : IsClosed {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) | G.V.Ωf q.1 q.2 = 1} :=
    isClosed_eq (cont_Ω G.V) continuous_const
  have : LocallyCompactSpace (H G.V) := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let C : ChartedSpace (H G.V) G.Mt :=
    { atlas := univ
      chartAt := fun p => (G.dev_local p).choose
      mem_chart_source := fun p => (G.dev_local p).choose_spec.1
      chart_mem_atlas := fun _ => trivial }
  exact ChartedSpace.locallyCompactSpace (H G.V) G.Mt

theorem standardBorel_Mt : StandardBorelSpace G.Mt := by
  have := G.locallyCompactSpace_Mt
  have := Labels.polishSpace_of_locallyCompact G.Mt
  infer_instance

/-- the covering projection is locally injective (`chart`, `dev_local`) -/
theorem pr_injPatch (p : G.Mt) : ∃ U : Set G.Mt, IsOpen U ∧ p ∈ U ∧ InjOn G.pr U := by
  obtain ⟨ι, hι, hev, -⟩ := G.chart p (chartAt _ (G.pr p : X)) (chart_mem_atlas _ _)
    (mem_chart_source _ _)
  obtain ⟨V, hVs, hVo, hpV⟩ := mem_nhds_iff.1 hev
  obtain ⟨e, hpe, he⟩ := G.dev_local p
  refine ⟨V ∩ e.source, hVo.inter e.open_source, ⟨hpV, hpe⟩, fun q hq q' hq' h => ?_⟩
  have h1 := hVs hq.1
  have h2 := hVs hq'.1
  simp only [mem_ofPred_eq] at h1 h2
  rw [h, h2, Prod.mk.injEq] at h1
  refine e.injOn hq.2 hq'.2 ?_
  rw [← he]
  exact Subtype.ext (Prod.ext (hι h1.1).symm (hι h1.2).symm)

/-- countably many injective open patches of compact closure ("covering with injective patches",
tex 2368–2371) -/
theorem exists_patches : ∃ W : ℕ → Set G.Mt, (∀ i, IsOpen (W i)) ∧
    (∀ i, IsCompact (closure (W i))) ∧ (∀ p, ∃ i, p ∈ W i) ∧ ∀ i, InjOn G.pr (W i) := by
  have := G.locallyCompactSpace_Mt
  have h : ∀ p, ∃ U : Set G.Mt, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧ InjOn G.pr U := by
    intro p
    obtain ⟨U, hU, hpU, hinj⟩ := G.pr_injPatch p
    obtain ⟨K, hK, hpK, hKU⟩ := exists_compact_subset hU hpU
    exact ⟨interior K, isOpen_interior, hpK, hK.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset hK.isClosed), hinj.mono (interior_subset.trans hKU)⟩
  choose U hUo hpU hUc hUi using h
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds
    (fun p => (hUo p).mem_nhds (hpU p))
  obtain ⟨p₀⟩ := G.neMt
  have hTne : T.Nonempty := by
    obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ p₀))
    exact ⟨p, hp⟩
  obtain ⟨u, rfl⟩ := hTc.exists_eq_range hTne
  refine ⟨fun i => U (u i), fun i => hUo _, fun i => hUc _, fun p => ?_, fun i => hUi _⟩
  obtain ⟨q, ⟨i, rfl⟩, hq⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ p))
  exact ⟨i, hq⟩

/-! ### The component index -/

/-- the index space: the second row and the number of the first patch that the component meets -/
abbrev Cmp : Type := (Fin G.V.dV → ℝ) × ℕ

theorem exists_idx : ∃ (c : G.Mt → G.Cmp) (s : G.Cmp → G.Mt), Measurable c ∧ Measurable s ∧
    (∀ p, (c p).1 = (G.dev p).2) ∧ (∀ p, (c p).2 ≠ 0) ∧
    (∀ p q, c q = c p ↔ q ∈ Cc G.V G.dev p) ∧ ∀ p, c (s (c p)) = c p :=
  exists_index (continuous_snd.comp G.dev_cont) (slices G.isDev)

/-- **The component of a point** (tex 2355–2362) -/
noncomputable def idx : G.Mt → G.Cmp := G.exists_idx.choose

/-- a Borel choice of a point in every component -/
noncomputable def pt : G.Cmp → G.Mt := G.exists_idx.choose_spec.choose

theorem measurable_idx : Measurable G.idx := G.exists_idx.choose_spec.choose_spec.1
theorem measurable_pt : Measurable G.pt := G.exists_idx.choose_spec.choose_spec.2.1
theorem idx_ne (p : G.Mt) : (G.idx p).2 ≠ 0 := G.exists_idx.choose_spec.choose_spec.2.2.2.1 p
theorem idx_iff (p q : G.Mt) : G.idx q = G.idx p ↔ q ∈ Cc G.V G.dev p :=
  G.exists_idx.choose_spec.choose_spec.2.2.2.2.1 p q
theorem idx_pt (p : G.Mt) : G.idx (G.pt (G.idx p)) = G.idx p :=
  G.exists_idx.choose_spec.choose_spec.2.2.2.2.2 p

/-- **The complete indices form a Borel set** (Lemma 7.2, tex 2215, 2249–2257) -/
theorem measurableSet_complete : MeasurableSet {b | IsCompleteCmp G.V G.dev G.idx b} := by
  have h : {b | IsCompleteCmp G.V G.dev G.idx b} =
      {b | G.idx (G.pt b) = b} ∩ G.pt ⁻¹' {p | IsCpl G.V G.dev p} :=
    Set.ext fun b => isCompleteCmp_iff G.isDev G.idx_iff G.idx_pt b
  rw [h]
  exact (measurableSet_eq_fun (G.measurable_idx.comp G.measurable_pt) measurable_id).inter
    (G.measurable_pt (isGδ_isCpl G.isDev).measurableSet)

/-! ### The parametrizations of Lemma 7.2 -/

theorem exists_prm : ∃ Φ : G.Cmp × (Fin (G.V.dV - 1) → ℝ) → G.Mt, Measurable Φ ∧
    ∀ b, IsCompleteCmp G.V G.dev G.idx b → (∀ w, G.idx (Φ (b, w)) = b) ∧
      ∃ (x y : Fin G.V.dV → ℝ) (ι : (Fin (G.V.dV - 1) → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)),
        Function.Injective ι ∧ G.V.Ωf x y = 1 ∧ (∀ w, G.V.Ωf (ι w) y = 0) ∧
          (∀ w, G.dev (Φ (b, w)) = (x + ι w, y)) ∧ x = Sat10Top.base G.V y ∧
            ∀ w, ι w ⬝ᵥ ι w = w ⬝ᵥ w := by
  have := G.standardBorel_Mt
  obtain ⟨Φ, hΦ, h⟩ := Sat10Top.exists_param_iso G.isDev G.measurable_idx G.measurable_pt
    G.idx_iff G.idx_pt
  refine ⟨Φ, hΦ, fun b hb => ⟨(h b hb).1, ?_⟩⟩
  obtain ⟨y, ι, h1, h2, h3, h4, h5⟩ := (h b hb).2
  exact ⟨_, y, ι, h1, h2, h3, h4, rfl, h5⟩

/-- **The evaluation map of Lemma 7.2**, jointly Borel (tex 2216), with the base row nearest to `0`
and isometric coordinates of `y^⊥` -/
noncomputable def prm : G.Cmp × (Fin (G.V.dV - 1) → ℝ) → G.Mt := G.exists_prm.choose

theorem measurable_prm : Measurable G.prm := G.exists_prm.choose_spec.1

/-! ### The action of `a_t` on the components -/

lemma aSL_mem_Cc (t : ℝ) {p q : G.Mt} (h : q ∈ Cc G.V G.dev p) :
    SL2.aSL t • q ∈ Cc G.V G.dev (SL2.aSL t • p) := by
  have hc : Continuous fun r : G.Mt => SL2.aSL t • r :=
    G.act_cont.comp (continuous_const.prodMk continuous_id)
  have hd : ∀ r : G.Mt, (G.dev (SL2.aSL t • r)).2 = Real.exp (-t) • (G.dev r).2 := fun r => by
    rw [G.dev_smul]; simp [SL2.aSL, SL2.a]
  refine mem_fibComp_of_preconn (π := fun r => (G.dev r).2)
    (isPreconnected_connectedComponentIn.image _ hc.continuousOn)
    ⟨p, mem_fibComp_self (π := fun r => (G.dev r).2) p, rfl⟩ ⟨q, h, rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  show (G.dev (SL2.aSL t • r)).2 = (G.dev (SL2.aSL t • p)).2
  rw [hd, hd]
  exact congrArg _ (fibComp_fiber (π := fun r => (G.dev r).2) hr)

lemma idx_aSL (t : ℝ) {p q : G.Mt} (h : G.idx q = G.idx p) :
    G.idx (SL2.aSL t • q) = G.idx (SL2.aSL t • p) :=
  (G.idx_iff _ _).2 (G.aSL_mem_Cc t ((G.idx_iff _ _).1 h))

open Classical in
/-- `a_t` on the indices of components; the other indices are fixed -/
noncomputable def trFun (t : ℝ) (b : G.Cmp) : G.Cmp :=
  if G.idx (G.pt b) = b then G.idx (SL2.aSL t • G.pt b) else b

lemma trFun_idx (t : ℝ) (p : G.Mt) : G.trFun t (G.idx p) = G.idx (SL2.aSL t • p) := by
  rw [trFun, ite_eq_left (G.idx_pt p)]
  exact G.idx_aSL t (G.idx_pt p)

lemma trFun_inv (t : ℝ) (b : G.Cmp) : G.trFun (-t) (G.trFun t b) = b := by
  by_cases h : G.idx (G.pt b) = b
  · rw [← h, trFun_idx, trFun_idx, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  · have h1 : ∀ t, G.trFun t b = b := fun t => by rw [trFun, ite_eq_right h]
    rw [h1, h1]

lemma measurable_trFun (t : ℝ) : Measurable (G.trFun t) := by
  classical
  have hc : Continuous fun r : G.Mt => SL2.aSL t • r :=
    G.act_cont.comp (continuous_const.prodMk continuous_id)
  exact Measurable.ite (measurableSet_eq_fun (G.measurable_idx.comp G.measurable_pt) measurable_id)
    (G.measurable_idx.comp (hc.measurable.comp G.measurable_pt)) measurable_id

/-- **The action of `a_t` on the components** (tex 2392–2393) -/
noncomputable def tr (t : ℝ) : G.Cmp ≃ᵐ G.Cmp where
  toFun := G.trFun t
  invFun := G.trFun (-t)
  left_inv := G.trFun_inv t
  right_inv := fun b => by simpa using G.trFun_inv (-t) b
  measurable_toFun := G.measurable_trFun t
  measurable_invFun := G.measurable_trFun (-t)

/-! ### The section and the counting lift -/

/-- the patches -/
noncomputable def W : ℕ → Set G.Mt := G.exists_patches.choose

/-- a Borel section with values in the first patch that meets the fibre (auxiliary; the section of
the cover is `sct`) -/
theorem exists_sct₀ : ∃ σ : unitAreaLocus A → G.Mt, Measurable σ ∧
    (∀ p, G.pr (σ (G.pr p)) = G.pr p) ∧ ∀ i, ∀ p ∈ G.W i, ∃ j ≤ i, σ (G.pr p) ∈ G.W j := by
  have := G.standardBorel_Mt
  obtain ⟨h1, -, h3, h4⟩ := G.exists_patches.choose_spec
  exact exists_sec G.pr_cont.measurable (fun i => (h1 i).measurableSet) h3 h4

theorem exists_clift : ∃ lift : Measure (unitAreaLocus A) → Measure G.Mt,
    ∀ (ρ : Measure (unitAreaLocus A)) (E : Set G.Mt), MeasurableSet E →
      lift ρ E = ∫⁻ x, ((G.pr ⁻¹' {x} ∩ E).encard : ℝ≥0∞) ∂ρ := by
  have := G.standardBorel_Mt
  obtain ⟨h1, -, h3, h4⟩ := G.exists_patches.choose_spec
  exact exists_lift G.pr_cont.measurable (fun i => (h1 i).measurableSet) h3 h4

/-- **The counting lift of measures** (tex 2186–2187) -/
noncomputable def clift : Measure (unitAreaLocus A) → Measure G.Mt := G.exists_clift.choose

/-! ### The cover -/

/-- auxiliary cover with the first section (`exists_sct₀`), used to construct the regular one -/
noncomputable def toCover₀ : Cover (g := g) (κ := κ) μ :=
  { G with
    dev_cont := G.dev_cont
    sec := G.exists_sct₀.choose
    sec_meas := G.exists_sct₀.choose_spec.1
    pr_sec := fun x hx => by
      obtain ⟨p, rfl⟩ := G.pr_surj x hx
      exact G.exists_sct₀.choose_spec.2.1 p
    Cmp := G.Cmp
    comp := G.idx
    measurable_comp := G.measurable_idx
    comp_iff := G.idx_iff
    measurableSet_isComplete := G.measurableSet_complete
    Φ := fun b w => G.prm (b, w)
    measurable_Φ := fun b => G.measurable_prm.comp (measurable_const.prodMk measurable_id)
    comp_isComplete := fun b hb => (G.exists_prm.choose_spec.2 b hb).1
    dev_isComplete := fun b hb =>
      let ⟨x, y, ι, h1, h2, h3, h4, _⟩ := (G.exists_prm.choose_spec.2 b hb).2
      ⟨x, y, ι, h1, h2, h3, h4⟩
    τa := G.tr
    comp_a := fun t p => (G.trFun_idx t p).symm
    lift := G.clift
    lift_apply := G.exists_clift.choose_spec }

/-- The first section is bounded over compact sets ("A finite family suffices on the retained
compact sets, using frame patches of compact closure", tex 2954–2955), when `M̃ → M` is proper modulo
the deck group. -/
theorem sec_bdd₀ (hprop : ∀ K : Set (unitAreaLocus A), IsCompact K →
      ∃ L : Set G.Mt, IsCompact L ∧ ∀ p : G.Mt, G.pr p ∈ K → ∃ γ : G.Γ, γ • p ∈ L)
    (K : Set (unitAreaLocus A)) (hK : IsCompact K) : ∃ L : Set G.Mt, IsCompact L ∧
      ∀ x ∈ K, x ∈ μ.support → G.exists_sct₀.choose x ∈ L := by
  obtain ⟨h1, h2, h3, -⟩ := G.exists_patches.choose_spec
  obtain ⟨L, hL, hLK⟩ := hprop K hK
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover G.W h1 (fun p _ => mem_iUnion.2 (h3 p))
  obtain ⟨N, hN⟩ := t.bddAbove
  refine ⟨⋃ j ∈ Finset.range (N + 1), closure (G.W j),
    (Finset.range (N + 1)).isCompact_biUnion fun j _ => h2 j, fun x hx hxs => ?_⟩
  obtain ⟨p, rfl⟩ := G.pr_surj x hxs
  obtain ⟨γ, hγ⟩ := hLK p hx
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (ht hγ)
  obtain ⟨j, hj, hjW⟩ := G.exists_sct₀.choose_spec.2.2 i _ hpi
  rw [G.pr_deck] at hjW
  exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le (hj.trans (hN hi))),
    subset_closure hjW⟩

/-- **A Borel section that is regular and bounded over compact sets** when `M̃ → M` is proper modulo
the deck group (tex 2937–2955): `Sat10Top.exists_bdd_regular_section`. -/
theorem exists_sct : ∃ σ : unitAreaLocus A → G.Mt, Measurable σ ∧
    (∀ x ∈ μ.support, G.pr (σ x) = x) ∧
      (Sat7.ProperMod G.toCover₀ → (SFinite μ → Sat9Sec.RegularOn μ σ) ∧
        (SFinite μ → SFinite G.reg → ∃ U : Set (unitAreaLocus A), IsOpen U ∧ μ Uᶜ = 0 ∧
          G.reg (Uᶜ ∩ G.toCover₀.good) = 0 ∧ ContinuousOn σ (U ∩ μ.support)) ∧
        ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ L : Set G.Mt, IsCompact L ∧
          ∀ x ∈ K, x ∈ μ.support → σ x ∈ L) := by
  by_cases h : SFinite μ ∧ Sat7.ProperMod G.toCover₀
  · have := h.1
    by_cases hr : SFinite G.reg
    · obtain ⟨s, h1, h2, ⟨U, h3, h4, h5, h6⟩, h7⟩ := Sat15Com.exists_bdd_regular_section_at
        G.toCover₀ (Sat8.flatInputs G.toCover₀ h.2) G.reg (G.sec_bdd₀ h.2)
      exact ⟨s, h1, h2, fun _ => ⟨fun _ => ⟨U, h3, h4, h6⟩, fun _ _ => ⟨U, h3, h4, h5, h6⟩, h7⟩⟩
    obtain ⟨s, h1, h2, h3, h4⟩ := Sat10Top.exists_bdd_regular_section G.toCover₀
      (Sat8.flatInputs G.toCover₀ h.2) (G.sec_bdd₀ h.2)
    exact ⟨s, h1, h2, fun _ => ⟨fun _ => h3, fun _ h' => absurd h' hr, h4⟩⟩
  · exact ⟨G.toCover₀.sec, G.toCover₀.sec_meas, G.toCover₀.pr_sec,
      fun h' => ⟨fun h'' => absurd ⟨h'', h'⟩ h, fun h'' => absurd ⟨h'', h'⟩ h, G.sec_bdd₀ h'⟩⟩

/-- **The Borel section** of the marked cover -/
noncomputable def sct : unitAreaLocus A → G.Mt := G.exists_sct.choose

/-- **The marked cover with its component index, parametrizations, section and counting lift**, from
its geometry. -/
noncomputable def toCover : Cover (g := g) (κ := κ) μ :=
  { G.toCover₀ with
    sec := G.sct
    sec_meas := G.exists_sct.choose_spec.1
    pr_sec := G.exists_sct.choose_spec.2.1 }

/-- **The section is bounded over compact sets** ("A finite family suffices on the retained compact
sets, using frame patches of compact closure", tex 2954–2955), when `M̃ → M` is proper modulo the
deck group. -/
theorem sec_bdd (hprop : Sat7.ProperMod G.toCover) (K : Set (unitAreaLocus A)) (hK : IsCompact K) :
    ∃ L : Set G.Mt, IsCompact L ∧ ∀ x ∈ K, x ∈ μ.support → G.sct x ∈ L :=
  (G.exists_sct.choose_spec.2.2 hprop).2.2 K hK

/-- **The section is regular for `μ` and the law `G.reg`** (tex 2926–2955) if almost every point of
that law is good. -/
theorem secRegAt [h : SFinite μ] [h' : SFinite G.reg] (hprop : Sat7.ProperMod G.toCover)
    (hgood : ∀ᵐ x ∂G.reg, x ∈ G.toCover.good) : Sat15Com.SecRegAt G.toCover G.reg := by
  obtain ⟨U, h1, h2, h3, h4⟩ := (G.exists_sct.choose_spec.2.2 hprop).2.1 h h'
  refine ⟨U, h1, h2, measure_mono_null (t := (Uᶜ ∩ G.toCover.good) ∪ G.toCover.goodᶜ)
    (fun x hx => ?_) (measure_union_null h3 (ae_iff.1 hgood)), h4⟩
  by_cases hg : x ∈ G.toCover.good
  · exact Or.inl ⟨hx, hg⟩
  · exact Or.inr hg

/-- **The flat charts `Φ_b` are locally bounded** (`GeomAtlas.PhiLocBdd`; tex 2207–2215): no
hypothesis. -/
theorem phiLocBdd : GeomAtlas.PhiLocBdd G.toCover := by
  intro C hC
  let D : G.Mt → Fin G.V.dV → ℝ := fun q => (G.dev q).1 - Sat10Top.base G.V (G.dev q).2
  have hD : Continuous D := by
    have hy : Continuous fun q => Sat10Top.cov G.V (G.dev q).2 :=
      (Sat10Top.continuous_cov G.V).comp (continuous_snd.comp G.dev_cont)
    have hn : ∀ q, Sat10Top.cov G.V (G.dev q).2 ⬝ᵥ Sat10Top.cov G.V (G.dev q).2 ≠ 0 := by
      intro q h
      have h1 := G.dev_area q
      rw [← Sat10Top.cov_dot, dotProduct_self_eq_zero.1 h, dotProduct_zero] at h1
      exact zero_ne_one h1
    exact (continuous_fst.comp G.dev_cont).sub (((hy.dotProduct hy).inv₀ hn).smul hy)
  obtain ⟨R, hR⟩ := (hC : IsCompact (X := G.Mt) C).exists_bound_of_continuousOn
    (hD.dotProduct hD).continuousOn
  refine ⟨Real.sqrt R, fun q hq hqc w hw => ?_⟩
  obtain ⟨x, y, ι, -, -, -, h4, rfl, h5⟩ := (G.exists_prm.choose_spec.2 _ hqc).2
  have h6 : G.dev q = (Sat10Top.base G.V y + ι w, y) := by
    have h7 := h4 w
    rwa [show G.exists_prm.choose (_, w) = q from hw] at h7
  have h8 : D q = ι w := by simp only [D, h6, add_sub_cancel_left]
  have h9 := hR q hq
  have h10 : ι w ⬝ᵥ ι w = w ⬝ᵥ w := h5 w
  rw [h8, Real.norm_eq_abs] at h9
  replace h9 : |w ⬝ᵥ w| ≤ R := h10 ▸ h9
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt (le_trans ?_ ((le_abs_self _).trans h9))
  rw [sq]
  exact Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ i)
/-- the index space is standard Borel (tex 2361–2362) -/
theorem stdCmp : StandardBorelSpace G.toCover.Cmp :=
  inferInstanceAs (StandardBorelSpace ((Fin G.V.dV → ℝ) × ℕ))

/-- **The evaluation map of Lemma 7.2 is jointly Borel** (tex 2216, 2258) -/
theorem measurable_joint_Φ :
    Measurable fun q : G.toCover.Cmp × (Fin (G.toCover.V.dV - 1) → ℝ) => G.toCover.Φ q.1 q.2 :=
  G.measurable_prm

/-- **A spare index**: `(0, 0)` is the index of no component. -/
theorem spare : ∃ b₀ : G.toCover.Cmp, b₀ ∉ G.toCover.completeC :=
  ⟨((0, 0) : G.Cmp), by rintro ⟨p, h, -⟩; exact G.idx_ne p (congrArg Prod.snd h)⟩

end CoverCore

end Sat9Top
end RationalBilliards
