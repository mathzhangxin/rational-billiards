/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.HodgeFrames
import RationalBilliards.MarkedCover.CoverFromPeriods
import RationalBilliards.MarkedCover.DeckGroups
import RationalBilliards.Hodge.ForniBound
import RationalBilliards.Strata.AreaFormCharts
import RationalBilliards.MarkedCover.HodgeNorm
import RationalBilliards.MarkedCover.MultipleBranchNull
import RationalBilliards.MarkedCover.NormalizedCoordinates
import RationalBilliards.MarkedCover.ComponentsAndSection

/-!
# The marked cover of an orbit closure and its frames

`MarkedCover`: the marked cover of `M = supp μ` with a marking of the relative homology of each
surface and with period charts (tex 985–992); it is constructed in `MarkedCover/Construction.lean`.
The deck
matrices preserve the pairing (`MarkedCover.ρ_symp`); `MarkedCover.toCoverCore` has the frames in
normalized coordinates. The marked cover takes all markings of one type, so in general it is not
connected, and connectedness is not used.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat13

open Dynamics Moduli Thm18 Sat9Top Sat11Top

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- **The geometry of the marked cover of `M = supp μ`**, as it is asked.  "(G)" geometric input,
"(D)" definition.  The Hodge norm is not asked: it is constructed from `Sat18Com.HarmAsk` -/
structure MarkedCover [hS : IsAbelianStratum g κ A] (μ : Measure (unitAreaLocus A)) where
  /-- (D) The linear model of the row tangent space `V`, of `K` and of `Ω` (`Sat18Com.VModel₁`). -/
  V₀ : Sat18Com.VModel₁
  /-- (G) The marked cover `M̃`: "for disintegration, a connected marked covering with globally
  defined period rows, for example a universal cover" (tex 2184–2186).  **The example is excluded
  here**: with the action `actMt` of `SL(2, ℝ)` itself, `M̃` is not simply connected (the closed
  path `θ ↦ r_θ p`, `0 ≤ θ ≤ 2π`, winds once in the tautological plane; checked in Lean when
  `V.N = 2`, read in general).  The cover meant is the one with trivial flat holonomy on
  `H¹(S, Σ; ℝ)`: marked surfaces of the finite cover, modulo change of marking acting trivially
  on `H¹(S, Σ)`.  There "a full rotation by `2π` returns the original marking" (tex 990), and the
  period rows are globally defined.  The cover constructed in `MarkedCover/Construction.lean` takes
  all
  markings of one type, so in general it is not connected; nothing here uses connectedness. -/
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
  /-- (D) -/
  [actΓ : MulAction Γ Mt]
  /-- (D) deck transformations are homeomorphisms. -/
  deck_cont : ∀ γ : Γ, Continuous fun p : Mt => γ • p
  /-- (G) the deck group acts freely (torsion-free level structure with labelled zeros, tex 753,
  986). -/
  deck_free : ∀ (γ : Γ) (p : Mt), γ • p = p → γ = 1
  /-- (D) deck transformations preserve the projection. -/
  pr_deck : ∀ (γ : Γ) (p : Mt), pr (γ • p) = pr p
  /-- (G) **The cover is normal over the intrinsic branch** (tex 753, 985: "a normal torsion-free
  finite level structure"; 1004–1010, 2184–2187): two lifts `p`, `p'` of one point whose sheets
  cover the same germ of `M` lie over one point of the intrinsic branch, and the deck group is
  transitive on the lifts of that point. Nothing is said on points where branches cross. -/
  branch_deck : ∀ p p' : Mt, pr p = pr p' → Filter.map pr (𝓝 p) = Filter.map pr (𝓝 p') →
    ∃ γ : Γ, γ • p = p'
  /-- (G) The developed rows `(x, y) ∈ V × V` in the coordinates of `V`: "In the marked cover the
  row
  tangent space is the same vector space `V` throughout, by flatness" (tex 2202–2203). -/
  dev : Mt → (Fin V₀.dV → ℝ) × (Fin V₀.dV → ℝ)
  /-- (G) **period coordinates** ("`M` is locally the set of pairs of rows in `V`", tex 768–769;
  "Unit area means `Ω(x, y) = 1`", tex 777): `dev` is locally injective and carries the
  neighbourhoods of `p` onto the neighbourhoods of `dev p` in the area-one locus of `V × V`. -/
  dev_coord : ∀ p, (∃ U ∈ 𝓝 p, InjOn dev U) ∧
    Filter.map dev (𝓝 p) = 𝓝[{q | V₀.Ωf q.1 q.2 = 1}] (dev p)
  /-- (G) the deck matrices (tex 2187), a representation of `Γ` on `V`. -/
  ρ : Γ →* ((Fin V₀.dV → ℝ) ≃ₗ[ℝ] (Fin V₀.dV → ℝ))
  /-- (G) Tie with PaperLib's period charts: near `p`, the chart `e` reads the developed rows
  through an injective linear map `ι : V → H¹(S, Σ; ℝ)` ("Local charts below are restrictions of
  conical period charts", tex 2187–2188), and `ι K` lies in the kernel of `H¹(S, Σ; ℝ) → H¹(S; ℝ)`
  (`K = ker π`, tex 770–772).  That `ι K` is this kernel in `ι V` is a theorem
  (`MarkedCover.chart_K`, `Sat18Com.rel_le_K`)-/
  chart : ∀ p : Mt, ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, ((pr p : X)) ∈ e.source →
    ∃ ι : (Fin V₀.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ), Function.Injective ι ∧
      (∀ᶠ q in 𝓝 p, e (pr q : X) = (ι (dev q).1, ι (dev q).2)) ∧
      V₀.K.map ι ≤ KZ.relDirections A e (pr p : X)
  /-- (D) a parameter of the construction of the Borel section, no condition
  (`Sat9Top.CoverCore.reg`) -/
  reg : Measure (unitAreaLocus A) := 0

attribute [instance] MarkedCover.neMt MarkedCover.topMt MarkedCover.t2Mt MarkedCover.scMt
  MarkedCover.actMt MarkedCover.grpΓ MarkedCover.actΓ

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

namespace MarkedCover

variable (C : MarkedCover (g := g) (κ := κ) μ)

/-- the Borel σ-algebra of the marked cover -/
instance measMt : MeasurableSpace C.Mt := borel C.Mt

instance borelMt : BorelSpace C.Mt := ⟨rfl⟩

/-- the projection is locally injective: the chart reads the developed rows (tex 768–769) -/
theorem locInj (p : C.Mt) : ∃ U ∈ 𝓝 p, InjOn C.pr U := by
  obtain ⟨ι, hι, hev, -⟩ := C.chart p _ (chart_mem_atlas _ _) (mem_chart_source _ _)
  obtain ⟨O, hO, hOi⟩ := (C.dev_coord p).1
  refine ⟨_, Filter.inter_mem hev hO, ?_⟩
  rintro q ⟨hq, hqO⟩ q' ⟨hq', hqO'⟩ h
  refine hOi hqO hqO' ?_
  have h1 : (ι (C.dev q).1, ι (C.dev q).2) = (ι (C.dev q').1, ι (C.dev q').2) := by
    rw [← show _ = _ from hq, ← show _ = _ from hq', h]
  exact Prod.ext (hι (congrArg Prod.fst h1)) (hι (congrArg Prod.snd h1))

/-- **deck transformations commute with the lifted action** (tex 985–990) -/
theorem deck_comm (γ : C.Γ) (h : SL(2, ℝ)) (p : C.Mt) : γ • h • p = h • γ • p :=
  Sat15.deck_comm_of_lift (fun _ => C.act_cont.comp (continuous_id.prodMk continuous_const))
    C.pr_smul C.deck_cont C.pr_deck C.locInj γ h p

/-- **the deck group is countable** (tex 2187) -/
theorem countΓ : Countable C.Γ := Sat15.countable_deck C.deck_free C.pr_deck C.locInj

/-! ### Normalized coordinates -/

section Normalized

variable {𝔐 : SurfaceModel g κ A} (P : Sat18Com.HarmAsk 𝔐 C.V₀ C.pr C.dev)

include P

omit P in
/-- the topological half of "period coordinates" -/
theorem hdev (p : C.Mt) : Filter.map C.dev (𝓝 p) = 𝓝[{q | C.V₀.Ωf q.1 q.2 = 1}] (C.dev p) :=
  (C.dev_coord p).2

/-- the Gram matrix of the Hodge inner product in the given coordinates, `⟨γ, α⟩ = Ω(γ, ∗α)` -/
noncomputable def rawG (p : C.Mt) :
    Matrix (Fin (P.model C.hdev).N) (Fin (P.model C.hdev).N) ℝ := P.G C.hdev p

/-- the marking, the Hodge theorem and the Hodge norm in the given coordinates, constructed
(`MarkedCover/HodgeNorm.lean`) -/
noncomputable def rawIn : Sat18Com.HarmIn 𝔐 (P.model C.hdev) C.pr C.dev (C.rawG P) :=
  P.toIn C.hdev

/-- **`Ω` is symplectic on `𝒱_a`** (tex 774–775, there from [AEM17]):
`Sat18Com.HarmIn.symplectic` -/
theorem nondeg (b : Fin C.V₀.N → ℝ) (hb : C.V₀.J *ᵥ b = 0) : b = 0 :=
  (C.rawIn P).symplectic C.hdev b hb

/-- **the linear model of the row tangent space** in symplectic coordinates of `𝒱_a` and isometric
coordinates of `K` (`Sat18Com.nrmV`) -/
noncomputable def V : VModel := Sat18Com.nrmV (P.model C.hdev) (C.nondeg P)

/-- **the Gram matrix of the Hodge inner product** in these coordinates (tex 799–800) -/
noncomputable def G (p : C.Mt) : Matrix (Fin (C.V P).N) (Fin (C.V P).N) ℝ :=
  ((P.model C.hdev).S (C.nondeg P))ᵀ * C.rawG P p * (P.model C.hdev).S (C.nondeg P)

/-- the marking and the Hodge theorem in these coordinates -/
noncomputable def nrmIn : Sat18Com.HarmIn 𝔐 (C.V P).raw C.pr C.dev (C.G P) :=
  (C.rawIn P).nrm (C.nondeg P)

/-- **the harmonic data of the marked cover**, constructed (`MarkedCover/HarmonicSplitting.lean`) -/
noncomputable def harm : HarmData 𝔐 (C.V P) C.pr C.dev (C.nrmIn P).hs (C.G P) :=
  (C.nrmIn P).toHarm

theorem G_cont : Continuous (C.G P) :=
  (continuous_const.matrix_mul (show Continuous (C.rawG P) from P.G_cont C.hdev)).matrix_mul
    continuous_const

theorem G_symm (p : C.Mt) : (C.G P p)ᵀ = C.G P p := by
  have h : ∀ {n : ℕ} (S B : Matrix (Fin n) (Fin n) ℝ), Bᵀ = B → (Sᵀ * B * S)ᵀ = Sᵀ * B * S := by
    intro n S B hB
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB,
      Matrix.mul_assoc]
  exact h _ (C.rawG P p) (P.G_symm C.hdev p)

theorem dev_coord' (p : C.Mt) :
    Filter.map C.dev (𝓝 p) = 𝓝[{q | (C.V P).Ωf q.1 q.2 = 1}] (C.dev p) := by
  rw [(C.dev_coord p).2]
  congr 1
  ext q
  exact (Eq.congr_left (Sat18Com.nrmV_Ωf (P.model C.hdev) (C.nondeg P) q.1 q.2)).symm

/-- "Unit area means `Ω(x, y) = 1`" (tex 777) -/
theorem dev_area (p : C.Mt) : (C.V P).Ωf (C.dev p).1 (C.dev p).2 = 1 := by
  have h := Sat18Com.mem_of_map_nhds (C.dev_coord' P p)
  rwa [mem_ofPred_eq] at h

/-- `dev` is a local homeomorphism onto the area-one locus (tex 768–769) -/
theorem dev_local : IsLocalHomeomorph fun p : C.Mt => (⟨C.dev p, C.dev_area P p⟩ :
    {q : (Fin (C.V P).dV → ℝ) × (Fin (C.V P).dV → ℝ) // (C.V P).Ωf q.1 q.2 = 1}) := by
  have h := Sat18Com.isLocalHomeomorph_of_coord
    (fun p => ⟨(C.dev_coord p).1, C.dev_coord' P p⟩) (C.dev_area P)
  exact h

/-- **`ι K` is the kernel of `H¹(S, Σ; ℝ) → H¹(S; ℝ)` inside `ι V`** (tex 770–772): one inclusion is
asked (`chart`), the other holds because `Ω` is symplectic on `𝒱_a` -/
theorem chart_K (p : C.Mt) (e) (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X)
    (hp : ((C.pr p : X)) ∈ e.source) :
    ∃ ι : (Fin (C.V P).dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ), Function.Injective ι ∧
      (∀ᶠ q in 𝓝 p, e (C.pr q : X) = (ι (C.dev q).1, ι (C.dev q).2)) ∧
      (C.V P).K.map ι = LinearMap.range ι ⊓ KZ.relDirections A e (C.pr p : X) := by
  obtain ⟨ι, hι, hev, hK⟩ := C.chart p e he hp
  refine ⟨ι, hι, hev, le_antisymm ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨v, rfl⟩, hK ⟨v, (Sat18Com.mem_nrmV_K (P.model C.hdev) (C.nondeg P) v).1 hv, rfl⟩⟩
  · rintro _ ⟨⟨w, rfl⟩, hw⟩
    exact ⟨w, ((C.V P).mem_K_iff w).2 fun w' => Sat18Com.rel_le_K 𝔐 (C.V P).Ωf C.pr_cont
      (C.dev_coord' P p) (C.dev_area P p) he hp hev hw w', rfl⟩

/-- **Almost every point of `M` has a single branch** (tex 1006–1011: the multiple-branch set is
locally a finite union of proper intersections in the period charts, hence null for the affine
measure): the lifts of `μ`-almost every point form one deck orbit. -/
theorem ae_single (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) :
    ∀ᵐ x ∂μ, ∀ p p' : C.Mt, C.pr p = x → C.pr p' = x → ∃ γ : C.Γ, γ • p = p' := by
  filter_upwards [Sat18Com.ae_map_nhds (κ := κ) hμ C.pr_cont C.pr_mem C.pr_surj (C.dev_area P)
    (C.dev_local P) fun p e he hp => (C.chart p e he hp).imp fun ι h => ⟨h.1, h.2.1⟩]
    with x hx p p' hp hp'
  exact C.branch_deck p p' (hp.trans hp'.symm) ((hx p hp).trans (hx p' hp').symm)

/-- the Hodge norm is a norm (tex 799–800) -/
theorem hodge_pos : ∀ p, (C.G P p).PosDef := (C.harm P).hodge_pos (C.G_symm P)

/-- **the Hodge star maps `𝒱_a` to itself** (tex 801–806): the citation [Fi16a, Theorem 1.3] is
`HarmIn.star_flat`, the argument of the paper is proved (`MarkedCover/StarPreservesTangent.lean`) -/
theorem hodge_compat : ∀ p, C.G P p * (C.V P).J * C.G P p = (C.V P).J :=
  (C.nrmIn P).hodge_compat (C.dev_coord' P)

/-- **a Borel symplectic Hodge-orthonormal frame of `𝒱_a` exists** (tex 801–806) -/
theorem exists_hframe : ∃ M : C.Mt → Matrix (Fin (C.V P).N) (Fin (C.V P).N) ℝ, Measurable M ∧
    (∀ p, (M p)ᵀ * C.G P p * M p = 1) ∧ ∀ p, (M p)ᵀ * (C.V P).J * M p = (C.V P).J :=
  Frame.exists_hframe (C.V P).J_orth (C.G_cont P).measurable (C.hodge_pos P) (C.hodge_compat P)

/-- **The Hodge star of the differential** (tex 799–807): `∗ Re ω = Im ω` on every surface,
`⟨α, πx⟩ = Ω(α, πy)` (`HarmIn.star_dev`) -/
theorem star (p : C.Mt) :
    C.G P p *ᵥ (C.V P).absP (C.dev p).1 = (C.V P).J *ᵥ (C.V P).absP (C.dev p).2 :=
  (C.nrmIn P).star_dev p

/-- **a Borel symplectic Hodge-orthonormal frame of the balanced space exists** (tex 778–780,
806–807) -/
theorem exists_bframe : ∃ b : C.Mt → Matrix (Fin (C.V P).N) (Fin ((C.V P).N - 2)) ℝ,
    Measurable b ∧ (∀ p, (b p)ᵀ * C.G P p * b p = 1) ∧
      (∀ p, (b p)ᵀ * (C.V P).J * b p = (C.V P).Jb) ∧
      ∀ p c, (C.V P).absP (C.dev p).1 ⬝ᵥ ((C.V P).J *ᵥ (b p *ᵥ c)) = 0 ∧
        (C.V P).absP (C.dev p).2 ⬝ᵥ ((C.V P).J *ᵥ (b p *ᵥ c)) = 0 := by
  have hdev : Continuous C.dev := continuous_subtypeVal.comp (C.dev_local P).continuous
  have hx : Measurable fun p : C.Mt => (C.V P).absP (C.dev p).1 :=
    ((C.V P).absP.continuous_of_finiteDimensional.comp (continuous_fst.comp hdev)).measurable
  refine Frame.exists_bframe ⟨(C.V P).J_anti, (C.V P).J_orth⟩ ⟨(C.V P).Jb_anti, (C.V P).Jb_orth⟩
    (C.exists_hframe P).choose_spec.1 hx (C.exists_hframe P).choose_spec.2.1
    (C.exists_hframe P).choose_spec.2.2 (fun p => ?_) (C.star P)
  rw [C.star P p]
  exact C.dev_area P p

variable (hD : P.DeckMarking C.ρ)

include hD

/-- a deck transformation is a change of the marking -/
theorem deckM : (C.harm P).DeckMarking C.ρ := hD

/-- **the deck matrices preserve `Ω`** ("Pairing is preserved by flat transport", tex 2554) -/
theorem ρ_symp (γ : C.Γ) (v w : Fin (C.V P).dV → ℝ) :
    (C.V P).Ωf (C.ρ γ v) (C.ρ γ w) = (C.V P).Ωf v w :=
  symp_of_dev (C.V P).Ωf (C.dev_area P) (C.dev_local P) (C.ρ γ).toLinearMap (fun p => by
    have h := C.dev_area P (γ • p)
    rw [HarmData.dev_deck (C.deckM P hD) C.pr_deck (C.hodge_pos P) γ p] at h
    exact h) v w

/-- **The `CoverCore` with constructed frames**, in normalized coordinates -/
noncomputable def toCoverCore (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) :
    CoverCore (g := g) (κ := κ) μ where
  V := C.V P
  Mt := C.Mt
  act_cont := C.act_cont
  pr := C.pr
  pr_cont := C.pr_cont
  pr_mem := C.pr_mem
  pr_surj := C.pr_surj
  pr_smul := C.pr_smul
  Γ := C.Γ
  countΓ := C.countΓ
  deck_cont := C.deck_cont
  deck_free := C.deck_free
  pr_deck := C.pr_deck
  deck_comm := C.deck_comm
  ae_single := C.ae_single P hμ
  dev := C.dev
  dev_area := C.dev_area P
  dev_local := C.dev_local P
  dev_smul := (C.harm P).dev_smul (C.hodge_pos P)
  ρ := C.ρ
  dev_deck := HarmData.dev_deck (C.deckM P hD) C.pr_deck (C.hodge_pos P)
  ρ_K := HarmData.rho_K (C.deckM P hD) (C.hodge_pos P)
  ρ_symp := C.ρ_symp P hD
  chart := C.chart_K P
  hodgeG := C.G P
  hodgeG_cont := C.G_cont P
  hodge_deck := HarmData.hodge_deck (C.deckM P hD) C.pr_deck (C.hodge_pos P)
  forni := (C.harm P).forni (C.hodge_pos P)
  hodge_rot := (C.harm P).hodge_rot (C.hodge_pos P)
  hs := (C.nrmIn P).hs
  hs_cont := (C.nrmIn P).hs_cont
  hs_deck := HarmData.hs_deck (C.deckM P hD) C.pr_deck
  reg := C.reg
  hframe := (C.exists_hframe P).choose
  hframe_meas := (C.exists_hframe P).choose_spec.1
  hframe_orth := (C.exists_hframe P).choose_spec.2.1
  hframe_symp := (C.exists_hframe P).choose_spec.2.2
  bframe := (C.exists_bframe P).choose
  bframe_meas := (C.exists_bframe P).choose_spec.1
  bframe_orth := (C.exists_bframe P).choose_spec.2.1
  bframe_symp := (C.exists_bframe P).choose_spec.2.2.1
  bframe_perp := (C.exists_bframe P).choose_spec.2.2.2

end Normalized

end MarkedCover

end Sat13
end RationalBilliards
