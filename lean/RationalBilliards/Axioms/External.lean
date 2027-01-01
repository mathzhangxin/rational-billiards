/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Strata.SystoleSemicontinuous
import RationalBilliards.Strata.StratumWithoutNames
import RationalBilliards.Sec15_LShape.Diagonals

/-!
# External theorems used by the paper, as axioms

This file declares the `axiom`s for the moduli-space results of [EM18], [EMM15], [NRW20] and for
[AEZ16]; `Axioms/ExternalCited.lean` declares the remaining cited theorems.  Each
axiom is the statement of a theorem from the literature that the paper cites and uses without
proof.  The `README` lists every axiom side by side with the exact statement in its source.

The axioms about moduli space are stated for *ordinary strata of genus at least two* (`2 ≤ g` and
every marked point is a zero, `∀ i, 1 ≤ κ i`), the setting of Theorem 1.1 of the paper and of the
cited sources.  The axiom `AEZ16.weak_asymptotic_diagonals` is about billiards in L-shaped tables
and involves no moduli space.

## The strata `Sat21.UStr 𝔐`, `𝔐.Stratum` and the axioms of [EMM15]

The sources work on the stratum `H₁(α)`, whose zeros have orders and no names.  The space `X` is a
finite manifold cover of a component of the stratum with labelled zeros.  The five results of
[EMM15] are stated on a stratum, as in the source, and not on the cover:

* `Sat21.UStr 𝔐` (`Strata/StratumWithoutNames.lean`) is **the stratum of the sources and of the
  paper**: the quotient of the unit-area locus of `X` by "isomorphic, by an isomorphism that may
  permute the zeros"; `Sat21.uproj 𝔐` is the projection.
* `SurfaceModel.Stratum` is the quotient by `SurfaceModel.Equiv` (the isomorphism fixes every
  zero), the stratum with labelled zeros, a finite cover of `Sat21.UStr 𝔐`; `SurfaceModel.proj` is
  the projection.
* `SurfaceModel.IsAffineMeasure`, `SurfaceModel.IsAffineMeasureU` are [EMM15, Definition 1.1] on the
  two; `SurfaceModel.IsAffineSubmanifold`, `SurfaceModel.IsAffineSubmanifoldU` are [EMM15,
  Definition 1.2]; `SurfaceModel.IsStratumHeight` is the list of properties of [EMM15, Proposition
  2.13], for functions on `Sat21.UStr 𝔐`.
* On `Sat21.UStr 𝔐`: `EMM15.Stratum.exists_height`, `EMM15.Stratum.countable_affine_submanifolds`,
  `EM18.Stratum.P_invariant_SL2_invariant`.
* On `𝔐.Stratum`: `EM18.Stratum.ergodic_P_invariant_affine`, `EMM15.Stratum.orbit_closure_affine`.

**Modelling choices** (flagged in the README):

1. *Points.*  Both spaces are the area-one part of the connected component of the stratum covered
   by `X`.  The restriction to one connected component (open, closed and invariant) only specializes
   the statements.  The two axioms on `𝔐.Stratum` are for **labelled** zeros (PaperLib's
   `IsMarkedDiffeoEquiv` fixes every marked point), while [EMM15] does not label the zeros; the
   labelled stratum is a finite cover of `H₁(α)` with the same period coordinates, and [EMM15, §8]
   itself works with labelled zeros.  They say that the measure or the orbit closure *upstairs* is
   affine; to deduce this from the statement downstairs one needs that relabelling the zeros carries
   an affine measure to an affine measure, which is not formalized.
2. *Affine measures.*  Conditions (i), (ii) of [EMM15, Definition 1.1] (the support is a
   properly immersed submanifold that is linear in period coordinates, and the measure is
   Lebesgue there) are expressed through the manifold cover, where PaperLib's period charts
   live: an ergodic `SL(2, ℝ)`-invariant probability measure `ν` on the stratum is *affine* iff
   it is the image under the projection of an ergodic measure on the cover that is affine in
   PaperLib's sense (`IsAffineInvariantMeasure`: locally a positive combination of Lebesgue measures
   on linear subspaces in period charts).  Period coordinates of the orbifold are those of the
   cover modulo a finite local group.  That the measure upstairs can be taken *ergodic and affine*
   is more than the words of the definition: the full lift of an affine measure (counting sheets)
   is locally linear, but that its ergodic components are again linear is the theorem of Eskin and
   Mirzakhani on the finite cover.  The axioms are thus read on finite level covers of the stratum,
   as the paper does (tex 752-756, 985-990); this step is not derived from the words downstairs.
3. *The cone measure.*  [EMM15, Definition 1.1 (ii)] writes `dν = dν₁ da`.  Here the cone over `ν₁`
   is taken with the homogeneous density `n r^(n-1) dr`, `n = 2d` the real dimension of the cone
   and `r` the factor of the scaling, that is `d a^(d-1) da` for the area `a = r²`
   (`homogeneousConeMeasure`): the density for which the cone over a slice of Lebesgue measure on
   a linear space of real dimension `n` is Lebesgue measure.

## From the stratum to the cover: `SurfaceModel.CoverFacts`

The rest of the project works on the unit-area locus of the cover `X`.  The cover versions of the
five results keep their names (`EMM15.exists_height`, `EMM15.ergodic_P_invariant_affine`, …) and
are **theorems**, proved below from the stratum axioms and from the (G) hypothesis
`SurfaceModel.CoverFacts 𝔐`: five precise facts about the finite covers `uproj` and `proj`
(properness, and four statements on how ergodic affine measures and invariant measures of the
stratum lift to the cover).  They are a hypothesis of the theorems of this file and a theorem for
every finite normal level cover (`SurfaceModel.CoverFacts.ofGeom`).
`EMM15.countable_affine_submanifolds` needs none of them.

## Other trusted statements

* PaperLib itself rests on one axiom, the Eskin–Mirzakhani–Mohammadi megatheorem
  `PaperLib.Dynamics.eskinMirzakhaniMohammadi_uniformParabolicEquidistribution`.
* `Background.upperSemicontinuous_sys` below, a standard fact that the paper uses without a
  reference (tex 953), is a theorem (`Strata/SystoleSemicontinuous.lean`), not an axiom.
-/

open MeasureTheory Filter Topology Set
open scoped Dynamics ENNReal Manifold MatrixGroups

namespace RationalBilliards

open Dynamics Moduli

/-- The upper triangular subgroup `P = {(∗ ∗; 0 ∗)}` of `SL(2, ℝ)` (it contains `-I`). -/
def SL2.upperTriangular : Subgroup SL(2, ℝ) where
  carrier := {p | (p : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    ring
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [ha]

/-! ### Push-forward of invariant and ergodic measures under an equivariant map -/

section PushForward

variable {G α β : Type*} [SMul G α] [SMul G β] [MeasurableSpace α] [MeasurableSpace β]

/-- The image of an invariant measure under a measurable equivariant map is invariant. -/
lemma smulInvariantMeasure_map {μ : Measure α} [SMulInvariantMeasure G α μ] {f : α → β}
    (hf : Measurable f) (hfe : ∀ (c : G) (x : α), f (c • x) = c • f x)
    (hc : ∀ c : G, Measurable fun y : β => c • y) : SMulInvariantMeasure G β (μ.map f) := by
  refine ⟨fun c s hs => ?_⟩
  rw [Measure.map_apply hf (hc c hs), Measure.map_apply hf hs]
  have e : f ⁻¹' ((fun y => c • y) ⁻¹' s) = (fun x => c • x) ⁻¹' (f ⁻¹' s) := by
    ext x; simp only [mem_preimage, hfe]
  rw [e]
  exact SMulInvariantMeasure.measure_preimage_smul c (hf hs)

/-- The image of an ergodic measure under a measurable equivariant map is ergodic. -/
lemma ergodicSMul_map {μ : Measure α} [ErgodicSMul G α μ] {f : α → β}
    (hf : Measurable f) (hfe : ∀ (c : G) (x : α), f (c • x) = c • f x)
    (hc : ∀ c : G, Measurable fun y : β => c • y) : ErgodicSMul G β (μ.map f) := by
  have hinv := smulInvariantMeasure_map (μ := μ) hf hfe hc
  refine { hinv with aeconst_of_forall_preimage_smul_ae_eq := ?_ }
  intro s hs hs'
  have h1 : ∀ c : G, (fun x => c • x) ⁻¹' (f ⁻¹' s) =ᵐ[μ] f ⁻¹' s := by
    intro c
    have h := (hf.quasiMeasurePreserving μ).preimage_ae_eq (hs' c)
    have e : (fun x => c • x) ⁻¹' (f ⁻¹' s) = f ⁻¹' ((fun y => c • y) ⁻¹' s) := by
      ext x; simp only [mem_preimage, hfe]
    rw [e]
    exact h
  have h2 := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G) (μ := μ) (hf hs) h1
  rw [eventuallyEmptyOrUniv_iff] at h2 ⊢
  rcases h2 with h2 | h2
  · left
    exact (ae_map_iff hf.aemeasurable hs).2 h2
  · right
    exact (ae_map_iff hf.aemeasurable hs.compl).2 h2

/-- Ergodicity for a subgroup gives ergodicity for the group, for an invariant measure. -/
lemma ergodicSMul_of_subgroup {G : Type*} [Group G] [MulAction G α] {H : Subgroup G}
    {μ : Measure α} [SMulInvariantMeasure G α μ] (h : ErgodicSMul H α μ) :
    ErgodicSMul G α μ where
  aeconst_of_forall_preimage_smul_ae_eq hs hinv :=
    h.aeconst_of_forall_preimage_smul_ae_eq hs fun p => hinv p

end PushForward

/-- In a hereditarily Lindelöf space, an open set is null iff it misses the support. -/
lemma measure_isOpen_eq_zero_iff {α : Type*} [TopologicalSpace α] [HereditarilyLindelofSpace α]
    [MeasurableSpace α] {μ : Measure α} {W : Set α} (hW : IsOpen W) :
    μ W = 0 ↔ Disjoint W μ.support := by
  constructor
  · intro h
    exact Set.subset_compl_iff_disjoint_right.1 (Measure.subset_compl_support_of_isOpen hW h)
  · intro h
    exact measure_mono_null (Set.subset_compl_iff_disjoint_right.2 h) Measure.measure_compl_support

/-- The support of the image of a measure under a continuous map is the closure of the image of
the support. -/
lemma support_map_eq_closure_image {α β : Type*} [TopologicalSpace α]
    [HereditarilyLindelofSpace α] [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [OpensMeasurableSpace β] {f : α → β} (hf : Continuous f) (hfm : Measurable f)
    (μ : Measure α) : (μ.map f).support = closure (f '' μ.support) := by
  have key : ∀ z : β, z ∉ (μ.map f).support ↔
      ∃ V : Set β, IsOpen V ∧ z ∈ V ∧ Disjoint (f ⁻¹' V) μ.support := by
    intro z
    rw [Measure.notMem_support_iff_exists]
    constructor
    · rintro ⟨U, hU, hU0⟩
      refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, ?_⟩
      rw [← measure_isOpen_eq_zero_iff (isOpen_interior.preimage hf),
        ← Measure.map_apply hfm isOpen_interior.measurableSet]
      exact measure_mono_null interior_subset hU0
    · rintro ⟨V, hV, hzV, hdis⟩
      refine ⟨V, hV.mem_nhds hzV, ?_⟩
      rw [Measure.map_apply hfm hV.measurableSet]
      exact (measure_isOpen_eq_zero_iff (hV.preimage hf)).2 hdis
  ext z
  rw [← not_iff_not, key, mem_closure_iff]
  push Not
  refine exists_congr fun V => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Set.disjoint_left, Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h _ ⟨h1, x, hx, rfl⟩
    exact h h1 hx
  · intro h x hx hx'
    exact h (f x) ⟨hx, x, hx', rfl⟩

/-- The support of the image of a measure under a continuous map depends only on the support of
the measure. -/
lemma support_map_eq_of_support_eq {α β : Type*} [TopologicalSpace α]
    [HereditarilyLindelofSpace α] [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [OpensMeasurableSpace β] {f : α → β} (hf : Continuous f) (hfm : Measurable f)
    {μ₁ μ₂ : Measure α} (h : μ₁.support = μ₂.support) :
    (μ₁.map f).support = (μ₂.map f).support := by
  rw [support_map_eq_closure_image hf hfm, support_map_eq_closure_image hf hfm, h]

/-! ### The stratum with labelled zeros as a quotient of the cover -/

namespace SurfaceModel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- The relation `SurfaceModel.Equiv` ("same translation surface") on the unit-area locus. -/
def setoid : Setoid (unitAreaLocus A) where
  r x y := 𝔐.Equiv (x : X) (y : X)
  iseqv := ⟨fun _ => Equiv.refl 𝔐 _, fun h => h.symm, fun h h' => h.trans h'⟩

/-- **The stratum with labelled zeros** (area one, the component covered by `X`): the
quotient of the unit-area locus of `X` by `SurfaceModel.Equiv`.  See the module docstring for the
modelling choices. -/
def Stratum : Type _ := Quotient 𝔐.setoid

/-- The quotient topology on the stratum. -/
instance : TopologicalSpace 𝔐.Stratum := instTopologicalSpaceQuotient

/-- The Borel σ-algebra of the stratum. -/
instance : MeasurableSpace 𝔐.Stratum := borel _

instance : BorelSpace 𝔐.Stratum := ⟨rfl⟩

/-- The projection from the unit-area locus of the cover to the stratum. -/
def proj : unitAreaLocus A → 𝔐.Stratum := Quotient.mk _

lemma isQuotientMap_proj : Topology.IsQuotientMap 𝔐.proj := isQuotientMap_quotient_mk'

lemma continuous_proj : Continuous 𝔐.proj := 𝔐.isQuotientMap_proj.continuous

lemma measurable_proj : Measurable 𝔐.proj := 𝔐.continuous_proj.measurable

lemma proj_eq_proj_iff {x y : unitAreaLocus A} : 𝔐.proj x = 𝔐.proj y ↔ 𝔐.Equiv (x : X) (y : X) :=
  Quotient.eq

/-- The action of `SL(2, ℝ)` on the stratum, induced from the cover (`Equiv.smul`). -/
instance : MulAction SL(2, ℝ) 𝔐.Stratum where
  smul h := Quotient.map (fun x : unitAreaLocus A => h • x) fun _ _ hxy => Equiv.smul hxy h
  one_smul q := Quotient.inductionOn q fun x => congrArg (Quotient.mk _) (one_smul _ x)
  mul_smul a b q := Quotient.inductionOn q fun x => congrArg (Quotient.mk _) (mul_smul a b x)

lemma proj_smul (h : SL(2, ℝ)) (x : unitAreaLocus A) : 𝔐.proj (h • x) = h • 𝔐.proj x := rfl

end SurfaceModel

namespace Sat21

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- (D) forget the names of the marked points -/
def forget : 𝔐.Stratum → UStr 𝔐 :=
  Quotient.lift (uproj 𝔐) fun _ _ h => (uproj_eq_iff 𝔐).2 (Sat20U.UEquiv.of_equiv h)

lemma forget_proj (x : unitAreaLocus A) : forget 𝔐 (𝔐.proj x) = uproj 𝔐 x := rfl

lemma continuous_forget : Continuous (forget 𝔐) := (continuous_uproj 𝔐).quotient_lift _

lemma forget_smul (h : SL(2, ℝ)) (z : 𝔐.Stratum) : forget 𝔐 (h • z) = h • forget 𝔐 z := by
  obtain ⟨x, rfl⟩ := 𝔐.isQuotientMap_proj.surjective z
  rfl

end Sat21

namespace SurfaceModel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

lemma continuous_const_smul_stratum (h : SL(2, ℝ)) :
    Continuous fun z : 𝔐.Stratum => h • z := by
  rw [𝔐.isQuotientMap_proj.continuous_iff]
  exact 𝔐.continuous_proj.comp (continuous_const_smul h)

lemma measurable_const_smul_stratum (h : SL(2, ℝ)) : Measurable fun z : 𝔐.Stratum => h • z :=
  (𝔐.continuous_const_smul_stratum h).measurable

/-- **Affine measure on the stratum with labelled zeros, [EMM15, Definition 1.1]**: "An ergodic
`SL(2, R)`-invariant probability measure `ν₁` on `H₁(α)` is called affine if the following hold: (i)
The support `M₁` of `ν₁` is an immersed submanifold of `H₁(α)`, i.e. there exists a manifold `N` and
a proper continuous map `f : N → H₁(α)` so that `M₁ = f(N)`. The self-intersection set of `M₁`, i.e.
the set of points of `M₁` which do not have a unique preimage under `f`, is a closed subset of `M₁`
of `ν₁`-measure 0. Furthermore, each point in `N` has a neighborhood `U` such that locally `ℝf(U)`
is given by a complex linear subspace defined over `ℝ` in the period coordinates. (ii) Let `ν` be
the measure supported on `ℝM₁` so that `dν = dν₁ da`. Then each point in `N` has a neighborhood `U`
such that the restriction of `ν` to `ℝf(U)` is an affine linear measure in the period coordinates on
`ℝf(U)`, i.e. it is (up to normalization) the restriction of the Lebesgue measure `λ` to the
subspace `ℝf(U)`."

Modelling choice (module docstring, item 2): clauses (i), (ii) are read in the period charts of
the manifold cover: `ν` is the image of an `SL(2, ℝ)`-ergodic measure on the cover satisfying
PaperLib's `IsAffineInvariantMeasure`. -/
structure IsAffineMeasure (ν : Measure 𝔐.Stratum) : Prop where
  /-- "probability measure" -/
  isProbabilityMeasure : IsProbabilityMeasure ν
  /-- "ergodic `SL(2, R)`-invariant" -/
  ergodic : ErgodicSMul SL(2, ℝ) 𝔐.Stratum ν
  /-- (i), (ii), read in the period charts of the manifold cover -/
  affine : ∃ μ : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A μ ∧
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ ∧ μ.map 𝔐.proj = ν

/-- **Affine invariant submanifold of the stratum with labelled zeros, [EMM15, Definition 1.2]**:
"We say that any suborbifold `M₁` for which there exists a measure `ν₁` such that the pair
`(M₁, ν₁)` satisfies (i) and (ii) an affine invariant submanifold." -/
def IsAffineSubmanifold (M : Set 𝔐.Stratum) : Prop :=
  ∃ ν : Measure 𝔐.Stratum, 𝔐.IsAffineMeasure ν ∧ ν.support = M

/-- **Affine measure on the stratum of the paper, [EMM15, Definition 1.1]** (quoted at
`SurfaceModel.IsAffineMeasure`): an ergodic `SL(2, ℝ)`-invariant probability measure on
`Sat21.UStr 𝔐`, the stratum whose zeros have no names, that is the image of an
`SL(2, ℝ)`-ergodic measure on the cover satisfying PaperLib's `IsAffineInvariantMeasure`.  Modelling
choice: item 2 of the module docstring. -/
structure IsAffineMeasureU (ν : Measure (Sat21.UStr 𝔐)) : Prop where
  /-- "probability measure" -/
  isProbabilityMeasure : IsProbabilityMeasure ν
  /-- "ergodic `SL(2, R)`-invariant" -/
  ergodic : ErgodicSMul SL(2, ℝ) (Sat21.UStr 𝔐) ν
  /-- (i), (ii), read in the period charts of the manifold cover -/
  affine : ∃ μ : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A μ ∧
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ ∧ μ.map (Sat21.uproj 𝔐) = ν

/-- **Affine invariant submanifold of the stratum of the paper, [EMM15, Definition 1.2]** (quoted at
`SurfaceModel.IsAffineSubmanifold`): the support of an affine measure on `Sat21.UStr 𝔐`. -/
def IsAffineSubmanifoldU (M : Set (Sat21.UStr 𝔐)) : Prop :=
  ∃ ν : Measure (Sat21.UStr 𝔐), 𝔐.IsAffineMeasureU ν ∧ ν.support = M

/-- `f` is a **height function** for `M` on the stratum `Sat21.UStr 𝔐` of the paper: the properties
listed in [EMM15, Proposition 2.13] (quoted in the docstring of `EMM15.Stratum.exists_height`):
`f : H₁(α) → [1, ∞]` is `SO(2)`-invariant; (a) `f(x) = ∞` iff `x ∈ M`, `f` is bounded on compact
subsets of `H₁(α) ∖ M`, and for any `ℓ > 0` the set `closure {f ≤ ℓ}` is a compact subset of
`H₁(α) ∖ M`; (b) there is `b > 0` and for every `0 < c < 1` there is `t₀ > 0` with
`(A_t f)(x) ≤ c f(x) + b` for all `x ∈ H₁(α) ∖ M` and `t > t₀`; (c) there is `σ > 1` with
`σ⁻¹ f(x) ≤ f(g x) ≤ σ f(x)` for `g` in a neighbourhood of the identity and all `x`.  (`ℓ` is
allowed to be any finite value; for `ℓ < 1` the sublevel set is empty.) -/
structure IsStratumHeight (M : Set (Sat21.UStr 𝔐)) (f : Sat21.UStr 𝔐 → ℝ≥0∞) : Prop where
  one_le : ∀ z, 1 ≤ f z
  rot : ∀ (θ : ℝ) (z : Sat21.UStr 𝔐), f (SL2.rSL θ • z) = f z
  eq_top_iff : ∀ z, f z = ∞ ↔ z ∈ M
  bounded_on_compact : ∀ K : Set (Sat21.UStr 𝔐), IsCompact K → Disjoint K M →
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ z ∈ K, f z ≤ C
  compact_sublevel : ∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ →
    IsCompact (closure {z | f z ≤ ℓ}) ∧ Disjoint (closure {z | f z ≤ ℓ}) M
  contraction : ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ c : ℝ, 0 < c → c < 1 → ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ z : Sat21.UStr 𝔐, z ∉ M → ∀ t : ℝ, t₀ < t →
      circleAvg t f z ≤ ENNReal.ofReal c * f z + b
  distortion : ∃ σ : ℝ≥0∞, 1 < σ ∧ σ ≠ ∞ ∧ ∀ᶠ h : SL(2, ℝ) in 𝓝 1,
    ∀ z : Sat21.UStr 𝔐, σ⁻¹ * f z ≤ f (h • z) ∧ f (h • z) ≤ σ * f z

/-- **(G) Facts about the finite covers `uproj : unitAreaLocus A → Sat21.UStr 𝔐` and
`proj : unitAreaLocus A → 𝔐.Stratum`** used to transport the results of [EMM15] from the stratum
to the cover ("Local computations are carried out on a
finite manifold cover of `M` given by a normal torsion-free level structure with labelled zeros;
measures on `M` are lifted to it by counting sheets with orbifold multiplicity", tex 752–755,
985–990).  They are geometric statements about this finite cover and a hypothesis of the theorems
that use them; for a finite normal level cover they are proved (`SurfaceModel.CoverFacts.ofGeom`).

* `isProper` — `uproj` is proper (a finite covering of an orbifold).
* `lift_SL2_invariant` — a `P`-invariant probability measure on the cover whose image on the
  stratum `Sat21.UStr 𝔐` is `SL(2, ℝ)`-invariant is `SL(2, ℝ)`-invariant ([EMM15, Theorem 1.3]
  read on the cover, which is a stratum with a level structure).
* `lift_affine` — an `SL(2, ℝ)`-ergodic probability measure on the cover with the same image on
  `𝔐.Stratum` as an ergodic affine measure is affine (it is a normalized ergodic component of the
  sheet-counting lift of that image, which is affine sheet by sheet).
* `lift_unique` — two ergodic affine measures on the cover with the same image and the same
  support are equal (both are the normalized sheet-counting lift restricted to that support).
* `lift_orbit_closure` — if the orbit of `proj x` is dense in the support of the image of an
  ergodic affine measure `μ₀`, then the orbit closure of `x` is the support of an ergodic affine
  measure with the same image (the component of the lift through `x`).

Degeneracy check: if `𝔐.Equiv` is equality (a one-sheeted cover of the stratum with labelled zeros),
all five hold (`SurfaceModel.coverFacts_of_injective`); each lifting statement needs, as input, an
affine measure upstairs with the prescribed image, which only the stratum axioms provide. -/
class CoverFacts : Prop where
  isProper : ∀ K : Set (Sat21.UStr 𝔐), IsCompact K → IsCompact (Sat21.uproj 𝔐 ⁻¹' K)
  lift_SL2_invariant : ∀ η : Measure (unitAreaLocus A), IsProbabilityMeasure η →
    SMulInvariantMeasure SL2.upperTriangular (unitAreaLocus A) η →
    SMulInvariantMeasure SL(2, ℝ) (Sat21.UStr 𝔐) (η.map (Sat21.uproj 𝔐)) →
    SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) η
  lift_affine : ∀ η μ₀ : Measure (unitAreaLocus A), IsProbabilityMeasure η →
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) η →
    IsAffineInvariantMeasure (abelianPeriodDim g m) A μ₀ →
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ₀ → η.map 𝔐.proj = μ₀.map 𝔐.proj →
    IsAffineInvariantMeasure (abelianPeriodDim g m) A η
  lift_unique : ∀ η₁ η₂ : Measure (unitAreaLocus A),
    IsAffineInvariantMeasure (abelianPeriodDim g m) A η₁ →
    IsAffineInvariantMeasure (abelianPeriodDim g m) A η₂ →
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) η₁ → ErgodicSMul SL(2, ℝ) (unitAreaLocus A) η₂ →
    η₁.map 𝔐.proj = η₂.map 𝔐.proj → η₁.support = η₂.support → η₁ = η₂
  lift_orbit_closure : ∀ μ₀ : Measure (unitAreaLocus A),
    IsAffineInvariantMeasure (abelianPeriodDim g m) A μ₀ →
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ₀ → ∀ x : unitAreaLocus A,
    (μ₀.map 𝔐.proj).support = closure (MulAction.orbit SL(2, ℝ) (𝔐.proj x)) →
    ∃ μ : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A μ ∧
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ ∧ μ.map 𝔐.proj = μ₀.map 𝔐.proj ∧
      μ.support = closure (MulAction.orbit SL(2, ℝ) x)

end SurfaceModel

/-! ### The results of [EMM15] on the stratum (axioms) -/

section AxiomsEMM

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **[EMM15, Proposition 2.13]** (Eskin–Mirzakhani–Mohammadi, *Isolation, equidistribution, and
orbit closures for the `SL(2, ℝ)` action on moduli space*, Ann. of Math. 182 (2015)), on the
stratum of the source and of the paper, whose zeros have no names (`Sat21.UStr 𝔐`).

"Let `M ⊂ H₁(α)` be an affine invariant submanifold. (In this proposition `M = ∅` is allowed.)
Then there exists an `SO(2)`-invariant function `f_M : H₁(α) → [1, ∞]` with the following
properties: (a) `f_M(x) = ∞` if and only if `x ∈ M`, and `f_M` is bounded on compact subsets of
`H₁(α) ∖ M`.  For any `ℓ > 0`, the set `closure {x : f_M(x) ≤ ℓ}` is a compact subset of
`H₁(α) ∖ M`.  (b) There exists `b > 0` (depending on `M`) and for every `0 < c < 1` there exists
`t₀ > 0` (depending on `M` and `c`) such that for all `x ∈ H₁(α) ∖ M` and all `t > t₀`,
`(A_t f_M)(x) ≤ c f_M(x) + b`.  (c) There exists `σ > 1` such that for all `g ∈ SL(2, ℝ)` in some
neighborhood of the identity and all `x ∈ H₁(α)`, `σ⁻¹ f_M(x) ≤ f_M(g x) ≤ σ f_M(x)`."

Here `(A_t f)(x) = (1/2π) ∫₀^{2π} f(a_t r_θ x) dθ` (`circleAvg`), and all these properties are the
fields of `SurfaceModel.IsStratumHeight`.  Reading of the source: `H₁(α)` is replaced by the
component that the level cover covers; "affine invariant submanifold" is
`SurfaceModel.IsAffineSubmanifoldU`. -/
axiom EMM15.Stratum.exists_height (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (M : Set (Sat21.UStr 𝔐)) (hM : M = ∅ ∨ 𝔐.IsAffineSubmanifoldU M) :
    ∃ f : Sat21.UStr 𝔐 → ℝ≥0∞, 𝔐.IsStratumHeight M f

/-- **[EMM15, Theorem 1.3]**, first half, on the stratum of the source and of the paper, whose zeros
have no names (the main result of [EM18], Eskin–Mirzakhani, *Invariant and stationary measures for
the `SL(2, ℝ)` action on moduli space*, Publ. Math. IHÉS 127 (2018)): "Let `P ⊂ SL(2, ℝ)` denote the
subgroup `(∗ ∗; 0 ∗)`. … Theorem 1.3. Let `ν` be any `P`-invariant probability measure on `H₁(α)`.
Then `ν` is `SL(2, ℝ)`-invariant and affine."  Only the `SL(2, ℝ)`-invariance is stated here. -/
axiom EM18.Stratum.P_invariant_SL2_invariant (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) (ν : Measure (Sat21.UStr 𝔐)) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure SL2.upperTriangular (Sat21.UStr 𝔐) ν] :
    SMulInvariantMeasure SL(2, ℝ) (Sat21.UStr 𝔐) ν

/-- **[EMM15, Theorem 1.3]** on the stratum with labelled zeros, for `P`-ergodic measures (quoted in
the docstring of `EM18.Stratum.P_invariant_SL2_invariant`): "Let `ν` be any `P`-invariant
probability measure on `H₁(α)`. Then `ν` is `SL(2, ℝ)`-invariant and affine."  "Affine" is [EMM15,
Definition 1.1] (`SurfaceModel.IsAffineMeasure`), which is defined for ergodic `SL(2, ℝ)`-invariant
measures; a `P`-ergodic `SL(2, ℝ)`-invariant measure is `SL(2, ℝ)`-ergodic, so for `P`-ergodic `ν`
the statement is the source's, read with labelled zeros (item 1 of the module docstring). -/
axiom EM18.Stratum.ergodic_P_invariant_affine (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) (ν : Measure 𝔐.Stratum) [IsProbabilityMeasure ν]
    [ErgodicSMul SL2.upperTriangular 𝔐.Stratum ν] : 𝔐.IsAffineMeasure ν

/-- **[EMM15, Proposition 2.16]**, on the stratum of the source and of the paper, whose zeros have
no names: "There are at most countably many affine invariant submanifolds in each stratum." -/
axiom EMM15.Stratum.countable_affine_submanifolds (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) : {M : Set (Sat21.UStr 𝔐) | 𝔐.IsAffineSubmanifoldU M}.Countable

/-- **[EMM15, Theorem 2.1]**, on the stratum with labelled zeros (arXiv:1305.3015v4, p. 3): "Theorem
2.1. Suppose `x ∈ H₁(α)`. Then, the orbit closure `\overline{P x} = \overline{SL(2, R) x}` is an
affine invariant submanifold of `H₁(α)`."  Only the `SL(2, ℝ)`-orbit closure is stated. -/
axiom EMM15.Stratum.orbit_closure_affine (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) (z : 𝔐.Stratum) :
    𝔐.IsAffineSubmanifold (closure (MulAction.orbit SL(2, ℝ) z))

end AxiomsEMM

/-! ### The other axioms of this file -/

section AxiomsOther

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **[NRW20, Theorem 2.3]** (Nevo–Rühr–Weiss, *Effective counting on translation surfaces*,
Adv. Math. 360 (2020); the statement is attributed there to [EM01, Theorem 5.2, Lemma 5.5] and
[Vee98, Corollary 2.8]).

"For any `x ∈ L`, and for any `1 ≤ α₂ < 2`, `sup_{t>0} π_L(Σ_t)(ℓ(x)^{-α₂}) < ∞`.  The bound can
be taken to be uniform as `x` ranges over compact sets in `L`."

Here `ℓ(x)` is the Euclidean length of a shortest saddle connection of `x`, and
`π(Σ_t) f (x) = ∫_K f(a_t k x) dm_K(k)` is the average over the circle `K = SO(2)`.  We use it for
the locus `L` equal to the whole stratum component. -/
axiom NRW20.systole_circle_moment (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (K : Set (unitAreaLocus A)) (hK : IsCompact K) (α₂ : ℝ) (h1 : 1 ≤ α₂) (h2 : α₂ < 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x ∈ K, ∀ t : ℝ, 0 < t →
      circleAvg t (fun y : unitAreaLocus A => (ENNReal.ofReal (𝔐.sys y))⁻¹ ^ α₂) x ≤ C

/-- **Background fact (not cited explicitly in the paper).**  The systole is an upper
semicontinuous function on the stratum: a saddle connection persists, with nearly the same
length, on all nearby surfaces.  (In fact the systole is continuous.)  The paper uses this
implicitly in Section 2.3, when the bound on the inverse systole moment is passed to weak limits
of circle measures.  Proved in `Strata/SystoleSemicontinuous.lean`. -/
theorem Background.upperSemicontinuous_sys (_hg : 2 ≤ g) (_hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) : UpperSemicontinuous fun x : unitAreaLocus A => 𝔐.sys x :=
  Usc.upperSemicontinuous_sys 𝔐

/-- **[AEZ16, Theorem 1.7 (ii)]** (Athreya–Eskin–Zorich, *Right-angled billiards and volumes of
moduli spaces of quadratic differentials on `ℂP¹`*, Ann. Sci. Éc. Norm. Supér. 49 (2016)).

"Suppose `Π` is an L-shaped billiard table as in Figure 4. Let `a = |P₃P₄| / |P₁P₂|`,
`b = |P₂P₃| / |P₄P₅|`. Then, (i) If `a` and `b` are both rational, or if there exists a non-square
integer `D > 0` such that `a, b ∈ ℚ(√D)` and `a + b̄ = 1` (where `b̄` is the Galois conjugate of
`b`), then `N_ij(Π, L) ∼ c_ij L² / (Area of the billiard table)`.  (ii) For any other L-shaped
billiard table, we have the "weak asymptotic formulas"
`N_ij(Π, L) "∼" (1/2π) · L² / (Area of the billiard table)` and
`N_i0(Π, L) "∼" (2/π) · L² / (Area of the billiard table)`."

Here `P₀` is the corner with interior angle `3π/2`, `P₁, …, P₅` are the right-angle corners,
`N_ij(Π, L)` is the number of (non-oriented) generalized diagonals of length at most `L` joining
`P_i` and `P_j`, and ([AEZ16, Section 2.2]) `N(L) "∼" c L²` means
`lim_{L→∞} (1/L) ∫₀^L N(e^t) e^{-2t} dt = c`.

Only the first formula of (ii) is used, for pairs of distinct right-angle corners, and only for
the tables `Q(a', b')` of the paper, which have area one.  In the paper's coordinates the two side
ratios of [AEZ16] are `1/a'` and `1/b'` (in one order or the other, depending on the labelling of
Figure 4; the exceptional condition is symmetric). -/
axiom AEZ16.weak_asymptotic_diagonals (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hb1 : b < 1) (hex : ¬ LExceptional (1 / a) (1 / b)) (i j : Fin 5) (hij : i ≠ j) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T,
        ((Table.LShape a b).diagCount (Table.LShapeCorner a b i) (Table.LShapeCorner a b j)
          (Real.exp t) : ℝ) * Real.exp (-2 * t))
      atTop (𝓝 (1 / (2 * Real.pi)))

end AxiomsOther

/-! ### The cover versions of the results of [EMM15] (theorems)

Each theorem below is the statement used by the rest of the project, on the unit-area locus of
the cover `X`, proved from the corresponding axiom on `𝔐.Stratum` and, except for the countability,
from the (G) hypothesis `SurfaceModel.CoverFacts 𝔐`. -/

namespace SurfaceModel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- The saturation of a set is the preimage of its image in the stratum. -/
lemma preimage_image_saturate (s : Set (unitAreaLocus A)) :
    𝔐.proj ⁻¹' (𝔐.proj '' 𝔐.saturate s) = 𝔐.saturate s := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
    exact ⟨z, hz, hzy.trans ((𝔐.proj_eq_proj_iff).1 hyx)⟩
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The image of the saturation is the image. -/
lemma image_saturate (s : Set (unitAreaLocus A)) : 𝔐.proj '' 𝔐.saturate s = 𝔐.proj '' s := by
  ext z
  constructor
  · rintro ⟨y, ⟨x, hx, hxy⟩, rfl⟩
    exact ⟨x, hx, (𝔐.proj_eq_proj_iff).2 hxy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, 𝔐.subset_saturate s hx, rfl⟩

lemma image_orbit (y : unitAreaLocus A) :
    𝔐.proj '' MulAction.orbit SL(2, ℝ) y = MulAction.orbit SL(2, ℝ) (𝔐.proj y) := by
  ext z
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h • y, ⟨h, rfl⟩, rfl⟩

lemma uproj_image_orbit (y : unitAreaLocus A) :
    Sat21.uproj 𝔐 '' MulAction.orbit SL(2, ℝ) y =
      MulAction.orbit SL(2, ℝ) (Sat21.uproj 𝔐 y) := by
  ext z
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h • y, ⟨h, rfl⟩, rfl⟩

/-- `uLocus` is the preimage of its image in the stratum. -/
lemma uproj_preimage_image_uLocus (y : unitAreaLocus A) :
    Sat21.uproj 𝔐 ⁻¹' (Sat21.uproj 𝔐 '' Sat20U.uLocus 𝔐 y) = Sat20U.uLocus 𝔐 y := by
  refine subset_antisymm ?_ (subset_preimage_image _ _)
  rintro z ⟨w, ⟨x, hx, h⟩, hw⟩
  exact ⟨x, hx, h.trans ((Sat21.uproj_eq_iff 𝔐).1 hw)⟩

variable {𝔐} in
/-- The image in the stratum of a stratum locus `N = uLocus y` is the orbit closure of the image of
`y`, and `N` is its preimage. -/
lemma IsStratumLocus.image_eq {N : Set (unitAreaLocus A)} (hN : 𝔐.IsStratumLocus N)
    {y : unitAreaLocus A} (hy : N = Sat20U.uLocus 𝔐 y) :
    Sat21.uproj 𝔐 '' N = closure (MulAction.orbit SL(2, ℝ) (Sat21.uproj 𝔐 y)) := by
  apply le_antisymm
  · rw [hy, ← uproj_image_orbit]
    rintro _ ⟨z, ⟨x, hx, h⟩, rfl⟩
    rw [← (Sat21.uproj_eq_iff 𝔐).2 h]
    exact image_closure_subset_closure_image (Sat21.continuous_uproj 𝔐) ⟨x, hx, rfl⟩
  · apply closure_minimal
    · rw [← uproj_image_orbit]
      refine image_mono ?_
      rw [hy]
      rintro _ ⟨h, rfl⟩
      exact Sat20U.smul_mem_uLocus (Sat20U.mem_uLocus y) h
    · have hpre : Sat21.uproj 𝔐 ⁻¹' (Sat21.uproj 𝔐 '' N) = N := by
        rw [hy, uproj_preimage_image_uLocus]
      rw [← (Sat21.isQuotientMap_uproj 𝔐).isClosed_preimage, hpre]
      exact hN.isClosed

variable {𝔐} in
/-- Pulling back a height function of the stratum gives a height function on the cover. -/
lemma isHeight_comp [hcov : 𝔐.CoverFacts] {M : Set (Sat21.UStr 𝔐)}
    {f : Sat21.UStr 𝔐 → ℝ≥0∞} (hf : 𝔐.IsStratumHeight M f) {N : Set (unitAreaLocus A)}
    (hNM : Sat21.uproj 𝔐 ⁻¹' M = N) :
    𝔐.IsHeight N (f ∘ Sat21.uproj 𝔐) where
  one_le x := hf.one_le _
  equiv x y hxy := congrArg f ((Sat21.uproj_eq_iff 𝔐).2 (.of_equiv hxy))
  rot θ x := hf.rot θ (Sat21.uproj 𝔐 x)
  eq_top_iff x := by
    rw [Function.comp_apply, hf.eq_top_iff, ← hNM]
    rfl
  bounded_on_compact K hK hKN := by
    obtain ⟨C, hC, hb⟩ := hf.bounded_on_compact (Sat21.uproj 𝔐 '' K)
      (hK.image (Sat21.continuous_uproj 𝔐))
      (by
        rw [Set.disjoint_left]
        rintro _ ⟨k, hk, rfl⟩ hkM
        exact Set.disjoint_left.1 hKN hk (hNM ▸ hkM))
    exact ⟨C, hC, fun x hx => hb _ ⟨x, hx, rfl⟩⟩
  compact_sublevel ℓ hℓ := by
    obtain ⟨hc, hd⟩ := hf.compact_sublevel ℓ hℓ
    have hsub : closure {x | (f ∘ Sat21.uproj 𝔐) x ≤ ℓ} ⊆ Sat21.uproj 𝔐 ⁻¹' closure {z | f z ≤ ℓ} :=
      (Sat21.continuous_uproj 𝔐).closure_preimage_subset {z | f z ≤ ℓ}
    refine ⟨(hcov.isProper _ hc).of_isClosed_subset isClosed_closure hsub, ?_⟩
    rw [← hNM]
    exact (hd.preimage (Sat21.uproj 𝔐)).mono_left hsub
  contraction := by
    obtain ⟨b, hb, h⟩ := hf.contraction
    refine ⟨b, hb, fun c hc0 hc1 => ?_⟩
    obtain ⟨t₀, ht₀, h'⟩ := h c hc0 hc1
    refine ⟨t₀, ht₀, fun x hx t ht => h' (Sat21.uproj 𝔐 x) (fun hxM => hx ?_) t ht⟩
    rw [← hNM]
    exact hxM
  distortion := by
    obtain ⟨σ, h1, h2, h3⟩ := hf.distortion
    exact ⟨σ, h1, h2, h3.mono fun h hh x => hh (Sat21.uproj 𝔐 x)⟩

/-- An ergodic affine measure on the cover has an affine image on the stratum with labelled
zeros. -/
lemma isAffineMeasure_map {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) : 𝔐.IsAffineMeasure (μ.map 𝔐.proj) where
  isProbabilityMeasure := by
    have := hμ.2.1
    infer_instance
  ergodic := ergodicSMul_map 𝔐.measurable_proj (fun c x => 𝔐.proj_smul c x)
    𝔐.measurable_const_smul_stratum
  affine := ⟨μ, hμ, herg, rfl⟩

/-- An ergodic affine measure on the cover has an affine image on the stratum of the paper. -/
lemma isAffineMeasureU_map {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) :
    𝔐.IsAffineMeasureU (μ.map (Sat21.uproj 𝔐)) where
  isProbabilityMeasure := by
    have := hμ.2.1
    have := (Sat21.continuous_uproj 𝔐).measurable
    infer_instance
  ergodic := ergodicSMul_map (Sat21.continuous_uproj 𝔐).measurable
    (fun c x => Sat21.uproj_smul 𝔐 c x) fun c => (continuous_const_smul c).measurable
  affine := ⟨μ, hμ, herg, rfl⟩

end SurfaceModel

section CoverTheorems

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **[EMM15, Theorem 2.1] on the stratum of the paper**: the orbit closures of `Sat21.UStr 𝔐` are
affine invariant submanifolds.  Proof: the orbit closure is the closure of the image of the one with
labelled zeros (`EMM15.Stratum.orbit_closure_affine`), and the image of an affine measure is
affine. -/
theorem EMM15.orbit_closure_affineU (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (z : Sat21.UStr 𝔐) : 𝔐.IsAffineSubmanifoldU (closure (MulAction.orbit SL(2, ℝ) z)) := by
  obtain ⟨x, rfl⟩ := (Sat21.isQuotientMap_uproj 𝔐).surjective z
  obtain ⟨ν, hν, hsupp⟩ := EMM15.Stratum.orbit_closure_affine hg hκ 𝔐 (𝔐.proj x)
  obtain ⟨μ, hμ, herg, rfl⟩ := hν.affine
  refine ⟨_, 𝔐.isAffineMeasureU_map hμ herg, ?_⟩
  have hc := 𝔐.continuous_proj
  have hu := Sat21.continuous_uproj 𝔐
  rw [support_map_eq_closure_image hc hc.measurable, ← 𝔐.image_orbit] at hsupp
  rw [support_map_eq_closure_image hu hu.measurable, ← 𝔐.uproj_image_orbit]
  -- the two images in the stratum with labelled zeros have the same closure
  have hf : Continuous (Sat21.forget 𝔐) := Sat21.continuous_forget 𝔐
  have key : ∀ s : Set (unitAreaLocus A),
      closure (Sat21.uproj 𝔐 '' s) = closure (Sat21.forget 𝔐 '' closure (𝔐.proj '' s)) := by
    intro s
    rw [closure_image_closure hf, image_image]
    rfl
  rw [key, key, hsupp]

/-- **[EMM15, Proposition 2.13] on the cover**: a height function for the preimage `N` of an
affine invariant submanifold of the stratum (or `N = ∅`), constant on `Equiv` classes (the pull
back of the height function of the stratum, `EMM15.Stratum.exists_height`).  Uses the properness
of the cover (`CoverFacts.isProper`) for the compactness of the sublevel sets. -/
theorem EMM15.exists_height (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts] (N : Set (unitAreaLocus A)) (hN : N = ∅ ∨ 𝔐.IsStratumLocus N) :
    ∃ f : unitAreaLocus A → ℝ≥0∞, 𝔐.IsHeight N f := by
  obtain ⟨M, hM, hNM⟩ : ∃ M : Set (Sat21.UStr 𝔐), (M = ∅ ∨ 𝔐.IsAffineSubmanifoldU M) ∧
      Sat21.uproj 𝔐 ⁻¹' M = N := by
    rcases hN with rfl | hN
    · exact ⟨∅, Or.inl rfl, rfl⟩
    · obtain ⟨y, hy⟩ := hN.exists_orbit
      refine ⟨Sat21.uproj 𝔐 '' N, Or.inr ?_, ?_⟩
      · rw [hN.image_eq hy]
        exact EMM15.orbit_closure_affineU hg hκ 𝔐 _
      · rw [hy]
        exact 𝔐.uproj_preimage_image_uLocus _
  obtain ⟨f, hf⟩ := EMM15.Stratum.exists_height hg hκ 𝔐 M hM
  exact ⟨f ∘ Sat21.uproj 𝔐, SurfaceModel.isHeight_comp hf hNM⟩

/-- **[EMM15, Theorem 1.3], first half, on the cover**: a `P`-invariant probability measure on the
unit-area locus of `X` is `SL(2, ℝ)`-invariant (from `EM18.Stratum.P_invariant_SL2_invariant`
and `CoverFacts.lift_SL2_invariant`). -/
theorem EMM15.P_invariant_SL2_invariant (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [hcov : 𝔐.CoverFacts]
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    [SMulInvariantMeasure SL2.upperTriangular (unitAreaLocus A) η] :
    SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) η := by
  have hm := (Sat21.continuous_uproj 𝔐).measurable
  have hP : SMulInvariantMeasure SL2.upperTriangular (Sat21.UStr 𝔐) (η.map (Sat21.uproj 𝔐)) :=
    smulInvariantMeasure_map hm (fun c x => Sat21.uproj_smul 𝔐 (c : SL(2, ℝ)) x)
      fun c => (continuous_const_smul (c : SL(2, ℝ))).measurable
  have : IsProbabilityMeasure (η.map (Sat21.uproj 𝔐)) := inferInstance
  exact hcov.lift_SL2_invariant η inferInstance inferInstance
    (EM18.Stratum.P_invariant_SL2_invariant hg hκ 𝔐 (η.map (Sat21.uproj 𝔐)))

/-- **[EMM15, Theorem 1.3] on the cover, for `P`-ergodic measures**: a `P`-ergodic probability
measure on the unit-area locus of `X` is affine in the sense of PaperLib (from
`EM18.Stratum.ergodic_P_invariant_affine`, `EM18.Stratum.P_invariant_SL2_invariant` and
`CoverFacts.lift_SL2_invariant`, `CoverFacts.lift_affine`). -/
theorem EMM15.ergodic_P_invariant_affine (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [hcov : 𝔐.CoverFacts]
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    [hη : ErgodicSMul SL2.upperTriangular (unitAreaLocus A) η] :
    IsAffineInvariantMeasure (abelianPeriodDim g m) A η := by
  have hinv := EMM15.P_invariant_SL2_invariant hg hκ 𝔐 η
  have herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) η := ergodicSMul_of_subgroup hη
  have : IsProbabilityMeasure (η.map 𝔐.proj) := inferInstance
  have hP : ErgodicSMul SL2.upperTriangular 𝔐.Stratum (η.map 𝔐.proj) :=
    ergodicSMul_map 𝔐.measurable_proj (fun c x => 𝔐.proj_smul (c : SL(2, ℝ)) x)
      fun c => 𝔐.measurable_const_smul_stratum (c : SL(2, ℝ))
  obtain ⟨μ₀, hμ₀, herg₀, hmap⟩ := (EM18.Stratum.ergodic_P_invariant_affine hg hκ 𝔐
    (η.map 𝔐.proj)).affine
  exact hcov.lift_affine η μ₀ inferInstance herg hμ₀ herg₀ hmap.symm

/-- **[EMM15, Proposition 2.16] on the cover**: the preimages in `X` of the affine invariant
submanifolds of the stratum (`SurfaceModel.IsStratumLocus`) form a countable family.  Proof: a
stratum locus is the preimage of its image, which is an affine invariant submanifold of the
stratum (`EMM15.orbit_closure_affineU`), and these are countably many
(`EMM15.Stratum.countable_affine_submanifolds`).  No `CoverFacts` are needed. -/
theorem EMM15.countable_affine_submanifolds (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) : {N | 𝔐.IsStratumLocus N}.Countable := by
  refine Set.MapsTo.countable_of_injOn (f := fun N => Sat21.uproj 𝔐 '' N) ?_ ?_
    (EMM15.Stratum.countable_affine_submanifolds hg hκ 𝔐)
  · intro N hN
    obtain ⟨y, hy⟩ := hN.exists_orbit
    show 𝔐.IsAffineSubmanifoldU (Sat21.uproj 𝔐 '' N)
    rw [hN.image_eq hy]
    exact EMM15.orbit_closure_affineU hg hκ 𝔐 _
  · intro N₁ h₁ N₂ h₂ heq
    obtain ⟨y₁, hy₁⟩ := h₁.exists_orbit
    obtain ⟨y₂, hy₂⟩ := h₂.exists_orbit
    have e₁ : Sat21.uproj 𝔐 ⁻¹' (Sat21.uproj 𝔐 '' N₁) = N₁ := by
      rw [hy₁, 𝔐.uproj_preimage_image_uLocus]
    have e₂ : Sat21.uproj 𝔐 ⁻¹' (Sat21.uproj 𝔐 '' N₂) = N₂ := by
      rw [hy₂, 𝔐.uproj_preimage_image_uLocus]
    rw [← e₁, ← e₂]
    exact congrArg (Sat21.uproj 𝔐 ⁻¹' ·) heq

/-- **[EMM15, Theorem 2.1] on the cover**: the orbit closure of a point of the unit-area locus of
`X` is the support of an ergodic affine invariant probability measure (from
`EMM15.Stratum.orbit_closure_affine` and `CoverFacts.lift_orbit_closure`). -/
theorem EMM15.orbit_closure_affine (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [hcov : 𝔐.CoverFacts] (x₀ : unitAreaLocus A) :
    ∃ μ : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A μ ∧
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ ∧
      μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) := by
  obtain ⟨ν, hν, hsupp⟩ := EMM15.Stratum.orbit_closure_affine hg hκ 𝔐 (𝔐.proj x₀)
  obtain ⟨μ₀, hμ₀, herg₀, hmap⟩ := hν.affine
  obtain ⟨μ, hμ, herg, -, hs⟩ :=
    hcov.lift_orbit_closure μ₀ hμ₀ herg₀ x₀ (by rw [hmap, hsupp])
  exact ⟨μ, hμ, herg, hs⟩

end CoverTheorems

end RationalBilliards
