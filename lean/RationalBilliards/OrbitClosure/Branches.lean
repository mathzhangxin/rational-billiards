/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.OneBranchAlmostEverywhere

/-!
# The source `M` of the proper immersion of an orbit closure into the stratum

Paper v14, tex 227–228: "We always regard `M` as the source of its proper immersion into the
stratum"; tex 749–751: "An affine invariant manifold is the image of a proper immersion of an
orbifold into a stratum [EMM15, Definitions 1.1–1.2].  By `M` we mean the source of this immersion,
the *intrinsic* orbit closure"; tex 768–769, 1008–1010: "locally a finite union of" linear
subspaces "in the period charts".

A point of the source of the immersion is a point `z` of the orbit closure together with one of the
finitely many local branches of the orbit closure at `z`.  So `M` is **the space of the branches**:

* (D) `IsBranch 𝔐 𝓜 z 𝓕`: `𝓕` is (the germ of) a branch of the closed set `𝓜` of the stratum at `z`.
  In an integral period map `f` at a surface `x` of the level cover over `z`, the set `𝓜` contains
  near `z` the surfaces whose rows lie in a linear subspace `V` of `H¹(S, Σ; ℝ)`, and `V` is maximal
  with this property: these are the subspaces `V_j` of [EMM15, Definition 1.1].  The branch is the
  germ at `z` of the image of `V` in the stratum.  Subspaces that are exchanged by an isomorphism of
  `z` (level deck group, permutations of the zeros) have the same image, and are one branch: the
  charts of the orbifold `M` at the point are `V` modulo its stabilizer;
* (D) `OrbitSrc 𝔐 z₀`: **`M`**, the pairs `(z, 𝓕)` for `𝓜` the closure of the orbit of `z₀`.  No
  cover of the orbit closure occurs in the definition;
* (D) the topology: a point near `(z, 𝓕)` is a branch that contains the germ of a fixed piece `S` of
  the branch `𝓕` (the topology of a space of germs);
* the action of `SL(2, ℝ)`;
* `isBranch_germ`, `exists_germ`: **the branches of the orbit closure are the germs through the
  points of the marked cover** `M̃`, for every proper marked cover.

No `sorry`, no axiom of its own.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat22M

open Sec13 Moduli Sat19Com Sat20U Sat21 Thm18 CoverProper

set_option linter.unusedSectionVars false

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  (𝔐 : SurfaceModel g κ A)

/-! ### Definitions -/

/-- (D) **the germ at `uproj x` of the image in the stratum of the surfaces with rows in `V`**, in
the period map `f` at the surface `x` of the level cover -/
def sheetF (f : X → PeriodSpace (abelianPeriodDim g m))
    (V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) (x : unitAreaLocus A) : Filter (UStr 𝔐) :=
  Filter.map (uproj 𝔐) (𝓝[{y | f (y : X) ∈ complexifiedSubspace V}] x)

/-- (D) **`𝓕` is a branch of `𝓜` at `z`** ([EMM15, Definition 1.1]; tex 749–751, 768–769): the germ
of the image of a linear subspace `V` that is maximal among those contained in `𝓜` near `z` -/
def IsBranch (𝓜 : Set (UStr 𝔐)) (z : UStr 𝔐) (𝓕 : Filter (UStr 𝔐)) : Prop :=
  ∃ (x : unitAreaLocus A) (f : X → PeriodSpace (abelianPeriodDim g m)), uproj 𝔐 x = z ∧
    IsPer f (x : X) ∧ ∃ V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ),
      f (x : X) ∈ complexifiedSubspace V ∧ sheetF 𝔐 f V x ≤ 𝓟 𝓜 ∧
      (∀ V', V ≤ V' → sheetF 𝔐 f V' x ≤ 𝓟 𝓜 → V' = V) ∧ 𝓕 = sheetF 𝔐 f V x

/-- (D) **`M`, the source of the proper immersion of the orbit closure of `z₀` into the stratum**
(tex 227–228, 749–751): the points of the orbit closure with a branch at the point -/
def OrbitSrc (z₀ : UStr 𝔐) : Type :=
  {n : UStr 𝔐 × Filter (UStr 𝔐) // IsBranch 𝔐 (closure (MulAction.orbit SL(2, ℝ) z₀)) n.1 n.2}

variable {𝔐} {z₀ : UStr 𝔐}

/-- (D) **the immersion `M → H₁(κ)`** -/
def OrbitSrc.imm (n : OrbitSrc 𝔐 z₀) : UStr 𝔐 := n.1.1

/-- (D) the branch -/
def OrbitSrc.br (n : OrbitSrc 𝔐 z₀) : Filter (UStr 𝔐) := n.1.2

lemma OrbitSrc.ext {n n' : OrbitSrc 𝔐 z₀} (h : n.imm = n'.imm) (h' : n.br = n'.br) : n = n' :=
  Subtype.ext (Prod.ext h h')

/-- (D) **the topology of `M`**: the branches that contain (the germ of) a given set `S` of the
stratum form an open set, and these sets generate the topology -/
instance : TopologicalSpace (OrbitSrc 𝔐 z₀) :=
  TopologicalSpace.generateFrom (range fun S : Set (UStr 𝔐) => {n : OrbitSrc 𝔐 z₀ | S ∈ n.br})

instance : MeasurableSpace (OrbitSrc 𝔐 z₀) := borel _

instance : BorelSpace (OrbitSrc 𝔐 z₀) := ⟨rfl⟩

/-! ### The action -/

variable {e e' : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
  {f f' : X → PeriodSpace (abelianPeriodDim g m)} {x : unitAreaLocus A}
  {V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)}

lemma sheetF_ac (h : SL(2, ℝ)) :
    sheetF 𝔐 (ac h f) V (h • x) = Filter.map (fun z => h • z) (sheetF 𝔐 f V x) := by
  have h1 := (Homeomorph.smul h : unitAreaLocus A ≃ₜ unitAreaLocus A).isEmbedding.map_nhdsWithin_eq
    {y | f (y : X) ∈ complexifiedSubspace V} x
  have h2 : (Homeomorph.smul h : unitAreaLocus A ≃ₜ unitAreaLocus A) ''
      {y : unitAreaLocus A | f (y : X) ∈ complexifiedSubspace V} =
        {y : unitAreaLocus A | ac h f (y : X) ∈ complexifiedSubspace V} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      show ac h f (h • (w : X)) ∈ complexifiedSubspace V
      rw [ac_smul]; exact sl_mem h hw
    · intro hy
      refine ⟨h⁻¹ • y, ?_, smul_inv_smul h y⟩
      show f (h⁻¹ • (y : X)) ∈ complexifiedSubspace V
      exact (sl_mem_iff h).1 hy
  rw [h2] at h1
  have h3 : (h • x : unitAreaLocus A) = (Homeomorph.smul h : unitAreaLocus A ≃ₜ _) x := rfl
  rw [sheetF, sheetF, h3, ← h1, Filter.map_map, Filter.map_map]
  rfl

/-- the action carries branches to branches -/
theorem IsBranch.smul {𝓜 : Set (UStr 𝔐)} (hM : ∀ (h : SL(2, ℝ)), ∀ z ∈ 𝓜, h • z ∈ 𝓜) {z : UStr 𝔐}
    {𝓕 : Filter (UStr 𝔐)} (hb : IsBranch 𝔐 𝓜 z 𝓕) (h : SL(2, ℝ)) :
    IsBranch 𝔐 𝓜 (h • z) (Filter.map (fun z => h • z) 𝓕) := by
  obtain ⟨x, f, rfl, hf, V, h1, h2, h3, rfl⟩ := hb
  have hle : ∀ V', sheetF 𝔐 (ac h f) V' (h • x) ≤ 𝓟 𝓜 ↔ sheetF 𝔐 f V' x ≤ 𝓟 𝓜 := fun V' => by
    rw [sheetF_ac, Filter.le_principal_iff, Filter.le_principal_iff, Filter.mem_map]
    refine iff_of_eq (congrArg (· ∈ sheetF 𝔐 f V' x) (Set.ext fun z => ⟨fun hz => ?_, hM h z⟩))
    have := hM h⁻¹ _ hz
    rwa [inv_smul_smul] at this
  refine ⟨h • x, ac h f, uproj_smul 𝔐 h x, hf.act hS.periodManifold h, V, ?_, (hle V).2 h2,
    fun V' hV hV' => h3 V' hV ((hle V').1 hV'), (sheetF_ac h).symm⟩
  show ac h f (h • (x : X)) ∈ _
  rw [ac_smul]; exact sl_mem h h1

lemma smul_mem_closure (h : SL(2, ℝ)) (z : UStr 𝔐)
    (hz : z ∈ closure (MulAction.orbit SL(2, ℝ) z₀)) :
    h • z ∈ closure (MulAction.orbit SL(2, ℝ) z₀) := by
  have h1 : MapsTo (fun w : UStr 𝔐 => h • w) (MulAction.orbit SL(2, ℝ) z₀)
      (MulAction.orbit SL(2, ℝ) z₀) := by
    rintro _ ⟨k, rfl⟩; exact ⟨h * k, mul_smul h k z₀⟩
  exact h1.closure (continuous_const_smul h) hz

/-- (D) **the action of `SL(2, ℝ)` on `M`** -/
instance : MulAction SL(2, ℝ) (OrbitSrc 𝔐 z₀) where
  smul h n := ⟨(h • n.1.1, Filter.map (fun z => h • z) n.1.2), n.2.smul smul_mem_closure h⟩
  one_smul n := Subtype.ext (Prod.ext (one_smul _ _) (by
    change Filter.map (fun z : UStr 𝔐 => (1 : SL(2, ℝ)) • z) n.1.2 = n.1.2
    simp only [one_smul]; exact Filter.map_id))
  mul_smul a b n := Subtype.ext (Prod.ext (mul_smul _ _ _) (by
    change Filter.map (fun z : UStr 𝔐 => (a * b) • z) n.1.2 =
      Filter.map (fun z => a • z) (Filter.map (fun z => b • z) n.1.2)
    rw [Filter.map_map]
    exact congrArg (fun q => Filter.map q n.1.2) (funext fun z => mul_smul a b z)))

lemma OrbitSrc.imm_smul (h : SL(2, ℝ)) (n : OrbitSrc 𝔐 z₀) : (h • n).imm = h • n.imm := rfl

lemma OrbitSrc.br_smul (h : SL(2, ℝ)) (n : OrbitSrc 𝔐 z₀) :
    (h • n).br = Filter.map (fun z => h • z) n.br := rfl

/-! ### The branches and the marked cover -/

variable {μ : Measure (unitAreaLocus A)} {G : DevCover (g := g) (κ := κ) μ}
  {T S : (Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}

lemma sheetF_congr (h : f =ᶠ[𝓝 (x : X)] fun y => pm S (e y)) :
    sheetF 𝔐 f V x = sheetF 𝔐 e (V.comap S.toLinearMap) x := by
  refine congrArg _ (nhdsWithin_eq_iff_eventuallyEqSet.2 ?_)
  filter_upwards [(continuous_subtypeVal.tendsto x).eventually h] with y hy
  show f (y : X) ∈ complexifiedSubspace V ↔ _
  rw [show f (y : X) = _ from hy]; exact Iff.rfl

/-- **the germ through a point `q` of the marked cover, read in a chart at another surface `x` of
the same point of the stratum** -/
theorem germ_eq_sheet (he' : e' ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) {q : G.Mt}
    (hx : (x : X) ∈ e.source) (hy : (G.pr q : X) ∈ e'.source)
    (hT : Good 𝔐 e e' (x : X) (G.pr q : X) T)
    {ι : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)} (hιi : Function.Injective ι)
    (hι : ∀ᶠ r in 𝓝 q, e' (G.pr r : X) = (ι (G.dev r).1, ι (G.dev r).2)) :
    germ 𝔐 G q = sheetF 𝔐 e ((LinearMap.range ι).comap T.toLinearMap) x ∧
      e (x : X) ∈ complexifiedSubspace ((LinearMap.range ι).comap T.toLinearMap) ∧
      F 𝔐 G q = uproj 𝔐 x := by
  have hQ : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have hs : ∀ z, pm T (pm T.symm z) = z := fun z => by simp [pm]
  have hv : Tendsto (Subtype.val : unitAreaLocus A → X) (𝓝 x) (𝓝 (x : X)) :=
    continuous_subtypeVal.tendsto x
  refine ⟨le_antisymm (fun O hO => ?_) (fun O hO => ?_), ?_, ?_⟩
  · -- the points near `q` lie on the sheet at `x`
    have hO1 : ∀ᶠ y in 𝓝 x, y ∈ {y : unitAreaLocus A | e (y : X) ∈ complexifiedSubspace
        ((LinearMap.range ι).comap T.toLinearMap)} → uproj 𝔐 y ∈ O :=
      mem_nhdsWithin_iff_eventually.1 hO
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hO1
    have hT' := hT.symm hx hy
    obtain ⟨h1, h2⟩ := hT'.tendsto hy hx
    have hpr : Tendsto (fun r : G.Mt => (G.pr r : X)) (𝓝 q) (𝓝 (G.pr q : X)) :=
      (continuous_subtypeVal.comp G.pr_cont).tendsto q
    show ∀ᶠ r in 𝓝 q, F 𝔐 G r ∈ O
    filter_upwards [hpr.eventually h2, hpr.eventually hT'.2, hι,
      hpr.eventually (h1.eventually hO1)] with r a1 a2 a3 a4
    obtain ⟨σ, hσ⟩ := a2
    have h4 := hσ.area (G.pr r).2
    have h5 := a4 ⟨_, h4⟩ rfl (by
      show e (e.symm (pm T.symm (e' (G.pr r : X)))) ∈ _
      rw [e.right_inv a1]
      have h6 : pm T (pm T.symm (e' (G.pr r : X))) ∈ complexifiedSubspace (LinearMap.range ι) := by
        rw [hs, a3]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      exact h6)
    have h7 : F 𝔐 G r = uproj 𝔐 ⟨_, h4⟩ := (uproj_eq_iff 𝔐).2 ⟨σ, hσ⟩
    rw [h7]; exact h5
  · -- the sheet at `x` consists of points near `q`
    obtain ⟨h1, h2⟩ := hT.tendsto hx hy
    show ∀ᶠ y in 𝓝[_] x, uproj 𝔐 y ∈ O
    refine mem_nhdsWithin_iff_eventually.2 ?_
    filter_upwards [hv.eventually h2, hv.eventually hT.2, hv.eventually (h1.eventually
      (Sat19Br.mem_sheet_near (κ := κ) G.pr_cont G.dev_area G.dev_local q he' hy hιi hι
        (show F 𝔐 G ⁻¹' O ∈ 𝓝 q from hO)))] with y a1 a2 a4 a3
    have h3 : e' (e'.symm (pm T (e (y : X)))) = pm T (e (y : X)) := e'.right_inv a1
    obtain ⟨r, q', hq', hz⟩ := a4 (by rw [h3]; exact a3)
    obtain ⟨σ, hσ⟩ := a2
    have h4 : A (e'.symm (pm T (e (y : X)))) = 1 := hσ.area y.2
    have h5 := IsQuadraticConeScaling.area_smul (A := A) r (G.pr q' : X)
    rw [← hz, h4, show A (G.pr q' : X) = 1 from (G.pr q').2, mul_one] at h5
    have h6 : (r : ℝ) = 1 := by
      have := r.2
      nlinarith
    have h7 : r = 1 := Subtype.ext h6
    rw [h7, one_smul] at hz
    have h8 : uproj 𝔐 y = F 𝔐 G q' := (uproj_eq_iff 𝔐).2 ⟨σ, by rw [← hz]; exact hσ⟩
    show uproj 𝔐 y ∈ O
    rw [h8]; exact hq'
  · have h1 : pm T (e (x : X)) ∈ complexifiedSubspace (LinearMap.range ι) := by
      rw [← hT.1, hι.self_of_nhds]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    exact h1
  · refine ((uproj_eq_iff 𝔐).2 ?_).symm
    have h1 := hT.2.self_of_nhds
    rwa [← hT.1, e'.left_inv hy] at h1

include hS in
/-- the area is a form in the rows of a period chart -/
lemma area_chart (𝔐 : SurfaceModel g κ A) (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X)
    {x : X} (hx : x ∈ e.source) : ∃ Om : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ]
      (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ, ∀ᶠ y in 𝓝 x, A y = Om (e y).1 (e y).2 := by
  obtain ⟨f, hf, h⟩ := area_frame 𝔐 x
  obtain ⟨S, hS'⟩ := hf.chart hS.periodManifold he hx
  refine ⟨(stdOm hS.admissible.2.1).compl₁₂ (gl _ S).toLinearMap (gl _ S).toLinearMap, ?_⟩
  filter_upwards [h, hS'] with y h1 h2
  rw [h1, h2]; rfl

/-- **a linear subspace in the orbit closure lies in a branch that comes from the marked cover** -/
theorem exists_sheet (H : 𝔐.CoverGeom) (hG : G.ProperMod)
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hx : (x : X) ∈ e.source)
    (hV : e (x : X) ∈ complexifiedSubspace V) (hL : sheetF 𝔐 e V x ≤ 𝓟 (range (F 𝔐 G))) :
    ∃ (q : G.Mt) (V' : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)), V ≤ V' ∧
      Module.finrank ℝ V' = G.V.dV ∧ e (x : X) ∈ complexifiedSubspace V' ∧
      F 𝔐 G q = uproj 𝔐 x ∧ germ 𝔐 G q = sheetF 𝔐 e V' x := by
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have hlc : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  -- near one point of the marked cover
  have hloc : ∀ q : G.Mt, ∃ 𝒱 : Set (Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)), 𝒱.Finite ∧
      (∀ V' ∈ 𝒱, Module.finrank ℝ V' = G.V.dV ∧ e (x : X) ∈ complexifiedSubspace V' ∧
        F 𝔐 G q = uproj 𝔐 x ∧ germ 𝔐 G q = sheetF 𝔐 e V' x) ∧
      ∃ O ∈ 𝓝 x, ∃ W ∈ 𝓝 q, ∀ y ∈ O, ∀ q' ∈ W, F 𝔐 G q' = uproj 𝔐 y →
        ∃ V' ∈ 𝒱, e (y : X) ∈ complexifiedSubspace V' := by
    intro q
    have he' := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (G.pr q : X)
    have hy := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (G.pr q : X)
    obtain ⟨ι, hιi, hι⟩ := G.chart q _ he' hy
    obtain ⟨𝒯, hfin, hgood, hlist⟩ := near_iso H he hx he' hy
    refine ⟨(fun T => (LinearMap.range ι).comap T.toLinearMap) '' 𝒯, hfin.image _, ?_, ?_⟩
    · rintro _ ⟨T, hT, rfl⟩
      obtain ⟨h1, h2, h3⟩ := germ_eq_sheet he' hx hy (hgood T hT) hιi hι
      refine ⟨?_, h2, h3, h1⟩
      have h4 := LinearEquiv.finrank_eq (T.ofSubmodule' (LinearMap.range ι))
      refine h4.trans ?_
      rw [LinearMap.finrank_range_of_inj hιi, Module.finrank_fin_fun]
    · rw [nhds_prod_eq] at hlist
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hlist
      refine ⟨_, hP, _, Filter.inter_mem (G.pr_cont.continuousAt.preimage_mem_nhds hQ) hι, ?_⟩
      rintro y hy' q' ⟨hq1, hq2⟩ hF
      obtain ⟨T, hT, h1⟩ := hPQ hy' hq1 ((uproj_eq_iff 𝔐).1 hF.symm)
      refine ⟨_, ⟨T, hT, rfl⟩, ?_⟩
      have h2 : pm T (e (y : X)) ∈ complexifiedSubspace (LinearMap.range ι) := by
        rw [← h1, show _ = _ from hq2]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      exact h2
  choose 𝒱 hfin h𝒱 O hO W hW hOW using hloc
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨L, hL', hLK⟩ := hG _ ((isProperMap_uproj H).isCompact_preimage
    (hK.image (continuous_uproj 𝔐)))
  obtain ⟨t, -, ht⟩ := hL'.elim_nhds_subcover W fun q _ => hW q
  have hfin' : (⋃ q ∈ t, 𝒱 q).Finite := t.finite_toSet.biUnion fun q _ => hfin q
  have := hfin'.to_subtype
  have hL0 : range (F 𝔐 G) ∈ sheetF 𝔐 e V x := Filter.le_principal_iff.1 hL
  have hL1 : ∀ᶠ y in 𝓝 x, y ∈ {y : unitAreaLocus A | e (y : X) ∈ complexifiedSubspace V} →
      uproj 𝔐 y ∈ range (F 𝔐 G) := 
    mem_nhdsWithin_iff_eventually.1 (show uproj 𝔐 ⁻¹' range (F 𝔐 G) ∈
      𝓝[{y : unitAreaLocus A | e (y : X) ∈ complexifiedSubspace V}] x from hL0)
  have hcov : ∀ᶠ y : unitAreaLocus A in 𝓝 x, e (y : X) ∈ complexifiedSubspace V →
      ∃ V' : (⋃ q ∈ t, 𝒱 q : Set _), e (y : X) ∈ complexifiedSubspace V'.1 := by
    filter_upwards [hL1, hKx, (biInter_finset_mem t).2 fun q _ => hO q] with y a1 a2 a3 a4
    obtain ⟨q', hq'⟩ := a1 a4
    obtain ⟨γ, hγ⟩ := hLK q' ⟨y, a2, hq'.symm⟩
    obtain ⟨q, hq, hγq⟩ := mem_iUnion₂.1 (ht hγ)
    obtain ⟨V', hV', h1⟩ := hOW q y (mem_iInter₂.1 a3 q hq) _ hγq (by rw [F_deck, hq'])
    exact ⟨⟨V', mem_iUnion₂.2 ⟨q, hq, hV'⟩⟩, h1⟩
  obtain ⟨Om, hOm⟩ := area_chart 𝔐 he hx
  obtain ⟨⟨V', hV'⟩, hle⟩ := exists_le_of_near Om (W := V)
    (V := fun V' : (⋃ q ∈ t, 𝒱 q : Set _) => V'.1) hV
    (by rw [← hOm.self_of_nhds]; exact x.2) (by
      rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hcov
      rw [← e.map_nhds_eq hx, eventually_map]
      filter_upwards [hcov, hOm] with y h1 h2 h3 h4
      exact h1 ⟨y, h2.trans h4⟩ rfl h3)
  obtain ⟨q, hq, h1⟩ := mem_iUnion₂.1 hV'
  obtain ⟨a1, a2, a3, a4⟩ := h𝒱 q V' h1
  exact ⟨q, V', hle, a1, a2, a3, a4⟩

/-- **the germ through a point of the marked cover is a branch** -/
theorem isBranch_germ (H : 𝔐.CoverGeom) (hG : G.ProperMod) (p : G.Mt) :
    IsBranch 𝔐 (range (F 𝔐 G)) (F 𝔐 G p) (germ 𝔐 G p) := by
  have he := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (G.pr p : X)
  have hx := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (G.pr p : X)
  set e := chartAt (PeriodSpace (abelianPeriodDim g m)) (G.pr p : X)
  obtain ⟨ι, hιi, hι⟩ := G.chart p _ he hx
  have hT : Good 𝔐 e e (G.pr p : X) (G.pr p : X) (LinearEquiv.refl ℝ _) := by
    refine ⟨rfl, ?_⟩
    filter_upwards [e.open_source.mem_nhds hx] with u hu
    show UEquiv 𝔐 u (e.symm (e u))
    rw [e.left_inv hu]; exact .of_equiv (.refl 𝔐 _)
  obtain ⟨h1, h2, -⟩ := germ_eq_sheet he hx hx hT hιi hι
  set V := (LinearMap.range ι).comap
    (LinearEquiv.refl ℝ (Fin (abelianPeriodDim g m) → ℝ)).toLinearMap with hV
  have hVr : V = LinearMap.range ι := rfl
  have hle : germ 𝔐 G p ≤ 𝓟 (range (F 𝔐 G)) :=
    Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun q => mem_range_self q))
  refine ⟨G.pr p, e, rfl, isPer_chart he hx, V, h2, h1 ▸ hle, fun V' hVV hV' => ?_, h1⟩
  obtain ⟨-, V'', h3, h4, -⟩ := exists_sheet H hG he hx
    (show e (G.pr p : X) ∈ complexifiedSubspace V' from ⟨hVV h2.1, hVV h2.2⟩) hV'
  have h5 : V = V'' := Submodule.eq_of_le_of_finrank_eq (hVV.trans h3) (by
    rw [h4, hVr, LinearMap.finrank_range_of_inj hιi, Module.finrank_fin_fun])
  exact le_antisymm (h5 ▸ h3) hVV

/-- **every branch is the germ through a point of the marked cover** -/
theorem exists_germ (H : 𝔐.CoverGeom) (hG : G.ProperMod) {z : UStr 𝔐} {𝓕 : Filter (UStr 𝔐)}
    (hb : IsBranch 𝔐 (range (F 𝔐 G)) z 𝓕) : ∃ q : G.Mt, F 𝔐 G q = z ∧ germ 𝔐 G q = 𝓕 := by
  obtain ⟨x, f, rfl, hf, V, h1, h2, h3, rfl⟩ := hb
  obtain ⟨e, he, hx, S, hS'⟩ := hf
  have h0 : f (x : X) = pm (gl _ S) (e x) := hS'.self_of_nhds
  rw [sheetF_congr hS'] at h2
  obtain ⟨q, V', a1, -, -, a4, a5⟩ := exists_sheet H hG he hx
    (show e (x : X) ∈ complexifiedSubspace (V.comap (gl _ S).toLinearMap) by
      rw [h0] at h1; exact h1) h2
  have h4 : (V'.map (gl _ S).toLinearMap).comap (gl _ S).toLinearMap = V' :=
    Submodule.comap_map_eq_of_injective (gl _ S).injective V'
  have h5 := h3 (V'.map (gl _ S).toLinearMap) (fun v hv => ⟨(gl _ S).symm v, a1 (by
      show gl _ S ((gl _ S).symm v) ∈ V
      rwa [LinearEquiv.apply_symm_apply]), (gl _ S).apply_symm_apply v⟩) (by
    rw [sheetF_congr hS', h4, ← a5]
    exact Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun q => mem_range_self q)))
  refine ⟨q, a4, ?_⟩
  rw [a5, sheetF_congr hS', ← h5, h4]

end Sat22M
end RationalBilliards
