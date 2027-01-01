/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.CountingFromCirclesOnM

/-!
# The quotient map of Section 13 on the source of the immersion

Paper v14, tex 5110–5113: "We write `M̃` for the orbit closure of `X̃`, regarded as the source of
its proper immersion in the stratum"; Lemmas 13.1 and 13.2 (tex 5117–5128, 5163–5174).  Here
`M̃ = MSp P'` (`OrbitClosure/Theorems.lean`), where `P'` is the triple cover `X̃` of `X = P`, and
the strata are those of the paper, without names of the zeros (`UStr`).

* (D) `IsQuotM P P' q`: `q : M̃ → H₁(κ)` assigns to a point over the surface `Ỹ` the surface of
  which `Ỹ` is the triple cover;
* `IsQuotM.eq`: `q` depends only on the surface; `exists_unique_quotM`: there is exactly one `q`;
* `IsQuotM.continuous`, `equivariant`, `base`, `isProperMap`, `finite_fibre`, `range_eq`;
* `IsQuotM.linear`: in period charts `q` is linear and injective on each branch;
* `IsQuotM.map_measure`: `q_* μ̃` is the image of `μ_X = Sec13.muX` in the stratum without names.

No `sorry`.  Only [EMM15, Theorem 2.1] is used, for the space `M̃`.
-/

open Set Filter Topology MeasureTheory Dynamics
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat22M

open Moduli Sat19 Sat21 Sat20U Sec13 Sat13 Thm18 CoverProper Sat18Cnt Sat19Com

variable {g m : ℕ} {κ : Fin m → ℕ} {P : StratumPt g κ}
  {P' : StratumPt (upGenus g m) (upOrder κ)}

/-- (D) **`q : M̃ → H₁(κ)` is the quotient map** (tex 5120–5125): `q n` is the surface of which the
surface of `n` is the cyclic triple cover, "with lengths multiplied by `√3` and with the images of
the zeros as obstacles" -/
def IsQuotM (P : StratumPt g κ) (P' : StratumPt (upGenus g m) (upOrder κ))
    (q : MSp P' → UStr P.𝔐) : Prop :=
  ∀ n, ∃ (y : unitAreaLocus P'.A) (z : unitAreaLocus P.A),
    uproj P'.𝔐 y = n.imm ∧ Covers P.𝔐 P'.𝔐 y z ∧ q n = uproj P.𝔐 z

variable {q : MSp P' → UStr P.𝔐}

/-- `q n` is the quotient of every surface at `n` -/
lemma IsQuotM.eq (hq : IsQuotM P P' q) {n : MSp P'} {y : unitAreaLocus P'.A}
    {z : unitAreaLocus P.A} (hy : uproj P'.𝔐 y = n.imm) (hz : Covers P.𝔐 P'.𝔐 y z) :
    q n = uproj P.𝔐 z := by
  obtain ⟨y', z', h1, h2, h3⟩ := hq n
  rw [h3]; exact h2.uproj_eq hz (h1.trans hy.symm)

/-- `q` depends only on the surface, not on the branch -/
lemma IsQuotM.eq_of_imm (hq : IsQuotM P P' q) {n n' : MSp P'} (h : n.imm = n'.imm) :
    q n = q n' := by
  obtain ⟨y, z, h1, h2, h3⟩ := hq n
  rw [h3]; exact (hq.eq (h1.trans h) h2).symm

/-- the quotient map of the level cover gives that of `M̃` -/
lemma IsQuotM.eq_forget (hq : IsQuotM P P' q) {q₀ : OrbCl P'.x → P.𝔐.Stratum}
    (h₀ : IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q₀) {n : MSp P'} (y : OrbCl P'.x)
    (hy : uproj P'.𝔐 y.1 = n.imm) : q n = forget P.𝔐 (q₀ y) := by
  obtain ⟨z, h1, h2⟩ := h₀.quot y
  rw [h2, forget_proj]; exact hq.eq hy h1

section

variable {μ' : Measure (unitAreaLocus P'.A)}
  (hμ' : IsOrbitMeasure (upGenus g m) (upOrder κ) P'.x μ')

include hμ' in
/-- **there is exactly one quotient map on `M̃`** (tex 5120–5125) -/
theorem exists_unique_quotM (hc : Covers P.𝔐 P'.𝔐 P'.x P.x) : ∃! q, IsQuotM P P' q := by
  obtain ⟨-, q₀, h₀⟩ := lemma131 hc
  choose y hy hyn using exists_level P' hμ'
  choose z hz hqz using fun n => h₀.quot ⟨y n, hy n⟩
  refine ⟨fun n => uproj P.𝔐 (z n), fun n => ⟨y n, z n, hyn n, hz n, rfl⟩, fun q hq => ?_⟩
  exact funext fun n => hq.eq (hyn n) (hz n)

include hμ' in
/-- `q` is continuous (tex 5125) -/
theorem IsQuotM.continuous (hq : IsQuotM P P' q) (hc : Covers P.𝔐 P'.𝔐 P'.x P.x) :
    Continuous q := by
  obtain ⟨-, q₀, h₀⟩ := lemma131 hc
  obtain ⟨G, hG⟩ := exists_dev P' hμ'
  have H := P'.cover.toCoverGeom
  rw [(isOpenQuotientMap_toM H hG).isQuotientMap.continuous_iff]
  have h1 : ∀ p, G.pr p ∈ closure (MulAction.orbit SL(2, ℝ) P'.x) := fun p => by
    rw [← hμ'.support]; exact G.pr_mem p
  have h2 : q ∘ toM H hG = forget P.𝔐 ∘ q₀ ∘ fun p => ⟨G.pr p, h1 p⟩ :=
    funext fun p => hq.eq_forget h₀ ⟨G.pr p, h1 p⟩ rfl
  rw [h2]
  exact (continuous_forget P.𝔐).comp (h₀.continuous.comp (G.pr_cont.subtype_mk h1))

/-- `q` is equivariant (tex 5126) -/
theorem IsQuotM.equivariant (hq : IsQuotM P P' q) (h : SL(2, ℝ)) (n : MSp P') :
    q (h • n) = h • q n := by
  obtain ⟨y, z, h1, h2, h3⟩ := hq n
  rw [h3, ← uproj_smul]
  exact hq.eq (by rw [uproj_smul, h1]; rfl) (h2.smul h)

/-- `q(X̃) = X` (tex 5127) -/
theorem IsQuotM.base (hq : IsQuotM P P' q) (hc : Covers P.𝔐 P'.𝔐 P'.x P.x) {n : MSp P'}
    (hn : n.imm = uproj P'.𝔐 P'.x) : q n = uproj P.𝔐 P.x := hq.eq hn.symm hc

include hμ' in
/-- **`q` is proper** (tex 5170) -/
theorem IsQuotM.isProperMap (hq : IsQuotM P P' q) (hc : Covers P.𝔐 P'.𝔐 P'.x P.x) :
    IsProperMap q := by
  obtain ⟨-, q₀, h₀⟩ := lemma131 hc
  obtain ⟨G, hG⟩ := exists_dev P' hμ'
  have H := P'.cover.toCoverGeom
  have := t2Space_uStr P.cover.toCoverGeom
  have := t2Space_uStr H
  have := weaklyLocallyCompact_uStr P.cover.toCoverGeom
  have hcont := hq.continuous hμ' hc
  refine isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK => ?_⟩
  have h1 : IsCompact (forget P.𝔐 ⁻¹' K) := by
    have h2 := ((isProperMap_uproj P.cover.toCoverGeom).isCompact_preimage hK).image
      P.𝔐.continuous_proj
    convert h2 using 1
    ext w
    obtain ⟨x, rfl⟩ := P.𝔐.isQuotientMap_proj.surjective w
    constructor
    · exact fun h => ⟨x, h, rfl⟩
    · rintro ⟨x', h, h'⟩; rw [← h']; exact h
  have h2 := (((lemma132_ii P.cover.toCoverGeom h₀).proper.isCompact_preimage h1).image
    continuous_subtypeVal).image (continuous_uproj P'.𝔐)
  refine ((isProperMap_imm H hG).isCompact_preimage h2).of_isClosed_subset
    (hK.isClosed.preimage hcont) fun n hn => ?_
  obtain ⟨y, hy, hyn⟩ := exists_level P' hμ' n
  refine ⟨y, ⟨⟨y, hy⟩, ?_, rfl⟩, hyn⟩
  show forget P.𝔐 (q₀ ⟨y, hy⟩) ∈ K
  rw [← hq.eq_forget h₀ ⟨y, hy⟩ hyn]; exact hn

include hμ' in
/-- **`q` has finite fibres** (tex 5170) -/
theorem IsQuotM.finite_fibre (hq : IsQuotM P P' q) (hc : Covers P.𝔐 P'.𝔐 P'.x P.x)
    (w : UStr P.𝔐) : (q ⁻¹' {w}).Finite := by
  obtain ⟨-, q₀, h₀⟩ := lemma131 hc
  obtain ⟨G, hG⟩ := exists_dev P' hμ'
  have H := P'.cover.toCoverGeom
  have h1 : (forget P.𝔐 ⁻¹' {w}).Finite := by
    refine ((finite_uproj P.cover.toCoverGeom w).image P.𝔐.proj).subset fun v hv => ?_
    obtain ⟨x, rfl⟩ := P.𝔐.isQuotientMap_proj.surjective v
    exact ⟨x, hv, rfl⟩
  have h2 : ((fun y : OrbCl P'.x => uproj P'.𝔐 y.1) '' (q₀ ⁻¹' (forget P.𝔐 ⁻¹' {w}))).Finite := by
    refine Set.Finite.image _ ?_
    rw [← biUnion_preimage_singleton]
    exact h1.biUnion fun v _ => (lemma132_ii P.cover.toCoverGeom h₀).finite_fibres v
  refine (h2.biUnion fun z _ => Sat22M.finite_fibre H hG z).subset fun n hn => ?_
  obtain ⟨y, hy, hyn⟩ := exists_level P' hμ' n
  refine mem_iUnion₂.2 ⟨n.imm, ⟨⟨y, hy⟩, ?_, hyn⟩, rfl⟩
  show forget P.𝔐 (q₀ ⟨y, hy⟩) = w
  rw [← hq.eq_forget h₀ ⟨y, hy⟩ hyn]; exact hn

include hμ' in
/-- **`q(M̃)` is the orbit closure of `X`** in the stratum (tex 5171–5172) -/
theorem IsQuotM.range_eq (hq : IsQuotM P P' q) (hc : Covers P.𝔐 P'.𝔐 P'.x P.x) :
    range q = closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x)) := by
  obtain ⟨-, q₀, h₀⟩ := lemma131 hc
  obtain ⟨G, hG⟩ := exists_dev P' hμ'
  have H := P'.cover.toCoverGeom
  refine subset_antisymm ?_ (closure_minimal ?_ (hq.isProperMap hμ' hc).isClosedMap.isClosed_range)
  · rintro _ ⟨n, rfl⟩
    obtain ⟨y, hy, hyn⟩ := exists_level P' hμ' n
    rw [hq.eq_forget h₀ ⟨y, hy⟩ hyn]
    have h1 : q₀ ⟨y, hy⟩ ∈ closure (MulAction.orbit SL(2, ℝ) (P.𝔐.proj P.x)) := by
      rw [← lemma132_iii h₀ (lemma132_ii P.cover.toCoverGeom h₀).proper]; exact mem_range_self _
    refine map_mem_closure (continuous_forget P.𝔐) h1 ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨h, (forget_smul P.𝔐 h (P.𝔐.proj P.x)).symm⟩
  · rintro _ ⟨h, rfl⟩
    have h1 : uproj P'.𝔐 P'.x ∈ range (OrbitSrc.imm : MSp P' → UStr P'.𝔐) := by
      rw [range_imm H hG]; exact subset_closure (MulAction.mem_orbit_self _)
    obtain ⟨n, hn⟩ := h1
    exact ⟨h • n, (hq.equivariant h n).trans (congrArg (h • ·) (hq.base hc hn))⟩

include hμ' in
/-- **`q` is linear and injective on each branch** (Lemma 13.2 (i), tex 5166–5169).  At every point
`n` of `M̃` there is a surface `y` of the level cover such that for every period chart `e'` at `y`
and every period chart `e` at a surface `z` of which `y` is the triple cover: the branch `n` is the
germ of a linear subspace `V` in the chart `e'` (`sheetF`); `V` lies in the subspace `J` invariant
under the deck group; `T` maps `J` isomorphically onto `H¹(S, Σ; ℝ)`; and for `y'` near `y` with
rows in `V` the value of `q` at the points over `y'` is the surface `ℓ y'` near `z` whose rows are
the images of those of `y'` under `T`. -/
theorem IsQuotM.linear (hq : IsQuotM P P' q) (hc : Covers P.𝔐 P'.𝔐 P'.x P.x) (n : MSp P') :
    ∃ y : unitAreaLocus P'.A, uproj P'.𝔐 y = n.imm ∧
    (∃ z, Covers P.𝔐 P'.𝔐 y z) ∧
    ∀ e' ∈ atlas (PeriodSpace (abelianPeriodDim (upGenus g m) m)) P'.X, (y : P'.X) ∈ e'.source →
    ∀ z : unitAreaLocus P.A, Covers P.𝔐 P'.𝔐 y z →
    ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) P.X, (z : P.X) ∈ e.source →
    ∃ (V J : Submodule ℝ (Fin (abelianPeriodDim (upGenus g m) m) → ℝ))
      (T : (Fin (abelianPeriodDim (upGenus g m) m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ))
      (ℓ : unitAreaLocus P'.A → unitAreaLocus P.A),
      e' (y : P'.X) ∈ complexifiedSubspace V ∧ n.br = sheetF P'.𝔐 e' V y ∧ V ≤ J ∧
      (∀ᶠ x in 𝓝 (y : P'.X), e' x ∈ complexifiedSubspace J ↔ ∃ τ, IsDeckThree (P'.𝔐.α x) τ) ∧
      InjOn T J ∧ J.map T = ⊤ ∧ ℓ y = z ∧
      Tendsto ℓ (𝓝[{y' | e' (y' : P'.X) ∈ complexifiedSubspace V}] y) (𝓝 z) ∧
      ∀ᶠ y' in 𝓝[{y' : unitAreaLocus P'.A | e' (y' : P'.X) ∈ complexifiedSubspace V}] y,
        (∀ n' : MSp P', n'.imm = uproj P'.𝔐 y' → q n' = uproj P.𝔐 (ℓ y')) ∧
        e (ℓ y' : P.X) = (T (e' (y' : P'.X)).1, T (e' (y' : P'.X)).2) := by
  classical
  obtain ⟨-, q₀, h₀⟩ := lemma131 hc
  obtain ⟨G, hG⟩ := exists_dev P' hμ'
  have H := P'.cover.toCoverGeom
  have hQ : IsQuadraticConeScaling P'.A := P'.str.periodManifold.isQuadraticConeScaling
  obtain ⟨p, rfl⟩ := surjective_toM H hG n
  have hprM : ∀ p, G.pr p ∈ closure (MulAction.orbit SL(2, ℝ) P'.x) := fun p => by
    rw [← hμ'.support]; exact G.pr_mem p
  refine ⟨G.pr p, rfl, (h₀.quot ⟨G.pr p, hprM p⟩).imp fun _ h => h.1,
    fun e' he' hy' z hz e he hze => ?_⟩
  obtain ⟨ι, hιi, hι⟩ := G.chart p e' he' hy'
  have hT : Good P'.𝔐 e' e' (G.pr p : P'.X) (G.pr p : P'.X) (LinearEquiv.refl ℝ _) := by
    refine ⟨rfl, ?_⟩
    filter_upwards [e'.open_source.mem_nhds hy'] with u hu
    show UEquiv P'.𝔐 u (e'.symm (e' u))
    rw [e'.left_inv hu]; exact .of_equiv (.refl P'.𝔐 _)
  obtain ⟨h1, h2, -⟩ := germ_eq_sheet he' hy' hy' hT hιi hι
  set V : Submodule ℝ (Fin (abelianPeriodDim (upGenus g m) m) → ℝ) := (LinearMap.range ι).comap
    (LinearEquiv.refl ℝ (Fin (abelianPeriodDim (upGenus g m) m) → ℝ)).toLinearMap with hV
  -- near `y` the surfaces with rows in `V` are those of the marked cover near `p`
  have hsheet : ∀ᶠ y' in 𝓝[{y' : unitAreaLocus P'.A | e' (y' : P'.X) ∈ complexifiedSubspace V}]
      (G.pr p), y' ∈ closure (MulAction.orbit SL(2, ℝ) P'.x) := by
    refine mem_nhdsWithin_iff_eventually.2 ?_
    have h3 := (continuous_subtypeVal.tendsto (G.pr p)).eventually
      (Sat19Br.mem_sheet_near (κ := upOrder κ) G.pr_cont G.dev_area G.dev_local p he' hy' hιi hι
        univ_mem)
    filter_upwards [h3] with y' h4 h5
    obtain ⟨r, q', -, h6⟩ := h4 h5
    have h7 := IsQuadraticConeScaling.area_smul (A := P'.A) r (G.pr q' : P'.X)
    rw [← h6, show P'.A (y' : P'.X) = 1 from y'.2, show P'.A (G.pr q' : P'.X) = 1 from
      (G.pr q').2, mul_one] at h7
    have h8 : (r : ℝ) = 1 := by have := r.2; nlinarith
    rw [show r = 1 from Subtype.ext h8, one_smul] at h6
    rw [show y' = G.pr q' from Subtype.ext h6]; exact hprM q'
  let y₀ : OrbCl P'.x := ⟨G.pr p, hprM p⟩
  obtain ⟨z₁, hz₁, hqz₁⟩ := h₀.quot y₀
  obtain ⟨J, T, ℓ₀, a1, a2, a3, a4, a5, a6⟩ := lemma132_i h₀ y₀ z
    ((hz.proj_eq hz₁).trans hqz₁.symm) e' he' hy' e he hze
  let ℓ : unitAreaLocus P'.A → unitAreaLocus P.A := fun y' =>
    if h : y' ∈ closure (MulAction.orbit SL(2, ℝ) P'.x) then ℓ₀ ⟨y', h⟩ else z
  have hℓ : ∀ y' : OrbCl P'.x, ℓ y'.1 = ℓ₀ y' := fun y' => dite_eq_left y'.2
  have hnear : ∀ {Q : OrbCl P'.x → Prop}, (∀ᶠ w in 𝓝 y₀, Q w) →
      ∀ᶠ y' in 𝓝[{y' : unitAreaLocus P'.A | e' (y' : P'.X) ∈ complexifiedSubspace V}] (G.pr p),
        ∃ h : y' ∈ closure (MulAction.orbit SL(2, ℝ) P'.x), Q ⟨y', h⟩ := by
    intro Q hQ
    rw [nhds_subtype_eq_comap, eventually_comap] at hQ
    filter_upwards [hsheet, mem_nhdsWithin_of_mem_nhds hQ] with y' b1 b2
    exact ⟨b1, b2 ⟨y', b1⟩ rfl⟩
  refine ⟨V, J, T, ℓ, h2, h1, ?_, a1, a2, a3, (hℓ y₀).trans a5, ?_, ?_⟩
  · -- the rows near `p` span `V`
    obtain ⟨-, hj⟩ := exists_top (G := G) (p := p) (V := fun _ : Unit => J.comap ι) (by
      have h3 : Tendsto (fun r => (⟨G.pr r, hprM r⟩ : OrbCl P'.x)) (𝓝 p) (𝓝 y₀) :=
        (G.pr_cont.subtype_mk hprM).tendsto p
      filter_upwards [h3.eventually a6, hι] with r b1 b2
      have b3 := b1.2.1
      rw [show e' (G.pr r : P'.X) = _ from b2] at b3
      exact ⟨(), b3⟩)
    rintro _ ⟨v, rfl⟩
    have h4 : v ∈ J.comap ι := by rw [hj]; trivial
    exact h4
  · intro O hO
    have h3 := hnear (a4.preimage_mem_nhds (by rw [a5]; exact hO))
    refine Filter.mem_map.2 ?_
    filter_upwards [h3] with y' hy₁
    obtain ⟨h, h4⟩ := hy₁
    show ℓ y' ∈ O
    rw [hℓ ⟨y', h⟩]; exact h4
  · filter_upwards [hnear a6] with y' hy₁
    obtain ⟨h, b1, -, b3⟩ := hy₁
    rw [hℓ ⟨y', h⟩]
    exact ⟨fun n' hn' => by rw [hq.eq_forget h₀ ⟨y', h⟩ hn'.symm, ← b1, forget_proj], b3⟩

include hμ' in
/-- **`q_* μ̃` is `μ_X`** (Definition 13.3, tex 5210–5216), in the stratum without names -/
theorem IsQuotM.map_measure (hq : IsQuotM P P' q) (hc : Covers P.𝔐 P'.𝔐 P'.x P.x)
    {q₀ : OrbCl P'.x → P.𝔐.Stratum} (h₀ : IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q₀) {ν : Measure (MSp P')}
    (hν : ν.map OrbitSrc.imm = μ'.map (uproj P'.𝔐)) :
    ν.map q = (muX q₀ μ').map (forget P.𝔐) := by
  obtain ⟨G, hG⟩ := exists_dev P' hμ'
  have H := P'.cover.toCoverGeom
  have := t2Space H hG
  have := locallyCompact H hG
  have := secondCountable H hG
  have := t2Space_uStr H
  have hne : Nonempty (MSp P') := by
    have h1 : uproj P'.𝔐 P'.x ∈ range (OrbitSrc.imm : MSp P' → UStr P'.𝔐) := by
      rw [range_imm H hG]; exact subset_closure (MulAction.mem_orbit_self _)
    exact ⟨h1.choose⟩
  obtain ⟨s, hs, hsi⟩ := exists_borel_section (isProperMap_imm H hG)
  have hqm := (hq.continuous hμ' hc).measurable
  have h1 : q = (q ∘ s) ∘ OrbitSrc.imm := funext fun n =>
    hq.eq_of_imm (hsi _ (mem_range_self n)).symm
  have h2 : forget P.𝔐 ∘ q₀ = (q ∘ s) ∘ uproj P'.𝔐 ∘ Subtype.val := funext fun y => by
    refine (hq.eq_forget h₀ y ?_).symm
    refine (hsi _ ?_).symm
    rw [range_imm H hG]
    refine map_mem_closure (continuous_uproj P'.𝔐) y.2 ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨h, rfl⟩
  have hae : μ' (closure (MulAction.orbit SL(2, ℝ) P'.x))ᶜ = 0 := compl_null hμ'.support
  have hu := (continuous_uproj P'.𝔐).measurable
  calc ν.map q = (ν.map OrbitSrc.imm).map (q ∘ s) := by
        rw [Measure.map_map (hqm.comp hs) (continuous_imm H hG).measurable, ← h1]
    _ = ((onOrbCl P'.x μ').map Subtype.val).map ((q ∘ s) ∘ uproj P'.𝔐) := by
        rw [hν, onOrbCl_map hae, Measure.map_map (hqm.comp hs) hu]
    _ = (onOrbCl P'.x μ').map (forget P.𝔐 ∘ q₀) := by
        rw [Measure.map_map ((hqm.comp hs).comp hu) measurable_subtypeVal, h2]; rfl
    _ = _ := by
        rw [muX, MarkedPoints.muX, Measure.map_map (continuous_forget P.𝔐).measurable
          h₀.continuous.measurable]

end

end Sat22M
end RationalBilliards
