/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.Branches

/-!
# `M` is a locally compact Hausdorff space and its immersion into the stratum is proper

Paper v14, tex 227–228, 749–756, 1004–1012; [EMM15, Definitions 1.1–1.2].  `M = OrbitSrc 𝔐 z₀` is
the space of the branches of the orbit closure of `z₀` in the stratum
(`OrbitClosure/Branches.lean`).  Let `G` be a proper marked cover with image the orbit closure
(`Setup`).  Then

* `toM`: the map `M̃ → M`, `p ↦` the branch through `p`, is an open continuous surjection
  (`isOpenQuotientMap_toM`); two points have the same image if and only if their branches agree;
* `t2Space`, `secondCountable`, `locallyCompact`, `continuous_smul_M`;
* **`isProperMap_imm`**, `range_imm`, `finite_fibre`: the immersion is proper, its image is the
  orbit
  closure, and it is finite to one;
* `map_imm_nhds`: near `n` the immersion covers exactly the branch `n.br`; `nhdsWithin_eq`: near `z`
  the orbit closure is the union of the finitely many branches at `z`;
* **`unique`**: `M` is, up to a unique homeomorphism over the stratum, the only space with a proper
  map to the stratum whose local images are the branches, each of them once;

No `sorry`, no axiom of its own.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat22M

open Sec13 Moduli Sat19Com Sat20U Sat21 Thm18 CoverProper

set_option linter.unusedSectionVars false

/-! ### A finite union of closed sets -/

/-- a finite union of closed sets that contains a neighbourhood of `q` has a member with interior
points near `q` -/
lemma exists_frequently_of_cover {Y I : Type*} [TopologicalSpace Y] {S : I → Set Y}
    (hS : ∀ i, IsClosed (S i)) (t : Finset I) {q : Y} (h : ∀ᶠ y in 𝓝 q, ∃ i ∈ t, y ∈ S i) :
    ∃ i ∈ t, ∃ᶠ y in 𝓝 q, S i ∈ 𝓝 y := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∀ᶠ y in 𝓝 q, y ∈ ⋃ i ∈ t, frontier (S i) := by
    filter_upwards [h, (eventually_all_finset t).2 hcon] with y ⟨i, hi, hy⟩ h2
    refine mem_iUnion₂.2 ⟨i, hi, ?_⟩
    rw [(hS i).frontier_eq]
    exact ⟨hy, fun h3 => h2 i hi (mem_interior_iff_mem_nhds.1 h3)⟩
  have h2 : ∀ t : Finset I, interior (⋃ i ∈ t, frontier (S i)) = ∅ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t _ ih =>
      rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty isClosed_frontier ih,
        interior_frontier (hS i)]
  have h3 : q ∈ interior (⋃ i ∈ t, frontier (S i)) := mem_interior_iff_mem_nhds.2 h1
  rw [h2 t] at h3
  exact h3

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {G : DevCover (g := g) (κ := κ) μ}
  {z₀ : UStr 𝔐}

/-- **if the image of a compact set `K` contains the branch through `q`, the branch through `q`
meets
the branch through a point of `K`** -/
lemma exists_meets (H : 𝔐.CoverGeom) {K : Set G.Mt} (hK : IsCompact K) {q : G.Mt}
    (h : ∀ᶠ q' in 𝓝 q, ∃ w ∈ K, F 𝔐 G w = F 𝔐 G q') : ∃ w ∈ K, Meets (G' := G) 𝔐 q w := by
  have := G.locallyCompactSpace_Mt
  have := t2Space_uStr H
  by_contra hcon
  push Not at hcon
  have h1 : ∀ w : G.Mt, ∃ C ∈ 𝓝 w, IsCompact C ∧ (w ∈ K →
      ¬ ∃ᶠ p' in 𝓝 q, F 𝔐 G ⁻¹' (F 𝔐 G '' C) ∈ 𝓝 p') := by
    intro w
    by_cases hw : w ∈ K
    · have h2 := hcon w hw
      simp only [Meets, not_forall] at h2
      obtain ⟨W, hW, h3⟩ := h2
      obtain ⟨C, hC, hCW, hCc⟩ := local_compact_nhds hW
      refine ⟨C, hC, hCc, fun _ h4 => h3 (h4.mono fun p' hp' => ?_)⟩
      filter_upwards [hp'] with p'' ⟨q', a1, a2⟩ using ⟨q', hCW a1, a2⟩
    · obtain ⟨C, hC, hCw⟩ := exists_compact_mem_nhds w
      exact ⟨C, hCw, hC, fun h => absurd h hw⟩
  choose C hC hCc hCn using h1
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover C fun w _ => hC w
  obtain ⟨w, hw, h2⟩ := exists_frequently_of_cover (S := fun w => F 𝔐 G ⁻¹' (F 𝔐 G '' C w))
    (fun w => ((hCc w).image (continuous_F 𝔐 G)).isClosed.preimage (continuous_F 𝔐 G)) t (q := q)
    (by
      filter_upwards [h] with q' ⟨w, hw, h3⟩
      obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 (ht hw)
      exact ⟨v, hv, w, hwv, h3⟩)
  exact hCn w (htK w hw) h2

/-! ### The marked cover over `M` -/

/-- a proper marked cover of the orbit closure of `z₀` -/
structure Setup (𝔐 : SurfaceModel g κ A) (G : DevCover (g := g) (κ := κ) μ) (z₀ : UStr 𝔐) :
    Prop where
  prop : G.ProperMod
  range_eq : range (F 𝔐 G) = closure (MulAction.orbit SL(2, ℝ) z₀)

variable (H : 𝔐.CoverGeom) (hG : Setup 𝔐 G z₀)

/-- (D) **the map `M̃ → M`**: the branch through `p` -/
def toM (p : G.Mt) : OrbitSrc 𝔐 z₀ :=
  ⟨(F 𝔐 G p, germ 𝔐 G p), hG.range_eq ▸ isBranch_germ H hG.prop p⟩

lemma imm_toM (p : G.Mt) : (toM H hG p).imm = F 𝔐 G p := rfl

lemma br_toM (p : G.Mt) : (toM H hG p).br = germ 𝔐 G p := rfl

lemma surjective_toM : Function.Surjective (toM H hG) := fun n => by
  have h : IsBranch 𝔐 (range (F 𝔐 G)) n.imm n.br := by rw [hG.range_eq]; exact n.2
  obtain ⟨q, h1, h2⟩ := exists_germ H hG.prop h
  exact ⟨q, OrbitSrc.ext h1 h2⟩

/-- a branch determines the point of the stratum -/
lemma F_eq_of_germ {p q : G.Mt} (h : germ 𝔐 G p = germ 𝔐 G q) (H : 𝔐.CoverGeom) :
    F 𝔐 G p = F 𝔐 G q := by
  have := t2Space_uStr H
  have h1 : (germ 𝔐 G p).NeBot := Filter.map_neBot
  exact eq_of_nhds_neBot (h1.mono (le_inf (germ_le_nhds 𝔐 G p) (h ▸ germ_le_nhds 𝔐 G q)))

lemma toM_eq_iff {p q : G.Mt} : toM H hG p = toM H hG q ↔ germ 𝔐 G p = germ 𝔐 G q :=
  ⟨fun h => congrArg OrbitSrc.br h, fun h => OrbitSrc.ext (F_eq_of_germ h H) h⟩

lemma continuous_toM : Continuous (toM H hG) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨S, rfl⟩
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  have h1 : ∀ᶠ q in 𝓝 p, F 𝔐 G q ∈ S := hp
  exact h1.eventually_nhds

lemma isOpenMap_toM : IsOpenMap (toM H hG) := by
  have := G.locallyCompactSpace_Mt
  intro O hO
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨C, hC, hCO, hCc⟩ := local_compact_nhds (hO.mem_nhds hp)
  refine ⟨{n | F 𝔐 G '' C ∈ n.br}, fun n hn => ?_,
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, rfl⟩, image_mem_map hC⟩
  obtain ⟨q, rfl⟩ := surjective_toM H hG n
  obtain ⟨w, hw, h1⟩ := exists_meets H hCc (q := q) hn
  exact ⟨w, hCO hw, (toM_eq_iff H hG).2 (germ_key H rfl h1).1.symm⟩

/-- **`M̃ → M` is an open continuous surjection** -/
theorem isOpenQuotientMap_toM : IsOpenQuotientMap (toM H hG) :=
  ⟨surjective_toM H hG, continuous_toM H hG, isOpenMap_toM H hG⟩

include H hG in
/-- **`M` is a Hausdorff space** -/
theorem t2Space : T2Space (OrbitSrc 𝔐 z₀) := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_toM H hG)]
  refine isClosed_iff_frequently.2 fun r hr => ?_
  obtain ⟨p, q⟩ := r
  refine (toM_eq_iff H hG).2 (germ_key H rfl (Meets.of_frequently (hr.mono fun r h => ?_))).1
  exact ((toM_eq_iff H hG).1 h).le

include H hG in
/-- `M` has a countable basis -/
theorem secondCountable : SecondCountableTopology (OrbitSrc 𝔐 z₀) :=
  (isOpenQuotientMap_toM H hG).secondCountableTopology

include H hG in
/-- **`M` is locally compact** -/
theorem locallyCompact : LocallyCompactSpace (OrbitSrc 𝔐 z₀) := by
  have := G.locallyCompactSpace_Mt
  exact (isOpenQuotientMap_toM H hG).locallyCompactSpace

lemma toM_smul (h : SL(2, ℝ)) (p : G.Mt) : toM H hG (h • p) = h • toM H hG p :=
  OrbitSrc.ext (F_smul 𝔐 G h p) (germ_smul 𝔐 G h p)

include H hG in
/-- **the action of `SL(2, ℝ)` on `M` is continuous** -/
theorem continuousSMul : ContinuousSMul SL(2, ℝ) (OrbitSrc 𝔐 z₀) := by
  refine ⟨?_⟩
  rw [(IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_toM H hG)).isQuotientMap.continuous_iff]
  refine ((continuous_toM H hG).comp G.act_cont).congr fun q => ?_
  exact toM_smul H hG q.1 q.2

instance : ContinuousConstSMul SL(2, ℝ) (OrbitSrc 𝔐 z₀) := ⟨fun h => by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨S, rfl⟩
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨(fun z => h • z) ⁻¹' S, rfl⟩⟩

/-! ### The immersion -/

include H hG in
/-- the immersion is continuous -/
theorem continuous_imm : Continuous (OrbitSrc.imm : OrbitSrc 𝔐 z₀ → UStr 𝔐) := by
  rw [(isOpenQuotientMap_toM H hG).isQuotientMap.continuous_iff]
  exact continuous_F 𝔐 G

include H hG in
/-- **near a point `n` the immersion covers exactly the branch `n`** -/
theorem map_imm_nhds (n : OrbitSrc 𝔐 z₀) : Filter.map OrbitSrc.imm (𝓝 n) = n.br := by
  obtain ⟨p, rfl⟩ := surjective_toM H hG n
  rw [← (isOpenQuotientMap_toM H hG).map_nhds_eq p, Filter.map_map]
  rfl

/-- the stratum is locally compact -/
theorem weaklyLocallyCompact_uStr (H : 𝔐.CoverGeom) : WeaklyLocallyCompactSpace (UStr 𝔐) := by
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have hlc : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  refine ⟨fun z => ?_⟩
  have hp := isProperMap_uproj H
  obtain ⟨C, hC, hCz⟩ :=
    exists_compact_superset (hp.isCompact_preimage (isCompact_singleton (x := z)))
  refine ⟨uproj 𝔐 '' C, hC.image (continuous_uproj 𝔐), ?_⟩
  have h1 := (hp.isClosedMap _ (isOpen_interior (s := C)).isClosed_compl).isOpen_compl
  refine Filter.mem_of_superset (h1.mem_nhds (show z ∉ _ by
    rintro ⟨x, hx, hxz⟩; exact hx (hCz hxz))) fun w hw => ?_
  obtain ⟨x, rfl⟩ := (isQuotientMap_uproj 𝔐).surjective w
  exact ⟨x, interior_subset (by_contra fun h => hw ⟨x, h, rfl⟩), rfl⟩

include H hG in
/-- **the immersion of `M` into the stratum is proper** (tex 749–751, 1006–1007) -/
theorem isProperMap_imm : IsProperMap (OrbitSrc.imm : OrbitSrc 𝔐 z₀ → UStr 𝔐) := by
  have := t2Space_uStr H
  have := weaklyLocallyCompact_uStr H
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_imm H hG, fun K hK => ?_⟩
  obtain ⟨L, hL, hLK⟩ := hG.prop _ ((isProperMap_uproj H).isCompact_preimage hK)
  refine (hL.image (continuous_toM H hG)).of_isClosed_subset
    (hK.isClosed.preimage (continuous_imm H hG)) fun n hn => ?_
  obtain ⟨p, rfl⟩ := surjective_toM H hG n
  obtain ⟨γ, hγ⟩ := hLK p hn
  exact ⟨γ • p, hγ, (toM_eq_iff H hG).2 (germ_deck 𝔐 G γ p)⟩

include H hG in
/-- **its image is the orbit closure** (tex 227–228) -/
theorem range_imm : range (OrbitSrc.imm : OrbitSrc 𝔐 z₀ → UStr 𝔐) =
    closure (MulAction.orbit SL(2, ℝ) z₀) := by
  rw [← hG.range_eq]
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨p, rfl⟩ := surjective_toM H hG n
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨toM H hG p, rfl⟩

/-- the level cover is finite over the stratum -/
lemma finite_uproj (H : 𝔐.CoverGeom) (z : UStr 𝔐) : (uproj 𝔐 ⁻¹' {z}).Finite := by
  obtain ⟨x, rfl⟩ := (isQuotientMap_uproj 𝔐).surjective z
  have h1 : uproj 𝔐 ⁻¹' {uproj 𝔐 x} =
      ⋃ σ : Equiv.Perm (Fin m), {z : unitAreaLocus A | Partner 𝔐 σ (x : X) (z : X)} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h => ((uproj_eq_iff 𝔐).1 h).symm, fun h => (uproj_eq_iff 𝔐).2 (UEquiv.symm h)⟩
  rw [h1]
  refine finite_iUnion fun σ => ?_
  rcases eq_empty_or_nonempty {z : unitAreaLocus A | Partner 𝔐 σ (x : X) (z : X)} with h | ⟨z, hz⟩
  · rw [h]; exact finite_empty
  · refine (finite_range fun γ : H.Γ => γ • z).subset fun w hw => ?_
    exact (H.equiv_iff z w).1 (Partner.unique hz hw)

include H hG in
/-- **the immersion is finite to one**: the orbit closure has finitely many branches at each
point -/
theorem finite_fibre (z : UStr 𝔐) : (OrbitSrc.imm ⁻¹' {z} : Set (OrbitSrc 𝔐 z₀)).Finite := by
  have hfin := finite_uproj H z
  obtain ⟨L, hL, hLK⟩ := hG.prop _ hfin.isCompact
  have h1 : ∀ p : G.Mt, ∃ W ∈ 𝓝 p, ∀ q ∈ W, F 𝔐 G q = z → q = p := by
    intro p
    obtain ⟨U, hUo, hpU, hinj⟩ := G.pr_injPatch p
    have h2 : (uproj 𝔐 ⁻¹' {z} \ {G.pr p})ᶜ ∈ 𝓝 (G.pr p) :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    refine ⟨_, Filter.inter_mem (hUo.mem_nhds hpU) (G.pr_cont.continuousAt.preimage_mem_nhds h2),
      fun q hq hz => hinj hq.1 hpU ?_⟩
    by_contra hne
    exact hq.2 ⟨hz, hne⟩
  choose W hW hWz using h1
  obtain ⟨t, -, ht⟩ := hL.elim_nhds_subcover W fun p _ => hW p
  refine (t.finite_toSet.image (toM H hG)).subset fun n hn => ?_
  obtain ⟨p, rfl⟩ := surjective_toM H hG n
  have hp : F 𝔐 G p = z := hn
  obtain ⟨γ, hγ⟩ := hLK p hp
  obtain ⟨q, hq, hγq⟩ := mem_iUnion₂.1 (ht hγ)
  refine ⟨q, hq, (toM_eq_iff H hG).2 ?_⟩
  rw [← hWz q _ hγq (by rw [F_deck, hp]), germ_deck]

include H hG in
/-- **near `z` the orbit closure is the union of the branches at `z`** ([EMM15, Definition 1.1]) -/
theorem nhdsWithin_eq (z : UStr 𝔐) : 𝓝[closure (MulAction.orbit SL(2, ℝ) z₀)] z =
    ⨆ n : {n : OrbitSrc 𝔐 z₀ // n.imm = z}, n.1.br := by
  have hc := continuous_imm H hG
  refine le_antisymm (fun S hS => ?_) (iSup_le fun n => ?_)
  · rw [Filter.mem_iSup] at hS
    have h1 : ∀ n : OrbitSrc 𝔐 z₀, n.imm = z → OrbitSrc.imm ⁻¹' S ∈ 𝓝 n := fun n hn => by
      have h2 := hS ⟨n, hn⟩
      rw [← map_imm_nhds H hG] at h2
      exact h2
    have h2 := (isProperMap_imm H hG).isClosedMap _
      (isOpen_interior (s := OrbitSrc.imm ⁻¹' S)).isClosed_compl
    refine mem_nhdsWithin_iff_eventually.2 ?_
    filter_upwards [h2.isOpen_compl.mem_nhds (show z ∉ _ by
      rintro ⟨n, hn, hz⟩; exact hn (mem_interior_iff_mem_nhds.2 (h1 n hz)))] with w hw hwM
    rw [← range_imm H hG] at hwM
    obtain ⟨n, rfl⟩ := hwM
    exact interior_subset (s := OrbitSrc.imm ⁻¹' S) (by_contra fun h => hw ⟨n, h, rfl⟩)
  · obtain ⟨n, rfl⟩ := n
    rw [← map_imm_nhds H hG]
    refine le_inf hc.continuousAt (Filter.le_principal_iff.2 (Filter.mem_map.2 ?_))
    exact Filter.univ_mem' fun n' => by
      show n'.imm ∈ closure (MulAction.orbit SL(2, ℝ) z₀)
      rw [← range_imm H hG]; exact mem_range_self n'

include H hG in
/-- **uniqueness of `M`**: a space `N` with a proper map `j` to the stratum, such that the local
images of `j` are the branches of the orbit closure and each branch occurs once, is `M` -/
theorem unique {N : Type*} [TopologicalSpace N] {j : N → UStr 𝔐} (hj : IsProperMap j)
    (hb : ∀ n, IsBranch 𝔐 (closure (MulAction.orbit SL(2, ℝ) z₀)) (j n) (Filter.map j (𝓝 n)))
    (hinj : ∀ n n', j n = j n' → Filter.map j (𝓝 n) = Filter.map j (𝓝 n') → n = n')
    (hsurj : ∀ z 𝓕, IsBranch 𝔐 (closure (MulAction.orbit SL(2, ℝ) z₀)) z 𝓕 →
      ∃ n, j n = z ∧ Filter.map j (𝓝 n) = 𝓕) :
    ∃! Φ : N ≃ₜ OrbitSrc 𝔐 z₀, ∀ n, (Φ n).imm = j n := by
  have := t2Space H hG
  let φ : N → OrbitSrc 𝔐 z₀ := fun n => ⟨(j n, Filter.map j (𝓝 n)), hb n⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro n n' h
      exact hinj n n' (congrArg OrbitSrc.imm h) (congrArg OrbitSrc.br h)
    · rintro ⟨⟨z, 𝓕⟩, h⟩
      obtain ⟨n, h1, h2⟩ := hsurj z 𝓕 h
      exact ⟨n, OrbitSrc.ext h1 h2⟩
  have hc : Continuous φ := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨S, rfl⟩
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    have h1 : ∀ᶠ q in 𝓝 p, j q ∈ S := hp
    exact h1.eventually_nhds
  have hcl : IsClosedMap φ :=
    (isProperMap_of_comp_of_t2 hc (continuous_imm H hG)
      (hj : IsProperMap (OrbitSrc.imm ∘ φ))).isClosedMap
  refine ⟨(Equiv.ofBijective φ hφ).toHomeomorphOfContinuousClosed hc hcl, fun n => rfl,
    fun Ψ hΨ => Homeomorph.ext fun n => OrbitSrc.ext (hΨ n) ?_⟩
  have h1 : Filter.map OrbitSrc.imm (𝓝 (Ψ n)) = Filter.map j (𝓝 n) := by
    rw [← Ψ.map_nhds_eq, Filter.map_map]
    exact congrArg (fun q => Filter.map q (𝓝 n)) (funext hΨ)
  rw [map_imm_nhds H hG] at h1
  exact h1

/-! ### The measure -/

/-- (D) the points of `M` whose point of the stratum has another branch -/
def multiple (𝔐 : SurfaceModel g κ A) (z₀ : UStr 𝔐) : Set (OrbitSrc 𝔐 z₀) :=
  {n | ∃ n' : OrbitSrc 𝔐 z₀, n'.imm = n.imm ∧ n' ≠ n}

lemma isSigmaCompact_multiple (H : 𝔐.CoverGeom) (hG : Setup 𝔐 G z₀) :
    IsSigmaCompact (multiple 𝔐 z₀) := by
  have := t2Space H hG
  have := locallyCompact H hG
  have := secondCountable H hG
  have := t2Space_uStr H
  have hc := continuous_imm H hG
  let D : Set (OrbitSrc 𝔐 z₀ × OrbitSrc 𝔐 z₀) := {r | r.2 ≠ r.1} ∩ {r | r.2.imm = r.1.imm}
  have h1 : IsLocallyClosed D := (isOpen_ne_fun continuous_snd continuous_fst).isLocallyClosed.inter
    (isClosed_eq (hc.comp continuous_snd) (hc.comp continuous_fst)).isLocallyClosed
  have := h1.locallyCompactSpace
  have h2 : IsSigmaCompact D := isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  have h3 : multiple 𝔐 z₀ = Prod.fst '' D := by
    ext n
    constructor
    · rintro ⟨n', a1, a2⟩; exact ⟨(n, n'), ⟨a2, a1⟩, rfl⟩
    · rintro ⟨⟨n, n'⟩, ⟨a1, a2⟩, rfl⟩; exact ⟨n', a2, a1⟩
  rw [h3]
  exact h2.image continuous_fst

lemma measurableSet_of_sigmaCompact {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {B : Set Y} (h : IsSigmaCompact B) : MeasurableSet B := by
  obtain ⟨K, hK, rfl⟩ := h
  exact MeasurableSet.iUnion fun i => (hK i).measurableSet

lemma measurableSet_multiple (H : 𝔐.CoverGeom) (hG : Setup 𝔐 G z₀) :
    MeasurableSet (multiple 𝔐 z₀) := by
  have := t2Space H hG
  exact measurableSet_of_sigmaCompact (isSigmaCompact_multiple H hG)

include H hG in
/-- **`M` is irreducible**: a closed set of `M` whose image is the orbit closure is `M` -/
theorem eq_univ_of_image {C : Set (OrbitSrc 𝔐 z₀)} (hC : IsClosed C)
    (h : closure (MulAction.orbit SL(2, ℝ) z₀) ⊆ OrbitSrc.imm '' C) : C = univ := by
  have := G.locallyCompactSpace_Mt
  refine eq_univ_of_forall fun n => ?_
  obtain ⟨q, rfl⟩ := surjective_toM H hG n
  obtain ⟨K, hK, hKq⟩ := exists_compact_mem_nhds q
  obtain ⟨L, hL, hLK⟩ := hG.prop _ ((isProperMap_uproj H).isCompact_preimage
    (hK.image (continuous_F 𝔐 G)))
  obtain ⟨w, hw, h1⟩ := exists_meets H (hL.inter_right (hC.preimage (continuous_toM H hG)))
    (q := q) (by
      filter_upwards [hKq] with q' hq'
      obtain ⟨n', hn', h2⟩ := h (show F 𝔐 G q' ∈ _ by rw [← hG.range_eq]; exact mem_range_self q')
      obtain ⟨p, rfl⟩ := surjective_toM H hG n'
      have h2 : F 𝔐 G p = F 𝔐 G q' := h2
      obtain ⟨γ, hγ⟩ := hLK p ⟨q', hq', h2.symm⟩
      refine ⟨γ • p, ⟨hγ, ?_⟩, by rw [F_deck, h2]⟩
      show toM H hG (γ • p) ∈ C
      rwa [(toM_eq_iff H hG).2 (germ_deck 𝔐 G γ p)])
  rw [(toM_eq_iff H hG).2 (germ_key H rfl h1).1]
  exact hw.2

end Sat22M
end RationalBilliards
