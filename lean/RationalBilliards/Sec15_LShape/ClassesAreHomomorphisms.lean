/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.CoversOfOneSurface
import RationalBilliards.Sec15_LShape.MonodromyOfCovers
import Mathlib.Topology.Subpath

/-!
# The classes on the sides are the homomorphisms `π₁ → ℤ/p`

Let `X` be homeomorphic to the surface glued from a finite polygon system `S` with convex pieces.
A closed cochain `x` on the sides gives the cyclic cover `cv Φ x`, and this cover gives a
homomorphism `π₁(X, x₀) → ℤ/p`.

* `psi χ`: (D) the values of a homomorphism on the sides, with a base point in every piece;
  `psi_mem`: they are a closed cochain;
* `eq_one_of_sides`: a homomorphism whose values on the sides are a coboundary is trivial;
* `psi_mon`: the values on the sides of the homomorphism of the cover `x` are `x` plus a coboundary;
* **`exists_mon_eq`, `mon_eq_iff`**: every homomorphism is the one of a cover, and two cochains give
  the same homomorphism if and only if their difference is a coboundary;
* **`card_Hm`**: there are `p^{2h}` homomorphisms ("`H¹(Z; 𝔽_p) ≅ 𝔽_p^{2h}`", tex 6134).

No `sorry`, no axiom.
-/

open Set Filter Topology Function unitInterval Module

namespace RationalBilliards
namespace Sat22

open PolySystem Sat18 Sat21

section

variable {ι : Type} {S : PolySystem ι} {p : ℕ} [Fact p.Prime]
  (hS : S.IsTranslationSurface) (hP : S.IsPolygonal) (hL : S.IsLinked) (hU : S.SimpleCorners)
  [∀ i, ContractibleSpace (closure (S.piece i))]
  {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (Φ : Surf S ≃ₜ X) (x₀ : X)

/-- (D) the closed piece in the surface -/
def gm (i : ι) : C(closure (S.piece i), X) :=
  ⟨fun z => Φ (prj ⟨i, z⟩), Φ.continuous.comp (continuous_mk.comp continuous_sigmaMk)⟩

variable (S) in
/-- (D) a base point in every piece -/
noncomputable def ctr (i : ι) : closure (S.piece i) := Classical.arbitrary _

variable {x₀}

/-- (D) the value of `χ` from the base point of the piece to a point of it -/
noncomputable def sf (χ : Hm x₀ p) (i : ι) (z : closure (S.piece i)) : ZMod p :=
  val χ (patch (gm Φ i) (ctr S i) z)

lemma sf_sub (χ : Hm x₀ p) (i : ι) (z w : closure (S.piece i)) :
    val χ (patch (gm Φ i) z w) = sf Φ χ i w - sf Φ χ i z := by
  unfold sf; rw [← patch_trans (gm Φ i) (ctr S i) z w, val_trans]; ring

include hS in
omit [Fact p.Prime] [∀ i, ContractibleSpace (closure (S.piece i))] in
lemma mem_cl {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) {z : ℂ} (hz : z ∈ segment ℝ e.1 e.2) :
    z ∈ closure (S.piece i) := frontier_subset_closure (segment_sub_frontier hS.wellFormed he hz)

include hS in
omit [Fact p.Prime] [∀ i, ContractibleSpace (closure (S.piece i))] in
lemma mem_cl' {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) {z : ℂ} (hz : z ∈ segment ℝ e.1 e.2) :
    z + S.shift i e ∈ closure (S.piece (S.next i e)) :=
  mem_cl hS (hS.glued_mem i e he) (add_mem_segment_glue hz)

/-- (D) **the values of a homomorphism on the sides** -/
noncomputable def psi (χ : Hm x₀ p) (x : S.Side) : ZMod p :=
  sf Φ χ x.1 ⟨x.2.1.1, mem_cl hS x.2.2 (left_mem_segment ℝ _ _)⟩ -
    sf Φ χ (S.next x.1 x.2.1) ⟨_, mem_cl' hS x.2.2 (left_mem_segment ℝ _ _)⟩

/-- the difference is the same at all points of the side -/
lemma psi_eq (χ : Hm x₀ p) {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) {z : ℂ}
    (hz : z ∈ segment ℝ e.1 e.2) : sf Φ χ i ⟨z, mem_cl hS he hz⟩ -
      sf Φ χ (S.next i e) ⟨_, mem_cl' hS he hz⟩ = psi hS Φ χ ⟨i, e, he⟩ := by
  have : ContractibleSpace (segment ℝ e.1 e.2) :=
    (convex_segment e.1 e.2).contractibleSpace ⟨_, left_mem_segment ℝ _ _⟩
  let a : C(segment ℝ e.1 e.2, closure (S.piece i)) :=
    ⟨fun z => ⟨z, mem_cl hS he z.2⟩, by fun_prop⟩
  let b : C(segment ℝ e.1 e.2, closure (S.piece (S.next i e))) :=
    ⟨fun z => ⟨z + S.shift i e, mem_cl' hS he z.2⟩, by fun_prop⟩
  let δ := PathConnectedSpace.somePath (⟨e.1, left_mem_segment ℝ _ _⟩ : segment ℝ e.1 e.2) ⟨z, hz⟩
  have h1 := sf_sub Φ χ i (a ⟨e.1, left_mem_segment ℝ _ _⟩) (a ⟨z, hz⟩)
  have h2 := sf_sub Φ χ (S.next i e) (b ⟨e.1, left_mem_segment ℝ _ _⟩) (b ⟨z, hz⟩)
  rw [patch_eq _ (δ.map a.continuous)] at h1
  rw [patch_eq _ (δ.map b.continuous)] at h2
  have h3 := val_mk_congr χ ((δ.map a.continuous).map (gm Φ i).continuous)
    ((δ.map b.continuous).map (gm Φ (S.next i e)).continuous) fun t =>
      congrArg Φ (mk_eq_of_gstep ⟨e, he, (δ t).2, rfl⟩)
  have h4 := h1.symm.trans (h3.trans h2)
  change sf Φ χ i (a ⟨z, hz⟩) - sf Φ χ (S.next i e) (b ⟨z, hz⟩) =
    sf Φ χ i (a ⟨e.1, left_mem_segment ℝ _ _⟩) -
      sf Φ χ (S.next i e) (b ⟨e.1, left_mem_segment ℝ _ _⟩)
  linear_combination h4

omit [Fact p.Prime] in
lemma sf_congr (χ : Hm x₀ p) {i j : ι} (h : i = j) {z w : ℂ} (hz : z ∈ closure (S.piece i))
    (hw : w ∈ closure (S.piece j)) (hzw : z = w) : sf Φ χ i ⟨z, hz⟩ = sf Φ χ j ⟨w, hw⟩ := by
  subst h hzw; rfl

lemma psi_glue (χ : Hm x₀ p) (x : S.Side) :
    psi hS Φ χ (glueSide hS x) = -psi hS Φ χ x := by
  obtain ⟨i, e, he⟩ := x
  have h2 := psi_eq hS Φ χ (hS.glued_mem i e he)
    (add_mem_segment_glue (left_mem_segment ℝ e.1 e.2))
  have h3 := psi_eq hS Φ χ he (left_mem_segment ℝ e.1 e.2)
  have h4 := sf_congr Φ χ (hS.next_next i e he) (mem_cl' hS (hS.glued_mem i e he)
    (add_mem_segment_glue (left_mem_segment ℝ e.1 e.2)))
    (mem_cl hS he (left_mem_segment ℝ e.1 e.2)) (by rw [hS.shift_glued i e he]; ring)
  rw [h4] at h2
  change psi hS Φ χ ⟨S.next i e, S.glue i e, hS.glued_mem i e he⟩ = _
  rw [← h3, neg_sub]; exact h2.symm

/-- (D) the value of `χ` at the first corner of a side -/
noncomputable def cr (χ : Hm x₀ p) (x : S.Side) : ZMod p :=
  sf Φ χ x.1 ⟨x.2.1.1, mem_cl hS x.2.2 (left_mem_segment ℝ _ _)⟩

lemma psi_eq_cr (χ : Hm x₀ p) (x : S.Side) :
    psi hS Φ χ x = cr hS Φ χ x -
      cr hS Φ χ ⟨S.next x.1 x.2.1, (hP _).2.choose (glueSide hS x).2⟩ :=
  congrArg (fun r => cr hS Φ χ x - r) (sf_congr Φ χ rfl _ _
    ((hP _).2.choose_spec.1 (glueSide hS x).2).symm)

/-- **the values on the sides are a closed cochain** -/
theorem psi_mem [Finite ι] (χ : Hm x₀ p) : psi hS Φ χ ∈ closedCo p hS hP hL := by
  classical
  have h1 : ∀ x, psi hS Φ χ x = cr hS Φ χ x -
    cr hS Φ χ ((cells hS hP hL).rot ((cells hS hP hL).τ x)) := psi_eq_cr hS hP Φ χ
  have h0 : ∀ x, psi hS Φ χ ((cells hS hP hL).τ x) = -psi hS Φ χ x := psi_glue hS Φ χ
  unfold closedCo
  generalize cells hS hP hL = C at h1 h0 ⊢
  generalize cr hS Φ χ = a at h1
  generalize psi hS Φ χ = ψ at h1 h0 ⊢
  refine ⟨h0, ?_⟩
  show C.div (ZMod p) _ = 0
  ext v
  show (∑ x, if C.start x = v then ψ x else 0) = 0
  let ρ : Equiv.Perm S.Side := (Function.Involutive.toPerm C.τ C.ττ).trans C.rot
  have h2 : ∀ x, C.start (ρ x) = C.start x := fun x => by
    show C.start (C.rot (C.τ x)) = _
    rw [C.start_rot, C.ττ]
  have h3 := Equiv.sum_comp ρ fun x => if C.start x = v then a x else 0
  simp only [h2] at h3
  have h4 : ∀ x, (if C.start x = v then ψ x else 0) =
      (if C.start x = v then a x else 0) - if C.start x = v then a (ρ x) else 0 := fun x => by
    rw [h1]
    split
    · rfl
    · rw [sub_self]
  simp only [h4, Finset.sum_sub_distrib, h3, sub_self]

/-! ### A homomorphism that is a coboundary on the sides -/

lemma lineMap_mem_seg (z w : ℂ) (t : I) : AffineMap.lineMap z w (t : ℝ) ∈ segment ℝ z w := by
  rw [segment_eq_image_lineMap]; exact ⟨t, t.2, rfl⟩

/-- (D) the segment as a path in a convex set -/
noncomputable def segPath {C : Set ℂ} (hC : Convex ℝ C) (z w : C) : Path z w where
  toFun t := ⟨AffineMap.lineMap (z : ℂ) (w : ℂ) (t : ℝ),
    hC.segment_subset z.2 w.2 (lineMap_mem_seg _ _ t)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    simp only [AffineMap.lineMap_apply]; fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- **a homomorphism whose values on the sides are a coboundary is trivial** -/
theorem eq_one_of_sides [Finite ι] [ChartedSpace ℂ X] (hC : ∀ i, Convex ℝ (S.piece i))
    (hU : S.SimpleCorners) (u : Hm x₀ p) (c : ι → ZMod p)
    (h : ∀ x : S.Side, psi hS Φ u x = c (S.next x.1 x.2.1) - c x.1) : u = 1 := by
  -- a function on the surface
  let g : Surf S → ZMod p := Quot.lift (fun q : Pt S => sf Φ u q.1 q.2 + c q.1) fun a b hab => by
    obtain ⟨e, he, hz, hb⟩ := hab
    have he : e ∈ S.sides a.1 := he
    have hz : (a.2 : ℂ) ∈ segment ℝ e.1 e.2 := hz
    have h1 : sf Φ u a.1 a.2 - sf Φ u (S.next a.1 e) ⟨_, mem_cl' hS he hz⟩ =
      c (S.next a.1 e) - c a.1 := (psi_eq hS Φ u he hz).trans (h _)
    have h2 : b = ⟨S.next a.1 e, ⟨_, mem_cl' hS he hz⟩⟩ := pv_injective hb
    rw [h2]
    change _ = sf Φ u (S.next a.1 e) ⟨_, mem_cl' hS he hz⟩ + c (S.next a.1 e)
    linear_combination h1
  have hg : ∀ q : Pt S, g (prj q) = sf Φ u q.1 q.2 + c q.1 := fun q => rfl
  -- near a point the function is the value of `u` on short paths
  have hloc : ∀ y : X, ∃ U ∈ 𝓝 y, ∀ y' ∈ U, ∀ γ : Path y y', (∀ t, γ t ∈ U) →
      val u (.mk γ) = g (Φ.symm y') - g (Φ.symm y) := by
    intro y
    obtain ⟨U, hU1, -, hU2⟩ := exists_simple_nhds y (univ_mem : (univ : Set X) ∈ 𝓝 y)
    let O : Set (Pt S) := {q | ∃ z : closure (S.piece q.1), prj ⟨q.1, z⟩ = Φ.symm y ∧
      ∀ t, gm Φ q.1 (segPath (hC q.1).closure z q.2 t) ∈ U}
    have hO : prj ⁻¹' {Φ.symm y} ⊆ interior O := by
      rintro ⟨i, z⟩ hz
      have hz : prj ⟨i, z⟩ = Φ.symm y := hz
      rw [mem_interior_iff_mem_nhds, Sigma.nhds_mk]
      have h1 : gm Φ i z = y := (congrArg Φ hz).trans (Φ.apply_symm_apply y)
      have h2 : gm Φ i ⁻¹' U ∈ 𝓝 z :=
        (gm Φ i).continuous.continuousAt.preimage_mem_nhds (by rwa [h1])
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h2
      rw [mem_map]
      filter_upwards [Metric.ball_mem_nhds z hr] with w hw
      refine ⟨z, hz, fun t => hb ?_⟩
      have h3 := (convex_ball (z : ℂ) r).segment_subset (Metric.mem_ball_self hr)
        (show (w : ℂ) ∈ Metric.ball (z : ℂ) r from hw)
        (lineMap_mem_seg (z : ℂ) (w : ℂ) t)
      exact h3
    have h1 := eventually_fibre_subset (isClosedMap_mk hS hU) isOpen_interior hO
    have h2 : ∀ᶠ y' in 𝓝 y, prj (S := S) ⁻¹' {Φ.symm y'} ⊆ interior O :=
      Φ.symm.continuous.continuousAt.eventually h1
    refine ⟨U ∩ {y' | prj (S := S) ⁻¹' {Φ.symm y'} ⊆ interior O}, inter_mem hU1 h2,
      fun y' hy' γ hγ => ?_⟩
    obtain ⟨⟨i, w⟩, hw⟩ := mk_surjective (Φ.symm y')
    obtain ⟨z, hz, hs⟩ := interior_subset (hy'.2 (show ⟨i, w⟩ ∈ prj ⁻¹' {Φ.symm y'} from hw))
    have e1 : y = gm Φ i z := by
      rw [← Φ.apply_symm_apply y]; exact (congrArg Φ hz).symm
    have e2 : y' = gm Φ i w := by
      rw [← Φ.apply_symm_apply y']; exact (congrArg Φ hw).symm
    have h3 := Path.Homotopic.Quotient.eq.2 (hU2 y y' γ
      (((segPath (hC i).closure z w).map (gm Φ i).continuous).cast e1 e2) (fun t => (hγ t).1) hs)
    have h4 := (val_mk_congr u (((segPath (hC i).closure z w).map
      (gm Φ i).continuous).cast e1 e2) ((segPath (hC i).closure z w).map
      (gm Φ i).continuous) fun t => rfl).trans
      ((congrArg (val u) (patch_eq (gm Φ i) _).symm).trans (sf_sub Φ u i z w))
    rw [h3, ← hw, ← hz, hg, hg]
    refine h4.trans ?_
    change _ = sf Φ u i w + c i - (sf Φ u i z + c i)
    ring
  -- the value on a path is the difference at the ends
  refine MonoidHom.ext fun l => ?_
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective l.asHom
  have hl : l = .of (.mk γ) := by rw [hγ]
  have key : IsLocallyConstant fun t : I => g (Φ.symm (γ t)) - val u (.mk (γ.subpath 0 t)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    obtain ⟨U, hU1, hU2⟩ := hloc (γ t₀)
    have h1 : ∀ᶠ t in 𝓝 t₀, uIcc t₀ t ⊆ γ ⁻¹' U :=
      (tendsto_const_nhds.uIcc tendsto_id).eventually
        (eventually_smallSets_subset.2 (γ.continuous.continuousAt.preimage_mem_nhds hU1))
    filter_upwards [h1] with t ht
    have h2 := hU2 (γ t) (ht right_mem_uIcc) (γ.subpath t₀ t) fun s => by
      have h3 : γ.subpath t₀ t s ∈ range (γ.subpath t₀ t) := mem_range_self s
      rw [Path.range_subpath] at h3
      obtain ⟨r, hr, h3⟩ := h3
      rw [← h3]; exact ht hr
    rw [← Path.Homotopic.mk_subpath_trans_mk_subpath γ 0 t₀ t, val_trans, h2]
    ring
  have h1 := key.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 0) (mem_univ 1)
  simp only [Path.subpath_self, Path.subpath_zero_one] at h1
  have h2 : val u (.mk (Path.refl (γ 0))) = 0 := val_refl u _
  rw [h2, val_mk_congr u (γ.cast γ.source γ.target) γ fun t => rfl, val_loop, γ.source,
    γ.target] at h1
  have h3 : (u (.of (.mk γ))).toAdd = 0 := by linear_combination h1
  rw [hl]; exact Multiplicative.toAdd.injective h3

/-! ### The homomorphisms of the covers -/

section Covers

variable [Finite ι] {x : S.Side → ZMod p}

/-- (D) **the cyclic cover of a closed cochain**, as a map to `X` -/
noncomputable def cv (Φ : Surf S ≃ₜ X) (x : S.Side → ZMod p) :
    Surf (S.cyclicCover (ofSide x)) → X :=
  Φ ∘ covF S (ofSide x)

include hU in
omit [∀ i, ContractibleSpace (closure (S.piece i))] [PathConnectedSpace X] in
theorem isCovering_cv (hx : x ∈ closedCo p hS hP hL) :
    IsAddQuotientCoveringMap (cv Φ x) (ZMod p) :=
  (isCovering_covF hS hP hL hU hx).homeomorph_comp Φ

/-- **the values on the sides of the homomorphism of the cover `x` are `x` plus a coboundary** -/
theorem psi_mon (x₀ : X) (hx : x ∈ closedCo p hS hP hL) : ∃ c : ι → ZMod p, ∀ y : S.Side,
    psi hS Φ (mon (isCovering_cv hS hP hL hU Φ hx) x₀) y =
      x y + (c (S.next y.1 y.2.1) - c y.1) := by
  have hf := isCovering_cv hS hP hL hU Φ hx
  obtain ⟨T, hT, hT'⟩ := exists_transport hf x₀
  let P : (i : ι) → ZMod p → closure (S.piece i) → Surf (S.cyclicCover (ofSide x)) :=
    fun i k z => prj ⟨(i, k), z⟩
  have hP1 : ∀ i k z, cv Φ x (P i k z) = gm Φ i z := fun i k z => rfl
  have hP2 : ∀ i k z, P i k z = k +ᵥ P i 0 z := fun i k z =>
    congrArg prj (pv_injective (Prod.ext (Prod.ext rfl (add_zero k).symm) rfl))
  have h1 : ∀ i, ∃ k : ZMod p, k +ᵥ T (gm Φ i (ctr S i)) = P i 0 (ctr S i) := fun i =>
    hf.apply_eq_iff_mem_orbit.1 ((hP1 i 0 _).trans (hT _).symm)
  choose c hc using h1
  -- the points of the sheet `0`
  have h2 : ∀ i z, P i 0 z = (sf Φ (mon hf x₀) i z + c i) +ᵥ T (gm Φ i z) := fun i z => by
    let δ := PathConnectedSpace.somePath (ctr S i) z
    have hcont : Continuous (P i 0) := continuous_mk.comp
      (@continuous_sigmaMk _ (fun j => closure ((S.cyclicCover (ofSide x)).piece j)) _ (i, 0))
    have h3 := hT' (δ.map (gm Φ i).continuous) ⟨fun t => P i 0 (δ t), hcont.comp δ.continuous⟩ rfl
      (c i) (by change P i 0 (δ 0) = _; rw [δ.source]; exact (hc i).symm)
    change P i 0 (δ 1) = _ at h3
    rw [δ.target] at h3
    exact h3
  refine ⟨c, fun ⟨i, e, he⟩ => ?_⟩
  have h3 := h2 i ⟨e.1, mem_cl hS he (left_mem_segment ℝ _ _)⟩
  have h4 := h2 (S.next i e) ⟨_, mem_cl' hS he (left_mem_segment ℝ _ _)⟩
  have h5 : P i 0 ⟨e.1, mem_cl hS he (left_mem_segment ℝ _ _)⟩ =
      P (S.next i e) (x ⟨i, e, he⟩) ⟨_, mem_cl' hS he (left_mem_segment ℝ _ _)⟩ := by
    refine mk_eq_of_gstep ⟨e, he, left_mem_segment ℝ _ _, ?_⟩
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change _ = 0 + ofSide x i e
    rw [zero_add, ofSide_mem x he]; rfl
  have h6 : gm Φ i ⟨e.1, mem_cl hS he (left_mem_segment ℝ _ _)⟩ =
      gm Φ (S.next i e) ⟨_, mem_cl' hS he (left_mem_segment ℝ _ _)⟩ :=
    congrArg Φ (mk_eq_of_gstep ⟨e, he, left_mem_segment ℝ _ _, rfl⟩)
  rw [hP2 _ (x _), h4, ← h6, vadd_vadd, h3] at h5
  have h7 := hf.isCancelVAdd.right_cancel _ _ _ h5
  change sf Φ _ i _ - sf Φ _ (S.next i e) _ = x ⟨i, e, he⟩ + (c (S.next i e) - c i)
  linear_combination h7

variable [ChartedSpace ℂ X] (hC : ∀ i, Convex ℝ (S.piece i))

include hU hC in
/-- homomorphisms whose values on the sides differ by a coboundary are equal -/
theorem eq_of_sides (χ χ' : Hm x₀ p) (h : psi hS Φ χ - psi hS Φ χ' ∈ exactCo p hS hP hL) :
    χ = χ' := by
  obtain ⟨c, hc⟩ := h
  have h1 : χ * χ'⁻¹ = 1 := eq_one_of_sides hS Φ hC hU _ c fun y => by
    have h2 : c (S.next y.1 y.2.1) - c y.1 = psi hS Φ χ y - psi hS Φ χ' y := congrFun hc y
    rw [h2]
    simp only [psi, sf, val_mul, val_inv]
    ring
  exact mul_inv_eq_one.1 h1

include hC in
/-- **every homomorphism `π₁ → ℤ/p` is the one of a cyclic cover** -/
theorem exists_mon_eq (χ : Hm x₀ p) : ∃ (x : S.Side → ZMod p) (hx : x ∈ closedCo p hS hP hL),
    mon (isCovering_cv hS hP hL hU Φ hx) x₀ = χ := by
  have hx := psi_mem hS hP hL Φ χ
  refine ⟨_, hx, eq_of_sides hS hP hL hU Φ hC _ _ ?_⟩
  obtain ⟨c, hc⟩ := psi_mon hS hP hL hU Φ x₀ hx
  exact ⟨c, funext fun y => by rw [Pi.sub_apply, hc y, add_sub_cancel_left]; rfl⟩

include hC in
/-- **two cochains give the same homomorphism if and only if their difference is a coboundary** -/
theorem mon_eq_iff {x y : S.Side → ZMod p} (hx : x ∈ closedCo p hS hP hL)
    (hy : y ∈ closedCo p hS hP hL) : mon (isCovering_cv hS hP hL hU Φ hx) x₀ =
      mon (isCovering_cv hS hP hL hU Φ hy) x₀ ↔ x - y ∈ exactCo p hS hP hL := by
  obtain ⟨c, hc⟩ := psi_mon hS hP hL hU Φ x₀ hx
  obtain ⟨d, hd⟩ := psi_mon hS hP hL hU Φ x₀ hy
  constructor
  · intro h
    refine ⟨d - c, funext fun s => ?_⟩
    have h1 := hc s
    rw [h, hd s] at h1
    change (d (S.next s.1 s.2.1) - c (S.next s.1 s.2.1)) - (d s.1 - c s.1) = x s - y s
    linear_combination h1
  · rintro ⟨b, hb⟩
    refine eq_of_sides hS hP hL hU Φ hC _ _ ⟨b + c - d, funext fun s => ?_⟩
    have h1 : b (S.next s.1 s.2.1) - b s.1 = x s - y s := congrFun hb s
    rw [Pi.sub_apply, hc s, hd s]
    change (b (S.next s.1 s.2.1) + c (S.next s.1 s.2.1) - d (S.next s.1 s.2.1)) -
      (b s.1 + c s.1 - d s.1) = _
    linear_combination h1

include hC in
/-- the homomorphism of a cover is trivial if and only if the cochain is a coboundary -/
theorem mon_eq_one_iff {x : S.Side → ZMod p} (hx : x ∈ closedCo p hS hP hL) :
    mon (isCovering_cv hS hP hL hU Φ hx) x₀ = 1 ↔ x ∈ exactCo p hS hP hL := by
  have h0 : (0 : S.Side → ZMod p) ∈ closedCo p hS hP hL := Submodule.zero_mem _
  have h1 : mon (isCovering_cv hS hP hL hU Φ h0) x₀ = 1 := by
    refine eq_of_sides hS hP hL hU Φ hC _ _ ?_
    obtain ⟨c, hc⟩ := psi_mon hS hP hL hU Φ x₀ h0
    refine ⟨c, funext fun s => ?_⟩
    have h2 : psi hS Φ (1 : Hm x₀ p) s = 0 := by
      have h3 : ∀ i z, sf Φ (1 : Hm x₀ p) i z = 0 := fun i z => rfl
      simp only [psi, h3, sub_self]
    rw [Pi.sub_apply, h2, hc s, sub_zero]
    exact (zero_add _).symm
  rw [← h1, mon_eq_iff hS hP hL hU Φ hC hx h0, sub_zero]

include hS hP hL hU hC Φ in
/-- **`H¹(Z; 𝔽_p) ≅ 𝔽_p^{2h}`** (tex 6134): there are `p^{2h}` homomorphisms `π₁ → ℤ/p` -/
theorem card_Hm [Nonempty ι] {h : ℕ} (hg : S.HasGenus h) : Nat.card (Hm x₀ p) = p ^ (2 * h) := by
  classical
  let Z := closedCo p hS hP hL
  let B := exactCo p hS hP hL
  have hBZ : B ≤ Z := (cells hS hP hL).exact_le_closed (ZMod p)
  let B' : Submodule (ZMod p) Z := B.comap Z.subtype
  let F : Z → Hm x₀ p := fun x => mon (isCovering_cv hS hP hL hU Φ x.2) x₀
  have hF : ∀ x y : Z, F x = F y ↔ x - y ∈ B' := fun x y => mon_eq_iff hS hP hL hU Φ hC x.2 y.2
  let G : Z ⧸ B' → Hm x₀ p := fun q => Submodule.Quotient.mk_surjective B' q |>.choose |> F
  have hG : Bijective G := by
    refine ⟨fun a b hab => ?_, fun χ => ?_⟩
    · have h1 := (Submodule.Quotient.eq B').2 ((hF _ _).1 hab)
      rwa [(Submodule.Quotient.mk_surjective B' a).choose_spec,
        (Submodule.Quotient.mk_surjective B' b).choose_spec] at h1
    · obtain ⟨x, hx, rfl⟩ := exists_mon_eq hS hP hL hU Φ hC χ
      refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, (hF _ ⟨x, hx⟩).2 ?_⟩
      exact (Submodule.Quotient.eq B').1 (Submodule.Quotient.mk_surjective B' _).choose_spec
  rw [← Nat.card_congr (Equiv.ofBijective G hG), natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_zmod]
  congr 1
  have h1 := Submodule.finrank_quotient_add_finrank B'
  have h2 : finrank (ZMod p) B' = finrank (ZMod p) B :=
    (Submodule.comapSubtypeEquivOfLe hBZ).finrank_eq
  have h3 : finrank (ZMod p) Z = finrank (ZMod p) B + 2 * h := by
    have : Nonempty S.Side := let ⟨i⟩ := ‹Nonempty ι›; let ⟨e, he⟩ := (hP i).1; ⟨⟨i, e, he⟩⟩
    have := Fintype.ofFinite ι
    have : Finite S.Vertex := Finite.of_surjective _ (cells hS hP hL).start_surj
    have := Fintype.ofFinite S.Vertex
    have h5 := (cells hS hP hL).finrank_closed (ZMod p) (h := h) (by
      have h2 := hg
      unfold HasGenus at h2
      rw [← Nat.card_coe_set_eq] at h2
      simpa only [Nat.card_eq_fintype_card] using h2)
    exact h5
  omega

end Covers

end

end Sat22
end RationalBilliards
