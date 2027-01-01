/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.DoubleZeroSurfaces
import RationalBilliards.Sec15_LShape.BirthOfCylinders

/-!
# The surfaces of Theorem 1.9 (ii) cover one surface

Paper v14, Theorem 15.11, last sentence (tex 6060–6062): "All these surfaces can be obtained from
the unfolding of the single table `Q` by forgetting the regular marked points, taking an unbranched
cover and rescaling."

* `IsUnbranchedCover Z Y d f`: `f : Z → Y` is a covering map of degree `d` of marked translation
  surfaces of area one that takes the marked points, and no other points, to marked points, and
  multiplies lengths by `√d` (it pulls the form of `Y` back to `√d` times the form of `Z`);
* `covF`: the cyclic cover of degree `p` of a polygonal surface as a map of the glued surfaces; the
  group `ℤ/p` acts freely with the surface below as quotient, also at the vertices
  (`mem_cornerClass_cover`), so the map is a covering map;
* **`noPrescribedRate_cover`**: Theorem 15.11 with its last sentence.  The single surface is `lX`,
  "the underlying surface of genus two" of `X_Q`, marked at its zero only (tex 5656–5663).  That
  `lX` is `X_Q` without its regular marked points is `Sat19.forgetsRegular_lshape`
  (`Sec01_Theorems/ForgettingRegularMarks.lean`).

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Topology Function Asymptotics
open scoped Manifold ENNReal Real

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat18Cnt Sat18 PolySystem Sat19

/-! ### The cyclic cover as a map -/

section Step

variable {ι : Type} {S : PolySystem ι} {p : ℕ} (χ : ι → ℂ × ℂ → ZMod p)

/-- (D) the piece below -/
def below (q : Pt (S.cyclicCover χ)) : Pt S := ⟨q.1.1, q.2⟩

/-- (D) the point `z` of the sheet `k` -/
def above (q : Pt S) (k : ZMod p) : Pt (S.cyclicCover χ) := ⟨(q.1, k), q.2⟩

variable {χ}

lemma below_above (q : Pt S) (k : ZMod p) : below χ (above χ q k) = q := rfl

lemma gstep_below {a b : (ι × ZMod p) × ℂ} (h : GStep (S.cyclicCover χ) a b) :
    GStep S (a.1.1, a.2) (b.1.1, b.2) := by
  obtain ⟨e, he, hz, rfl⟩ := h
  exact ⟨e, he, hz, rfl⟩

lemma gstep_above {a b : ι × ℂ} (h : GStep S a b) :
    ∃ c : ZMod p, ∀ k, GStep (S.cyclicCover χ) ((a.1, k), a.2) ((b.1, k + c), b.2) := by
  obtain ⟨e, he, hz, rfl⟩ := h
  exact ⟨χ a.1 e, fun k => ⟨e, he, hz, rfl⟩⟩

variable (S χ) in
/-- (D) **the covering map** `Z_χ → Z` -/
def covF : Surf (S.cyclicCover χ) → Surf S :=
  Quot.lift (fun q => prj (below χ q)) fun _ _ h => mk_eq_of_gstep (gstep_below h)

lemma covF_prj (q : Pt (S.cyclicCover χ)) : covF S χ (prj q) = prj (below χ q) := rfl

lemma continuous_below : Continuous (below χ : Pt (S.cyclicCover χ) → Pt S) :=
  continuous_sigma fun i => continuous_sigmaMk (σ := fun i => closure (S.piece i)) (i := i.1)

lemma continuous_covF : Continuous (covF S χ) :=
  continuous_quot_lift _ (continuous_mk.comp continuous_below)

lemma surjective_covF : Surjective (covF S χ) := fun x => by
  obtain ⟨q, rfl⟩ := mk_surjective x
  exact ⟨prj (above χ q 0), rfl⟩

/-- the deck group -/
instance : AddAction (ZMod p) (Surf (S.cyclicCover χ)) where
  vadd l := Quot.map (fun q => above χ (below χ q) (l + q.1.2)) fun a b h => by
    obtain ⟨e, he, hz, h⟩ := h
    refine ⟨e, he, hz, ?_⟩
    have h1 : b.1.1 = S.next a.1.1 e := congrArg (fun v => v.1.1) h
    have h2 : b.1.2 = a.1.2 + χ a.1.1 e := congrArg (fun v => v.1.2) h
    have h3 : (b.2 : ℂ) = a.2 + S.shift a.1.1 e := congrArg Prod.snd h
    refine Prod.ext (Prod.ext h1 ?_) h3
    change l + b.1.2 = l + a.1.2 + χ a.1.1 e
    rw [h2, add_assoc]
  zero_vadd x := by
    obtain ⟨q, rfl⟩ := mk_surjective x
    refine congrArg prj (pv_injective ?_)
    exact Prod.ext (Prod.ext rfl (zero_add _)) rfl
  add_vadd l l' x := by
    obtain ⟨q, rfl⟩ := mk_surjective x
    refine congrArg prj (pv_injective ?_)
    exact Prod.ext (Prod.ext rfl (add_assoc _ _ _)) rfl

lemma vadd_prj (l : ZMod p) (q : Pt (S.cyclicCover χ)) :
    l +ᵥ (prj q : Surf (S.cyclicCover χ)) = prj (above χ (below χ q) (l + q.1.2)) := rfl

lemma covF_vadd (l : ZMod p) (x : Surf (S.cyclicCover χ)) : covF S χ (l +ᵥ x) = covF S χ x := by
  obtain ⟨q, rfl⟩ := mk_surjective x
  rfl

instance : ContinuousConstVAdd (ZMod p) (Surf (S.cyclicCover χ)) := ⟨fun l => by
  refine isQuotientMap_mk.continuous_iff.2 ?_
  refine continuous_mk.comp (continuous_sigma fun i => ?_)
  exact continuous_sigmaMk (σ := fun i : ι × ZMod p => closure ((S.cyclicCover χ).piece i))
    (i := (i.1, l + i.2))⟩

/-- points glued below have glued lifts -/
lemma lift_glue {a b : Pt S} (h : prj a = prj b) : ∃ c : ZMod p, ∀ k,
    (prj (above χ a k) : Surf (S.cyclicCover χ)) = prj (above χ b (k + c)) := by
  have h1 := Quot.eqvGen_exact h
  clear h
  induction h1 with
  | rel a b h =>
    obtain ⟨c, hc⟩ := gstep_above (χ := χ) h
    exact ⟨c, fun k => mk_eq_of_gstep (hc k)⟩
  | refl a => exact ⟨0, fun k => by rw [add_zero]⟩
  | symm a b _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨-c, fun k => by rw [hc, neg_add_cancel_right]⟩
  | trans a b d _ _ ih ih' =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := ih'
    exact ⟨c + c', fun k => by rw [hc, hc', add_assoc]⟩

/-- **the fibres are the orbits of the deck group** -/
theorem covF_eq_iff {x y : Surf (S.cyclicCover χ)} :
    covF S χ x = covF S χ y ↔ x ∈ AddAction.orbit (ZMod p) y := by
  constructor
  · obtain ⟨a, rfl⟩ := mk_surjective x
    obtain ⟨b, rfl⟩ := mk_surjective y
    intro h
    obtain ⟨c, hc⟩ := lift_glue (χ := χ) h.symm
    refine ⟨a.1.2 - b.1.2 - c, ?_⟩
    change (prj (above χ (below χ b) (a.1.2 - b.1.2 - c + b.1.2)) : Surf _) = _
    rw [hc]
    refine congrArg prj (pv_injective (Prod.ext (Prod.ext rfl ?_) rfl))
    change a.1.2 - b.1.2 - c + b.1.2 + c = a.1.2
    ring
  · rintro ⟨l, rfl⟩
    exact covF_vadd l y

end Step

section Free

variable {ι : Type} [Finite ι] {S : PolySystem ι} {p : ℕ} [Fact p.Prime]
  (hS : S.IsTranslationSurface) (hP : S.IsPolygonal) (hL : S.IsLinked) (hU : S.SimpleCorners)
  {x : S.Side → ZMod p} (hx : x ∈ closedCo p hS hP hL)

include hU hx in
/-- **the deck group acts freely, also at the vertices** -/
theorem vadd_free {l : ZMod p} {y : Surf (S.cyclicCover (ofSide x))} (h : l +ᵥ y = y) : l = 0 := by
  have hS' := isTranslationSurface_cyclicCover S (ofSide x) hS (isCochain_ofSide hS hP hL hx)
  have hU' : (S.cyclicCover (ofSide x)).SimpleCorners := fun i => hU i.1
  obtain ⟨q, rfl⟩ := mk_surjective y
  by_cases hq : q.2.1 ∈ (S.cyclicCover (ofSide x)).piece q.1
  · have h1 := eq_of_mk_eq hS' hU' hq h.symm
    have h2 : q.1.2 = l + q.1.2 := congrArg (fun r : Pt (S.cyclicCover (ofSide x)) => r.1.2) h1
    simpa using h2.symm
  have hfr : q.2.1 ∈ frontier (S.piece q.1.1) := by
    rw [(hS.wellFormed.isOpen _).frontier_eq]; exact ⟨q.2.2, hq⟩
  let a : Fr (S.cyclicCover (ofSide x)) := ⟨pv q, hfr⟩
  let b : Fr (S.cyclicCover (ofSide x)) := ⟨((q.1.1, l + q.1.2), q.2.1), hfr⟩
  by_cases ha : a ∈ Vert (S.cyclicCover (ofSide x))
  · obtain ⟨T, hT⟩ := exists_corner_potential hS hP hL hU hx
    have h1 : b.1 ∈ (S.cyclicCover (ofSide x)).cornerClass a.1 := by
      rw [cornerClass_eq_fibre hS' hU' ha]; exact ⟨b, h, rfl⟩
    have h2 := ((mem_cornerClass_cover hT a.1 b.1).1 h1).2
    have h3 : l + q.1.2 = q.1.2 := sub_left_injective h2
    simpa using h3
  · by_contra hl
    have hne : ofFr a ≠ ofFr b := fun h1 => hl (by
      have h2 : q.1.2 = l + q.1.2 := congrArg (fun r : Pt (S.cyclicCover (ofSide x)) => r.1.2) h1
      simpa using h2.symm)
    obtain ⟨e, he, hz, h1⟩ := gstep_of_mk_eq hS' hU' ha (q := ofFr b) h.symm hne
    have h2 : q.1.1 = S.next q.1.1 e := congrArg (fun v => v.1.1) h1
    have h3 : (q.2.1 : ℂ) = q.2.1 + S.shift q.1.1 e := congrArg Prod.snd h1
    have h4 : S.shift q.1.1 e = 0 := by simpa using h3.symm
    have h5 : S.glue q.1.1 e = (e.2, e.1) := by simp [PolySystem.glue, h4]
    have h6 : (e.2, e.1) ∈ S.sides q.1.1 := by
      have h7 : S.glue q.1.1 e ∈ S.sides (S.next q.1.1 e) := hS.glued_mem q.1.1 e he
      rwa [← h2, h5] at h7
    have h7 : q.2.1 ∈ openSegment ℝ e.1 e.2 := by
      refine mem_openSegment_of_ne_left_right (fun h8 => ha ⟨e, he, h8.symm⟩)
        (fun h8 => ha ⟨_, h6, h8.symm⟩) hz
    refine disjoint_left.1 (hS.wellFormed.sides_disjoint q.1.1 e he _ h6 fun h8 =>
      hS.wellFormed.side_ne q.1.1 e he (congrArg Prod.fst h8)) h7 ?_
    rw [segment_symm]; exact hz

include hU hx in
/-- **the cyclic cover is a covering map of degree `p`**, with the deck group `ℤ/p` -/
theorem isCovering_covF : IsAddQuotientCoveringMap (covF S (ofSide x)) (ZMod p) := by
  have hS' := isTranslationSurface_cyclicCover S (ofSide x) hS (isCochain_ofSide hS hP hL hx)
  have hU' : (S.cyclicCover (ofSide x)).SimpleCorners := fun i => hU i.1
  have := t2Space_surf hS hU
  have := t2Space_surf hS' hU'
  have := compactSpace_surf hS'
  have : IsCancelVAdd (ZMod p) (Surf (S.cyclicCover (ofSide x))) :=
    isCancelVAdd_iff_eq_zero_of_vadd_eq.2 fun _ _ h => vadd_free hS hP hL hU hx h
  have hq : IsQuotientMap (covF S (ofSide x)) :=
    continuous_covF.isClosedMap.isQuotientMap continuous_covF surjective_covF
  exact hq.isAddQuotientCoveringMap_of_properlyDiscontinuousVAdd covF_eq_iff

end Free

/-! ### Covers of polygonal surfaces -/

/-- (D) **an unbranched cover of polygonal surfaces**: a local homeomorphism of the glued surfaces
with `d` points over every point, that takes corners and no other points to corners, and preserves
the developing maps -/
structure PolyCover {ι ι₀ : Type} {S : PolySystem ι} {S₀ : PolySystem ι₀} (H : GeoSys S)
    (H₀ : GeoSys S₀) (d : ℕ) (F : H.Space → H₀.Space) : Prop where
  loc : IsLocalHomeomorph F
  card : ∀ y, Nat.card (F ⁻¹' {y}) = d
  corners : ∀ y, F y ∈ H₀.corners ↔ y ∈ H.corners
  dev : ∀ y, ∀ᶠ w in 𝓝 y, H₀.atl.dev (F y) (F w) = H.atl.dev y w

section Poly

variable {ι ι₀ ι₁ : Type} {S : PolySystem ι} {S₀ : PolySystem ι₀} {S₁ : PolySystem ι₁}
  {H : GeoSys S} {H₀ : GeoSys S₀} {H₁ : GeoSys S₁}

lemma PolyCover.refl (H : GeoSys S) : PolyCover H H 1 id where
  loc := (Homeomorph.refl H.Space).isLocalHomeomorph
  card y := by rw [preimage_id]; simp
  corners _ := Iff.rfl
  dev _ := Eventually.of_forall fun _ => rfl

lemma PolyCover.comp {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) {F : H.Space → H₀.Space}
    {F' : H₁.Space → H.Space} (h : PolyCover H H₀ d F) (h' : PolyCover H₁ H e F') :
    PolyCover H₁ H₀ (e * d) (F ∘ F') where
  loc := h.loc.comp h'.loc
  card y := by
    have hf : Finite (F ⁻¹' {y}) := Nat.finite_of_card_ne_zero (by rw [h.card]; exact hd)
    let _ := Fintype.ofFinite (F ⁻¹' {y})
    have hf' : ∀ z, Finite (F' ⁻¹' {z}) := fun z =>
      Nat.finite_of_card_ne_zero (by rw [h'.card]; exact he)
    let E : (F ∘ F') ⁻¹' {y} ≃ Σ z : F ⁻¹' {y}, F' ⁻¹' {(z : H.Space)} :=
      { toFun := fun w => ⟨⟨F' w, w.2⟩, ⟨w, rfl⟩⟩
        invFun := fun w => ⟨w.2, by
          have h1 : F' w.2 = w.1 := w.2.2
          have h2 : F w.1 = y := w.1.2
          rw [mem_preimage, comp_apply, h1, h2]; rfl⟩
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨z, h1⟩, ⟨w, hw⟩⟩
          have hw' : F' w = z := hw
          subst hw'
          rfl }
    rw [Nat.card_congr E, Nat.card_sigma, Finset.sum_congr rfl fun z _ => h'.card _,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, h.card, smul_eq_mul,
      mul_comm]
  corners y := (h.corners _).trans (h'.corners y)
  dev y := by
    filter_upwards [h'.dev y, (h'.loc.continuous.tendsto y).eventually (h.dev (F' y))] with w h1 h2
    exact h2.trans h1

/-- the cyclic covers are unbranched covers -/
theorem polyCover_covF [Finite ι] {p : ℕ} [Fact p.Prime] (hS : S.IsTranslationSurface)
    (hP : S.IsPolygonal) (hL : S.IsLinked) {x : S.Side → ZMod p} (hx : x ∈ closedCo p hS hP hL)
    (H : GeoSys S) (H' : GeoSys (S.cyclicCover (ofSide x))) :
    PolyCover H' H p (covF S (ofSide x)) where
  loc := (isCovering_covF hS hP hL H.simple hx).isLocalHomeomorph
  card y := by
    obtain ⟨w, hw⟩ := surjective_covF (S := S) (χ := ofSide x) y
    exact (Nat.card_congr ((isCovering_covF hS hP hL H.simple hx).fiberEquivAddGroup
      ⟨w, hw⟩)).trans (Nat.card_zmod p)
  corners y := by
    constructor
    · rintro ⟨a, ⟨e, he, ha⟩, h⟩
      let a' : Fr (S.cyclicCover (ofSide x)) := ⟨((a.1.1, 0), a.1.2), a.2⟩
      have h1 : covF S (ofSide x) y = covF S (ofSide x) (prj (ofFr a')) := h.symm
      obtain ⟨l, rfl⟩ := covF_eq_iff.1 h1
      exact ⟨⟨((a.1.1, l + 0), a.1.2), a.2⟩, ⟨e, he, ha⟩, rfl⟩
    · rintro ⟨a, ⟨e, he, ha⟩, rfl⟩
      exact ⟨⟨(a.1.1.1, a.1.2), a.2⟩, ⟨e, he, ha⟩, rfl⟩
  dev y := by
    have h := H.isConeChart (covF S (ofSide x) y)
    have h' := H'.isConeChart y
    have hc : ContinuousAt (H'.atl.dev y) y :=
      ((H'.cht y).continuousAt h'.mem).pow _
    have h0 : H'.atl.dev y y = 0 := by
      have h2 : H'.cht y y = 0 := h'.centre
      exact (congrArg (· ^ H'.order y) h2).trans (zero_pow h'.ne)
    have h1 : ∀ᶠ w in 𝓝 y, ‖H'.atl.dev y w‖ < H.rad (covF S (ofSide x) y) := by
      have := hc.norm.tendsto
      rw [h0, norm_zero] at this
      exact this.eventually (gt_mem_nhds h.pos)
    filter_upwards [(H'.cht y).open_source.mem_nhds h'.mem, h1] with w hw hw1
    obtain ⟨r, rfl⟩ := mk_surjective w
    obtain ⟨q, hq, hqr, hn⟩ := (h'.mem_iff r).1 hw
    have h2 : H'.atl.dev y (prj r) = r.2.1 - q.2.1 := h'.pow r q hq hqr hn
    rw [h2] at hw1 ⊢
    refine h.pow (below (ofSide x) r) (below (ofSide x) q) ?_ (congrArg Prod.fst hqr) hw1
    rw [← hq]; rfl

end Poly

/-- **a cyclic cover with a prescribed failure of convergence** (tex 6233–6240;
`PolySystem.IsDZ.exists_cover` with the covering map) -/
theorem exists_step {ι : Type} [Finite ι] {S : PolySystem ι} {h : ℕ} (hh : 1 ≤ h)
    (hS : S.IsDZ (h + 1)) (H : GeoSys S) {ρ : ℝ → ℝ} (hρ : ∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1)
    (hn : ¬ ConvergesAtRate S.rate (majorant ρ)) (p : ℕ) [Fact p.Prime] :
    ∃ (S' : PolySystem (ι × ZMod p)) (H' : GeoSys S') (F : H'.Space → H.Space),
      S'.IsDZ (p * h + 1) ∧ S'.area = p * S.area ∧ ¬ ConvergesAtRate S'.rate (majorant ρ) ∧
      PolyCover H' H p F := by
  have := H.nonempty
  by_contra hcon
  push Not at hcon
  refine hn (lemma_15_14_rate (p := p) hS.surf hS.polygonal hS.linked hS.convex (by omega)
    hS.genus hρ fun j => ?_)
  by_contra hj
  have h1 := hS.cover j.2.1 j.2.2
  have H' : GeoSys (S.cyclicCover (ofSide j.1)) := h1.geoSys
  exact hcon _ H' (covF S (ofSide j.1)) h1 (area_cover _) hj
    (polyCover_covF hS.surf hS.polygonal hS.linked j.2.1 H H')

/-- **the tower of covers over one surface** (tex 6232–6240), by the prime factors of `n` -/
theorem exists_tower {ι₀ : Type} [Finite ι₀] {S₀ : PolySystem ι₀} (h₀ : S₀.IsDZ 2) (H₀ : GeoSys S₀)
    {ρ : ℝ → ℝ} (hρ : ∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1)
    (hn₀ : ¬ ConvergesAtRate S₀.rate (majorant ρ)) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ι : Type) (_ : Finite ι) (S : PolySystem ι) (H : GeoSys S) (F : H.Space → H₀.Space),
      S.IsDZ (n + 1) ∧ S.area = n * S₀.area ∧ ¬ ConvergesAtRate S.rate (majorant ρ) ∧
      PolyCover H H₀ n F := by
  induction n using induction_on_primes with
  | zero => omega
  | one => exact ⟨ι₀, inferInstance, S₀, H₀, id, h₀, by simp, hn₀, .refl H₀⟩
  | prime_mul p a hp ih =>
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    obtain ⟨ι, _, S, H, F, h1, h2, h3, h4⟩ := ih ha
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨S', H', F', h5, h6, h7, h8⟩ := exists_step ha h1 H hρ h3 p
    exact ⟨ι × ZMod p, inferInstance, S', H', F ∘ F', h5, by rw [h6, h2]; push_cast; ring, h7,
      h4.comp (by omega) hp.ne_zero h8⟩

/-! ### Marked translation surfaces -/

/-- (D) **`f : Z → Y` is an unbranched cover of degree `d`, followed by the change of the lengths
that makes the area one** (tex 6060–6062): a covering map with `d` points over each point, the
marked points of `Z` are the points over the marked points of `Y`, and off the marked points `f` is
differentiable and pulls the form of `Y` back to `√d` times the form of `Z`.  (Then the zeros of `Z`
have the orders of the zeros below them: `f` is a local homeomorphism also there.) -/
structure IsUnbranchedCover (Z Y : MarkedSurface) (d : ℕ) (f : Z.T₀ → Y.T₀) : Prop where
  covering : IsCoveringMap f
  degree : ∀ y, Nat.card (f ⁻¹' {y}) = d
  marked : f ⁻¹' range Y.q₀ = range Z.q₀
  mdifferentiableAt : ∀ x, x ∉ range Z.q₀ → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  form : ∀ x, x ∉ range Z.q₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
    Y.β.complexCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = √d * Z.β.complexCovector x v

section Form

variable {ι ι₀ : Type} {S : PolySystem ι} {S₀ : PolySystem ι₀} {H : GeoSys S} {H₀ : GeoSys S₀}
  {d : ℕ} {F : H.Space → H₀.Space} {m m₀ : ℕ} {p : Fin m → H.Space} {p₀ : Fin m₀ → H₀.Space}
  {κ : Fin m → ℕ} {κ₀ : Fin m₀ → ℕ}

/-- off the corners an unbranched cover is differentiable -/
lemma PolyCover.mdiff (h : PolyCover H H₀ d F) (hinj : Injective p)
    (hκ : ∀ i, H.order (p i) = κ i + 1) (hreg : ∀ x, x ∉ range p → H.order x = 1) {x : H.Space}
    (h1 : H₀.order (F x) = 1) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x := by
  obtain ⟨L, hL, -⟩ := H.isPrimAt_dev hinj hκ hreg x
  have hm : F x ∈ (H₀.cht (F x)).source := H₀.atl.mem (F x)
  have h0 : H.atl.dev x x = H₀.cht (F x) (F x) := by
    have := (h.dev x).self_of_nhds
    rw [← this]
    change H₀.cht (F x) (F x) ^ H₀.order (F x) = _
    rw [h1, pow_one]
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H₀.cht (F x)).symm (H.atl.dev x x) := by
    rw [h0]
    exact mdifferentiableAt_atlas_symm (mem_range_self (F x)) ((H₀.cht (F x)).map_source hm)
  refine (h2.comp x hL.mdifferentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [h.dev x, h.loc.continuous.continuousAt.preimage_mem_nhds
    ((H₀.cht (F x)).open_source.mem_nhds hm)] with w hw hw'
  rw [comp_apply, ← hw]
  change F w = (H₀.cht (F x)).symm (H₀.cht (F x) (F w) ^ H₀.order (F x))
  rw [h1, pow_one]
  exact ((H₀.cht (F x)).left_inv hw').symm

/-- the form of the cover is the pull back of the form below -/
lemma PolyCover.form (h : PolyCover H H₀ d F) (hinj : Injective p)
    (hκ : ∀ i, H.order (p i) = κ i + 1) (hreg : ∀ x, x ∉ range p → H.order x = 1)
    (hinj₀ : Injective p₀) (hκ₀ : ∀ i, H₀.order (p₀ i) = κ₀ i + 1)
    (hreg₀ : ∀ x, x ∉ range p₀ → H₀.order x = 1) {x : H.Space} (h1 : H₀.order (F x) = 1)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (H₀.translationStructure hinj₀ hκ₀ hreg₀).complexCovector (F x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x v) =
        (H.translationStructure hinj hκ hreg).complexCovector x v := by
  obtain ⟨L, hL, hLv⟩ := H.isPrimAt_dev hinj hκ hreg x
  obtain ⟨L₀, hL₀, hLv₀⟩ := H₀.isPrimAt_dev hinj₀ hκ₀ hreg₀ (F x)
  have h2 := hL₀.comp x (h.mdiff hinj hκ hreg h1).hasMFDerivAt
  have h3 := hL.congr_of_eventuallyEq (h.dev x)
  have h4 := hasMFDerivAt_unique h2 h3
  rw [← hLv, ← hLv₀]
  exact congrArg (fun M : ℂ →L[ℝ] ℂ => M v) h4

end Form

/-- **the surface of area one of a cover of the L-shaped surface** -/
theorem exists_marked_cover (D : PolySystem.Dims) (hD : LSurf.ar D = 1) {ι : Type} [Finite ι]
    {S : PolySystem ι} {g : ℕ} (hg : 2 ≤ g) (hS : S.IsDZ g) (H : GeoSys S)
    {F : H.Space → D.geoSys.Space} (hA : S.area = ((g - 1 : ℕ) : ℝ))
    (h : PolyCover H D.geoSys (g - 1) F) :
    ∃ (Z : MarkedSurface) (f : Z.T₀ → (LSurf.lSurf D).T₀),
      IsUnbranchedCover Z (LSurf.lSurf D) (g - 1) f ∧ Z.m = g - 1 ∧ (∀ i, Z.κ i = 2) ∧
      ∀ L, Z.N L = (S.scale (√S.area)⁻¹).count L := by
  have hA0 : 0 < S.area := by rw [hA]; exact_mod_cast (by omega : 0 < g - 1)
  have hr : 0 < (√S.area)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hA0)
  obtain ⟨p₀, h1, h2⟩ := H.exists_marking hS.zeros
  obtain ⟨h3, h4⟩ := order_marking hS H h2 (κ := fun _ => 2) fun _ => rfl
  obtain ⟨β, hβ, hβA⟩ := exists_scaled (H.translationStructure h1 h3 h4) hr
  have hor : ∀ x, x ∉ range p₀ → D.geoSys.order (F x) = 1 := fun x hx => by
    refine D.zero_order.2 _ fun hx' => hx ?_
    rw [D.zero_spec.2] at hx'
    rw [h2]
    exact (h.corners x).1 hx'
  let Z : MarkedSurface := ⟨H.Space, g - 1, fun _ => 2, p₀, β, h1, by omega, by
    rw [hβA, H.flatArea_eq h1 h3 h4, ← ENNReal.ofReal_mul (sq_nonneg _), inv_pow,
      Real.sq_sqrt hA0.le, inv_mul_cancel₀ hA0.ne', ENNReal.ofReal_one]⟩
  refine ⟨Z, F, ⟨?_, h.card, ?_, fun x hx => h.mdiff h1 h3 h4 (hor x hx), fun x hx v => ?_⟩, rfl,
    fun _ => rfl, fun L => ?_⟩
  · have h5 : IsCoveringMapOn F univ :=
      h.loc.continuous.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
        (fun y _ => Nat.finite_of_card_ne_zero (by
          have := h.card y
          change Nat.card (F ⁻¹' {y}) ≠ 0
          omega))
        fun y _ => h.loc.isLocalHomeomorphOn y (mem_univ y)
    exact isCoveringMap_iff_isCoveringMapOn_univ.2 h5
  · change F ⁻¹' range D.zero = range p₀
    rw [D.zero_spec.2, h2]
    ext x; exact h.corners x
  · have h5 := h.form h1 h3 h4 D.zero_spec.1 D.zero_order.1 D.zero_order.2 (hor x hx) v
    have h6 : ∀ (y : D.Sf) (w : TangentSpace 𝓘(ℝ, ℂ) y),
        (LSurf.norm D).complexCovector y w = D.trans.complexCovector y w := fun y w => by
      have h7 := (exists_scaled D.trans
        (inv_pos.2 (Real.sqrt_pos.2 (LSurf.ar_pos D)))).choose_spec.1 y w
      refine h7.trans ?_
      rw [hD, Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul]
    refine (h6 (F x) _).trans (h5.trans ?_)
    change _ = (√((g - 1 : ℕ) : ℝ) : ℂ) * β.complexCovector x v
    rw [hβ, hA, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀, Complex.ofReal_one, one_mul]
    rw [← hA]; exact (Real.sqrt_pos.2 hA0).ne'
  · have h5 := cylCount_scaled hr (geoEquiv_scaled hr hβ) (L / (√S.area)⁻¹)
    rw [mul_div_cancel₀ _ hr.ne', cylCount_of_marks hS.marked h1 h3 h4 h2] at h5
    rw [count_scale hr hS.surf]
    exact h5.symm

/-- **Theorem 15.11 with its last sentence** (tex 6052–6063).  For `ρ : [1, ∞) → (0, 1]` with
`ρ → 0` there is a table `Q = Q(a, b)` such that `N_Q(R)/R²` does not converge at the rate `ρ`, and
for each `g ≥ 2` there is a surface `Z` of area one and genus `g`, with `g - 1` double zeros and no
other marked points, with the same property, *which is an unbranched cover of degree `g - 1`,
rescaled, of the single surface `lX`*: the surface of genus two under `X_Q`, area one, marked at its
zero only (tex 5656–5663). -/
theorem noPrescribedRate_cover
    (HT : ∀ ρ : ℝ → ℝ, (∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) → Tendsto ρ atTop (𝓝 0) →
      ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ ∀ c : ℝ,
        ¬ IsBoundedUnder (· ≤ ·) atTop
          (fun R => |((Table.LShape a b).N R : ℝ) / R ^ 2 - c| / ρ R)) {ρ : ℝ → ℝ}
    (hρ : ∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1),
      (∀ c : ℝ, ¬ IsBoundedUnder (· ≤ ·) atTop
        (fun R => |((Table.LShape a b).N R : ℝ) / R ^ 2 - c| / ρ R)) ∧
      ∀ g : ℕ, 2 ≤ g → ∃ (Z : MarkedSurface) (f : Z.T₀ → (lX ha ha1 hb hb1).T₀),
        IsUnbranchedCover Z (lX ha ha1 hb hb1) (g - 1) f ∧
        IsAdmissibleAbelianStratum g Z.κ ∧ Z.m = g - 1 ∧ (∀ i, Z.κ i = 2) ∧ (∀ L, Z.N L < ⊤) ∧
        ∀ c : ℝ, ¬ IsBoundedUnder (· ≤ ·) atTop
          (fun L => |((Z.N L).toNat : ℝ) / L ^ 2 - c| / ρ L) := by
  have hr : ∀ R, 1 ≤ R → 0 < majorant ρ R ∧ majorant ρ R ≤ 1 := fun R hR =>
    ⟨majorant_pos hρ R hR, majorant_le_one hρ R (by linarith)⟩
  obtain ⟨a, b, ha, ha1, hb, hb1, hbad⟩ := HT (majorant ρ) hr (majorant_tendsto_zero hρ hρ0)
  -- a rate for `ρ` is a rate for its majorant
  have key : ∀ Φ : ℝ → ℝ, ∀ c : ℝ,
      IsBoundedUnder (· ≤ ·) atTop (fun R => |Φ R - c| / ρ R) →
        (fun R => Φ R - c) =O[atTop] majorant ρ := fun Φ c hc => by
    obtain ⟨M, hM⟩ := hc
    rw [eventually_map] at hM
    refine IsBigO.of_bound M ?_
    filter_upwards [hM, eventually_ge_atTop 1] with L hL hL1
    have h8 := (hρ L hL1).1
    have h9 : ρ L ≤ majorant ρ L := le_majorant_self hρ L hL1
    rw [div_le_iff₀ h8] at hL
    have hM0 : 0 ≤ M := by
      by_contra h
      have := abs_nonneg (Φ L - c)
      nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (h8.trans_le h9)]
    exact hL.trans (mul_le_mul_of_nonneg_left h9 hM0)
  have key' : ∀ Φ : ℝ → ℝ, ∀ c : ℝ, (fun R => Φ R - c) =O[atTop] majorant ρ →
      IsBoundedUnder (· ≤ ·) atTop (fun R => |Φ R - c| / majorant ρ R) := fun Φ c hc => by
    obtain ⟨K, hK⟩ := hc.bound
    refine ⟨K, ?_⟩
    rw [eventually_map]
    filter_upwards [hK, eventually_ge_atTop (1 : ℝ)] with R hR hR1
    have h7 := majorant_pos hρ R hR1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h7] at hR
    rwa [div_le_iff₀ h7]
  -- the surface of genus two
  have hn : ¬ ConvergesAtRate (lDims ha ha1 hb hb1).surf.rate (majorant ρ) := by
    rintro ⟨c, hc⟩
    refine hbad (c / 8) (key' _ _ ?_)
    have h4 : (fun R : ℝ => (R ^ 2)⁻¹) =O[atTop] majorant ρ := by
      refine IsBigO.of_bound (ρ 1)⁻¹ ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have h5 := majorant_ge_inv hρ R hR
      have h6 := (hρ 1 le_rfl).1
      have hR0 : 0 < R := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
        abs_of_pos (majorant_pos hρ R hR)]
      calc (R ^ 2)⁻¹ ≤ R⁻¹ := by
            apply inv_anti₀ hR0; nlinarith
        _ = (ρ 1)⁻¹ * (ρ 1 / R) := by field_simp
        _ ≤ (ρ 1)⁻¹ * majorant ρ R := by gcongr
    have h5 := IsBigO.majorant_comp_div hρ two_pos hc
    obtain ⟨K, hK⟩ := lShapeHalfCount a b ha ha1 hb hb1
    have h3 : (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2 -
        1 / 8 * (lDims ha ha1 hb hb1).surf.rate (R / 2)) =O[atTop] fun R : ℝ => (R ^ 2)⁻¹ := by
      refine IsBigO.of_bound K ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have h1 : ((Table.LShape a b).N R : ℝ) / R ^ 2 -
          1 / 8 * (lDims ha ha1 hb hb1).surf.rate (R / 2) =
          (((Table.LShape a b).N R : ℝ) -
            1 / 2 * ((lDims ha ha1 hb hb1).surf.count (R / 2) : ℝ)) * (R ^ 2)⁻¹ := by
        unfold PolySystem.rate
        field_simp
        ring
      rw [h1, norm_mul]
      exact mul_le_mul_of_nonneg_right (hK R) (norm_nonneg _)
    refine ((h3.trans h4).add (h5.const_mul_left (1 / 8))).congr_left fun R => ?_
    ring
  refine ⟨a, b, ha, ha1, hb, hb1, fun c hc => hbad c (key' _ _ (key _ c hc)), fun g hg => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨ι, _, S, H, F, h1, h2, h3, h4⟩ := exists_tower (lDims ha ha1 hb hb1).isDZ
    (lDims ha ha1 hb hb1).geoSys hρ hn n (by omega)
  rw [area_lDims, mul_one] at h2
  obtain ⟨Z, f, hf, e1, e2, e3⟩ := exists_marked_cover _ (ar_lDims ha ha1 hb hb1) hg h1 H
    (by rw [h2, Nat.add_sub_cancel]) h4
  have hA0 : 0 < S.area := by rw [h2]; exact_mod_cast (by omega : 0 < n)
  have hr0 : 0 < (√S.area)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hA0)
  refine ⟨Z, f, hf, ⟨by omega, Z.pos, ?_⟩, e1, e2, fun L => ?_, fun c hc => ?_⟩
  · rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      e1, smul_eq_mul]
    omega
  · rw [e3]; exact ENat.natCast_lt_top _
  · simp only [e3, ENat.toNat_natCast] at hc
    exact h3 (convergesAtRate_of_scale hr0 h1.surf hρ ⟨c, key _ c hc⟩)

end Sat21
end RationalBilliards
