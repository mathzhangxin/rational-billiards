/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.TrajectoriesAreGeodesics

/-!
# Maps between polygonal surfaces put together from similarities `z ↦ q + c z`

`F` is a map from the surface of the polygonal system `S` to the surface of `S₀`.
`Similar H H₀ c F` says that every closed piece of `S` is covered by finitely many closed sets on
each of which `F` is `z ↦ q + c z` into a closed piece of `S₀`.  A piece of `S` need not go into
one piece of `S₀`.  Then

* `Similar.dev`: near every point, the corners included, `F` multiplies the developing map by `c`;
* `Similar.isOpenMap`: `F` is open;
* `Similar.bijective`: if the points inside the pieces of `S` are the only points over their images
  then `F` is bijective;
* `Similar.order_eq`: then `F` keeps the total angles;
* `Similar.mdiff`, `Similar.mdiff_symm`, `Similar.form`: off the corners `F` and its inverse are
  differentiable, and `F` pulls the form of `S₀` back to `c` times the form of `S`.
-/

open Set Filter Topology Metric Function Dynamics
open scoped Manifold Dynamics

namespace RationalBilliards
namespace Sat18

open PolySystem GeoSys

/-- a continuous germ with `f ^ a = c z ^ b` has `a ∣ b` -/
lemma dvd_of_pow_eq {f : ℂ → ℂ} {a b : ℕ} {c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hf : ∀ᶠ w in 𝓝 0, ContinuousAt f w) (h : ∀ᶠ w in 𝓝 0, f w ^ a = c * w ^ b) : a ∣ b := by
  have h1 : AnalyticAt ℂ f 0 := analyticAt_of_pow (h := fun w => c * w ^ b) ha hf h (by fun_prop)
  have h2 : analyticOrderAt (f ^ a) 0 = b := by
    refine (h1.pow a).analyticOrderAt_eq_natCast.2 ⟨fun _ => c, by fun_prop, hc, ?_⟩
    filter_upwards [h] with w hw
    rw [Pi.pow_apply, hw, sub_zero, smul_eq_mul, mul_comm]
  rw [analyticOrderAt_pow h1] at h2
  have h3 : analyticOrderAt f 0 ≠ ⊤ := by
    intro h4
    rw [h4, nsmul_eq_mul, ENat.mul_top (by exact_mod_cast ha)] at h2
    exact ENat.top_ne_natCast b h2
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h3
  rw [← hk, nsmul_eq_mul] at h2
  exact ⟨k, by exact_mod_cast h2.symm⟩

variable {ι ι₀ : Type} {S : PolySystem ι} {S₀ : PolySystem ι₀}

lemma GeoSys.cht_centre (H : GeoSys S) (x : H.Space) : H.cht x x = 0 := (H.isConeChart x).centre

lemma GeoSys.dev_centre (H : GeoSys S) (x : H.Space) : H.atl.dev x x = 0 :=
  (congrArg (· ^ H.order x) (H.cht_centre x)).trans (zero_pow (H.isConeChart x).ne)

/-- (D) `F` is put together from the similarities `z ↦ q + c z` of closed parts of the pieces -/
structure Similar (H : GeoSys S) (H₀ : GeoSys S₀) (c : ℝ) (F : H.Space → H₀.Space) where
  pos : 0 < c
  /-- the parts -/
  J : Type
  [fin : Finite J]
  /-- the part `j` is the intersection of this closed set with every closed piece `i` -/
  A : ι → J → Set ℂ
  closed : ∀ i j, IsClosed (A i j)
  /-- the piece of `S₀` to which it goes -/
  k : ι → J → ι₀
  q : ι → J → ℂ
  cover : ∀ i, ∀ z ∈ closure (S.piece i), ∃ j, z ∈ A i j
  eq : ∀ i j z (hz : z ∈ closure (S.piece i)), z ∈ A i j →
    ∃ h : q i j + c * z ∈ closure (S₀.piece (k i j)), F (H.pt i z hz) = H₀.pt (k i j) _ h

namespace Similar

variable {H : GeoSys S} {H₀ : GeoSys S₀} {c : ℝ} {F : H.Space → H₀.Space}

section Local

variable (P : Similar H H₀ c F)
include P

lemma near (x : H.Space) : ∀ᶠ w in 𝓝 x, F w ∈ (H₀.cht (F x)).source ∧
    H₀.atl.dev (F x) (F w) = c * H.atl.dev x w := by
  have := P.fin
  have := H.finite
  have hC := H.isConeChart x
  have hC₀ := H₀.isConeChart (F x)
  -- a part near a representative contains it
  have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ q ∈ {q : Pt S | prj q = x}, ∀ j,
      q.2.1 + u ∈ P.A q.1 j → q.2.1 ∈ P.A q.1 j := by
    refine (H.fibre_finite x).eventually_all.2 fun q _ => eventually_all.2 fun j => ?_
    by_cases h : q.2.1 ∈ P.A q.1 j
    · exact Eventually.of_forall fun _ _ => h
    · have h2 : Tendsto (fun u : ℂ => q.2.1 + u) (𝓝 0) (𝓝 q.2.1) := by
        have : ContinuousAt (fun u : ℂ => q.2.1 + u) 0 := by fun_prop
        simpa using this.tendsto
      filter_upwards [h2.eventually ((P.closed q.1 j).isOpen_compl.mem_nhds h)] with u hu h3
        using absurd h3 hu
  have hd : ContinuousAt (H.atl.dev x) x := ((H.cht x).continuousAt hC.mem).pow _
  have h0 : H.atl.dev x x = 0 := H.dev_centre x
  have hd' : Tendsto (H.atl.dev x) (𝓝 x) (𝓝 0) := by
    have := hd.tendsto; rwa [h0] at this
  have hr : 0 < H₀.rad (F x) / c := div_pos hC₀.pos P.pos
  filter_upwards [(H.cht x).open_source.mem_nhds hC.mem, hd'.eventually h1,
    hd'.eventually (ball_mem_nhds 0 hr)] with w hw h2 h3
  obtain ⟨p, rfl⟩ := mk_surjective w
  obtain ⟨q, hq, hqp, hn⟩ := (hC.mem_iff p).1 hw
  have h4 : H.atl.dev x (prj p) = p.2.1 - q.2.1 := hC.pow p q hq hqp hn
  rw [h4] at h2 h3 ⊢
  obtain ⟨i, z, hz⟩ := p
  obtain ⟨i', z', hz'⟩ := q
  obtain rfl : i' = i := hqp
  obtain ⟨j, hj⟩ := P.cover i' z hz
  have h5 := h2 _ hq j (by simpa using hj)
  obtain ⟨a1, a2⟩ := P.eq i' j z hz hj
  obtain ⟨b1, b2⟩ := P.eq i' j z' hz' h5
  have h6 : (P.q i' j + c * z) - (P.q i' j + c * z') = c * (z - z') := by ring
  have h7 : ‖(P.q i' j + c * z) - (P.q i' j + c * z')‖ < H₀.rad (F x) := by
    rw [h6, norm_mul, Complex.norm_real, Real.norm_of_nonneg P.pos.le]
    have h3' : ‖z - z'‖ < H₀.rad (F x) / c := by simpa [dist_eq_norm] using h3
    rwa [lt_div_iff₀ P.pos, mul_comm] at h3'
  have h8 : H₀.pt (P.k i' j) _ b1 = F x := by rw [← b2]; exact congrArg F hq
  have h9 : F (prj ⟨i', z, hz⟩) = H₀.pt (P.k i' j) _ a1 := a2
  rw [h9]
  refine ⟨(hC₀.mem_iff ⟨P.k i' j, _, a1⟩).2 ⟨⟨P.k i' j, _, b1⟩, h8, rfl, h7⟩, ?_⟩
  exact (hC₀.pow ⟨P.k i' j, _, a1⟩ ⟨P.k i' j, _, b1⟩ h8 rfl h7).trans h6

/-- **`F` multiplies the developing maps by `c`**, also at the corners -/
theorem dev (x : H.Space) : ∀ᶠ w in 𝓝 x, H₀.atl.dev (F x) (F w) = c * H.atl.dev x w :=
  (P.near x).mono fun _ h => h.2

theorem continuous : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hC := H.isConeChart x
  have hC₀ := H₀.isConeChart (F x)
  have hd : ContinuousAt (H.atl.dev x) x := ((H.cht x).continuousAt hC.mem).pow _
  have h0 : H.atl.dev x x = 0 := H.dev_centre x
  have h1 : Tendsto (fun w => H₀.cht (F x) (F w) ^ H₀.order (F x)) (𝓝 x) (𝓝 0) := by
    have h2 : Tendsto (fun w => (c : ℂ) * H.atl.dev x w) (𝓝 x) (𝓝 0) := by
      have := (hd.const_mul (c : ℂ)).tendsto; rwa [h0, mul_zero] at this
    exact h2.congr' ((P.dev x).mono fun w h => h.symm)
  have h2 : Tendsto (fun w => H₀.cht (F x) (F w)) (𝓝 x) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
    simp only [norm_pow] at h1
    have h3 := h1.rpow_const (p := ((H₀.order (F x) : ℝ))⁻¹) (Or.inr (by positivity))
    rw [Real.zero_rpow (by have := hC₀.ne; positivity)] at h3
    refine h3.congr fun w => Real.pow_rpow_inv_natCast (norm_nonneg _) hC₀.ne
  have h3 : ContinuousAt (H₀.cht (F x)).symm 0 := by
    rw [← hC₀.centre]
    exact (H₀.cht (F x)).symm.continuousAt ((H₀.cht (F x)).map_source hC₀.mem)
  have h4 := h3.tendsto.comp h2
  rw [show (H₀.cht (F x)).symm 0 = F x by
    rw [← hC₀.centre]; exact (H₀.cht (F x)).left_inv hC₀.mem] at h4
  exact h4.congr' ((P.near x).mono fun w h => (H₀.cht (F x)).left_inv h.1)

/-- in the charts `F` is a root of `c z ^ n` -/
lemma germ (x : H.Space) : let f := fun z => H₀.cht (F x) (F ((H.cht x).symm z))
    (∀ᶠ z in 𝓝 0, ContinuousAt f z) ∧ (∀ᶠ z in 𝓝 0, f z ^ H₀.order (F x) = c * z ^ H.order x) ∧
      ContinuousAt (H.cht x).symm 0 ∧ (H.cht x).symm 0 = x := by
  intro f
  have hC := H.isConeChart x
  have hC₀ := H₀.isConeChart (F x)
  have h0 : (H.cht x).symm 0 = x := by rw [← hC.centre]; exact (H.cht x).left_inv hC.mem
  have ht : (0 : ℂ) ∈ (H.cht x).target := by
    rw [← hC.centre]; exact (H.cht x).map_source hC.mem
  have h1 : ContinuousAt (H.cht x).symm 0 := (H.cht x).symm.continuousAt ht
  have h2 := h1.eventually (by rw [h0]; exact P.near x)
  refine ⟨?_, ?_, h1, h0⟩
  · filter_upwards [h2, (H.cht x).open_target.mem_nhds ht] with z a1 a2
    have a3 : ContinuousAt (F ∘ (H.cht x).symm) z :=
      P.continuous.continuousAt.comp ((H.cht x).symm.continuousAt a2)
    exact ContinuousAt.comp (g := H₀.cht (F x)) (f := F ∘ (H.cht x).symm)
      ((H₀.cht (F x)).continuousAt a1.1) a3
  · filter_upwards [h2, (H.cht x).open_target.mem_nhds ht] with z a1 a2
    refine a1.2.trans ?_
    change (c : ℂ) * (H.cht x) ((H.cht x).symm z) ^ H.order x = _
    rw [(H.cht x).right_inv a2]

/-- **`F` is open** -/
theorem isOpenMap : IsOpenMap F := by
  refine isOpenMap_iff_nhds_le.2 fun x => ?_
  have hC₀ := H₀.isConeChart (F x)
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'
  obtain ⟨h1, h2, h3, h4⟩ := P.germ x
  set f := fun z => H₀.cht (F x) (F ((H.cht x).symm z)) with hf
  have hf0 : f 0 = 0 := by simp only [hf, h4]; exact hC₀.centre
  have h5 : AnalyticAt ℂ f 0 :=
    analyticAt_of_pow (h := fun z => c * z ^ H.order x) hC₀.ne h1 h2 (by fun_prop)
  have h6 : 𝓝 (f 0) ≤ map f (𝓝 0) := by
    refine h5.eventually_constant_or_nhds_le_map_nhds.resolve_left fun h => ?_
    obtain ⟨z, ⟨a1, a2⟩, a3⟩ := (((h.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
    rw [a1, hf0, zero_pow hC₀.ne] at a2
    exact (mul_ne_zero hc (pow_ne_zero _ a3)) a2.symm
  rw [hf0] at h6
  have h7 : map (H₀.cht (F x)).symm (𝓝 0) = 𝓝 (F x) := by
    have := (H₀.cht (F x)).symm.map_nhds_eq
      (show H₀.cht (F x) (F x) ∈ _ from (H₀.cht (F x)).map_source hC₀.mem)
    rw [(H₀.cht (F x)).left_inv hC₀.mem] at this
    rwa [H₀.cht_centre] at this
  rw [← h7]
  refine (map_mono h6).trans ?_
  rw [map_map]
  have h8 : Tendsto (H.cht x).symm (𝓝 0) (𝓝 x) := by have := h3.tendsto; rwa [h4] at this
  refine (le_of_eq (Filter.map_congr (m₂ := F ∘ (H.cht x).symm) ?_)).trans ?_
  · filter_upwards [h8.eventually (P.near x)] with z hz
    exact (H₀.cht (F x)).left_inv hz.1
  · rw [← map_map]; exact map_mono h8

theorem surjective : Surjective F := by
  have := H.nonempty
  have h1 : IsClopen (range F) :=
    ⟨(isCompact_range P.continuous).isClosed, P.isOpenMap.isOpen_range⟩
  exact range_eq_univ.1 (h1.eq_univ (range_nonempty F))

/-- **if the inner points of the pieces are alone over their images, then `F` is injective** -/
theorem injective (h : ∀ i z (hz : z ∈ S.piece i) x,
    F x = F (H.pt i z (subset_closure hz)) → x = H.pt i z (subset_closure hz)) : Injective F := by
  intro x x' hx
  by_contra hne
  obtain ⟨U, U', hU, hU', hxU, hxU', hd⟩ := t2_separation hne
  have h1 : IsOpen (U ∩ F ⁻¹' (F '' U')) :=
    hU.inter ((P.isOpenMap _ hU').preimage P.continuous)
  have h2 : x ∈ U ∩ F ⁻¹' (F '' U') := ⟨hxU, x', hxU', hx.symm⟩
  obtain ⟨⟨i, z, hz⟩, rfl⟩ := mk_surjective x
  have h3 : Continuous fun z : closure (S.piece i) => H.pt i z z.2 :=
    continuous_mk.comp (continuous_sigmaMk (σ := fun i => closure (S.piece i)))
  have h4 := (h3.continuousAt (x := ⟨z, hz⟩)).eventually
    (show ∀ᶠ y in 𝓝 (H.pt i z hz), y ∈ U ∩ F ⁻¹' (F '' U') from h1.mem_nhds h2)
  rw [nhds_subtype_eq_comap_nhdsWithin, eventually_comap, eventually_nhdsWithin_iff] at h4
  obtain ⟨w, a1, a2⟩ := (h4.and_frequently (mem_closure_iff_frequently.1 hz)).exists
  obtain ⟨a3, y, a4, a5⟩ := a1 (subset_closure a2) ⟨w, subset_closure a2⟩ rfl
  have a6 := h i w a2 y a5
  exact disjoint_left.1 hd a3 (by rw [← a6]; exact a4)

/-- (D) the homeomorphism -/
noncomputable def homeo (h : Injective F) : H.Space ≃ₜ H₀.Space :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨h, P.surjective⟩) P.continuous

lemma homeo_apply (h : Injective F) (x : H.Space) : P.homeo h x = F x := rfl

/-- **`F` keeps the total angles** -/
theorem order_eq (h : Injective F) (x : H.Space) : H₀.order (F x) = H.order x := by
  have hC := H.isConeChart x
  have hC₀ := H₀.isConeChart (F x)
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'
  obtain ⟨h1, h2, -, -⟩ := P.germ x
  refine Nat.dvd_antisymm (dvd_of_pow_eq hC₀.ne hc h1 h2) ?_
  -- the inverse
  set G := (P.homeo h).symm with hG
  have hGF : ∀ w, G (F w) = w := (P.homeo h).symm_apply_apply
  have hFG : ∀ w, F (G w) = w := (P.homeo h).apply_symm_apply
  set e := H₀.cht (F x) with he
  have e0 : e.symm 0 = F x := by rw [← hC₀.centre]; exact e.left_inv hC₀.mem
  have ht : (0 : ℂ) ∈ e.target := by rw [← hC₀.centre]; exact e.map_source hC₀.mem
  have h3 : Tendsto (fun z => G (e.symm z)) (𝓝 0) (𝓝 x) := by
    have := (G.continuous.continuousAt (x := e.symm 0)).comp (e.symm.continuousAt ht)
    have := this.tendsto
    simp only [comp_apply, e0, hGF] at this
    exact this
  refine dvd_of_pow_eq (f := fun z => H.cht x (G (e.symm z))) hC.ne (inv_ne_zero hc) ?_ ?_
  · filter_upwards [h3.eventually ((H.cht x).open_source.mem_nhds hC.mem),
      e.open_target.mem_nhds ht] with z a1 a2
    have a3 : ContinuousAt (G ∘ e.symm) z :=
      G.continuous.continuousAt.comp (e.symm.continuousAt a2)
    exact ContinuousAt.comp (g := H.cht x) (f := G ∘ e.symm) ((H.cht x).continuousAt a1) a3
  · filter_upwards [h3.eventually (P.dev x), e.open_target.mem_nhds ht] with z a1 a2
    rw [hFG] at a1
    change e (e.symm z) ^ H₀.order (F x) = c * (H.cht x (G (e.symm z)) ^ H.order x) at a1
    rw [e.right_inv a2] at a1
    rw [a1, inv_mul_cancel_left₀ hc]

end Local

/-! ### The form -/

section Form

variable {m m₀ : ℕ} {p : Fin m → H.Space} {p₀ : Fin m₀ → H₀.Space} {κ : Fin m → ℕ}
  {κ₀ : Fin m₀ → ℕ} (P : Similar H H₀ c F) (hinj : Injective p)
  (hκ : ∀ i, H.order (p i) = κ i + 1) (hreg : ∀ x, x ∉ range p → H.order x = 1)
include P hinj hκ hreg

/-- where the total angle is `2 π`, `F` is differentiable -/
theorem mdiff {x : H.Space} (h1 : H₀.order (F x) = 1) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x := by
  obtain ⟨L, hL, -⟩ := H.isPrimAt_dev hinj hκ hreg x
  have hC₀ := H₀.isConeChart (F x)
  have h0 : (c : ℂ) * H.atl.dev x x = H₀.cht (F x) (F x) := by
    rw [H₀.cht_centre, H.dev_centre, mul_zero]
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H₀.cht (F x)).symm (c * H.atl.dev x x) := by
    rw [h0]
    exact mdifferentiableAt_atlas_symm (mem_range_self (F x)) ((H₀.cht (F x)).map_source hC₀.mem)
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => (c : ℂ) * H.atl.dev x w) x := by
    have h4 : DifferentiableAt ℝ (fun z : ℂ => (c : ℂ) * z) (H.atl.dev x x) := by fun_prop
    exact h4.mdifferentiableAt.comp x hL.mdifferentiableAt
  refine (h2.comp x h3).congr_of_eventuallyEq ?_
  filter_upwards [P.near x] with w hw
  rw [comp_apply, ← hw.2]
  change F w = (H₀.cht (F x)).symm (H₀.cht (F x) (F w) ^ H₀.order (F x))
  rw [h1, pow_one]
  exact ((H₀.cht (F x)).left_inv hw.1).symm

omit hinj hκ hreg in
/-- so is the inverse -/
theorem mdiff_symm (hF : Injective F) (hinj₀ : Injective p₀)
    (hκ₀ : ∀ i, H₀.order (p₀ i) = κ₀ i + 1) (hreg₀ : ∀ x, x ∉ range p₀ → H₀.order x = 1)
    {x : H.Space} (h1 : H₀.order (F x) = 1) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P.homeo hF).symm (F x) := by
  obtain ⟨L, hL, -⟩ := H₀.isPrimAt_dev hinj₀ hκ₀ hreg₀ (F x)
  have hC := H.isConeChart x
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'
  have hx : H.order x = 1 := (P.order_eq hF x).symm.trans h1
  have h0 : (c : ℂ)⁻¹ * H₀.atl.dev (F x) (F x) = H.cht x x := by
    rw [H.cht_centre, H₀.dev_centre, mul_zero]
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H.cht x).symm
      ((c : ℂ)⁻¹ * H₀.atl.dev (F x) (F x)) := by
    rw [h0]
    exact mdifferentiableAt_atlas_symm (mem_range_self x) ((H.cht x).map_source hC.mem)
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun w => (c : ℂ)⁻¹ * H₀.atl.dev (F x) w) (F x) := by
    have h4 : DifferentiableAt ℝ (fun z : ℂ => (c : ℂ)⁻¹ * z) (H₀.atl.dev (F x) (F x)) := by
      fun_prop
    exact h4.mdifferentiableAt.comp (F x) hL.mdifferentiableAt
  refine (h2.comp (F x) h3).congr_of_eventuallyEq ?_
  have h5 : Tendsto (P.homeo hF).symm (𝓝 (F x)) (𝓝 x) := by
    have := ((P.homeo hF).symm.continuous.tendsto (F x))
    rwa [show (P.homeo hF).symm (F x) = x from (P.homeo hF).symm_apply_apply x] at this
  filter_upwards [h5.eventually (P.dev x), h5.eventually ((H.cht x).open_source.mem_nhds hC.mem)]
    with w hw hw'
  rw [show F ((P.homeo hF).symm w) = w from (P.homeo hF).apply_symm_apply w] at hw
  rw [comp_apply, hw, inv_mul_cancel_left₀ hc]
  change _ = (H.cht x).symm (H.cht x ((P.homeo hF).symm w) ^ H.order x)
  rw [hx, pow_one]
  exact ((H.cht x).left_inv hw').symm

/-- **`F` pulls the form of `S₀` back to `c` times the form of `S`** -/
theorem form (hinj₀ : Injective p₀) (hκ₀ : ∀ i, H₀.order (p₀ i) = κ₀ i + 1)
    (hreg₀ : ∀ x, x ∉ range p₀ → H₀.order x = 1) {x : H.Space} (h1 : H₀.order (F x) = 1)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (H₀.translationStructure hinj₀ hκ₀ hreg₀).complexCovector (F x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x v) =
        c * (H.translationStructure hinj hκ hreg).complexCovector x v := by
  obtain ⟨L, hL, hLv⟩ := H.isPrimAt_dev hinj hκ hreg x
  obtain ⟨L₀, hL₀, hLv₀⟩ := H₀.isPrimAt_dev hinj₀ hκ₀ hreg₀ (F x)
  have h2 := hL₀.comp x (P.mdiff hinj hκ hreg h1).hasMFDerivAt
  have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => (c : ℂ) * z) (H.atl.dev x x)
      ((c : ℂ) • ContinuousLinearMap.id ℝ ℂ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (H.atl.dev x x)).const_mul (c : ℂ)).hasMFDerivAt
  have h3 := (h5.comp x hL).congr_of_eventuallyEq (P.dev x)
  have h4 := hasMFDerivAt_unique h2 h3
  rw [← hLv, ← hLv₀]
  exact congrArg (fun M : ℂ →L[ℝ] ℂ => M v) h4

end Form

end Similar

end Sat18
end RationalBilliards
