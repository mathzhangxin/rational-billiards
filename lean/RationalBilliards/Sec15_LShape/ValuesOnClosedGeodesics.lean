/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.LaidSurfaceSimpleCorners
import RationalBilliards.Sec14_Billiards.LaidSurfaceFamilies
import RationalBilliards.Sec15_LShape.ClassesAreHomomorphisms
import RationalBilliards.Sec15_LShape.CoreCurveNonzero

/-!
# The core curve of a cylinder of a polygonal surface is not zero in `H₁(Z; 𝔽_p)`

* `along g χ s t`: (D) the value of the homomorphism `χ` on the part of the path `g : ℝ → X`
  between the times `s` and `t`;
* `along_leg`, `along_orbit`: along a geodesic of a polygonal surface the value is the sum of the
  values on the sides that are crossed;
* **`exists_ne_of_closedGeo`**: on a closed geodesic some homomorphism `π₁ → ℤ/p` is not zero
  ("its class is nonzero in `H₁(Z; 𝔽_p)`", tex 6133), from the same statement for the classes on the
  sides (`exists_closed_hol_ne`).

No `sorry`, no axiom.
-/

open Set Filter Topology Function unitInterval

namespace RationalBilliards
namespace Sat22

open PolySystem Sat18 Sat18Cnt Sat21

section Along

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X} {p : ℕ}

/-- (D) **the value of `χ` on the part of a path between two times** -/
noncomputable def along (g : C(ℝ, X)) (χ : Hm x₀ p) (s t : ℝ) : ZMod p := val χ (patch g s t)

lemma along_add (g : C(ℝ, X)) (χ : Hm x₀ p) (s t r : ℝ) :
    along g χ s t + along g χ t r = along g χ s r := val_patch_add g χ s t r

/-- (D) the straight path between two times -/
def tpath (s t : ℝ) : Path s t where
  toFun r := s + r * (t - s)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- the value of a periodic path on one period does not depend on the start -/
lemma along_period (g : C(ℝ, X)) (χ : Hm x₀ p) {L : ℝ} (hL : Periodic g L) (s : ℝ) :
    along g χ s (s + L) = along g χ 0 L := by
  have h1 := along_add g χ 0 s (s + L)
  have h2 := along_add g χ 0 L (s + L)
  have h3 : along g χ L (s + L) = along g χ 0 s := by
    unfold along
    rw [patch_eq g (tpath L (s + L)), patch_eq g (tpath 0 s)]
    refine val_mk_congr χ _ _ fun t => ?_
    change g (L + t * (s + L - L)) = g (0 + t * (s - 0))
    rw [← hL (0 + t * (s - 0))]; congr 1; ring
  rw [h3] at h2
  linear_combination h1 - h2

end Along

section Poly

variable {ι : Type} {S : PolySystem ι} {p : ℕ} [Fact p.Prime] {H : GeoSys S}
  (hC : ∀ i, Convex ℝ (S.piece i)) [∀ i, ContractibleSpace (closure (S.piece i))]
  {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (Φ : H.Space ≃ₜ X) {x₀ : X}
  {m : ℕ} {p₀ : Fin m → H.Space} {κ : Fin m → ℕ} (K : H.Marks p₀ κ)

open Classical in
/-- (D) the values `sf`, extended by zero -/
noncomputable def sfz (χ : Hm x₀ p) (i : ι) (z : ℂ) : ZMod p :=
  if h : z ∈ closure (S.piece i) then sf (S := S) Φ χ i ⟨z, h⟩ else 0

lemma sfz_eq (χ : Hm x₀ p) {i : ι} {z : ℂ} (h : z ∈ closure (S.piece i)) :
    sfz Φ χ i z = sf (S := S) Φ χ i ⟨z, h⟩ := by simp only [sfz, h, ↓reduceDIte]

include hC in
/-- the value on a straight path in one piece -/
lemma along_piece (g : C(ℝ, X)) (χ : Hm x₀ p) {i : ι} {z u : ℂ} {T τ : ℝ} (hτ : 0 ≤ τ)
    (hz : ∀ t ∈ Icc 0 τ, z + t • u ∈ closure (S.piece i))
    (hg : ∀ t ∈ Icc 0 τ, g (T + t) = Φ (ptMap H i (z + t • u))) :
    along g χ T (T + τ) = sfz Φ χ i (z + τ • u) - sfz Φ χ i z := by
  have h0 := hz 0 (left_mem_Icc.2 hτ)
  rw [zero_smul, add_zero] at h0
  have h1 := hz τ (right_mem_Icc.2 hτ)
  rw [sfz_eq Φ χ h0, sfz_eq Φ χ h1]
  refine Eq.trans ?_ (sf_sub (S := S) Φ χ i ⟨z, h0⟩ ⟨_, h1⟩)
  unfold along
  rw [patch_eq g (tpath T (T + τ)),
    patch_eq (gm (S := S) Φ i) (segPath (hC i).closure ⟨z, h0⟩ ⟨_, h1⟩)]
  refine val_mk_congr χ _ _ fun t => ?_
  have h2 : (t : ℝ) * τ ∈ Icc 0 τ :=
    ⟨mul_nonneg t.2.1 hτ, mul_le_of_le_one_left hτ t.2.2⟩
  have h3 := hg _ h2
  rw [ptMap_eq (hz _ h2)] at h3
  change g (T + t * (T + τ - T)) = Φ (H.pt i (AffineMap.lineMap z (z + τ • u) (t : ℝ)) _)
  rw [show T + (t : ℝ) * (T + τ - T) = T + t * τ by ring, h3]
  congr 2
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul, add_comm]

/-- (D) the path in `X` -/
def gX (g : C(ℝ, H.Space)) : C(ℝ, X) := ⟨fun t => Φ (g t), Φ.continuous.comp g.continuous⟩

include hC in
/-- **the value on one leg of a geodesic** -/
lemma along_leg (g : C(ℝ, H.Space)) {u : ℂ} (hu : u ≠ 0)
    (hγ : Sat18.IsGeo K.ts g ((1 : ℝ) • u)) (χ : Hm x₀ p) {T : ℝ} {b b' : State ι}
    (hb : (laid_of_marks K).OnB g u T b) (hb' : S.step b = some b') :
    along ((gX Φ g)) χ T (T + S.hitTime b) =
      S.stepχ (ofSide (psi H.surf Φ χ)) b + sfz Φ χ b'.piece b'.pos - sfz Φ χ b.piece b.pos := by
  have hW := H.surf.wellFormed
  obtain ⟨hT, hon, hreg, -⟩ := hb.leg hγ hu
  have hv : b.vel = u := hb.vel
  -- on the closed leg the path is the straight line of the piece
  have hdense : Icc 0 (S.hitTime b) ⊆ closure (Ioo 0 (S.hitTime b)) := by
    rw [closure_Ioo hT.ne]
  have hz : ∀ t ∈ Icc 0 (S.hitTime b), b.pos + t • u ∈ closure (S.piece b.piece) := fun t ht => by
    have h1 : MapsTo (fun t : ℝ => b.pos + t • u) (Ioo 0 (S.hitTime b)) (S.piece b.piece) :=
      fun r hr => by
        have := (hon r hr.1 hr.2).mem
        rwa [State.fwd_pos, hv] at this
    exact h1.closure (by fun_prop) (hdense ht)
  have hg : EqOn (fun t => g (T + t)) (fun t => ptMap H b.piece (b.pos + t • u))
      (Icc 0 (S.hitTime b)) := by
    refine EqOn.of_subset_closure (s := Ioo 0 (S.hitTime b)) (fun t ht => ?_) ?_ ?_
      Ioo_subset_Icc_self hdense
    · have h1 := (hon t ht.1 ht.2).eq
      rw [State.fwd_pos, hv] at h1
      exact h1
    · exact (g.continuous.comp (by fun_prop)).continuousOn
    · exact (continuousOn_ptMap (H := H) b.piece).comp (by fun_prop) hz
  have h1 := along_piece hC Φ (gX Φ g) χ (T := T) hT.le hz fun t ht => congrArg Φ (hg ht)
  rw [h1]
  -- the side
  have he := hreg.2.choose_spec.1
  have hp := openSegment_subset_segment ℝ _ _ hreg.2.choose_spec.2
  have hhp : S.hitPoint b = b.pos + S.hitTime b • u := by rw [hitPoint_eq, hv]
  rw [← hhp, stepχ_ofSide _ hreg]
  have h2 := psi_eq H.surf Φ χ he hp
  rw [← sfz_eq Φ χ, ← sfz_eq Φ χ] at h2
  have h3 : b'.piece = S.next b.piece hreg.2.choose ∧
      b'.pos = S.hitPoint b + S.shift b.piece hreg.2.choose := by
    unfold step at hb'
    simp only [hreg, ↓reduceDIte, Option.some.injEq] at hb'
    rw [← hb']
    refine ⟨rfl, ?_⟩
    show S.lin b.piece hreg.2.choose (S.hitPoint b) + _ = _
    rw [H.surf.isGlued.lin_eq _ _ he]; rfl
  rw [h3.1, h3.2]
  linear_combination h2

include hC in
/-- the value along the orbit -/
lemma along_orbit (g : C(ℝ, H.Space)) {u : ℂ} (hu : u ≠ 0)
    (hγ : Sat18.IsGeo K.ts g ((1 : ℝ) • u)) (χ : Hm x₀ p) {T : ℝ} {a : State ι}
    (ha : (laid_of_marks K).On g u T a) (n : ℕ) : ∃ b c, S.orbit a 1 = some b ∧
      S.orbit a (n + 1) = some c ∧
      along (gX Φ g) χ (T + tm S a 1) (T + tm S a (n + 1)) =
        S.mon (ofSide (psi H.surf Φ χ)) a (n + 1) - S.mon (ofSide (psi H.surf Φ χ)) a 1 +
          sfz Φ χ c.piece c.pos - sfz Φ χ b.piece b.pos := by
  induction n with
  | zero =>
    obtain ⟨b, hb, -⟩ := ha.orbit_on hγ hu 0
    refine ⟨b, b, hb, hb, ?_⟩
    have := along_add (gX Φ g) χ (T + tm S a 1) (T + tm S a 1) (T + tm S a 1)
    linear_combination this
  | succ n ih =>
    obtain ⟨b, c, hb, hc, h⟩ := ih
    obtain ⟨c', hc', hB⟩ := ha.orbit_on hγ hu n
    obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
    obtain ⟨d, hd, -⟩ := ha.orbit_on hγ hu (n + 1)
    refine ⟨b, d, hb, hd, ?_⟩
    have h1 : S.step c' = some d := by
      have : (S.orbit a (n + 1)).bind S.step = some d := hd
      rwa [hc] at this
    have h2 := along_leg hC Φ K g hu hγ χ hB h1
    have h3 : tm S a (n + 1 + 1) = tm S a (n + 1) + S.hitTime c' := by rw [tm, hc]; rfl
    have h4 : S.mon (ofSide (psi H.surf Φ χ)) a (n + 1 + 1) =
        S.mon (ofSide (psi H.surf Φ χ)) a (n + 1) +
          S.stepχ (ofSide (psi H.surf Φ χ)) c' := by rw [PolySystem.mon, hc]; rfl
    rw [h3, h4, ← along_add _ χ _ (T + tm S a (n + 1)), h, ← add_assoc T, h2]
    ring

include hC in
/-- **the core curve is not zero in `H₁(Z; 𝔽_p)`** (tex 6133), for a closed geodesic of a polygonal
surface: some homomorphism is not zero on it -/
theorem exists_ne_of_closedGeo (hP : S.IsPolygonal) (q : ClosedGeo K.ts) (x₀ : X) :
    ∃ χ : Hm x₀ p, along (gX Φ ⟨q.γ, q.geo.continuous⟩) χ 0 1 ≠ 0 := by
  have := H.finite
  set L := laid_of_marks K
  obtain ⟨T, a, ha⟩ := L.exists_free q
  obtain ⟨ha1, ha2⟩ := ha.periodic
  obtain ⟨h1, h2⟩ := L.unit q
  have hn : 0 < ‖q.c‖ := norm_pos_iff.2 q.ne
  have hu := norm_dir q
  have hu0 : dir q ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  rw [div_one] at ha2
  -- the class
  obtain ⟨x, hx, hxa⟩ := exists_closed_hol_ne (p := p) H.surf hP H.linked hC ⟨a, ha1⟩
  let χ : Hm x₀ p := mon (isCovering_cv H.surf hP H.linked H.simple (S := S) Φ hx) x₀
  refine ⟨χ, fun h0 => hxa ?_⟩
  -- the value on one period, in the time of the flow
  let g : C(ℝ, H.Space) := ⟨fun t => q.γ (1 / ‖q.c‖ * t), q.geo.continuous.comp (by fun_prop)⟩
  have hper : Periodic (gX Φ g) ‖q.c‖ := fun t => congrArg Φ
    ((h2 ‖q.c‖).2 (by rw [one_div_mul_cancel hn.ne']; exact q.per) t)
  have h3 : along (gX Φ g) χ 0 ‖q.c‖ = along (gX Φ ⟨q.γ, q.geo.continuous⟩) χ 0 1 := by
    unfold along
    rw [patch_eq (gX Φ g) (tpath 0 ‖q.c‖), patch_eq (gX Φ ⟨q.γ, _⟩) (tpath 0 1)]
    refine val_mk_congr χ _ _ fun t => ?_
    change Φ (q.γ (1 / ‖q.c‖ * (0 + t * (‖q.c‖ - 0)))) = Φ (q.γ (0 + t * (1 - 0)))
    congr 2; field_simp; ring
  have hp := isPeriodicWith_period ha1.2.2.2
  obtain ⟨b, c, hb, hc, h4⟩ := along_orbit hC Φ K g hu0 h1 χ ha (S.period a)
  have hbc : b = c := Option.some.inj (hb.symm.trans (hp.2.2.symm.trans hc))
  have h5 := ha.primLength_eq h1 hu
  have h6 : T + tm S a (S.period a + 1) = T + tm S a 1 + ‖q.c‖ := by rw [← ha2, h5]; ring
  rw [h6, along_period _ χ hper, h3, h0, hbc, add_sub_cancel_right] at h4
  -- the values of `χ` on the sides are `x` plus a coboundary
  obtain ⟨d, hd⟩ := psi_mon H.surf hP H.linked H.simple (S := S) Φ x₀ hx
  have h7 : psi H.surf Φ χ = x + (cells H.surf hP H.linked).cob (ZMod p) d := funext hd
  have h8 : holL p a (psi H.surf Φ χ) = 0 := by
    rw [holL_apply]
    show S.mon _ a (1 + S.period a) - S.mon _ a 1 = 0
    rw [add_comm 1]; exact h4.symm
  rw [h7, map_add, hol_cob H.surf hP H.linked ⟨d, rfl⟩ ha1.2.2.2, add_zero] at h8
  exact h8

end Poly

end Sat22
end RationalBilliards
