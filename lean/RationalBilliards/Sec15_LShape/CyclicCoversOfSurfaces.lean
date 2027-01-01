/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.SurfacesFromPolygons
import RationalBilliards.Sec14_Billiards.FinitelyManyCylinders
import RationalBilliards.Sec15_LShape.CoreCurveOfSurface
import RationalBilliards.Sec15_LShape.Rates
import RationalBilliards.Sec15_LShape.StructureOnCover

/-!
# The cyclic covers of a translation surface, class by class

Paper, Lemma 15.14 and its proof (tex 6116–6151), for every marked translation surface `Z`, with the
classes `χ : π₁(Z) → ℤ/p`.

* `TranslationSurface`: (D) a compact connected translation surface of any area with marked points;
* `IsCoverOfClass`: (D) "the associated connected unbranched cyclic cover of degree `p`" of a class;
* `card_classes`: there are `p^{2h}` classes ("`H¹(Z; 𝔽_p) ≅ 𝔽_p^{2h}`", tex 6134);
* `exists_coverOfClass`: every nonzero class has its cover;
* `count_coverOfClass`: the number of cylinders of the cover (tex 6143–6147);
* `ncard_zero`, `ncard_ne_zero`: how many classes vanish on a core curve (tex 6131–6136);
* `average_covers`: the average over the nonzero classes (tex 6149–6151).

No `sorry`, no axiom.
-/

open Set Filter Topology Function Dynamics unitInterval
open scoped Manifold

namespace RationalBilliards
namespace Sat22

open Sat11Top Sat12Com Sat13 Sec13 Sat18 Sat18Cnt Sat19 Sat20 Sat21 PolySystem

/-- the fundamental group sees a surface as a path connected space -/
theorem pathConnected_surface (T : Type) [TopologicalSpace T] [ConnectedSpace T]
    [ChartedSpace ℂ T] : PathConnectedSpace T :=
  have := ChartedSpace.locallyPathConnectedSpace ℂ T
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- (D) **a compact connected translation surface** of any area, with finitely many marked points,
all zeros among them (tex 256–259); `κ i` is the order of the zero at the marked point `i`, and `0`
at a regular point.  (`Sat19.MarkedSurface` is the case of area one.) -/
structure TranslationSurface where
  /-- the surface, a compact connected smooth surface -/
  T₀ : Type
  [top : TopologicalSpace T₀]
  [t2 : T2Space T₀]
  [compact : CompactSpace T₀]
  [conn : ConnectedSpace T₀]
  [charted : ChartedSpace ℂ T₀]
  [mfd : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  /-- the number of marked points -/
  m : ℕ
  /-- their orders -/
  κ : Fin m → ℕ
  /-- the marked points -/
  q₀ : Fin m → T₀
  /-- the complex structure and the holomorphic form -/
  β : TranslationStructure T₀ q₀ κ
  inj : Injective q₀

attribute [instance] TranslationSurface.top TranslationSurface.t2 TranslationSurface.compact
  TranslationSurface.conn TranslationSurface.charted TranslationSurface.mfd

/-- (D) a marked surface of area one as a translation surface -/
def _root_.RationalBilliards.Sat19.MarkedSurface.toTranslationSurface (Z : MarkedSurface) :
    TranslationSurface := ⟨Z.T₀, Z.m, Z.κ, Z.q₀, Z.β, Z.inj⟩

/-- (D) `N_Z(L)`, the number of cylinders of circumference at most `L` (tex 259–264) -/
noncomputable def TranslationSurface.N (Z : TranslationSurface) (L : ℝ) : ℕ∞ :=
  Sat18Cnt.cylCount Z.β L

/-- (D) **the cover associated with a class** `χ : π₁(Z, x₀) → ℤ/p` (tex 6118–6121): `ℤ/p` acts on
the connected surface `W` with quotient map `f : W → Z`, a covering map, and the lift of a loop `γ`
at `x₀` ends at the translate by `χ(γ)` of its start; the marked points of `W` are the points over
those of `Z`, and off them `f` is differentiable and pulls the form of `Z` back to that of `W` -/
structure IsCoverOfClass {Z : TranslationSurface} {p : ℕ} {x₀ : Z.T₀} (χ : Hm x₀ p)
    (W : TranslationSurface) (f : W.T₀ → Z.T₀) : Prop where
  deck : ∃ _ : AddAction (ZMod p) W.T₀, IsAddQuotientCoveringMap f (ZMod p) ∧
    ∀ (γ : Path x₀ x₀) (Γ : C(I, W.T₀)), f ∘ Γ = γ → Γ 1 = (χ (.of (.mk γ))).toAdd +ᵥ Γ 0
  marked : f ⁻¹' range Z.q₀ = range W.q₀
  mdifferentiableAt : ∀ x, x ∉ range W.q₀ → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  form : ∀ x, x ∉ range W.q₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
    Z.β.complexCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = W.β.complexCovector x v

/-- the cover is an unbranched covering of degree `p` -/
theorem IsCoverOfClass.covering {Z : TranslationSurface} {p : ℕ} {x₀ : Z.T₀} {χ : Hm x₀ p}
    {W : TranslationSurface} {f : W.T₀ → Z.T₀} (h : IsCoverOfClass χ W f) :
    IsCoveringMap f ∧ ∀ y, Nat.card (f ⁻¹' {y}) = p := by
  obtain ⟨_, hf, -⟩ := h.deck
  refine ⟨hf.isCoveringMap, fun y => ?_⟩
  obtain ⟨w, hw⟩ := hf.surjective y
  exact (Nat.card_congr (hf.fiberEquivAddGroup ⟨w, hw⟩)).trans (Nat.card_zmod p)

variable (Z : TranslationSurface)

/-- a surface is glued from squares, as a surface; the genus is the same -/
theorem exists_squares (hm : 0 < Z.m) : ∃ (a : TranslationStructure Z.T₀ Z.q₀ Z.κ)
    (𝓛 : FlatLoc Z.T₀ (range Z.q₀)), Nonempty (Tile a 𝓛) := by
  obtain ⟨b, M, -, hG⟩ := exists_gauss_seq Z.inj Z.β
  obtain ⟨𝓛, h𝓛⟩ := exists_natural (scl Z.inj (M 0) (b 0))
  exact ⟨_, 𝓛, exists_tile hm (hG 0) h𝓛⟩

variable {Z} {p : ℕ} [hp : Fact p.Prime] {h : ℕ}

/-- **`H¹(Z; 𝔽_p) ≅ 𝔽_p^{2h}`** (tex 6134) -/
theorem card_classes (hg : IsAdmissibleAbelianStratum h Z.κ) (x₀ : Z.T₀) :
    Nat.card (Hm x₀ p) = p ^ (2 * h) := by
  have := pathConnected_surface Z.T₀
  obtain ⟨a, 𝓛, ⟨Q⟩⟩ := exists_squares Z hg.2.1
  have : ∀ i, ContractibleSpace (closure (Q.S.poly.piece i)) := fun i =>
    (Q.S.convex_poly i).closure.contractibleSpace (Q.S.nonempty_poly i).closure
  have h1 : 2 * h + Fintype.card Q.V = Fintype.card Q.I + 2 := by
    rw [Q.card_eq Z.inj]
    have := hg.2.2
    have := hg.1
    omega
  exact card_Hm Q.S.isTranslationSurface_poly Q.S.isPolygonal_poly Q.S.isLinked_poly
    Q.S.simpleCorners_poly (S := Q.S.poly) Q.homeo Q.S.convex_poly (Q.S.hasGenus_poly h1)

/-- **every nonzero class has a connected cover** -/
theorem exists_coverOfClass (hm : 0 < Z.m) {x₀ : Z.T₀} (χ : Hm x₀ p) (hχ : χ ≠ 1) :
    ∃ (W : TranslationSurface) (f : W.T₀ → Z.T₀), IsCoverOfClass χ W f ∧
      ∀ i j, f (W.q₀ i) = Z.q₀ j → W.κ i = Z.κ j := by
  have := pathConnected_surface Z.T₀
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨a, 𝓛, ⟨Q⟩⟩ := exists_squares Z hm
  have : ∀ i, ContractibleSpace (closure (Q.S.poly.piece i)) := fun i =>
    (Q.S.convex_poly i).closure.contractibleSpace (Q.S.nonempty_poly i).closure
  have hS := Q.S.isTranslationSurface_poly
  have hP := Q.S.isPolygonal_poly
  have hL := Q.S.isLinked_poly
  have hU := Q.S.simpleCorners_poly
  obtain ⟨x, hx, hxχ⟩ := exists_mon_eq hS hP hL hU (S := Q.S.poly) Q.homeo Q.S.convex_poly χ
  have hx' : x ∉ exactCo p hS hP hL := fun h => hχ (by
    rw [← hxχ]; exact (mon_eq_one_iff hS hP hL hU _ Q.S.convex_poly hx).2 h)
  have H := geoSys_cyclicCover hS hP hL Q.geo ⟨x, hx, hx'⟩
  let E : Type := Surf (Q.S.poly.cyclicCover (ofSide x))
  have : T2Space E := inferInstanceAs (T2Space H.Space)
  have : CompactSpace E := inferInstanceAs (CompactSpace H.Space)
  have : ConnectedSpace E := inferInstanceAs (ConnectedSpace H.Space)
  have hf := isCovering_cv hS hP hL hU (S := Q.S.poly) Q.homeo hx
  obtain ⟨c, mf, m', κ', q, b, hinj, h1, h2, h3⟩ :=
    exists_coverStructure (E := E) Z.inj Z.β (f := cv (S := Q.S.poly) Q.homeo x) hf
  refine ⟨⟨E, m', κ', q, b, hinj⟩, cv (S := Q.S.poly) Q.homeo x, ⟨?_, h1,
    fun y hy => (h2 y hy).1.mdifferentiableAt one_ne_zero, fun y hy v =>
      (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h2 y hy).2).symm⟩, h3⟩
  refine ⟨inferInstanceAs (AddAction (ZMod p) (Surf _)), hf, fun γ Γ hΓ => ?_⟩
  rw [← hxχ]
  exact mon_spec hf γ Γ hΓ

section Count

variable {𝓛 : FlatLoc Z.T₀ (range Z.q₀)}

/-- the lifts of the core curve move their ends by the value of the class -/
lemma mon_core [PathConnectedSpace Z.T₀] {c : Cylinder Z.β} (K : Core 𝓛 c) {E : Type*}
    [TopologicalSpace E] [AddAction (ZMod p) E] {f : E → Z.T₀}
    (hf : IsAddQuotientCoveringMap f (ZMod p)) (x₀ : Z.T₀) (Γ : ℝ → E) (hΓ : Continuous Γ)
    (h : ∀ t, f (Γ t) = K.loop t) : Γ 1 = along K.loopC (mon hf x₀) 0 1 +ᵥ Γ 0 := by
  obtain ⟨T, hT, hT'⟩ := exists_transport hf x₀
  obtain ⟨k, hk⟩ := hf.apply_eq_iff_mem_orbit.1 ((h 0).trans (hT (K.loop 0)).symm)
  have hk : k +ᵥ T (K.loop 0) = Γ 0 := hk
  let Γ' : C(I, E) := ⟨fun t => Γ (0 + t * (1 - 0)), hΓ.comp (by fun_prop)⟩
  have h1 := hT' ((tpath 0 1).map K.loopC.continuous) Γ' (funext fun t => h _) k (by
    change Γ (0 + ((0 : I) : ℝ) * (1 - 0)) = k +ᵥ T (K.loop 0)
    rw [hk]; congr 1; simp)
  have h2 : Γ' 1 = Γ 1 := by change Γ (0 + ((1 : I) : ℝ) * (1 - 0)) = _; congr 1; simp
  have h3 : T (K.loopC 1) = T (K.loop 0) := congrArg T K.loop_one
  rw [h2, h3, ← vadd_vadd, hk] at h1
  rw [h1]; unfold along
  rw [patch_eq K.loopC (tpath 0 1)]

/-- **the cylinders of the cover** (tex 6137–6147): a cylinder with `χ(γ) = 0` has `p` lifts of the
same circumference, one with `χ(γ) ≠ 0` has one, of `p` times the circumference -/
theorem count_coverOfClass [PathConnectedSpace Z.T₀] (hm : 0 < Z.m) (h𝓛 : IsNatural Z.β 𝓛)
    (K : ∀ c : Cylinder Z.β, Core 𝓛 c) {x₀ : Z.T₀} {χ : Hm x₀ p} {W : TranslationSurface}
    {f : W.T₀ → Z.T₀} (hW : IsCoverOfClass χ W f) (R : ℝ) :
    W.N R < ⊤ ∧ (W.N R).toNat =
      p * {c : Cylinder Z.β | along (K c).loopC χ 0 1 = 0 ∧ ‖c.vec‖ ≤ R}.ncard +
        {c : Cylinder Z.β | along (K c).loopC χ 0 1 ≠ 0 ∧ ‖c.vec‖ ≤ R / p}.ncard := by
  obtain ⟨⟨act, hf, hmon⟩, hmk, hdiff, hform⟩ := hW
  have hχ : mon hf x₀ = χ := mon_eq_of hf hmon
  have hm' : Nonempty (Fin Z.m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin W.m) := by
    obtain ⟨x, hx⟩ := hf.surjective (Z.q₀ ⟨0, hm⟩)
    have h3 : x ∈ range W.q₀ := by rw [← hmk]; exact ⟨_, hx.symm⟩
    obtain ⟨i, -⟩ := h3
    exact ⟨i⟩
  have hPl : Pulls W.β Z.β f 1 :=
    ⟨one_pos, hf.isCoveringMap.continuous, hmk, hdiff, fun x hx v => by
      rw [hform x hx v, Complex.ofReal_one, one_mul]⟩
  have h1 := ncard_cover hf hPl K h𝓛 (M := fun c => along (K c).loopC χ 0 1)
    (fun c Γ hΓ h => by rw [← hχ]; exact mon_core (K c) hf x₀ Γ hΓ h)
    (finite_cylinders Z.inj Z.β) R
  rw [div_one] at h1
  exact ⟨h1.1.encard_lt_top, h1.2⟩

end Count

/-! ### How many classes vanish on a core curve -/

section Classes

variable [PathConnectedSpace Z.T₀] {x₀ : Z.T₀}

/-- (D) the value on a part of a path as a homomorphism of the group of classes -/
noncomputable def ev (g : C(ℝ, Z.T₀)) (x₀ : Z.T₀) (p : ℕ) : Hm x₀ p →* Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun χ => .ofAdd (along g χ 0 1)) fun χ χ' => by
    rw [← ofAdd_add]; exact congrArg Multiplicative.ofAdd (val_mul χ χ' _)

/-- "the classes `χ` with `χ(γ) = 0` form a hyperplane" (tex 6133–6135) -/
lemma ncard_ker (hg : IsAdmissibleAbelianStratum h Z.κ) {g : C(ℝ, Z.T₀)}
    (hne : ∃ χ : Hm x₀ p, along g χ 0 1 ≠ 0) :
    {χ : Hm x₀ p | along g χ 0 1 = 0}.ncard = p ^ (2 * h - 1) := by
  have h1 : (ev g x₀ p).range = ⊤ := by
    have h2 : Nat.card (Multiplicative (ZMod p)) = p := Nat.card_zmod p
    have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨by rw [h2]; exact hp.out⟩
    refine (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_left fun h3 => ?_
    obtain ⟨χ, hχ⟩ := hne
    have h4 : ev g x₀ p χ ∈ (ev g x₀ p).range := ⟨χ, rfl⟩
    rw [h3, Subgroup.mem_bot] at h4
    exact hχ (Multiplicative.ofAdd.injective h4)
  have h2 := (ev g x₀ p).ker.card_mul_index
  rw [Subgroup.index_ker, h1, Nat.card_congr Subgroup.topEquiv.toEquiv,
    show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p, card_classes hg] at h2
  have h3 : Nat.card (ev g x₀ p).ker = {χ : Hm x₀ p | along g χ 0 1 = 0}.ncard := by
    rw [← Nat.card_coe_set_eq]; rfl
  rw [h3] at h2
  have h4 : p ^ (2 * h) = p ^ (2 * h - 1) * p := by
    rw [← pow_succ]; congr 1; have := hg.1; omega
  exact Nat.eq_of_mul_eq_mul_right hp.out.pos (h2.trans h4)

omit [PathConnectedSpace Z.T₀] in
/-- there are `p^{2h} - 1` nonzero classes -/
lemma card_nonzero (hg : IsAdmissibleAbelianStratum h Z.κ) [Fintype {χ : Hm x₀ p // χ ≠ 1}] :
    (Fintype.card {χ : Hm x₀ p // χ ≠ 1} : ℝ) = (p : ℝ) ^ (2 * h) - 1 := by
  classical
  have h1 : Nat.card (Hm x₀ p) ≠ 0 := by
    rw [card_classes hg]; exact pow_ne_zero _ hp.out.ne_zero
  have := Nat.finite_of_card_ne_zero h1
  have := Fintype.ofFinite (Hm x₀ p)
  have h2 : Fintype.card {χ : Hm x₀ p // χ ≠ 1} + 1 = p ^ (2 * h) := by
    rw [← card_classes hg (x₀ := x₀), Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    have : 0 < Fintype.card (Hm x₀ p) := Fintype.card_pos
    omega
  have h3 : (Fintype.card {χ : Hm x₀ p // χ ≠ 1} : ℝ) + 1 = (p : ℝ) ^ (2 * h) := by
    exact_mod_cast h2
  linarith

/-- **"the probability that `χ(γ) = 0` is `β`"** (tex 6135–6136) -/
theorem ncard_zero (hg : IsAdmissibleAbelianStratum h Z.κ) {g : C(ℝ, Z.T₀)}
    (hne : ∃ χ : Hm x₀ p, along g χ 0 1 ≠ 0) [Fintype {χ : Hm x₀ p // χ ≠ 1}] :
    ({j : {χ : Hm x₀ p // χ ≠ 1} | along g j.1 0 1 = 0}.ncard : ℝ) =
      ((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1) *
        Fintype.card {χ : Hm x₀ p // χ ≠ 1} := by
  have h0 : Nat.card (Hm x₀ p) ≠ 0 := by
    rw [card_classes hg]; exact pow_ne_zero _ hp.out.ne_zero
  have := Nat.finite_of_card_ne_zero h0
  have h1 : (Subtype.val '' {j : {χ : Hm x₀ p // χ ≠ 1} | along g j.1 0 1 = 0}) =
      {χ : Hm x₀ p | along g χ 0 1 = 0} \ {1} := by
    ext χ
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨χ, h2⟩, h1, rfl⟩
  have h2 : (1 : Hm x₀ p) ∈ {χ : Hm x₀ p | along g χ 0 1 = 0} := rfl
  have h3 := ncard_sdiff_singleton_add_one h2 (toFinite _)
  rw [← h1, ncard_image_of_injective _ Subtype.val_injective, ncard_ker hg hne] at h3
  have h4 : ({j : {χ : Hm x₀ p // χ ≠ 1} | along g j.1 0 1 = 0}.ncard : ℝ) + 1 =
      (p : ℝ) ^ (2 * h - 1) := by exact_mod_cast h3
  have h5 : (1 : ℝ) < (p : ℝ) ^ (2 * h) := one_lt_pow₀ (by exact_mod_cast hp.out.one_lt)
    (by have := hg.1; omega)
  rw [card_nonzero hg, div_mul_cancel₀ _ (by linarith)]
  linarith

/-- double counting -/
lemma sum_ncard_of {J α : Type*} [Fintype J] {U : Set α} (hU : U.Finite) (V : J → α → Prop) {b : ℝ}
    (hV : ∀ F, ({j | V j F}.ncard : ℝ) = b) :
    ∑ j, ({F | V j F ∧ F ∈ U}.ncard : ℝ) = b * U.ncard := by
  classical
  have h1 : ∀ j, ({F | V j F ∧ F ∈ U}.ncard : ℝ) =
      ∑ F ∈ hU.toFinset, if V j F then (1 : ℝ) else 0 := fun j => by
    rw [Finset.sum_boole, ← ncard_coe_finset]
    congr 2
    ext F
    simp [and_comm]
  have h2 : ∀ F, (∑ j, if V j F then (1 : ℝ) else 0) = b := fun F => by
    rw [← hV F, Finset.sum_boole, ← ncard_coe_finset]
    congr 2
    ext j
    simp
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [h2, Finset.sum_const, nsmul_eq_mul]
  rw [ncard_eq_toFinset_card U hU, mul_comm]

/-- **the average over the covers of the nonzero classes** (tex 6149–6151):
`𝔼_χ N_{Z_χ}(R) = p β N_Z(R) + (1 - β) N_Z(R/p)` -/
theorem average_covers (hg : IsAdmissibleAbelianStratum h Z.κ)
    [Fintype {χ : Hm x₀ p // χ ≠ 1}] {W : {χ : Hm x₀ p // χ ≠ 1} → TranslationSurface}
    {f : ∀ χ, (W χ).T₀ → Z.T₀} (hW : ∀ χ, IsCoverOfClass χ.1 (W χ) (f χ)) (R : ℝ) :
    ∑ χ, (((W χ).N R).toNat : ℝ) = Fintype.card {χ : Hm x₀ p // χ ≠ 1} *
      (p * (((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1)) * (Z.N R).toNat +
        (1 - ((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1)) * (Z.N (R / p)).toNat) := by
  have hm : Nonempty (Fin Z.m) := ⟨⟨0, hg.2.1⟩⟩
  obtain ⟨𝓛, h𝓛⟩ := exists_natural Z.β
  let K : ∀ c : Cylinder Z.β, Core 𝓛 c := fun c => Classical.choice (exists_core h𝓛 c)
  have hne : ∀ c, ∃ χ : Hm x₀ p, along (K c).loopC χ 0 1 ≠ 0 := fun c =>
    (K c).exists_ne Z.inj h𝓛 x₀
  set β := ((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1) with hβ
  set M : ℝ := (Fintype.card {χ : Hm x₀ p // χ ≠ 1} : ℝ) with hM
  have h1 := sum_ncard_of (J := {χ : Hm x₀ p // χ ≠ 1}) (finite_cylinders Z.inj Z.β R)
    (fun j c => along (K c).loopC j.1 0 1 = 0) fun c => ncard_zero hg (hne c)
  have h2 := sum_ncard_of (J := {χ : Hm x₀ p // χ ≠ 1}) (finite_cylinders Z.inj Z.β (R / p))
    (fun j c => along (K c).loopC j.1 0 1 ≠ 0) (b := (1 - β) * M) fun c => by
      have h3 := ncard_add_ncard_compl {j : {χ : Hm x₀ p // χ ≠ 1} |
        along (K c).loopC j.1 0 1 = 0}
      rw [Nat.card_eq_fintype_card] at h3
      have h5 : ({j : {χ : Hm x₀ p // χ ≠ 1} | along (K c).loopC j.1 0 1 = 0}.ncard : ℝ) +
          {j : {χ : Hm x₀ p // χ ≠ 1} | along (K c).loopC j.1 0 1 ≠ 0}.ncard = M := by
        rw [hM]; exact_mod_cast h3
      rw [ncard_zero hg (hne c)] at h5
      linear_combination h5
  have h3 : ∀ χ : {χ : Hm x₀ p // χ ≠ 1}, (((W χ).N R).toNat : ℝ) =
      p * ({c : Cylinder Z.β | along (K c).loopC χ.1 0 1 = 0 ∧
        c ∈ {c : Cylinder Z.β | ‖c.vec‖ ≤ R}}.ncard : ℝ) +
      ({c : Cylinder Z.β | along (K c).loopC χ.1 0 1 ≠ 0 ∧
        c ∈ {c : Cylinder Z.β | ‖c.vec‖ ≤ R / p}}.ncard : ℝ) := fun χ => by
    exact_mod_cast (count_coverOfClass hg.2.1 h𝓛 K (hW χ) R).2
  rw [Finset.sum_congr rfl fun χ _ => h3 χ, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  change _ = M * (p * β * ({c : Cylinder Z.β | ‖c.vec‖ ≤ R}.ncard : ℝ) +
    (1 - β) * ({c : Cylinder Z.β | ‖c.vec‖ ≤ R / p}.ncard : ℝ))
  ring

end Classes

end Sat22
end RationalBilliards
