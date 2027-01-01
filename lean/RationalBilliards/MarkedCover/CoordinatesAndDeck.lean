/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.Sheets
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The marked cover: coordinates, deck group and local form

Paper, tex 757–782, 985–1012, 2184–2204.  For one type `(W, Ω, k₀)` (`MarkedCover/Sheets.lean`) the
marked cover `MT = MtSet M W Ω k k₀` has

* linear coordinates of `W` (`LinModel`: `W ≅ ℝ^N × ℝ^r`, the second factor is `K = W ∩ R`, where
  `R ⊆ rad Ω` is the space of the coboundaries), constructed in `exists_linModel`;
* the lifted action `actM`, the deck action of `Stab W Ω k₀`, and the deck matrices `rho`;
* `branch_deck`: two marked points over one point with one germ of `M` differ by a deck
  transformation (tex 1004–1010, 2184–2187);
* `chart_form`: the tie with the period charts (tex 2187–2188).
-/

open Set Filter Topology Matrix
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat19Com

open Dynamics

/-! ### Linear coordinates -/

/-- **linear coordinates of the row tangent space `W`**: `W ≅ ℝ^N × ℝ^r`, the second factor being
the relative kernel `K = W ∩ R`, and the matrix `J` of `Ω` on the first (tex 768–775).  `R`, the
space of the coboundaries `ker (H¹(S, Σ; ℝ) → H¹(S; ℝ))`, lies in the radical of `Ω` -/
structure LinModel {d : ℕ} (W : Submodule ℝ (Fin d → ℝ))
    (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ) (R : Submodule ℝ (Fin d → ℝ)) where
  N : ℕ
  r : ℕ
  dV : ℕ
  adapt : (Fin dV → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) × (Fin r → ℝ)
  J : Matrix (Fin N) (Fin N) ℝ
  inc : (Fin dV → ℝ) →ₗ[ℝ] (Fin d → ℝ)
  linv : (Fin d → ℝ) →ₗ[ℝ] (Fin dV → ℝ)
  linv_inc : ∀ v, linv (inc v) = v
  inc_mem : ∀ v, inc v ∈ W
  inc_linv : ∀ w ∈ W, inc (linv w) = w
  om : ∀ v w, Om (inc v) (inc w) = (adapt v).1 ⬝ᵥ (J *ᵥ (adapt w).1)
  ker : ∀ v, (adapt v).1 = 0 ↔ inc v ∈ R
  rad : ∀ v ∈ R, ∀ u, Om v u = 0

theorem exists_linModel {d : ℕ} (W : Submodule ℝ (Fin d → ℝ))
    (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ) (hOm : ∀ v, Om v v = 0)
    (R : Submodule ℝ (Fin d → ℝ)) (hR : ∀ v ∈ R, ∀ u, Om v u = 0) :
    Nonempty (LinModel W Om R) := by
  have hanti : ∀ u v, Om u v = -Om v u := fun u v => by
    have h := hOm (u + v)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hOm, hOm] at h
    linarith
  let K₀ : Submodule ℝ W := R.comap W.subtype
  obtain ⟨C, hC⟩ := K₀.exists_isCompl
  have hf1 : Module.Free ℝ C := Module.Free.of_divisionRing ℝ C
  have hf2 : Module.Free ℝ K₀ := Module.Free.of_divisionRing ℝ K₀
  let N := Module.finrank ℝ C
  let r := Module.finrank ℝ K₀
  let bC := (Module.finBasis ℝ C).equivFun
  let bK := (Module.finBasis ℝ K₀).equivFun
  let ad : (Fin (N + r) → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) × (Fin r → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin N) (Fin r) ℝ ℝ)
  let E : ((Fin N → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] W :=
    (LinearEquiv.prodCongr bC.symm bK.symm).trans (Submodule.prodEquivOfIsCompl C K₀ hC.symm)
  let F : (Fin (N + r) → ℝ) ≃ₗ[ℝ] W := ad.trans E
  obtain ⟨lw, hlw⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hE : ∀ a z, ((E (a, z) : W) : Fin d → ℝ) = ((bC.symm a : C) : W) + ((bK.symm z : K₀) : W) :=
    fun a z => rfl
  have hK : ∀ z u, Om ((bK.symm z : K₀) : W) u = 0 := fun z u =>
    hR _ (bK.symm z).2 u
  let B : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    Om.compl₁₂ (W.subtype ∘ₗ C.subtype ∘ₗ bC.symm.toLinearMap)
      (W.subtype ∘ₗ C.subtype ∘ₗ bC.symm.toLinearMap)
  refine ⟨⟨N, r, N + r, ad, LinearMap.toMatrix₂' ℝ B, W.subtype ∘ₗ F.toLinearMap,
    F.symm.toLinearMap ∘ₗ lw, fun v => ?_, fun v => (F v).2, fun w hw => ?_, fun v w => ?_,
    fun v => ?_, hR⟩⟩
  · have h1 : lw (W.subtype (F v)) = F v := LinearMap.congr_fun hlw (F v)
    show F.symm (lw (W.subtype (F v))) = v
    rw [h1, F.symm_apply_apply]
  · have h1 : lw (W.subtype ⟨w, hw⟩) = ⟨w, hw⟩ := LinearMap.congr_fun hlw ⟨w, hw⟩
    show ((F (F.symm (lw w)) : W) : Fin d → ℝ) = w
    rw [F.apply_symm_apply]
    exact congrArg Subtype.val h1
  · have h1 : ∀ v, ((F v : W) : Fin d → ℝ) =
        ((bC.symm (ad v).1 : C) : W) + ((bK.symm (ad v).2 : K₀) : W) := fun v => hE _ _
    show Om ((F v : W) : Fin d → ℝ) ((F w : W) : Fin d → ℝ) = _
    rw [h1, h1, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hK, hK,
      hanti _ ((bK.symm (ad w).2 : K₀) : W), hK, neg_zero, add_zero, add_zero, add_zero]
    have h2 := Matrix.toLinearMap₂'_apply' (LinearMap.toMatrix₂' ℝ B) (ad v).1 (ad w).1
    rw [Matrix.toLinearMap₂'_toMatrix'] at h2
    exact h2
  · have h1 : ((F v : W) : Fin d → ℝ) =
        ((bC.symm (ad v).1 : C) : W) + ((bK.symm (ad v).2 : K₀) : W) := hE _ _
    have hKR : (((bK.symm (ad v).2 : K₀) : W) : Fin d → ℝ) ∈ R := (bK.symm (ad v).2).2
    show (ad v).1 = 0 ↔ ((F v : W) : Fin d → ℝ) ∈ R
    constructor
    · intro h
      rw [h1, h, map_zero, Submodule.coe_zero, Submodule.coe_zero, zero_add]; exact hKR
    · intro h
      have h2 : ((bC.symm (ad v).1 : C) : W) ∈ K₀ := by
        rw [h1] at h
        exact (R.add_mem_iff_left hKR).1 h
      have h4 := (Submodule.disjoint_def.1 hC.symm.disjoint) _ (bC.symm (ad v).1).2 h2
      have h5 : bC.symm (ad v).1 = 0 := Subtype.ext h4
      exact bC.symm.map_eq_zero_iff.1 h5

namespace LinModel

variable {d : ℕ} {W : Submodule ℝ (Fin d → ℝ)} {Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ}
  {R : Submodule ℝ (Fin d → ℝ)} (L : LinModel W Om R)

lemma inc_injective : Function.Injective L.inc := Function.LeftInverse.injective L.linv_inc

/-- the rows in the coordinates of `W` -/
def co (z : PeriodSpace d) : (Fin L.dV → ℝ) × (Fin L.dV → ℝ) := (L.linv z.1, L.linv z.2)

/-- the rows of a pair of coordinate vectors -/
def ic (q : (Fin L.dV → ℝ) × (Fin L.dV → ℝ)) : PeriodSpace d := (L.inc q.1, L.inc q.2)

lemma co_ic (q : (Fin L.dV → ℝ) × (Fin L.dV → ℝ)) : L.co (L.ic q) = q :=
  Prod.ext (L.linv_inc _) (L.linv_inc _)

lemma ic_co {z : PeriodSpace d} (hz : z ∈ complexifiedSubspace W) : L.ic (L.co z) = z :=
  Prod.ext (L.inc_linv _ hz.1) (L.inc_linv _ hz.2)

lemma ic_mem (q : (Fin L.dV → ℝ) × (Fin L.dV → ℝ)) : L.ic q ∈ complexifiedSubspace W :=
  ⟨L.inc_mem _, L.inc_mem _⟩

lemma continuous_co : Continuous L.co :=
  (L.linv.continuous_of_finiteDimensional.comp continuous_fst).prodMk
    (L.linv.continuous_of_finiteDimensional.comp continuous_snd)

lemma continuous_ic : Continuous L.ic :=
  (L.inc.continuous_of_finiteDimensional.comp continuous_fst).prodMk
    (L.inc.continuous_of_finiteDimensional.comp continuous_snd)

/-- the coordinates carry the neighbourhoods in the area-one locus of `W ⊗ ℝ²` to those in the
area-one locus of the coordinate space -/
lemma map_co_nhds {z : PeriodSpace d} (hz : z ∈ complexifiedSubspace W) :
    Filter.map L.co (𝓝[{z | z ∈ complexifiedSubspace W ∧ Om z.1 z.2 = 1}] z) =
      𝓝[{q | (L.adapt q.1).1 ⬝ᵥ (L.J *ᵥ (L.adapt q.2).1) = 1}] (L.co z) := by
  have hemb : IsInducing L.ic :=
    IsInducing.of_comp L.continuous_ic L.continuous_co (by
      rw [show L.co ∘ L.ic = id from funext L.co_ic]; exact IsInducing.id)
  have h1 := hemb.map_nhdsWithin_eq
    {q | (L.adapt q.1).1 ⬝ᵥ (L.J *ᵥ (L.adapt q.2).1) = 1} (L.co z)
  rw [L.ic_co hz] at h1
  have h2 : L.ic '' {q | (L.adapt q.1).1 ⬝ᵥ (L.J *ᵥ (L.adapt q.2).1) = 1} =
      {z | z ∈ complexifiedSubspace W ∧ Om z.1 z.2 = 1} := by
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨L.ic_mem q, (L.om _ _).trans hq⟩
    · rintro ⟨hw, h3⟩
      refine ⟨L.co w, ?_, L.ic_co hw⟩
      have h4 := L.om (L.co w).1 (L.co w).2
      have h5 : (L.inc (L.co w).1, L.inc (L.co w).2) = w := L.ic_co hw
      have h6 : L.inc (L.co w).1 = w.1 := congrArg Prod.fst h5
      have h7 : L.inc (L.co w).2 = w.2 := congrArg Prod.snd h5
      rw [h6, h7, h3] at h4
      exact h4.symm
  rw [← h2, ← h1, Filter.map_map, show L.co ∘ L.ic = id from funext L.co_ic, Filter.map_id]

/-- the matrix of a linear bijection that preserves `W` in the coordinates of `W` -/
def res (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (hT : ∀ v, T v ∈ W ↔ v ∈ W) :
    (Fin L.dV → ℝ) ≃ₗ[ℝ] (Fin L.dV → ℝ) where
  toFun v := L.linv (T (L.inc v))
  map_add' u v := by simp only [map_add]
  map_smul' c v := by simp only [map_smul, RingHom.id_apply]
  invFun v := L.linv (T.symm (L.inc v))
  left_inv v := by
    show L.linv (T.symm (L.inc (L.linv (T (L.inc v))))) = v
    rw [L.inc_linv _ ((hT _).2 (L.inc_mem v)), T.symm_apply_apply, L.linv_inc]
  right_inv v := by
    have h : T.symm (L.inc v) ∈ W := by rw [← hT, T.apply_symm_apply]; exact L.inc_mem v
    show L.linv (T (L.inc (L.linv (T.symm (L.inc v))))) = v
    rw [L.inc_linv _ h, T.apply_symm_apply, L.linv_inc]

lemma inc_res (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (hT : ∀ v, T v ∈ W ↔ v ∈ W)
    (v : Fin L.dV → ℝ) : L.inc (L.res T hT v) = T (L.inc v) :=
  L.inc_linv _ ((hT _).2 (L.inc_mem v))

end LinModel

/-! ### The cover -/

section MT

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  {M : Set (unitAreaLocus A)} {W : Submodule ℝ (Fin d → ℝ)}
  {Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ} {E : Type} [MulAction (GZ d) E]
  {k : Fr d X → E} {k₀ : E} {n : ℕ}
  {R : Submodule ℝ (Fin d → ℝ)}

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] [MulAction (GZ d) E] in
lemma MtSet.area {p : Fr d X} (hp : p ∈ MtSet M W Om k k₀) : A p.base = 1 := by
  obtain ⟨⟨f, x, h, rfl, hs⟩, -⟩ := hp; exact hs.1

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] [MulAction (GZ d) E] in
lemma MtSet.mem {p : Fr d X} (hp : p ∈ MtSet M W Om k k₀) :
    (⟨p.base, MtSet.area hp⟩ : unitAreaLocus A) ∈ M := by
  obtain ⟨⟨f, x, h, rfl, hs⟩, -⟩ := hp; exact hs.mem

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] [MulAction (GZ d) E] in
lemma MtSet.dv_mem {p : Fr d X} (hp : p ∈ MtSet M W Om k k₀) :
    p.dv ∈ complexifiedSubspace W := by
  obtain ⟨⟨f, x, h, rfl, hs⟩, -⟩ := hp; exact hs.2.1

omit [MulAction (GZ d) E] in
/-- a locally constant datum of the marked points is constant along the lifted action -/
lemma k_act (hP : IsIntegralPeriodManifold d X A) (hk : IsLocallyConstant k) (h : SL(2, ℝ))
    (p : Fr d X) : k (Fr.act hP h p) = k p := by
  have := connectedSpace_sl2
  have hc : Continuous fun h : SL(2, ℝ) => Fr.act hP h p :=
    Continuous.comp (g := fun q : SL(2, ℝ) × Fr d X => Fr.act hP q.1 q.2)
      (f := fun h => (h, p)) (Fr.continuous_act hP) (by fun_prop)
  have h1 : IsLocallyConstant (k ∘ fun h : SL(2, ℝ) => Fr.act hP h p) := hk.comp_continuous hc
  have h2 : k (Fr.act hP h p) = k (Fr.act hP 1 p) := h1.apply_eq_of_preconnectedSpace h 1
  rw [h2, Fr.act_one]

omit [MulAction (GZ d) E] in
/-- **the lifted action preserves the marked cover** -/
lemma act_mem (H : Setting d M n Om) (hk : IsLocallyConstant k) (h : SL(2, ℝ)) {p : Fr d X}
    (hp : p ∈ MtSet M W Om k k₀) : Fr.act H.period h p ∈ MtSet M W Om k k₀ := by
  obtain ⟨⟨f, x, hf, rfl, hs⟩, hk0⟩ := hp
  exact ⟨⟨ac h f, h • x, hf.act H.period h, rfl, hs.act H.period H.alt H.inv h⟩,
    (k_act H.period hk h _).trans hk0⟩

/-- **the lifted action of `SL(2, ℝ)` on the marked cover** (tex 989–990) -/
@[reducible] noncomputable def actM (H : Setting d M n Om) (hk : IsLocallyConstant k) :
    MulAction SL(2, ℝ) (MtSet M W Om k k₀) where
  smul h p := ⟨Fr.act H.period h p.1, act_mem H hk h p.2⟩
  one_smul p := Subtype.ext (Fr.act_one H.period p.1)
  mul_smul h h' p := Subtype.ext (Fr.act_mul H.period h h' p.1)

/-- **the deck action** -/
@[reducible] noncomputable def deckM (hks : ∀ (S : GZ d) p, k (S • p) = S • k p) :
    MulAction (Stab W Om k₀) (MtSet M W Om k k₀) where
  smul S p := ⟨(S : GZ d) • p.1, smul_mem_MtSet hks S.2 p.2⟩
  one_smul p := Subtype.ext (one_smul _ p.1)
  mul_smul S T p := Subtype.ext (mul_smul (S : GZ d) (T : GZ d) p.1)

/-- **the deck matrices** (tex 2187) -/
noncomputable def rho (L : LinModel W Om R) :
    Stab W Om k₀ →* ((Fin L.dV → ℝ) ≃ₗ[ℝ] (Fin L.dV → ℝ)) where
  toFun S := L.res (gl d S) S.2.1
  map_one' := LinearEquiv.ext fun v => L.inc_injective (by
    rw [L.inc_res]; exact gl_one_apply _)
  map_mul' S T := LinearEquiv.ext fun v => L.inc_injective (by
    rw [L.inc_res, mul_apply_eq_comp, L.inc_res, L.inc_res]; exact gl_mul_apply _ _ _)

lemma inc_rho (L : LinModel W Om R) (S : Stab W Om k₀) (v : Fin L.dV → ℝ) :
    L.inc (rho L S v) = gl d (S : GZ d) (L.inc v) := L.inc_res _ S.2.1 _

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] [MulAction (GZ d) E] in
/-- **neighbourhoods in the marked cover**: near `(x, [f])` it consists of the `(y, [f])` with `y`
of
area one and rows in `W` -/
lemma eventually_MT (hk : IsLocallyConstant k) {f : X → PeriodSpace d} {x : X} {h : IsPer f x}
    (hp : Fr.mk f x h ∈ MtSet M W Om k k₀) {P : MtSet M W Om k k₀ → Prop} :
    (∀ᶠ q in 𝓝 (⟨Fr.mk f x h, hp⟩ : MtSet M W Om k k₀), P q) ↔
      ∀ᶠ y in 𝓝 x, A y = 1 → f y ∈ complexifiedSubspace W →
        ∃ h' hq, P ⟨Fr.mk f y h', hq⟩ := by
  rw [nhds_subtype_eq_comap, Filter.eventually_comap, Fr.eventually_mk]
  constructor
  · intro h1
    filter_upwards [h1, eventually_mem hk hp] with y h2 h3 h4 h5
    exact ⟨h2.choose, (h3 _).2 ⟨h4, h5⟩, h2.choose_spec _ rfl⟩
  · intro h1
    filter_upwards [h1, eventually_mem hk hp, h.eventually] with y h2 h3 h4
    refine ⟨h4, ?_⟩
    rintro ⟨q, hq⟩ rfl
    obtain ⟨h5, h6⟩ := (h3 h4).1 hq
    obtain ⟨h7, h8, h9⟩ := h2 h5 h6
    exact h9

/-- the developed rows of the marked cover, in the coordinates of `W` -/
def devM (L : LinModel W Om R) (p : MtSet M W Om k k₀) :
    (Fin L.dV → ℝ) × (Fin L.dV → ℝ) := L.co p.1.dv

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] [MulAction (GZ d) E] in
lemma ic_devM (L : LinModel W Om R) (p : MtSet M W Om k k₀) : L.ic (devM L p) = p.1.dv :=
  L.ic_co (MtSet.dv_mem p.2)

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] [MulAction (GZ d) E] in
/-- **period coordinates** (tex 768–777): the developed rows carry the neighbourhoods of a marked
point onto the neighbourhoods in the area-one locus -/
theorem map_devM_nhds (L : LinModel W Om R) (hk : IsLocallyConstant k) (p : MtSet M W Om k k₀) :
    Filter.map (devM L) (𝓝 p) =
      𝓝[{q | (L.adapt q.1).1 ⬝ᵥ (L.J *ᵥ (L.adapt q.2).1) = 1}] (devM L p) := by
  obtain ⟨p, hp⟩ := p
  induction p using Fr.ind with
  | h f x h =>
  have hs := (mem_MtSet.1 hp).1
  have h1 : Filter.map (fun q : MtSet M W Om k k₀ => q.1.dv) (𝓝 ⟨Fr.mk f x h, hp⟩) =
      𝓝[{z | z ∈ complexifiedSubspace W ∧ Om z.1 z.2 = 1}] (f x) := by
    ext O
    have e1 : O ∈ Filter.map (fun q : MtSet M W Om k k₀ => q.1.dv) (𝓝 ⟨Fr.mk f x h, hp⟩) ↔
        ∀ᶠ q in 𝓝 (⟨Fr.mk f x h, hp⟩ : MtSet M W Om k k₀), q.1.dv ∈ O := Iff.rfl
    rw [e1, eventually_MT hk hp, mem_nhdsWithin_iff_eventually, ← h.map_nhds, eventually_map]
    refine eventually_congr ?_
    filter_upwards [hs.2.2.1, eventually_mem hk hp, h.eventually] with y h2 h3 h4
    constructor
    · rintro h5 ⟨h6, h7⟩
      obtain ⟨_, _, h8⟩ := h5 (h2.trans h7) h6
      exact h8
    · intro h5 h6 h7
      exact ⟨h4, (h3 h4).2 ⟨h6, h7⟩, h5 ⟨h7, h2.symm.trans h6⟩⟩
  have h2 : (devM L : MtSet M W Om k k₀ → _) = L.co ∘ fun q => q.1.dv := rfl
  rw [h2, ← Filter.map_map, h1, L.map_co_nhds hs.2.1]
  rfl

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] [MulAction (GZ d) E] in
/-- the developed rows are locally injective -/
theorem devM_injOn (L : LinModel W Om R) (p : MtSet M W Om k k₀) :
    ∃ U ∈ 𝓝 p, InjOn (devM L) U := by
  obtain ⟨p, hp⟩ := p
  induction p using Fr.ind with
  | h f x h =>
  obtain ⟨U, hU, hinj⟩ := h.injOn
  have h1 : {q : Fr d X | ∃ y h', y ∈ U ∧ q = Fr.mk f y h'} ∈ 𝓝 (Fr.mk f x h) :=
    Fr.mem_nhds_mk.2 ((h.eventually.and hU).mono fun y h' => ⟨h'.1, y, h'.1, h'.2, rfl⟩)
  refine ⟨_, continuous_subtypeVal.continuousAt.preimage_mem_nhds h1, ?_⟩
  rintro ⟨q, hq⟩ ⟨y, h2, h3, h4⟩ ⟨q', hq'⟩ ⟨y', h2', h3', h4'⟩ e
  have h4a : q = Fr.mk f y h2 := h4
  have h4b : q' = Fr.mk f y' h2' := h4'
  have e1 := congrArg L.ic e
  rw [ic_devM, ic_devM] at e1
  have e2 : q.dv = q'.dv := e1
  rw [h4a, h4b] at e2
  obtain rfl := hinj h3 h3' e2
  exact Subtype.ext (h4a.trans h4b.symm)

/-- **two marked points over one point of `M` with one germ of `M` differ by a deck
transformation** (tex 1004–1010, 2184–2187) -/
theorem branch_deckM (H : Setting d M n Om)
    (hk : IsLocallyConstant k) (hks : ∀ (S : GZ d) p, k (S • p) = S • k p)
    (p p' : MtSet M W Om k k₀) (h : p.1.base = p'.1.base)
    (hg : ∀ O : Set X, (∀ᶠ q in 𝓝 p, q.1.base ∈ O) → ∀ᶠ q in 𝓝 p', q.1.base ∈ O) :
    ∃ S : Stab W Om k₀, (S : GZ d) • p.1 = p'.1 := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨p', hp'⟩ := p'
  obtain ⟨S, hS⟩ := Fr.exists_smul H.period (p := p) (p' := p') h
  subst hS
  refine ⟨⟨S, ?_⟩, rfl⟩
  induction p using Fr.ind with
  | h f x hf =>
  have hs := (mem_MtSet.1 hp).1
  have hp2 : Fr.mk (fun y => pm (gl d S) (f y)) x (hf.smulZ S) ∈ MtSet M W Om k k₀ := hp'
  have hs' := (mem_MtSet.1 hp2).1
  have hO := om_of_area hf hs.2.2.1 hs'.2.2.1
  -- the germ: near `x`, rows in `S⁻¹ W` are rows in `W`
  have h1 := hg {y | f y ∈ complexifiedSubspace W} ((eventually_MT hk hp).2 (by
    filter_upwards [eventually_mem hk hp, hf.eventually] with y h2 h3 h4 h5
    exact ⟨h3, (h2 h3).2 ⟨h4, h5⟩, h5⟩))
  have h2 := (eventually_MT hk hp2).1 h1
  have h3 : W.comap (gl d S).toLinearMap ≤ W := by
    have h4 : f x ∈ complexifiedSubspace (W.comap (gl d S).toLinearMap) := hs'.2.1
    have h5 : Om (f x).1 (f x).2 = 1 := by rw [← hs.2.2.1.self_of_nhds]; exact hs.1
    obtain ⟨-, h6⟩ := exists_le_of_near (ι := Fin 1) Om (V := fun _ => W) h4 h5 (by
      rw [← hf.map_nhds, eventually_map]
      filter_upwards [h2, hs.2.2.1] with y h7 h8 h9 h10
      obtain ⟨_, _, h11⟩ := h7 (h8.trans h10) h9
      exact ⟨0, h11⟩)
    exact h6
  have h4 : W.comap (gl d S).toLinearMap = W :=
    Submodule.eq_of_le_of_finrank_eq h3 (LinearEquiv.finrank_eq ((gl d S).ofSubmodule' W))
  refine ⟨fun v => ?_, hO, ?_⟩
  · have := SetLike.ext_iff.1 h4 v; exact this
  · have h5 := hks S (Fr.mk f x hf)
    rw [hp'.2, hp.2] at h5
    exact h5.symm

omit [MulAction (GZ d) E] in
/-- **the tie with the period charts** (tex 2187–2188): near a marked point the chart `e` reads the
developed rows through an injective linear map, and along the images of the kernel the area is
constant -/
theorem chart_form (H : Setting d M n Om) (L : LinModel W Om R) (hk : IsLocallyConstant k)
    (p : MtSet M W Om k k₀) {e : OpenPartialHomeomorph X (PeriodSpace d)}
    (he : e ∈ atlas (PeriodSpace d) X) (hx : p.1.base ∈ e.source) :
    ∃ ι : (Fin L.dV → ℝ) →ₗ[ℝ] (Fin d → ℝ), Function.Injective ι ∧
      (∀ᶠ q in 𝓝 p, e q.1.base = (ι (devM L q).1, ι (devM L q).2)) ∧
      ∀ v, (L.adapt v).1 = 0 → ∀ᶠ z in 𝓝 (e p.1.base), ∀ᶠ s : ℝ × ℝ in 𝓝 0,
        A (e.symm (z + (s.1 • ι v, s.2 • ι v))) = A (e.symm z) := by
  obtain ⟨p, hp⟩ := p
  induction p using Fr.ind with
  | h f x hf =>
  have hs := (mem_MtSet.1 hp).1
  have hx' : x ∈ e.source := hx
  obtain ⟨T, hT⟩ := hf.chart H.period he hx'
  have hinv : ∀ v, gl d T⁻¹ (gl d T v) = v := fun v => by
    rw [← gl_mul_apply, inv_mul_cancel, gl_one_apply]
  have hinv' : ∀ v, gl d T (gl d T⁻¹ v) = v := fun v => by
    rw [← gl_mul_apply, mul_inv_cancel, gl_one_apply]
  refine ⟨(gl d T⁻¹).toLinearMap ∘ₗ L.inc, (gl d T⁻¹).injective.comp L.inc_injective, ?_, ?_⟩
  · refine (eventually_MT hk hp).2 ?_
    filter_upwards [hT, eventually_mem hk hp, hf.eventually] with y h1 h2 h3 h4 h5
    refine ⟨h3, (h2 h3).2 ⟨h4, h5⟩, ?_⟩
    have h6 := ic_devM L ⟨Fr.mk f y h3, (h2 h3).2 ⟨h4, h5⟩⟩
    have h7 : L.ic (devM L ⟨Fr.mk f y h3, (h2 h3).2 ⟨h4, h5⟩⟩) = f y := h6
    show e y = _
    refine Prod.ext ?_ ?_
    · have h9 : L.inc (devM L ⟨Fr.mk f y h3, (h2 h3).2 ⟨h4, h5⟩⟩).1 = gl d T (e y).1 :=
        congrArg Prod.fst (h7.trans h1)
      show (e y).1 = gl d T⁻¹ (L.inc _)
      rw [h9, hinv]
    · have h9 : L.inc (devM L ⟨Fr.mk f y h3, (h2 h3).2 ⟨h4, h5⟩⟩).2 = gl d T (e y).2 :=
        congrArg Prod.snd (h7.trans h1)
      show (e y).2 = gl d T⁻¹ (L.inc _)
      rw [h9, hinv]
  · intro v hv
    have h1 : ∀ᶠ z in 𝓝 (e x), A (e.symm z) = Om (gl d T z.1) (gl d T z.2) := by
      have h2 : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
        have := (e.continuousAt_symm (e.map_source hx')).tendsto
        rwa [e.left_inv hx'] at this
      filter_upwards [h2.eventually (hs.2.2.1.and hT), e.open_target.mem_nhds (e.map_source hx')]
        with z h3 h4
      rw [h3.1, h3.2, e.right_inv h4]; rfl
    show ∀ᶠ z in 𝓝 (e x), _
    have hv1 := L.rad _ ((L.ker v).1 hv)
    have hv2 : ∀ u, Om u (L.inc v) = 0 := fun u => by
      have h := H.alt (u + L.inc v)
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, H.alt, H.alt, hv1] at h
      linarith
    filter_upwards [h1.eventually_nhds] with z h2
    have h3 : Tendsto (fun s : ℝ × ℝ => z + (s.1 • gl d T⁻¹ (L.inc v), s.2 • gl d T⁻¹ (L.inc v)))
        (𝓝 0) (𝓝 z) := by
      have : Continuous fun s : ℝ × ℝ =>
          z + (s.1 • gl d T⁻¹ (L.inc v), s.2 • gl d T⁻¹ (L.inc v)) := by fun_prop
      have h5 := this.tendsto 0
      have h6 : z + ((0 : ℝ × ℝ).1 • gl d T⁻¹ (L.inc v), (0 : ℝ × ℝ).2 • gl d T⁻¹ (L.inc v)) =
          z := by
        rw [Prod.fst_zero, Prod.snd_zero, zero_smul, Prod.mk_zero_zero, add_zero]
      rwa [h6] at h5
    filter_upwards [h3.eventually h2] with s h4
    show A (e.symm (z + (s.1 • gl d T⁻¹ (L.inc v), s.2 • gl d T⁻¹ (L.inc v)))) = _
    rw [h4, h2.self_of_nhds]
    simp only [Prod.fst_add, Prod.snd_add, map_add, map_smul, hinv', LinearMap.add_apply,
      LinearMap.smul_apply, hv1, hv2, smul_zero, add_zero]

end MT

end Sat19Com
end RationalBilliards
