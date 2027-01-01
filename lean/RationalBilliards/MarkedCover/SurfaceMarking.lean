/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.Construction
import RationalBilliards.Sec13_MarkedPoints.NearbyPoints

/-!
# The marking of the surfaces of the constructed cover

`MkData`: relative classes and relative paths over the stratum, chart by chart. The coordinates of
the class of a path in the basis of a chart, the kernel of the absolute periods, which is flat (tex
782: "The kernel `K` is fixed in the"; `isLocallyConstant_kap`), and the transport along
`SL(2, ℝ)`, induced by affine homeomorphisms (`MkData.tr`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat19Com

open Dynamics Moduli Thm18 Sat11Top Sec13

lemma matC_one (z : ℂ) : Sat13.matC 1 z = z :=
  Sat13.matC_apply 1 (by rw [Matrix.one_mulVec])

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **relative classes and relative paths over the stratum**, chart by chart -/
structure MkData (𝔐 : SurfaceModel g κ A) where
  /-- a period chart at every point, with the family of structures of the class -/
  D : ∀ x : X, PCh 𝔐 x
  /-- the coordinates of the class of a path in the basis of the chart at `x` -/
  co : X → (ℝ → 𝔐.S₀) → (Fin (abelianPeriodDim g m) → ℝ)
  /-- the coboundary: functions on the zeros to relative classes -/
  kp : X → (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)
  /-- the period of a path is the linear function `co x δ` of the period coordinates -/
  per : ∀ x i j δ, IsRelPath 𝔐.p₀ κ i j δ → ∀ y ∈ (D x).U,
    ((D x).β y).pathPeriod δ = ∑ k, (co x δ k : ℂ) * (D x).E y k
  /-- a coboundary has on a path from `i` to `j` the value `f j - f i` -/
  bd : ∀ x i j δ, IsRelPath 𝔐.p₀ κ i j δ → ∀ f, co x δ ⬝ᵥ kp x f = f j - f i
  /-- the relative paths generate -/
  inj : ∀ x u, (∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ → co x δ ⬝ᵥ u = 0) → u = 0
  /-- the coboundaries lie in the radical of the area form -/
  rad : ∀ (x : X) (T : GZ (abelianPeriodDim g m)),
    (∀ᶠ y in 𝓝 x, A y = stdOm hS.admissible.2.1 (gl _ T ((D x).e y).1) (gl _ T ((D x).e y).2)) →
    ∀ f u, stdOm (g := g) hS.admissible.2.1 (gl _ T (kp x f)) u = 0
  /-- the identifications on overlaps and along `SL(2, ℝ)` near `1` -/
  trans : ∀ x x' y, y ∈ (D x).U → y ∈ (D x').U → ∀ᶠ h : SL(2, ℝ) in 𝓝 1, h • y ∈ (D x').U ∧
    ∃ φ : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo ((D x).β y) ((D x').β (h • y)) h.val φ ∧
      ∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ → ∀ᶠ y' in 𝓝 y,
        ((D x').β y').pathPeriod (φ ∘ δ) = ((D x).β y').pathPeriod δ

namespace MkData

variable {𝔐 : SurfaceModel g κ A} (K : MkData 𝔐)

/-- the marked point over `x` of the chart at `x` -/
def σ (x : X) : Fr (abelianPeriodDim g m) X :=
  Fr.mk (K.D x).e x (isPer_chart (K.D x).he ((K.D x).sub (K.D x).mem))

theorem exists_T (p : Fr (abelianPeriodDim g m) X) :
    ∃ T : GZ (abelianPeriodDim g m), T • K.σ p.base = p :=
  Fr.exists_smul hS.periodManifold rfl

/-- the matrix from the chart at `x` to the marking -/
noncomputable def T (p : Fr (abelianPeriodDim g m) X) : GZ (abelianPeriodDim g m) :=
  (K.exists_T p).choose

lemma T_spec (p : Fr (abelianPeriodDim g m) X) : K.T p • K.σ p.base = p :=
    (K.exists_T p).choose_spec

lemma T_unique {p : Fr (abelianPeriodDim g m) X} {S : GZ (abelianPeriodDim g m)}
    (h : S • K.σ p.base = p) : K.T p = S := by
  have h1 : (S⁻¹ * K.T p) • K.σ p.base = K.σ p.base := by
    rw [mul_smul, K.T_spec, inv_smul_eq_iff]; exact h.symm
  have h2 := Fr.free h1
  rw [inv_mul_eq_one] at h2
  exact h2.symm

lemma T_smul (S : GZ (abelianPeriodDim g m)) (p : Fr (abelianPeriodDim g m) X) :
    K.T (S • p) = S * K.T p :=
  K.T_unique (by rw [Fr.base_smul, mul_smul, K.T_spec])

/-- **the labelled relative kernel at a marked point**: the coboundary in the marking (tex 782,
986) -/
noncomputable def kap (p : Fr (abelianPeriodDim g m) X) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) :=
  (gl _ (K.T p)).toLinearMap ∘ₗ K.kp p.base

/-- an isomorphism of the surface of the family at `x` with the surface of `x` -/
theorem exists_g (x : X) : ∃ φ : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo ((K.D x).β x) (𝔐.α x) 1 φ :=
  IsAffineHomeo.of_markedDiffeo ((K.D x).eqv x (K.D x).mem)

/-- a chosen one -/
noncomputable def gm (x : X) : 𝔐.S₀ ≃ₜ 𝔐.S₀ := (K.exists_g x).choose

lemma gm_spec (x : X) : IsAffineHomeo ((K.D x).β x) (𝔐.α x) 1 (K.gm x) :=
  (K.exists_g x).choose_spec

/-- **the pairing of a relative class with a relative path at a marked point** (tex 1645–1649) -/
noncomputable def ev (p : Fr (abelianPeriodDim g m) X) (δ : ℝ → 𝔐.S₀) :
    (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ where
  toFun u := K.co p.base ((K.gm p.base).symm ∘ δ) ⬝ᵥ gl _ (K.T p)⁻¹ u
  map_add' u v := by rw [map_add, dotProduct_add]
  map_smul' c u := by rw [map_smul, dotProduct_smul, RingHom.id_apply]

lemma ev_apply (p : Fr (abelianPeriodDim g m) X) (δ : ℝ → 𝔐.S₀)
    (u : Fin (abelianPeriodDim g m) → ℝ) :
    K.ev p δ u = K.co p.base ((K.gm p.base).symm ∘ δ) ⬝ᵥ gl _ (K.T p)⁻¹ u := rfl

omit hS in
lemma isRelPath_one {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀]
    [ConnectedSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {p₀ : Fin m → S₀} {a b : TranslationStructure S₀ p₀ κ} {φ : S₀ ≃ₜ S₀}
    (h : IsAffineHomeo a b 1 φ) {i j : Fin m} {δ : ℝ → S₀} (hδ : IsRelPath p₀ κ i j δ) :
    IsRelPath p₀ κ i j (φ ∘ δ) :=
  .affine (B := 1) (by rw [Matrix.SpecialLinearGroup.coe_one]; exact h) hδ

lemma relPath_gm {x : X} {i j : Fin m} {δ : ℝ → 𝔐.S₀} (hδ : IsRelPath 𝔐.p₀ κ i j δ) :
    IsRelPath 𝔐.p₀ κ i j ((K.gm x).symm ∘ δ) :=
  isRelPath_one (aff_symm (K.gm_spec x)) hδ

lemma relPath_gm' {x : X} {i j : Fin m} {δ : ℝ → 𝔐.S₀} (hδ : IsRelPath 𝔐.p₀ κ i j δ) :
    IsRelPath 𝔐.p₀ κ i j (K.gm x ∘ δ) :=
  isRelPath_one (K.gm_spec x) hδ

lemma gl_inv_apply {d : ℕ} (T : GZ d) (v : Fin d → ℝ) : gl d T⁻¹ (gl d T v) = v := by
  rw [← gl_mul_apply, inv_mul_cancel, gl_one_apply]

lemma gl_apply_inv {d : ℕ} (T : GZ d) (v : Fin d → ℝ) : gl d T (gl d T⁻¹ v) = v := by
  rw [← gl_mul_apply, mul_inv_cancel, gl_one_apply]

/-- the developed periods in the chart at the point -/
lemma dv_eq (p : Fr (abelianPeriodDim g m) X) :
    p.dv = pm (gl _ (K.T p)) ((K.D p.base).e p.base) := by
  conv_lhs => rw [← K.T_spec p, Fr.dv_smul]
  rfl

/-- **the periods of the surface are the pairings with the developed rows** (tex 753–769) -/
theorem ev_dv (p : Fr (abelianPeriodDim g m) X) {i j : Fin m} {δ : ℝ → 𝔐.S₀}
    (hδ : IsRelPath 𝔐.p₀ κ i j δ) :
    (⟨K.ev p δ p.dv.1, K.ev p δ p.dv.2⟩ : ℂ) = (𝔐.α p.base).pathPeriod δ := by
  induction p using Fr.ind with
  | h f x hf =>
  have h1 := K.per x i j _ (K.relPath_gm (x := x) hδ) x (K.D x).mem
  have h2 : (𝔐.α x).pathPeriod δ = ((K.D x).β x).pathPeriod ((K.gm x).symm ∘ δ) := by
    have h3 := Sat14.pathPeriod_affine (aff_symm (K.gm_spec x)) (by simp) hδ
    rw [h3, matC_one]
  show _ = (𝔐.α x).pathPeriod δ
  rw [h2, h1, K.ev_apply, K.ev_apply, K.dv_eq (Fr.mk f x hf)]
  simp only [pm, gl_inv_apply, Fr.base_mk]
  refine Complex.ext ?_ ?_
  · simp only [Complex.re_sum, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [PCh.E, pcH, Complex.mul_re]
  · simp only [Complex.im_sum, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [PCh.E, pcH, Complex.mul_im]

/-- **a relative class is its values on the relative paths** -/
theorem ev_inj (p : Fr (abelianPeriodDim g m) X) (u : Fin (abelianPeriodDim g m) → ℝ)
    (h : ∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ → K.ev p δ u = 0) : u = 0 := by
  have h1 : gl _ (K.T p)⁻¹ u = 0 := K.inj p.base _ fun i j δ hδ => by
    have h2 := h i j _ (K.relPath_gm' (x := p.base) hδ)
    rw [K.ev_apply] at h2
    have h3 : (K.gm p.base).symm ∘ (K.gm p.base) ∘ δ = δ := by
      funext t; exact (K.gm p.base).symm_apply_apply _
    rwa [h3] at h2
  rw [← gl_apply_inv (K.T p) u, h1, map_zero]

/-- **a class of the kernel takes on a path from `i` to `j` the value `f j - f i`** (tex 782, 986)
-/
theorem ev_kap (p : Fr (abelianPeriodDim g m) X) {i j : Fin m} {δ : ℝ → 𝔐.S₀}
    (hδ : IsRelPath 𝔐.p₀ κ i j δ) (f : Fin m → ℝ) : K.ev p δ (K.kap p f) = f j - f i := by
  rw [K.ev_apply]
  have h1 : gl _ (K.T p)⁻¹ (K.kap p f) = K.kp p.base f := gl_inv_apply _ _
  rw [h1]
  exact K.bd p.base i j _ (K.relPath_gm hδ) f

/-- **the pairing does not depend on the marking** -/
theorem ev_smul (S : GZ (abelianPeriodDim g m)) (p : Fr (abelianPeriodDim g m) X)
    (δ : ℝ → 𝔐.S₀) (u : Fin (abelianPeriodDim g m) → ℝ) :
    K.ev (S • p) δ (gl _ S u) = K.ev p δ u := by
  induction p using Fr.ind with
  | h f x hf =>
  rw [K.ev_apply, K.ev_apply, K.T_smul, _root_.mul_inv_rev, gl_mul_apply, gl_inv_apply]
  rfl

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] in
/-- a linear function of the period coordinates that vanishes near a point is zero -/
lemma lin_zero_of_near {d : ℕ} {f : X → PeriodSpace d} [ChartedSpace (PeriodSpace d) X] {y : X}
    (hf : IsPer f y) {c : Fin d → ℝ} (h : ∀ᶠ z in 𝓝 y, c ⬝ᵥ (f z).1 = 0) : c = 0 := by
  have h1 : ∀ᶠ w in 𝓝 (f y), c ⬝ᵥ w.1 = 0 := by rw [← hf.map_nhds, eventually_map]; exact h
  have h2 : Tendsto (fun t : ℝ => ((f y).1 + t • c, (f y).2)) (𝓝 0) (𝓝 (f y)) := by
    have h3 : Continuous fun t : ℝ => ((f y).1 + t • c, (f y).2) := by fun_prop
    have h4 := h3.tendsto 0
    simpa only [zero_smul, add_zero] using h4
  obtain ⟨t, ht, ht0⟩ := (((h2.eventually h1).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have h5 := h1.self_of_nhds
  rw [dotProduct_add, h5, zero_add, dotProduct_smul, smul_eq_mul] at ht
  exact dotProduct_self_eq_zero.1 ((mul_eq_zero.1 ht).resolve_left ht0)

/-- **the matrix of an identification**: when `φ` is compatible with the classes of paths near `y`,
and `S` is the matrix from the chart at `x` to the chart at `x'` near `y`, the coordinates of
`φ ∘ δ` and of `δ` correspond under `S` -/
lemma co_trans {x x' y : X} (hy : y ∈ (K.D x).U) (hy' : y ∈ (K.D x').U)
    {S : GZ (abelianPeriodDim g m)}
    (hS' : ∀ᶠ z in 𝓝 y, (K.D x').e z = pm (gl _ S) ((K.D x).e z)) {i j : Fin m} {δ δ' : ℝ → 𝔐.S₀}
    (hδ : IsRelPath 𝔐.p₀ κ i j δ) (hδ' : IsRelPath 𝔐.p₀ κ i j δ')
    (h : ∀ᶠ z in 𝓝 y, ((K.D x').β z).pathPeriod δ' = ((K.D x).β z).pathPeriod δ)
    (v : Fin (abelianPeriodDim g m) → ℝ) : K.co x' δ' ⬝ᵥ gl _ S v = K.co x δ ⬝ᵥ v := by
  have h1 : (gl _ S : _ → _) = fun v => (S.map (Int.castRingHom ℝ)).val *ᵥ v := rfl
  have key : K.co x' δ' ᵥ* (S.map (Int.castRingHom ℝ)).val - K.co x δ = 0 := by
    refine lin_zero_of_near (y := y) (isPer_chart (K.D x).he ((K.D x).sub hy)) ?_
    filter_upwards [hS', h, (K.D x).isOpen.mem_nhds hy, (K.D x').isOpen.mem_nhds hy']
      with z h2 h3 h4 h5
    rw [K.per x' i j δ' hδ' z h5, K.per x i j δ hδ z h4] at h3
    have h6 := congrArg Complex.re h3
    have h7 : ((K.D x').e z).1 = (S.map (Int.castRingHom ℝ)).val *ᵥ ((K.D x).e z).1 :=
      congrArg Prod.fst h2
    have h8 : ∀ x'' (c : Fin (abelianPeriodDim g m) → ℝ),
        (∑ k, (c k : ℂ) * (K.D x'').E z k).re = c ⬝ᵥ ((K.D x'').e z).1 := fun x'' c => by
      simp only [Complex.re_sum, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [PCh.E, pcH, Complex.mul_re]
    rw [h8, h8, h7, dotProduct_mulVec] at h6
    rw [sub_dotProduct, h6, sub_self]
  rw [h1]
  show K.co x' δ' ⬝ᵥ ((S.map (Int.castRingHom ℝ)).val *ᵥ v) = _
  rw [dotProduct_mulVec, sub_eq_zero.1 key]

/-- the charts at `x` and at a point `y` near `x`: the matrix between them and the matrices of a
marked point -/
lemma near_T {f : X → PeriodSpace (abelianPeriodDim g m)} {x : X} (hf : IsPer f x) :
    ∀ᶠ y in 𝓝 x, ∀ h' : IsPer f y, y ∈ (K.D x).U ∧ ∃ S : GZ (abelianPeriodDim g m),
      (∀ᶠ z in 𝓝 y, (K.D y).e z = pm (gl _ S) ((K.D x).e z)) ∧
        K.T (Fr.mk f y h') * S = K.T (Fr.mk f x hf) := by
  have h1 := K.T_spec (Fr.mk f x hf)
  have h2 := (Fr.mk_eq.1 h1).2
  filter_upwards [h2.eventually_nhds, (K.D x).isOpen.mem_nhds (K.D x).mem] with y h3 h4 h'
  refine ⟨h4, ?_⟩
  have hx := isPer_chart (K.D x).he ((K.D x).sub h4)
  have hy := isPer_chart (K.D y).he ((K.D y).sub (K.D y).mem)
  obtain ⟨S, hS'⟩ := hx.trans hS.periodManifold hy
  refine ⟨S, hS', ?_⟩
  have h5 : K.T (Fr.mk f y h') = K.T (Fr.mk f x hf) * S⁻¹ := by
    refine K.T_unique ?_
    refine Fr.mk_eq.2 ⟨rfl, ?_⟩
    filter_upwards [hS', h3] with z h6 h7
    have h8 : pm (gl _ (K.T (Fr.mk f x hf))) ((K.D x).e z) = f z := h7
    show pm (gl _ (K.T (Fr.mk f x hf) * S⁻¹)) ((K.D y).e z) = f z
    rw [h6, ← pm_mul, inv_mul_cancel_right, h8]
  rw [h5, inv_mul_cancel_right]

/-- **the labelled kernel is flat** (tex 782: "The kernel `K` is fixed in the labelled frames") -/
theorem isLocallyConstant_kap : IsLocallyConstant K.kap := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 (Fr.ind fun f x hf => ?_)
  refine Fr.eventually_mk.2 ?_
  filter_upwards [K.near_T hf, hf.eventually] with y h1 h2
  refine ⟨h2, ?_⟩
  obtain ⟨h3, S, hS', hT⟩ := h1 h2
  -- the coboundaries of the two charts
  have h4 : ∀ v, K.kp y v = gl _ S (K.kp x v) := fun v => by
    obtain ⟨-, φ, hφ, hφδ⟩ := (K.trans x y y h3 (K.D y).mem).self_of_nhds
    have h5 : gl _ S⁻¹ (K.kp y v) - K.kp x v = 0 := K.inj x _ fun i j δ hδ => by
      have h6 := K.co_trans h3 (K.D y).mem hS' hδ (.affine hφ hδ) (hφδ i j δ hδ)
        (gl _ S⁻¹ (K.kp y v))
      rw [gl_apply_inv, K.bd y i j _ (.affine hφ hδ)] at h6
      rw [dotProduct_sub, ← h6, K.bd x i j δ hδ, sub_self]
    rw [← sub_eq_zero.1 h5, gl_apply_inv]
  refine LinearMap.ext fun v => ?_
  show gl _ (K.T (Fr.mk f y h2)) (K.kp y v) = gl _ (K.T (Fr.mk f x hf)) (K.kp x v)
  rw [h4, ← hT, gl_mul_apply]

/-- the transport of the pairing from `p` to `h p` by an affine homeomorphism -/
def Tr (h : SL(2, ℝ)) (p : Fr (abelianPeriodDim g m) X) : Prop :=
  ∃ φ : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo (𝔐.α p.base) (𝔐.α (h • p.base)) h.val φ ∧
    ∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ →
      K.ev (Fr.act hS.periodManifold h p) (φ ∘ δ) = K.ev p δ

lemma Tr.mul {h k : SL(2, ℝ)} {p : Fr (abelianPeriodDim g m) X} (h1 : K.Tr k p)
    (h2 : K.Tr h (Fr.act hS.periodManifold k p)) : K.Tr (h * k) p := by
  obtain ⟨φ, hφ, hφδ⟩ := h1
  obtain ⟨ψ, hψ, hψδ⟩ := h2
  refine ⟨φ.trans ψ, ?_, fun i j δ hδ => ?_⟩
  · rw [Fr.base_act] at hψ
    have := hφ.trans hψ
    rw [smul_smul] at this
    rw [Matrix.SpecialLinearGroup.coe_mul]; exact this
  · rw [Fr.act_mul]
    exact (hψδ i j _ (.affine hφ hδ)).trans (hφδ i j δ hδ)

lemma Tr.inv {h : SL(2, ℝ)} {p : Fr (abelianPeriodDim g m) X} (h1 : K.Tr h p) :
    K.Tr h⁻¹ (Fr.act hS.periodManifold h p) := by
  obtain ⟨φ, hφ, hφδ⟩ := h1
  have h2 : IsAffineHomeo (𝔐.α (h • p.base)) (𝔐.α p.base) (h⁻¹).val φ.symm := by
    have h3 := hφ.symm (by rw [h.2]; exact isUnit_one)
    have h4 : (h⁻¹).val = (h.val)⁻¹ := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def, h.2]; simp
    rw [h4]; exact h3
  refine ⟨φ.symm, ?_, fun i j δ hδ => ?_⟩
  · rw [Fr.base_act, inv_smul_smul]; exact h2
  · have h3 := hφδ i j _ (IsRelPath.affine h2 hδ)
    have h4 : φ ∘ φ.symm ∘ δ = δ := by funext t; exact φ.apply_symm_apply _
    rw [h4] at h3
    rw [← Fr.act_mul, inv_mul_cancel, Fr.act_one]
    exact h3.symm

/-- the transport for `h` near `1` -/
lemma Tr.near (p : Fr (abelianPeriodDim g m) X) : ∀ᶠ h : SL(2, ℝ) in 𝓝 1, K.Tr h p := by
  have hc : ContinuousSMul SL(2, ℝ) X := hS.periodManifold.continuousSMul_sl2
  induction p using Fr.ind with
  | h f x hf =>
  have hx : Tendsto (fun h : SL(2, ℝ) => h • x) (𝓝 1) (𝓝 x) := by
    have h1 : Continuous fun h : SL(2, ℝ) => h • x := continuous_id.smul continuous_const
    simpa only [one_smul] using h1.tendsto 1
  have hx2 : Tendsto (fun h : SL(2, ℝ) => (h, x)) (𝓝 1) (𝓝 (1, x)) :=
    (continuous_id.prodMk continuous_const).tendsto 1
  filter_upwards [hx.eventually (K.near_T hf), hx.eventually hf.eventually,
    hx2.eventually (hf.ac_near_one hS.periodManifold), K.trans x x x (K.D x).mem (K.D x).mem]
    with h h1 h2 h3 h4
  obtain ⟨h5, S, hS', hT⟩ := h1 h2
  obtain ⟨-, φ₁, hφ₁, hδ₁⟩ := h4
  obtain ⟨-, φ₂, hφ₂, hδ₂⟩ := (K.trans x (h • x) (h • x) h5 (K.D (h • x)).mem).self_of_nhds
  rw [one_smul, Matrix.SpecialLinearGroup.coe_one] at hφ₂
  have hq : Fr.act hS.periodManifold h (Fr.mk f x hf) = Fr.mk f (h • x) h2 := by
    rw [Fr.act_mk]; exact Fr.mk_eq.2 ⟨rfl, h3⟩
  have hφ : IsAffineHomeo (𝔐.α x) (𝔐.α (h • x)) h.val
      ((K.gm x).symm.trans (φ₁.trans (φ₂.trans (K.gm (h • x))))) := by
    have := (aff_symm (K.gm_spec x)).trans (hφ₁.trans (hφ₂.trans (K.gm_spec (h • x))))
    simpa only [Matrix.one_mul, Matrix.mul_one] using this
  refine ⟨_, hφ, fun i j δ hδ => LinearMap.ext fun u => ?_⟩
  rw [hq, K.ev_apply, K.ev_apply]
  set ε := (K.gm x).symm ∘ δ with hε
  have hεr : IsRelPath 𝔐.p₀ κ i j ε := K.relPath_gm hδ
  have h6 : (K.gm (h • x)).symm ∘ ((K.gm x).symm.trans (φ₁.trans (φ₂.trans (K.gm (h • x))))) ∘ δ =
      φ₂ ∘ φ₁ ∘ ε := by
    funext t; exact (K.gm (h • x)).symm_apply_apply _
  have h7 : IsRelPath 𝔐.p₀ κ i j (φ₁ ∘ ε) := .affine hφ₁ hεr
  have h8 : IsRelPath 𝔐.p₀ κ i j (φ₂ ∘ φ₁ ∘ ε) := isRelPath_one hφ₂ h7
  show K.co (h • x) ((K.gm (h • x)).symm ∘ _) ⬝ᵥ gl _ (K.T (Fr.mk f (h • x) h2))⁻¹ u =
    K.co x ε ⬝ᵥ gl _ (K.T (Fr.mk f x hf))⁻¹ u
  rw [h6]
  have h9 : gl _ (K.T (Fr.mk f (h • x) h2))⁻¹ u =
      gl _ S (gl _ (K.T (Fr.mk f x hf))⁻¹ u) := by
    rw [← gl_mul_apply, ← hT, _root_.mul_inv_rev, mul_inv_cancel_left]
  rw [h9, K.co_trans h5 (K.D (h • x)).mem hS' h7 h8 (hδ₂ i j _ h7)]
  have h10 := K.co_trans (x := x) (x' := x) (y := x) (K.D x).mem (K.D x).mem (S := 1)
    (Eventually.of_forall fun z => (pm_one _).symm) hεr h7 (hδ₁ i j ε hεr)
    (gl _ (K.T (Fr.mk f x hf))⁻¹ u)
  rwa [gl_one_apply] at h10

/-- **the transport along `SL(2, ℝ)` is induced by affine homeomorphisms** (tex 989–990,
1647–1649) -/
theorem tr (h : SL(2, ℝ)) (p : Fr (abelianPeriodDim g m) X) : K.Tr h p := by
  have hcon := connectedSpace_sl2
  let H : Set SL(2, ℝ) := {k | K.Tr k p}
  have hnear : ∀ k : SL(2, ℝ), ∀ᶠ k' in 𝓝 k, K.Tr (k' * k⁻¹) (Fr.act hS.periodManifold k p) :=
    fun k => by
    have h1 : Tendsto (fun k' : SL(2, ℝ) => k' * k⁻¹) (𝓝 k) (𝓝 1) := by
      have : Continuous fun k' : SL(2, ℝ) => k' * k⁻¹ := by fun_prop
      simpa using this.tendsto k
    exact h1.eventually (Tr.near K _)
  have hop : IsOpen H := isOpen_iff_mem_nhds.2 fun k hk => by
    filter_upwards [hnear k] with k' h1
    have h2 := Tr.mul K hk h1
    rwa [inv_mul_cancel_right] at h2
  have hcl : IsClosed H := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.2 fun k hk => ?_
    filter_upwards [hnear k] with k' h1 h2
    apply hk
    have h3 := Tr.inv K h1
    rw [← Fr.act_mul, inv_mul_cancel_right] at h3
    have h4 := Tr.mul K h2 h3
    rwa [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right] at h4
  have h1 : (1 : SL(2, ℝ)) ∈ H := (Tr.near K p).self_of_nhds
  have : h ∈ H := by rw [IsClopen.eq_univ ⟨hcl, hop⟩ ⟨1, h1⟩]; trivial
  exact this

end MkData

end Sat19Com
end RationalBilliards
