/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.PathClassCoefficients
import RationalBilliards.MarkedCover.IntegralPeriodMaps
import RationalBilliards.Sec13_MarkedPoints.NearbySurfaces

/-!
# The identifications of the surfaces of the family respect the classes of paths

Paper, tex 753–757, 985–990.  The class of strata says that the surface of the period chart at
`x` over a point `y` is isomorphic to the surface of `y`, but not that the isomorphisms can be
chosen compatible with the classes of paths.  This is proved here (`exists_trans`): for two charts
`C`, `C'` at points of the stratum with `y` in both domains, and `h ∈ SL(2, ℝ)` near `1`, there is
an
affine homeomorphism `φ` with linear part `h` from the surface of `C` over `y` to the surface of
`C'` over `h y` such that the periods of `φ δ` in `C'` and of `δ` in `C` agree near `y`, for every
relative path `δ`.

The proof: a class of real closed forms `θ` on the first surface is carried by any `h`-affine `φ`
to forms `η` on the second; the surfaces `a + ∑ v_k θ_k` and `b + ∑ (h v)_k η_k` are `h`-affine by
the same `φ`, so the second one represents the point `h z`, where `z` is the point represented by
the first.  By `Sec13.twist` the coordinates of `h z` are the periods along `f γ'_j` for an
automorphism `f` of `b`; there are finitely many matrices for these `f` (`Sec13.finite_twist`), so
for a generic direction `v` one of them is the matrix `S` of the change of charts.  Then `f⁻¹ φ` is
the wanted identification.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

lemma matC_symm {B : Matrix (Fin 2) (Fin 2) ℝ} {v w : ℂ} (h : matC B v = w) :
    ![w.re, w.im] = B.mulVec ![v.re, v.im] := by
  have h1 : matC B v = ⟨(B.mulVec ![v.re, v.im]) 0, (B.mulVec ![v.re, v.im]) 1⟩ :=
    matC_apply B (by ext i; fin_cases i <;> rfl)
  rw [← h, h1]
  ext i; fin_cases i <;> rfl

section Push

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b a' b' : TranslationStructure S₀ p₀ κ}
  {B : Matrix (Fin 2) (Fin 2) ℝ} {φ : S₀ ≃ₜ S₀}

lemma aff_form (h : IsAffineHomeo a b B φ) {x : S₀} (hx : x ∉ range p₀) (v : ℂ) :
    cv b (φ x) (dm φ x v) = matC B (cv a x v) := (matC_apply B (h.form x hx v)).symm

lemma aff_dm_symm (h : IsAffineHomeo a b B φ) {x : S₀} (hx : x ∉ range p₀) (v : ℂ) :
    dm φ.symm (φ x) (dm φ x v) = v := by
  have h1 : HD φ (dm φ x) x := HD.of_contMDiffAt (h.contMDiffAt hx)
  have h2 : HD φ.symm (dm φ.symm (φ x)) (φ x) :=
    HD.of_contMDiffAt (h.smooth_symm.contMDiffAt ((isOpen_unmarked p₀).mem_nhds (h.notMem hx)))
  have h3 : HD (fun y => φ.symm (φ y)) ((dm φ.symm (φ x)).comp (dm φ x)) x := h2.comp h1
  have h4 : HD (fun y : S₀ => y) ((dm φ.symm (φ x)).comp (dm φ x)) x :=
    h3.congr (Eventually.of_forall fun y => (φ.symm_apply_apply y).symm)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h4.unique (HD.id x))

lemma push_apply (h : IsAffineHomeo a b B φ) (θ : FF S₀) {x : S₀} (hx : x ∉ range p₀) (v : ℂ) :
    pul φ.symm θ (φ x) (dm φ x v) = θ x v := by
  show θ (φ.symm (φ x)) (dm φ.symm (φ x) (dm φ x v)) = _
  rw [aff_dm_symm h hx, φ.symm_apply_apply]

/-- the image of a closed form that vanishes near the marked points -/
lemma push_mem (h : IsAffineHomeo a b B φ) {θ : FF S₀} (hθ : θ ∈ VF p₀) :
    pul φ.symm θ ∈ VF p₀ := by
  have h0 : ∀ i, ∀ᶠ y in 𝓝 (p₀ i), pul φ.symm θ y = 0 := fun i => by
    have h1 := (φ.symm.continuous.continuousAt (x := p₀ i)).eventually
      (by rw [h.symm_marked]; exact hθ.2 i)
    filter_upwards [h1] with y hy
    rw [pul, hy, ContinuousLinearMap.zero_comp]
  refine ⟨fun x => ?_, h0⟩
  by_cases hx : x ∈ range p₀
  · obtain ⟨i, rfl⟩ := hx
    refine ⟨fun _ => 0, contMDiffAt_const, ?_⟩
    filter_upwards [h0 i] with y hy
    rw [hy]; exact HD.const 0 y
  · obtain ⟨f, hf, hfd⟩ := hθ.1 (φ.symm x)
    have h1 : ∀ᶠ y in 𝓝 x, y ∉ range p₀ := (isOpen_unmarked p₀).mem_nhds hx
    have h2 := fun y (hy : y ∉ range p₀) =>
      h.smooth_symm.contMDiffAt ((isOpen_unmarked p₀).mem_nhds hy)
    refine ⟨fun y => f (φ.symm y), hf.comp x (h2 x hx), ?_⟩
    filter_upwards [h1, φ.symm.continuous.continuousAt.eventually hfd] with y h3 h4
    exact h4.comp (HD.of_contMDiffAt (h2 y h3))

/-- integrals along the image of a relative path -/
lemma fP_map (h : IsAffineHomeo a b B φ) {θ η : FF S₀}
    (hη : ∀ x, x ∉ range p₀ → ∀ v, η (φ x) (dm φ x v) = θ x v) {i j : Fin m} {δ : ℝ → S₀}
    (hδ : IsRelPath p₀ κ i j δ) : fP η (φ ∘ δ) = fP θ δ := by
  unfold fP
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hp := hδ.interior t ht
  have hf := h.mdifferentiableAt hp
  have hg := (hδ.contMDiffAt t ht).mdifferentiableAt one_ne_zero
  have h1 := (HasMFDerivAt.comp t hf.hasMFDerivAt hg.hasMFDerivAt).mfderiv
  exact (congrArg (fun L : ℝ →L[ℝ] ℂ => η (φ (δ t)) (L 1)) h1).trans (hη _ hp _)

/-- **the same map is affine for the changed forms** -/
lemma aff_add (h : IsAffineHomeo a b B φ) {d : ℕ} {θ : Fin d → FF S₀}
    (hr : ∀ k x v, (θ k x v).im = 0) {v : Fin d → ℂ} (ha : cv a' = cv a + lin θ v)
    (hb : cv b' = cv b + lin (fun k => pul φ.symm (θ k)) fun k => matC B (v k)) :
    IsAffineHomeo a' b' B φ := by
  suffices key : ∀ x, x ∉ range p₀ → ∀ u : ℂ, matC B (cv a' x u) = cv b' (φ x) (dm φ x u) from
    ⟨h.map_marked, h.smooth, h.smooth_symm, fun x hx u => matC_symm (key x hx u)⟩
  intro x hx u
  rw [ha, hb]
  show matC B (cv a x u + lin θ v x u) = cv b (φ x) (dm φ x u) + lin _ _ (φ x) (dm φ x u)
  rw [map_add, aff_form h hx, lin_apply, lin_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [push_apply h (θ k) hx]
  have h1 : θ k x u = (((θ k x u).re : ℝ) : ℂ) := Complex.ext rfl (hr k x u)
  rw [h1, mul_comm, ← Complex.real_smul, map_smul, Complex.real_smul, mul_comm]

lemma aff_inv {h : SL(2, ℝ)} (H : IsAffineHomeo a b h.val φ) :
    IsAffineHomeo b a (h⁻¹).val φ.symm := by
  have h1 := H.symm (by simp)
  have h4 : (h⁻¹).val = (h.val)⁻¹ := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def, h.2]; simp
  rwa [h4]

end Push

section Rows

variable {d : ℕ}

/-- an integral matrix on `ℂ^d` -/
noncomputable def sc (S : GZ d) : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
  Matrix.mulVecLin (S.val.map (Int.cast : ℤ → ℂ))

lemma sc_apply (S : GZ d) (u : Fin d → ℂ) (l : Fin d) :
    sc S u l = ∑ k, ((S.val l k : ℤ) : ℂ) * u k := rfl

/-- `SL(2, ℝ)` on `ℂ^d` -/
noncomputable def hc (h : SL(2, ℝ)) (u : Fin d → ℂ) : Fin d → ℂ := fun k => matC h.val (u k)

lemma hc_add (h : SL(2, ℝ)) (u v : Fin d → ℂ) : hc h (u + v) = hc h u + hc h v :=
  funext fun _ => map_add _ _ _

lemma hc_smul (h : SL(2, ℝ)) (r : ℝ) (u : Fin d → ℂ) : hc h (r • u) = r • hc h u :=
  funext fun k => (matC h.val).map_smul r (u k)

lemma continuous_hc (h : SL(2, ℝ)) : Continuous (hc h : (Fin d → ℂ) → _) :=
  continuous_pi fun k => (matC h.val).continuous.comp (continuous_apply k)

lemma hc_zero (h : SL(2, ℝ)) : hc h (0 : Fin d → ℂ) = 0 := funext fun _ => map_zero _

lemma hc_surj (h : SL(2, ℝ)) (u : Fin d → ℂ) : ∃ v, hc h v = u := by
  have hL : Function.Surjective (matC h.val) := by
    have h1 : LinearMap.det (matC h.val).toLinearMap ≠ 0 := by
      have := matC_det h.val
      rw [h.2] at this
      exact this.trans_ne one_ne_zero
    have h2 : LinearMap.ker (matC h.val).toLinearMap = ⊥ := by
      by_contra hk
      exact h1 (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk)
    exact LinearMap.surjective_of_injective (f :=
        (matC h.val).toLinearMap) (LinearMap.ker_eq_bot.1 h2)
  choose v hv using fun k => hL (u k)
  exact ⟨v, funext hv⟩

lemma sc_hc (h : SL(2, ℝ)) (S : GZ d) (u : Fin d → ℂ) : hc h (sc S u) = sc S (hc h u) := by
  funext l
  rw [hc, sc_apply, sc_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ((S.val l k : ℤ) : ℂ) = (((S.val l k : ℤ) : ℝ) : ℂ) := by norm_cast
  rw [h1, ← Complex.real_smul, map_smul, Complex.real_smul]; rfl

lemma pcH_sl (h : SL(2, ℝ)) (z : PeriodSpace d) : pcH d (sl h z) = hc h (pcH d z) := by
  funext k
  refine (matC_apply h.val ?_).symm
  ext i
  fin_cases i <;> simp [pcH, sl, prodMatTwoRealAct_apply, Matrix.mulVec, dotProduct]

lemma pcH_pm (S : GZ d) (z : PeriodSpace d) : pcH d (pm (gl d S) z) = sc S (pcH d z) := by
  funext l
  rw [sc_apply]
  apply Complex.ext
  · simp [pcH, pm, gl_apply, Matrix.mulVec, dotProduct]
  · simp [pcH, pm, gl_apply, Matrix.mulVec, dotProduct]

end Rows

section Chart

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- a vector off the kernels of finitely many nonzero maps -/
lemma exists_generic {d : ℕ} {𝓛 : Set ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))} (hf : 𝓛.Finite)
    (h0 : ∀ L ∈ 𝓛, L ≠ 0) : ∃ u, ∀ L ∈ 𝓛, L u ≠ 0 := by
  have h1 := dense_biInter_of_isOpen (S := 𝓛) (f := fun L => {u | L u ≠ 0})
    (fun L _ => isOpen_ne_zero L) hf.countable fun L hL => dense_ne_zero (h0 L hL)
  obtain ⟨u, hu⟩ := h1.nonempty
  exact ⟨u, fun L hL => by simpa using mem_iInter₂.1 hu L hL⟩

/-- **the identification with the wanted matrix** -/
theorem exists_good {y : X} {h : SL(2, ℝ)} (C : PCh 𝔐 y) (C' : PCh 𝔐 (h • y))
    {θ θ' : Fin (abelianPeriodDim g m) → FF 𝔐.S₀} (hθ : Dual C θ) (hθ' : Dual C' θ')
    {S : GZ (abelianPeriodDim g m)}
    (hE : ∀ᶠ z in 𝓝 y, C'.e (h • z) = sl h (pm (gl _ S) (C.e z))) :
    ∃ φ : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo (C.β y) (C'.β (h • y)) h.val φ ∧
      ∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ → ∀ k,
        (coV θ δ k : ℂ) = ∑ l, (coV θ' (φ ∘ δ) l : ℂ) * ((S.val l k : ℤ) : ℂ) := by
  classical
  have hct : ContinuousSMul SL(2, ℝ) X := hS.periodManifold.continuousSMul_sl2
  -- some identification
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo (C.β y) (C'.β (h • y)) h.val φ := by
    obtain ⟨f1, h1⟩ := IsAffineHomeo.of_markedDiffeo (C.eqv y C.mem)
    obtain ⟨f2, h2⟩ := 𝔐.spec.2.2.1 h y
    obtain ⟨f3, h3⟩ := IsAffineHomeo.of_markedDiffeo (C'.eqv _ C'.mem).symm
    have h4 := (h1.trans h2).trans h3
    rw [Matrix.one_mul, Matrix.mul_one] at h4
    exact ⟨_, h4⟩
  set η : Fin (abelianPeriodDim g m) → FF 𝔐.S₀ := fun k => pul φ.symm (θ k) with hη
  have hηm : ∀ k, η k ∈ VF 𝔐.p₀ := fun k => push_mem hφ (hθ.mem k)
  obtain ⟨ε, B, hB⟩ := exists_linFam 𝔐.spec.1 (C.β y) hθ.mem
  obtain ⟨ε', B', hB'⟩ := exists_linFam 𝔐.spec.1 (C'.β (h • y)) hηm
  have hH : Tendsto (hc h : (Fin (abelianPeriodDim g m) → ℂ) → _) (𝓝 0) (𝓝 0) := by
    have := (continuous_hc (d := abelianPeriodDim g m) h).tendsto 0
    rwa [hc_zero] at this
  have hZ : Tendsto C.Z (𝓝 0) (𝓝 y) := by
    have := C.Z_near.self_of_nhds.1.tendsto
    rwa [C.Z_zero] at this
  have hs0 : ∀ {r : ℝ}, 0 < r → ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ‖v‖ < r :=
    fun hr => by
      filter_upwards [ball_mem_nhds (0 : Fin (abelianPeriodDim g m) → ℂ) hr] with v hv
      exact mem_ball_zero_iff.1 hv
  -- small deformations
  have hP : ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ),
      (𝔐.α (h • C.Z v)).IsMarkedDiffeoEquiv (B' (hc h v)) ∧
      C'.E (h • C.Z v) = C'.E (h • y) + sc S (hc h v) ∧ ‖hc h v‖ < ε' := by
    filter_upwards [rep_dual C hθ.mem hθ.dual hB, C.Z_near, hZ.eventually hE, hs0 hB.pos,
      hH.eventually (hs0 hB'.pos)] with v h1 h2 h3 h4 h5
    refine ⟨?_, ?_, h5⟩
    · obtain ⟨f1, k1⟩ := IsAffineHomeo.of_markedDiffeo h1
      obtain ⟨f2, k2⟩ := 𝔐.spec.2.2.1 h (C.Z v)
      have k3 := aff_add (a' := B v) (b' := B' (hc h v)) hφ hθ.real (hB.cv_eq v h4)
        (hB'.cv_eq _ h5)
      have k4 := ((aff_inv k2).trans k1).trans k3
      have k5 : h.val * (1 * (h⁻¹).val) = 1 := by
        rw [Matrix.one_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one]
      rw [k5] at k4
      exact k4.isMarkedDiffeoEquiv
    · have h6 := hE.self_of_nhds
      show pcH _ _ = pcH _ _ + _
      rw [h3, h6, pcH_sl, pcH_sl, pcH_pm, pcH_pm, ← sc_hc, ← hc_add, ← map_add]
      congr 2
      exact h2.2.2
  -- a generic direction
  set 𝒩 := {M : Fin (abelianPeriodDim g m) → Fin (abelianPeriodDim g m) → ℂ |
    ∃ f : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo (C'.β (h • y)) (C'.β (h • y)) 1 f ∧
      M = fun j i => fP (η i) fun t => f (C'.γ j t)} with h𝒩
  have hfin : 𝒩.Finite := finite_twist _ hηm C'.adm
  obtain ⟨u₀, hu₀⟩ := exists_generic (𝓛 := ((fun M => mL M - sc S) '' 𝒩) \ {0})
    ((hfin.image _).subset sdiff_subset) fun L hL => hL.2
  obtain ⟨v₀, rfl⟩ := hc_surj h u₀
  have hs : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • v₀) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v₀
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hs.eventually hP)
  set v : ℕ → Fin (abelianPeriodDim g m) → ℂ :=
    fun n => (1 / (((n + n₀ : ℕ) : ℝ) + 1)) • v₀ with hv
  have hvt : Tendsto v atTop (𝓝 0) := hs.comp (tendsto_add_atTop_nat n₀)
  have hvP := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  have hx : Tendsto (fun n => h • C.Z (v n)) atTop (𝓝 (h • y)) :=
    ((continuous_const_smul h).tendsto y).comp (hZ.comp hvt)
  obtain ⟨n, f, hf, hmem, hper⟩ := (twist C' C'.mem hx
    (hB'.conv_zero (fun n => (hvP n).2.2) (hH.comp hvt))
    (Eventually.of_forall fun n => (hvP n).1).frequently).exists
  set M : Fin (abelianPeriodDim g m) → Fin (abelianPeriodDim g m) → ℂ :=
    fun j i => fP (η i) fun t => f (C'.γ j t) with hM
  have hMS : mL M = sc S := by
    by_contra hne
    refine hu₀ (mL M - sc S) ⟨⟨M, ⟨f, hf, rfl⟩, rfl⟩, fun h0 => hne (sub_eq_zero.1 h0)⟩ ?_
    have h1 : mL M (hc h (v n)) = sc S (hc h (v n)) := by
      funext j
      have h2 := hper j
      have h3 := congrFun (hvP n).2.1 j
      rw [h2, hB'.period (hvP n).2.2 (Adm.comp (C'.adm j) hf).1, period_aff hf (C'.adm j).1,
        Pi.add_apply, C'.E_eq C'.mem] at h3
      exact add_left_cancel h3
    have h4 : hc h (v n) = ((1 / (((n + n₀ : ℕ) : ℝ) + 1) : ℝ) : ℂ) • hc h v₀ := by
      rw [hv]; simp only []; rw [hc_smul]; funext k; exact Complex.real_smul
    rw [h4, map_smul, map_smul] at h1
    have h5 : ((1 / (((n + n₀ : ℕ) : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by positivity)
    rw [LinearMap.sub_apply, smul_right_injective _ h5 h1, sub_self]
  -- the good identification
  have hφ' : IsAffineHomeo (C.β y) (C'.β (h • y)) h.val (φ.trans f.symm) := by
    have := hφ.trans (aff_symm hf)
    rwa [Matrix.one_mul] at this
  refine ⟨φ.trans f.symm, hφ', fun i j δ hδ k => ?_⟩
  have e1 : fP (η k) (φ ∘ δ) = fP (θ k) δ :=
    fP_map hφ (fun x hx v => push_apply hφ (θ k) hx v) hδ
  have hδ' : IsRelPath 𝔐.p₀ κ i j ((φ.trans f.symm) ∘ δ) := .affine hφ' hδ
  have e2 : fP (η k) (f ∘ ((φ.trans f.symm) ∘ δ)) = fP (pul f (η k)) ((φ.trans f.symm) ∘ δ) :=
    fP_map hf (fun x _ v => rfl) hδ'
  have e3 : f ∘ ((φ.trans f.symm) ∘ δ) = φ ∘ δ := funext fun t => f.apply_symm_apply _
  have e4 := coef_vf hθ' (pul_mem hf (hηm k)) hδ'
  rw [coV, ← hθ.im, ← e1, ← e3, e2, e4]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [fP_pul (aff_c1 hf).1 (C'.adm l).1]
  have h1 := congrFun (LinearMap.congr_fun hMS (Pi.single k 1)) l
  rw [sc_apply] at h1
  simpa [mL, Pi.single_apply] using h1

/-- the chart at another point of its domain -/
def cen {x y : X} (C : PCh 𝔐 x) (hy : y ∈ C.U) : PCh 𝔐 y := { C with mem := hy }

lemma Dual.cen {x y : X} {C : PCh 𝔐 x} {θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀} (h : Dual C θ)
    (hy : y ∈ C.U) : Dual (Sat19Com.cen C hy) θ := ⟨h.mem, h.dual, h.real⟩

/-- **the identifications of the surfaces on overlaps, and along `SL(2, ℝ)` near `1`, can be chosen
compatible with the classes of paths** -/
theorem exists_trans {x x' y : X} (C : PCh 𝔐 x) (C' : PCh 𝔐 x') (hy : y ∈ C.U) (hy' : y ∈ C'.U) :
    ∀ᶠ h : SL(2, ℝ) in 𝓝 1, h • y ∈ C'.U ∧
      ∃ φ : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo (C.β y) (C'.β (h • y)) h.val φ ∧
        ∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ → ∀ᶠ y' in 𝓝 y,
          (C'.β y').pathPeriod (φ ∘ δ) = (C.β y').pathPeriod δ := by
  have hct : ContinuousSMul SL(2, ℝ) X := hS.periodManifold.continuousSMul_sl2
  obtain ⟨θ, hθ⟩ := exists_dual' C
  obtain ⟨θ', hθ'⟩ := exists_dual' C'
  have p := isPer_chart C.he (C.sub hy)
  have p' := isPer_chart C'.he (C'.sub hy')
  obtain ⟨S, hS'⟩ := p.trans hS.periodManifold p'
  have h1 : ∀ᶠ h : SL(2, ℝ) in 𝓝 1, h • y ∈ C'.U := by
    have h2 : Tendsto (fun h : SL(2, ℝ) => h • y) (𝓝 1) (𝓝 y) := by
      have h3 : Continuous fun h : SL(2, ℝ) => h • y := by fun_prop
      have := h3.tendsto 1
      rwa [one_smul] at this
    exact h2.eventually (C'.isOpen.mem_nhds hy')
  have h2 := p'.near_one hS.periodManifold
  rw [nhds_prod_eq] at h2
  filter_upwards [h1, h2.curry] with h h3 h4
  refine ⟨h3, ?_⟩
  obtain ⟨φ, hφ, hco⟩ := exists_good (cen C hy) (cen C' h3) (hθ.cen hy) (hθ'.cen h3) (S := S) (by
    filter_upwards [h4, hS'] with z h5 h6
    exact h5.trans (by rw [h6]; rfl))
  refine ⟨φ, hφ, fun i j δ hδ => ?_⟩
  filter_upwards [hS', C.isOpen.mem_nhds hy, C'.isOpen.mem_nhds hy'] with z h5 h6 h7
  rw [per' hθ' (.affine hφ hδ) h7, per' hθ hδ h6]
  have h8 : C'.E z = sc S (C.E z) := by
    show pcH _ _ = _
    rw [h5, pcH_pm]; rfl
  simp only [h8, sc_apply, hco i j δ hδ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

end Chart

end Sat19Com
end RationalBilliards
