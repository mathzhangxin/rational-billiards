/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.DirichletPrinciple
import RationalBilliards.MarkedCover.OmegaIsIntersection

/-!
# The Hodge theorem on the marked cover, pointwise

Paper, tex 774–782, 1645–1646.

* `rad_eq`: **the radical of `Ω` is the space of coboundaries** (dimension count: `Ω` has rank `2g`
  on a space of dimension `2g + m - 1`, and the coboundaries have dimension `m - 1`);
* `CovDat.hodge_point`: at every point of the constructed cover every absolute class is the class of
  the real part of a holomorphic form.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat19Com

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

lemma stdOm_single_B (hm : 1 ≤ m) (v : Fin (abelianPeriodDim g m) → ℝ) (k : Fin g) :
    stdOm hm v (Pi.single (iB hm k) 1) = v (iA hm k) := by
  rw [stdOm_apply, Finset.sum_eq_single k]
  · have h1 : iA hm k ≠ iB hm k := fun h => by
      have := congrArg Fin.val h
      simp only [iA, iB] at this
      have := k.2; omega
    rw [Pi.single_eq_same, Pi.single_eq_of_ne h1]; ring
  · intro l _ hl
    have h1 : iA hm l ≠ iB hm k := fun h => by
      have := congrArg Fin.val h
      simp only [iA, iB] at this
      have := l.2; omega
    have h2 : iB hm l ≠ iB hm k := fun h => hl (by
      have := congrArg Fin.val h
      simp only [iB] at this
      exact Fin.ext (by omega))
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]; ring
  · simp

lemma stdOm_single_A (hm : 1 ≤ m) (v : Fin (abelianPeriodDim g m) → ℝ) (k : Fin g) :
    stdOm hm v (Pi.single (iA hm k) 1) = -v (iB hm k) := by
  rw [stdOm_apply, Finset.sum_eq_single k]
  · have h1 : iB hm k ≠ iA hm k := fun h => by
      have := congrArg Fin.val h
      simp only [iA, iB] at this
      have := k.2; omega
    rw [Pi.single_eq_same, Pi.single_eq_of_ne h1]; ring
  · intro l _ hl
    have h1 : iB hm l ≠ iA hm k := fun h => by
      have := congrArg Fin.val h
      simp only [iA, iB] at this
      have := k.2; omega
    have h2 : iA hm l ≠ iA hm k := fun h => hl (by
      have := congrArg Fin.val h
      simp only [iA] at this
      exact Fin.ext this)
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]; ring
  · simp

/-- the first `2g` coordinates -/
def fst2 {g m : ℕ} (hm : 1 ≤ m) : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin g → ℝ) × (Fin g →
    ℝ) where
  toFun v := (fun k => v (iA hm k), fun k => v (iB hm k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma fst2_surj {g m : ℕ} (hm : 1 ≤ m) : Function.Surjective (fst2 (g := g) hm) := by
  rintro ⟨u, v⟩
  refine ⟨fun j => if h : j.val < g then u ⟨j, h⟩ else
    if h' : j.val - g < g then v ⟨j - g, h'⟩ else 0, Prod.ext (funext fun k => ?_)
      (funext fun k => ?_)⟩
  · show (if h : (iA hm k).val < g then _ else _) = _
    have h1 : (iA hm k).val < g := k.2
    rw [dite_eq_left h1]; rfl
  · show (if h : (iB hm k).val < g then _ else _) = _
    have h1 : ¬ (iB hm k).val < g := by simp [iB]
    have h2 : (iB hm k).val - g < g := by simp [iB]
    rw [dite_eq_right h1, dite_eq_left h2]
    congr 1
    exact Fin.ext (by simp [iB])

/-- the kernel of the coboundary: the constants -/
lemma kpV_ker {x : X} (C : PCh 𝔐 x) {f : Fin m → ℝ} (hf : kpV C f = 0) (i j : Fin m) :
    f i = f j := by
  have := nonempty_fin (hS := hS)
  obtain ⟨G, hG, hGf, hv⟩ := exists_const 𝔐.spec.1 fun i => (f i : ℂ)
  obtain ⟨F, hF, hFd, hF0⟩ := exists_primitive_of_arcs hv fun i j δ hδ => dep C hv (fun k => by
    rw [fP_dm_γ hG hGf, hf]; simp) hδ.adm
  have h1 : IsLocallyConstant fun x => G x - F x := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    have h2 := const_of_hd (f := G) (g := F) (x := x) (η := dm G)
      (Eventually.of_forall fun y => HD.of_contMDiffAt (hG y)) (Eventually.of_forall hFd)
    exact h2
  have h2 := h1.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (𝔐.p₀ i))
    (mem_univ (𝔐.p₀ j))
  simp only [hF0, hGf, sub_zero] at h2
  exact_mod_cast h2

/-- **the radical of `Ω` is the space of the coboundaries** (tex 774–782) -/
theorem rad_eq {x : X} (C : PCh 𝔐 x) (T : GZ (abelianPeriodDim g m))
    (hA : ∀ᶠ z in 𝓝 x, A z = stdOm hS.admissible.2.1 (gl _ T (C.e z).1) (gl _ T (C.e z).2))
    {v : Fin (abelianPeriodDim g m) → ℝ}
    (hv : ∀ u, stdOm hS.admissible.2.1 (gl _ T v) (gl _ T u) = 0) : ∃ f, kpV C f = v := by
  have hm := hS.admissible.2.1
  let Φ : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin g → ℝ) × (Fin g → ℝ) :=
    (fst2 hm) ∘ₗ (gl _ T).toLinearMap
  have hker : ∀ v, (∀ u, stdOm hm (gl _ T v) (gl _ T u) = 0) → v ∈ LinearMap.ker Φ := fun v h => by
    have h1 : ∀ w, stdOm hm (gl _ T v) w = 0 := fun w => by
      have := h ((gl _ T).symm w)
      rwa [LinearEquiv.apply_symm_apply] at this
    refine LinearMap.mem_ker.2 (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
    · exact (stdOm_single_B hm _ k).symm.trans (h1 _)
    · exact neg_eq_zero.1 ((stdOm_single_A hm _ k).symm.trans (h1 _))
  have hle : LinearMap.range (kpV C) ≤ LinearMap.ker Φ := by
    rintro _ ⟨f, rfl⟩
    refine hker _ fun u => ?_
    have h1 := rad' C (Ω := (stdOm (g := g) hm).compl₁₂ (gl _ T).toLinearMap
      (gl _ T).toLinearMap) hA f
    exact LinearMap.congr_fun h1 u
  have hΦ : LinearMap.range Φ = ⊤ :=
    LinearMap.range_eq_top.2 ((fst2_surj hm).comp (gl _ T).surjective)
  have d1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hΦ, finrank_top] at d1
  have d2 := LinearMap.finrank_range_add_finrank_ker (kpV C)
  have d3 : Module.finrank ℝ (LinearMap.ker (kpV C)) ≤ 1 := by
    refine finrank_le_one (⟨fun _ => 1, ?_⟩ : LinearMap.ker (kpV C)) fun w => ?_
    · refine LinearMap.mem_ker.2 (funext fun k => ?_)
      show (1 : ℝ) - 1 = 0
      ring
    · obtain ⟨i⟩ := nonempty_fin (hS := hS)
      refine ⟨w.1 i, Subtype.ext (funext fun j => ?_)⟩
      show w.1 i * 1 = w.1 j
      rw [mul_one, kpV_ker C (LinearMap.mem_ker.1 w.2) i j]
  have h1 : LinearMap.range (kpV C) = LinearMap.ker Φ := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at d1
    rw [Module.finrank_fin_fun] at d2
    have d4 : abelianPeriodDim g m = 2 * g + m - 1 := rfl
    omega
  have h2 : v ∈ LinearMap.range (kpV C) := h1 ▸ hker v hv
  exact h2

namespace CovDat

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

/-- **the Hodge theorem at a point of the cover** (tex 1645–1646): the class `a` is the class of the
real part of a holomorphic form -/
theorem hodge_point (a : Fin C.mc.V₀.N → ℝ) (p : C.mc.Mt) :
    ∃ (h h' : Fin (abelianPeriodDim g m) → ℝ) (ϑ : @OneForm 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts),
      (∃ f, h = C.inc (C.mc.V₀.vec a 0) + C.kap f) ∧
        (∀ x, @OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts ϑ x) ∧
        ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
          C.ev p γ h = (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).re ∧
          C.ev p γ h' = (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).im := by
  have hm := hS.admissible.2.1
  let P : Fr (abelianPeriodDim g m) X := p.1
  let C₀ := cht 𝔐 P.base
  let T := (mkData 𝔐).T P
  let f₀ := (mkData 𝔐).gm P.base
  have hf₀ : IsAffineHomeo (C₀.β P.base) (𝔐.α P.base) 1 f₀ := (mkData 𝔐).gm_spec P.base
  have hθ := tht_spec 𝔐 P.base
  have hA : ∀ᶠ z in 𝓝 P.base, A z = stdOm hm (gl _ T (C₀.e z).1) (gl _ T (C₀.e z).2) :=
    area_frame_mt (mkData 𝔐) p.2
  -- the form with given periods
  let η : (Fin (abelianPeriodDim g m) → ℝ) → FF 𝔐.S₀ := fun u =>
    pul f₀.symm (lin (tht 𝔐 P.base) fun k => (u k : ℂ))
  have hη : ∀ u, η u ∈ VF 𝔐.p₀ := fun u => pul_mem (aff_symm hf₀) (lin_mem hθ.mem _)
  have rη : ∀ u x v, (η u x v).im = 0 := fun u x v => by
    show (lin (tht 𝔐 P.base) (fun k => (u k : ℂ)) _ _).im = 0
    rw [lin_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Complex.im_ofReal_mul, hθ.real, mul_zero]
  have pη : ∀ u k, (fP (η u) fun t => f₀ (C₀.γ k t)).re = u k := fun u k => by
    have h1 : fP (η u) (fun t => f₀ (C₀.γ k t)) =
        fP (lin (tht 𝔐 P.base) fun k => (u k : ℂ)) (C₀.γ k) := by
      have h2 := fP_pul (η := lin (tht 𝔐 P.base) fun k => (u k : ℂ)) (aff_c1 (aff_symm hf₀)).1
        (Adm.comp (C₀.adm k) hf₀).1
      refine h2.trans ?_
      congr 1
      funext t
      exact f₀.symm_apply_apply _
    rw [h1, fP_lin (fun k => (hθ.mem k).1) _ (C₀.adm k).1]
    have h3 : ∀ i, (u i : ℂ) * fP (tht 𝔐 P.base i) (C₀.γ k) = if i = k then (u i : ℂ) else 0 :=
      fun i => by rw [hθ.dual i k]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => h3 i]
    simp
  set u₀ := gl _ T⁻¹ (C.inc (C.mc.V₀.vec a 0)) with hu₀
  obtain ⟨ϑ, hϑ, hper⟩ := exists_harm C₀ hf₀
    (Ω := (stdOm (g := g) hm).compl₁₂ (gl _ T).toLinearMap (gl _ T).toLinearMap) hA (hη u₀) (rη u₀)
  set w : Fin (abelianPeriodDim g m) → ℝ :=
    fun k => (formPeriod (𝔐.α P.base) ϑ fun t => f₀ (C₀.γ k t)).re with hw
  set w' : Fin (abelianPeriodDim g m) → ℝ :=
    fun k => (formPeriod (𝔐.α P.base) ϑ fun t => f₀ (C₀.γ k t)).im with hw'
  obtain ⟨f, hf⟩ := rad_eq C₀ T hA (v := w - u₀) fun u => by
    have h1 := hper (η u) (hη u) (rη u)
    simp only [pη] at h1
    have h2 : stdOm hm (gl _ T u) (gl _ T w) = stdOm hm (gl _ T u) (gl _ T u₀) := h1
    have h3 := stdOm_self hm (gl _ T u + gl _ T (w - u₀))
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, stdOm_self, stdOm_self] at h3
    have h4 : stdOm hm (gl _ T u) (gl _ T (w - u₀)) = 0 := by
      rw [map_sub, map_sub, h2, sub_self]
    rw [h4] at h3
    linarith
  have hkap : C.kap f = gl _ T (kpV C₀ f) := by
    have h2 : C.kap = (mkData 𝔐).kap p.1 := p.2.2.symm
    rw [h2]; rfl
  have hev : ∀ (v : Fin (abelianPeriodDim g m) → ℝ) (γ : ℝ → 𝔐.S₀),
      C.ev p γ (gl _ T v) = coV (tht 𝔐 P.base) (f₀.symm ∘ γ) ⬝ᵥ v := fun v γ => by
    show (mkData 𝔐).ev P γ (gl _ T v) = _
    rw [(mkData 𝔐).ev_apply, MkData.gl_inv_apply]; rfl
  refine ⟨gl _ T w, gl _ T w', ϑ, ⟨f, ?_⟩, hϑ, fun i j γ hγ => ?_⟩
  · rw [hkap, hf, map_sub, hu₀, MkData.gl_apply_inv, add_sub_cancel]
  · have h1 := formPeriod_coef P.base hϑ ((mkData 𝔐).relPath_gm (x := P.base) hγ)
    have h2 : (mkData 𝔐).gm P.base ∘ ((mkData 𝔐).gm P.base).symm ∘ γ = γ :=
      funext fun t => ((mkData 𝔐).gm P.base).apply_symm_apply _
    rw [h2] at h1
    refine ⟨(hev w γ).trans ?_, (hev w' γ).trans ?_⟩
    · exact (dot_re _ _).symm.trans (congrArg Complex.re h1).symm
    · exact (dot_im _ _).symm.trans (congrArg Complex.im h1).symm

end CovDat

end Sat19Com
end RationalBilliards
