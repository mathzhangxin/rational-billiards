/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.StarReduction

/-!
# The Hodge theorem for all classes on the marked cover

`Sat19ComEx`, `Sat19ComHT`, `Sat19ComHodge` for every relative class `c` (there: for the classes of
the
tangent space of `M`), used for [Fi16a, Theorem 1.3].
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

namespace CovDat

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

/-- **the Hodge theorem at a point of the cover**, every class -/
theorem full_point (c : Fin (abelianPeriodDim g m) → ℝ) (p : C.mc.Mt) :
    ∃ (h h' : Fin (abelianPeriodDim g m) → ℝ) (ϑ : @OneForm 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts),
      (∃ f, h = c + C.kap f) ∧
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
  set u₀ := gl _ T⁻¹ (c) with hu₀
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

/-- **the Hodge theorem, with continuous relative classes**, every class -/
theorem full_thm (c : Fin (abelianPeriodDim g m) → ℝ) :
    ∃ h h' : C.mc.Mt → (Fin (abelianPeriodDim g m) → ℝ), Continuous h ∧
    Continuous h' ∧ ∀ p, (∃ f, h p = c + C.kap f) ∧
      ∃ ϑ : @OneForm 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts,
        (∀ x, @OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts ϑ x) ∧
        ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
          C.ev p γ (h p) = (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).re ∧
          C.ev p γ (h' p) = (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).im := by
  choose h h' ϑ hf hϑ hev using C.full_point c
  have hm := hS.admissible.2.1
  -- the continuity at a point
  have key : ∀ p : C.mc.Mt, ∀ ε > 0, ∀ᶠ q in 𝓝 p,
      ‖gl _ ((mkData 𝔐).T p.1)⁻¹ (h q) - gl _ ((mkData 𝔐).T p.1)⁻¹ (h p)‖ ≤ ε ∧
        ‖gl _ ((mkData 𝔐).T p.1)⁻¹ (h' q) - gl _ ((mkData 𝔐).T p.1)⁻¹ (h' p)‖ ≤ ε := by
    intro p ε hε
    let P : Fr (abelianPeriodDim g m) X := p.1
    set T := (mkData 𝔐).T P with hTd
    obtain ⟨C', he, hγ, hkp, hcv⟩ := exists_lch (cht 𝔐 P.base) (tht_spec 𝔐 P.base)
    set θ := tht 𝔐 P.base with hθd
    have hθ : Dual C' θ := ⟨(tht_spec 𝔐 P.base).mem, fun k j => by
      rw [hγ]; exact (tht_spec 𝔐 P.base).dual k j, (tht_spec 𝔐 P.base).real⟩
    have hA : ∀ᶠ z in 𝓝 P.base, A z = stdOm hm (gl _ T (C'.e z).1) (gl _ T (C'.e z).2) := by
      rw [he]; exact area_frame_mt (mkData 𝔐) p.2
    have hrad : ∀ v, (∀ u, (stdOm (g := g) hm).compl₁₂ (gl _ T).toLinearMap (gl _ T).toLinearMap
        u v = 0) → ∃ f, kpV C' f = v := fun v hv => rad_eq C' T hA fun u => by
      have h1 : stdOm hm (gl _ T u) (gl _ T v) = 0 := hv u
      have h3 := stdOm_self hm (gl _ T u + gl _ T v)
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, stdOm_self, stdOm_self,
        h1] at h3
      linarith
    have ht := triv P he hθ
    -- the periods of the classes in the family
    have hW : ∀ q : C.mc.Mt, q.1.base ∈ C'.U → ∀ Ψ : 𝔐.S₀ ≃ₜ 𝔐.S₀,
        IsAffineHomeo (C'.β q.1.base) (𝔐.α q.1.base) 1 Ψ →
        (∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ →
          ∀ v, (mkData 𝔐).ev q.1 (Ψ ∘ δ) (gl _ T v) = coV θ δ ⬝ᵥ v) →
        ∃ η : OneForm (Cx (C'.β q.1.base)), (∀ x, η.HolomorphicAt x) ∧
          ∀ k, gl _ T⁻¹ (h q) k = (formPeriod (C'.β q.1.base) η (C'.γ k)).re ∧
            gl _ T⁻¹ (h' q) k = (formPeriod (C'.β q.1.base) η (C'.γ k)).im := by
      intro q hq Ψ hΨ hevΨ
      let ϑq : OneForm (Cx (𝔐.α q.1.base)) := ϑ q
      have hϑq : ∀ x, ϑq.HolomorphicAt x := hϑ q
      obtain ⟨η, hη, hηp⟩ := pull_form hΨ hϑq
      have hθq := hθ.cen hq
      have h1 : ∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ → formPeriod (𝔐.α q.1.base) ϑq (Ψ ∘ δ) =
          ∑ k, (coV θ δ k : ℂ) * formPeriod (𝔐.α q.1.base) ϑq fun t => Ψ (C'.γ k t) :=
        fun i j δ hδ => formPeriod_chart (C := cen C' hq) hθq hΨ hϑq hδ
      have h2 : ∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ →
          coV θ δ ⬝ᵥ gl _ T⁻¹ (h q) = (formPeriod (𝔐.α q.1.base) ϑq (Ψ ∘ δ)).re ∧
          coV θ δ ⬝ᵥ gl _ T⁻¹ (h' q) = (formPeriod (𝔐.α q.1.base) ϑq (Ψ ∘ δ)).im :=
        fun i j δ hδ => by
          have h3 := hev q i j _ (MkData.isRelPath_one hΨ hδ)
          rw [← hevΨ i j δ hδ, ← hevΨ i j δ hδ, MkData.gl_apply_inv, MkData.gl_apply_inv]
          exact h3
      refine ⟨η, hη, fun k => ?_⟩
      have h4 : gl _ T⁻¹ (h q) - (fun k => (formPeriod (𝔐.α q.1.base) ϑq fun t =>
          Ψ (C'.γ k t)).re) = 0 :=
        inj' hθ fun i j δ hδ => by
          rw [dotProduct_sub, (h2 i j δ hδ).1, h1 i j δ hδ, dot_re, sub_self]
      have h5 : gl _ T⁻¹ (h' q) - (fun k => (formPeriod (𝔐.α q.1.base) ϑq fun t =>
          Ψ (C'.γ k t)).im) = 0 :=
        inj' hθ fun i j δ hδ => by
          rw [dotProduct_sub, (h2 i j δ hδ).2, h1 i j δ hδ, dot_im, sub_self]
      rw [hηp _ (C'.adm k).1]
      exact ⟨congrFun (sub_eq_zero.1 h4) k, congrFun (sub_eq_zero.1 h5) k⟩
    -- the family
    obtain ⟨hp, Ψ₀, hΨ₀, hev₀⟩ := ht.self_of_nhds
    obtain ⟨η₀, hη₀, hper₀⟩ := hW p hp Ψ₀ hΨ₀ hev₀
    obtain ⟨δ, hδ, hcont⟩ := cont_fam C' hθ hA hrad (aff_id (C'.β P.base)) hη₀ hε
    have hEc : ContinuousAt C'.E P.base := (pcH _).continuous.continuousAt.comp
      (C'.e.continuousAt (C'.sub C'.mem))
    have hbase : Tendsto (fun q : C.mc.Mt => q.1.base) (𝓝 p) (𝓝 P.base) :=
      (Fr.continuous_base.comp continuous_subtypeVal).tendsto p
    have hE : ∀ᶠ q : C.mc.Mt in 𝓝 p, ‖C'.E q.1.base - C'.E P.base‖ < δ := by
      have h1 := (hEc.tendsto.comp hbase).eventually (Metric.ball_mem_nhds _ hδ)
      filter_upwards [h1] with q hq using mem_ball_iff_norm.1 hq
    filter_upwards [(continuous_subtypeVal.tendsto p).eventually ht, hE] with q hq hq2
    obtain ⟨hqU, Ψ, hΨ, hevΨ⟩ := hq
    obtain ⟨η, hη, hper⟩ := hW q hqU Ψ hΨ hevΨ
    have hk := hcont _ hq2 _ (hcv _ hqU) η hη (by
      obtain ⟨f₁, hf₁⟩ := hf q
      obtain ⟨f₂, hf₂⟩ := hf p
      refine ⟨f₁ - f₂, fun k => ?_⟩
      rw [← (hper k).1, ← (hper₀ k).1, hkp]
      have h2 : C.kap = (mkData 𝔐).kap p.1 := p.2.2.symm
      have h3 : gl _ T⁻¹ (h q) - gl _ T⁻¹ (h p) = kpV (cht 𝔐 P.base) (f₁ - f₂) := by
        rw [← map_sub, hf₁, hf₂, add_sub_add_left_eq_sub, ← map_sub, h2]
        exact MkData.gl_inv_apply _ _
      exact congrFun h3 k)
    refine ⟨(pi_norm_le_iff_of_nonneg hε.le).2 fun k => ?_,
      (pi_norm_le_iff_of_nonneg hε.le).2 fun k => ?_⟩
    · rw [Pi.sub_apply, (hper k).1, (hper₀ k).1]; exact (hk k).1
    · rw [Pi.sub_apply, (hper k).2, (hper₀ k).2]; exact (hk k).2
  have hcts : ∀ s : C.mc.Mt → (Fin (abelianPeriodDim g m) → ℝ), (∀ p : C.mc.Mt, ∀ ε > 0,
      ∀ᶠ q in 𝓝 p, ‖gl _ ((mkData 𝔐).T p.1)⁻¹ (s q) - gl _ ((mkData 𝔐).T p.1)⁻¹ (s p)‖ ≤ ε) →
      Continuous s := fun s hs => continuous_iff_continuousAt.2 fun p => by
    have h1 : Tendsto (fun q => gl _ ((mkData 𝔐).T p.1)⁻¹ (s q)) (𝓝 p)
        (𝓝 (gl _ ((mkData 𝔐).T p.1)⁻¹ (s p))) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hs p (ε / 2) (half_pos hε)] with q hq
      rw [dist_eq_norm]; exact hq.trans_lt (half_lt_self hε)
    have h2 : Continuous (gl _ ((mkData 𝔐).T p.1)) :=
      LinearMap.continuous_of_finiteDimensional (gl _ ((mkData 𝔐).T p.1)).toLinearMap
    have h3 := (h2.tendsto _).comp h1
    have h4 : (gl _ ((mkData 𝔐).T p.1) ∘ fun q => gl _ ((mkData 𝔐).T p.1)⁻¹ (s q)) = s :=
      funext fun q => MkData.gl_apply_inv _ _
    rw [h4, MkData.gl_apply_inv] at h3
    exact h3
  exact ⟨h, h', hcts h fun p ε hε => (key p ε hε).mono fun q hq => hq.1,
    hcts h' fun p ε hε => (key p ε hε).mono fun q hq => hq.2, fun p => ⟨hf p, ϑ p, hϑ p, hev p⟩⟩

end CovDat

end Sat19Com
end RationalBilliards
