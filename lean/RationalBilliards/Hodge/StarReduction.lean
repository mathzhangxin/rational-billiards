/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.HodgeTheoremContinuous

/-!
# The flat star of the constructed cover: reduction and special cases

Paper, tex 799–807.  `CovDat.StarFlat` is [Fi16a, Theorem 1.3] on the constructed
cover, proved in `Hodge/StarFlat.lean` from [Fi17, Corollary 1.3 (i)].  Here, without that axiom:

* `CovDat.starFlat_of_inv`: it follows when the star preserves `𝒱_a` at every point.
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

/-- a vector of the row tangent space is a class `(a, 0)` up to a coboundary -/
lemma exists_cls {u : Fin (abelianPeriodDim g m) → ℝ} (hu : u ∈ C.W) :
    ∃ a f, u = C.inc (C.mc.V₀.vec a 0) + C.kap f := by
  let v := C.L.linv u
  have h1 : C.inc v = u := C.L.inc_linv u hu
  let a := (C.mc.V₀.adapt v).1
  let z := (C.mc.V₀.adapt v).2
  obtain ⟨f, hf⟩ := (C.inc_K_iff 0 z).2 rfl
  refine ⟨a, f, ?_⟩
  rw [← h1, ← hf, ← map_add]
  congr 1
  refine C.mc.V₀.adapt.injective ?_
  rw [map_add]
  ext <;> simp [Sat18Com.VModel₁.vec, a, z]

lemma ev_injp {p : C.mc.Mt} {u v : Fin (abelianPeriodDim g m) → ℝ}
    (h : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → C.ev p γ u = C.ev p γ v) : u = v :=
  sub_eq_zero.1 ((mkData 𝔐).ev_inj p.1 _ fun i j γ hγ => by
    have h1 := h i j γ hγ
    show C.ev p γ (u - v) = 0
    rw [map_sub, h1, sub_self])

/-- **[Fi16a, Theorem 1.3] from the invariance of `𝒱_a` under the star** at every point -/
theorem starFlat_of_inv (h : ∀ (p : C.mc.Mt) (a : Fin C.mc.V₀.N → ℝ)
      (ϑ : @OneForm 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts),
      (∀ x, @OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts ϑ x) →
      C.Cls p a (fun γ => (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).re) →
      ∃ b, C.Cls p b (fun γ => (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).im)) : C.StarFlat := by
  refine ⟨C.W ⊔ LinearMap.range C.kap, fun p c => ⟨fun hc => ?_, ?_⟩⟩
  · obtain ⟨u, hu, _, ⟨f₀, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
    obtain ⟨b, f, rfl⟩ := C.exists_cls hu
    obtain ⟨h₁, h₁', ϑ, ⟨f₁, hf₁⟩, hϑ, hev⟩ := C.hodge_point b p
    obtain ⟨a, fa, hfa⟩ := h p b ϑ hϑ ⟨f₁,
        fun i j γ hγ => by rw [← hf₁]; exact (hev i j γ hγ).1.symm⟩
    refine ⟨-a, f₁ - f - f₀, Complex.I • ϑ, fun x =>
      @OneForm.HolomorphicAt.const_smul 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts _ _ (hϑ x) _,
      ⟨-fa, fun i j γ hγ => ?_⟩, fun i j γ hγ => ?_⟩
    · have h1 : C.mc.V₀.vec (-a) 0 = -C.mc.V₀.vec a 0 := by
        rw [Sat18Com.VModel₁.vec, Sat18Com.VModel₁.vec, ← map_neg, Prod.neg_mk, neg_zero]
      beta_reduce
      rw [Sat18Com.formPeriod_const_smul, h1, map_neg, map_neg, ← neg_add, map_neg, ← hfa i j γ hγ]
      simp
    · rw [Sat18Com.formPeriod_const_smul]
      have h1 : C.inc (C.mc.V₀.vec b 0) + C.kap f + C.kap f₀ + C.kap (f₁ - f - f₀) = h₁ := by
        rw [hf₁, map_sub, map_sub]; abel
      rw [h1, (hev i j γ hγ).1]; simp
  · rintro ⟨a, f, ϑ, hϑ, hcl, him⟩
    obtain ⟨b, fb, hfb⟩ := h p a ϑ hϑ hcl
    have h1 : c + C.kap f = C.inc (C.mc.V₀.vec b 0) + C.kap fb :=
      C.ev_injp (p := p) fun i j γ hγ => (him i j γ hγ).trans (hfb i j γ hγ)
    rw [eq_sub_of_add_eq h1, add_sub_assoc, ← map_sub]
    exact Submodule.add_mem_sup (C.L.inc_mem _) (LinearMap.mem_range_self _ _)

end CovDat

end Sat19Com
end RationalBilliards
