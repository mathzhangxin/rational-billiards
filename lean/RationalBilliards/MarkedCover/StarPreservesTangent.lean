/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.HarmonicSplitting

/-!
# The Hodge star preserves the absolute tangent space, and `Ω` is symplectic on it

Paper, tex 774–775, 799–807: "by [Fi16a, Theorem 1.3] the Hodge star maps the flat subbundle
`𝒱_a` […] to a flat subbundle.  This image contains the tautological plane at every point; since
the period rows of nearby points span `𝒱_a`, it contains `𝒱_a`, and it equals `𝒱_a` by dimension.
The pair `(πx, πy)` is Hodge-orthonormal in area one."

* `HarmIn.star_dev`: `∗ Re ω = Im ω`, that is `G πx = J πy`;
* `HarmIn.exists_star`: every class of `𝒱_a` is the star of a class of `𝒱_a`;
* **`HarmIn.star_pair`**: for every `b` there is an `a` with `J b = G a` and `G b = - J a` (the
  star is `J⁻¹ G` and its square is `-1`);
* **`HarmIn.symplectic`**: `Ω` is nondegenerate on `𝒱_a` ([AEM17] in tex 774–775; here it follows
  from the invariance under the star): if `b = ∗a` and `Ω(·, b) = 0` then `a` has energy zero.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat18Com

open Dynamics Moduli Thm18 Sat11Top

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- the periods of a multiple of a form -/
lemma formPeriod_const_smul {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀]
    [ConnectedSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {p₀ : Fin m → S₀} (α : TranslationStructure S₀ p₀ κ) (c : ℂ)
    (ϑ : @TauCeti.RiemannSurface.OneForm S₀ _ α.complexCharts) (γ : ℝ → S₀) :
    formPeriod α (c • ϑ) γ = c * formPeriod α ϑ γ := by
  unfold formPeriod
  rw [← intervalIntegral.integral_const_mul]
  rfl

namespace Marking

variable {𝔐 : SurfaceModel g κ A} {V : VModel₁} {Mt : Type} [TopologicalSpace Mt]
  [MulAction SL(2, ℝ) Mt] {pr : Mt → unitAreaLocus A}
  {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)} (P : Marking 𝔐 V pr dev)

include P

/-- a vector of `V` whose periods are the values of `F` gives `F` its absolute class -/
lemma hasClass_of_vec {p : Mt} (v : Fin V.dV → ℝ) {F : (ℝ → 𝔐.S₀) → ℝ}
    (h : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → P.ev p γ (P.inc v) = F γ) :
    HasClass 𝔐 V P.inc P.kap (P.ev p) (V.absP v) F := by
  obtain ⟨f, hf⟩ := (P.inc_K_iff 0 (V.adapt v).2).2 rfl
  refine ⟨f, fun i j γ hγ => ?_⟩
  rw [← h i j γ hγ, ← hf, ← map_add]
  congr 2
  refine V.adapt.injective ?_
  rw [map_add]
  ext <;> simp [VModel₁.absP, VModel₁.vec]

omit P in
lemma _root_.RationalBilliards.Sat18Com.HasClass.neg
    {inc : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
    {kap : (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
    {e : (ℝ → 𝔐.S₀) → (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ} {a : Fin V.N → ℝ}
    {F : (ℝ → 𝔐.S₀) → ℝ} (h : HasClass 𝔐 V inc kap e a F) :
    HasClass 𝔐 V inc kap e (-a) (fun γ => -F γ) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨-f, fun i j γ hγ => ?_⟩
  have h1 : V.vec (-a) 0 = -V.vec a 0 := by
    rw [VModel₁.vec, VModel₁.vec, ← map_neg, Prod.neg_mk, neg_zero]
  beta_reduce
  rw [hf i j γ hγ, h1, map_neg, map_neg, ← neg_add, map_neg]

/-- the periods of `ω` are the period rows -/
lemma ev_row (p : Mt) (i j : Fin m) (γ : ℝ → 𝔐.S₀) (hγ : IsRelPath 𝔐.p₀ κ i j γ) :
    P.ev p γ (P.inc (dev p).1) = (formPeriod (𝔐.α (pr p)) (𝔐.α (pr p)).ω γ).re ∧
      P.ev p γ (P.inc (dev p).2) = (formPeriod (𝔐.α (pr p)) (𝔐.α (pr p)).ω γ).im := by
  rw [formPeriod_ω, ← P.ev_dev p i j γ hγ]
  exact ⟨rfl, rfl⟩

/-- **Every class of `𝒱_a` is the star of a class of `𝒱_a`** (tex 801–806): the image of `𝒱_a` under
the star is flat ([Fi16a, Theorem 1.3]) and contains the period rows of all points -/
theorem exists_star (hdev : ∀ p, Filter.map dev (𝓝 p) = 𝓝[{q | V.Ωf q.1 q.2 = 1}] (dev p))
    (p : Mt) (b : Fin V.N → ℝ) :
    ∃ (a : Fin V.N → ℝ) (ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts),
      (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ x) ∧
      HasClass 𝔐 V P.inc P.kap (P.ev p) a (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).re) ∧
      HasClass 𝔐 V P.inc P.kap (P.ev p) b (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).im) := by
  obtain ⟨W, hW⟩ := P.star_flat
  -- the first row of every point is the star of `-y`
  have h1 : ∀ q, (dev q).1 ∈ W.comap P.inc := fun q => by
    refine (hW q _).2 ⟨-V.absP (dev q).2, 0, Complex.I • (𝔐.α (pr q)).ω, fun x =>
      @TauCeti.RiemannSurface.OneForm.HolomorphicAt.const_smul 𝔐.S₀ _
        (𝔐.α (pr q)).complexCharts _ _ ((𝔐.α (pr q)).holomorphic x) _, ?_, fun i j γ hγ => ?_⟩
    · obtain ⟨f, hf⟩ := HasClass.neg (P.hasClass_of_vec (p := q) (dev q).2
        fun i j γ hγ => (P.ev_row q i j γ hγ).2)
      refine ⟨f, fun i j γ hγ => ?_⟩
      rw [← hf i j γ hγ]
      beta_reduce
      rw [formPeriod_const_smul]; simp
    · rw [map_zero, add_zero, (P.ev_row q i j γ hγ).1, formPeriod_const_smul]; simp
  -- so the class `(b, 0)` is in the flat subbundle, and is the star of some `a` at `p`
  obtain ⟨a, f, ϑ, hϑ, h2, h3⟩ := (hW p _).1 (rows_span V.Ωf (mem_of_map_nhds (hdev p)) (hdev p)
    (W.comap P.inc) (Eventually.of_forall h1) (V.vec b 0))
  exact ⟨a, ϑ, hϑ, h2, f, fun i j γ hγ => (h3 i j γ hγ).symm⟩

end Marking

namespace HarmIn

variable {𝔐 : SurfaceModel g κ A} {V : VModel₀} {Mt : Type} [TopologicalSpace Mt]
  [MulAction SL(2, ℝ) Mt] {pr : Mt → unitAreaLocus A}
  {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)}
  {hodgeG : Mt → Matrix (Fin V.N) (Fin V.N) ℝ} (P : HarmIn 𝔐 V pr dev hodgeG)

include P

/-- **`∗ Re ω = Im ω`** (tex 806–807) -/
theorem star_dev (p : Mt) : hodgeG p *ᵥ V.absP (dev p).1 = V.J *ᵥ V.absP (dev p).2 :=
  (P.hodge_inner p _ _ (𝔐.α (pr p)).ω (𝔐.α (pr p)).holomorphic
    (P.hasClass_of_vec _ fun i j γ hγ => (P.ev_row p i j γ hγ).1)
    (P.hasClass_of_vec _ fun i j γ hγ => (P.ev_row p i j γ hγ).2)).symm

/-- **the star maps `𝒱_a` to itself, and its square is `-1`** (tex 801–806) -/
theorem star_pair (hdev : ∀ p, Filter.map dev (𝓝 p) = 𝓝[{q | V.Ωf q.1 q.2 = 1}] (dev p))
    (p : Mt) (b : Fin V.N → ℝ) :
    ∃ a : Fin V.N → ℝ, V.J *ᵥ b = hodgeG p *ᵥ a ∧ hodgeG p *ᵥ b = V.J *ᵥ (-a) := by
  obtain ⟨a, ϑ, hϑ, h1, h2⟩ := P.exists_star hdev p b
  refine ⟨a, P.hodge_inner p a b ϑ hϑ h1 h2, (P.hodge_inner p b (-a) ((-Complex.I) • ϑ) (fun x =>
    @TauCeti.RiemannSurface.OneForm.HolomorphicAt.const_smul 𝔐.S₀ _
      (𝔐.α (pr p)).complexCharts _ _ (hϑ x) _) ?_ ?_).symm⟩
  · obtain ⟨f, hf⟩ := h2
    refine ⟨f, fun i j γ hγ => ?_⟩
    rw [← hf i j γ hγ]
    beta_reduce
    rw [formPeriod_const_smul]; simp
  · obtain ⟨f, hf⟩ := HasClass.neg h1
    refine ⟨f, fun i j γ hγ => ?_⟩
    rw [← hf i j γ hγ]
    beta_reduce
    rw [formPeriod_const_smul]; simp

/-- **`Ω` is symplectic on `𝒱_a`** (tex 774–775, where [AEM17] is cited) -/
theorem symplectic [Nonempty Mt]
    (hdev : ∀ p, Filter.map dev (𝓝 p) = 𝓝[{q | V.Ωf q.1 q.2 = 1}] (dev p)) (b : Fin V.N → ℝ)
    (hb : V.J *ᵥ b = 0) : b = 0 := by
  obtain ⟨p⟩ := ‹Nonempty Mt›
  obtain ⟨a, ϑ, hϑ, h1, f, h2⟩ := P.exists_star hdev p b
  have h3 := P.energy p a ϑ hϑ h1
  rw [← P.hodge_inner p a b ϑ hϑ h1 ⟨f, h2⟩, hb, dotProduct_zero, ENNReal.ofReal_zero] at h3
  have h4 : P.inc (V.vec b 0) + P.kap f = 0 := P.ev_inj p _ fun i j γ hγ => by
    rw [← h2 i j γ hγ]
    beta_reduce
    rw [Sat15.formPeriod_eq_zero_of_energy hϑ h3 hγ, Complex.zero_im]
  exact (P.inc_K_iff b 0).1 ⟨-f, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h4⟩

omit P in
/-- `G J G = J` in symplectic coordinates -/
theorem hodge_compat {V : VModel} {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)}
    {hodgeG : Mt → Matrix (Fin V.N) (Fin V.N) ℝ} (P : HarmIn 𝔐 V.raw pr dev hodgeG)
    (hdev : ∀ p, Filter.map dev (𝓝 p) = 𝓝[{q | V.Ωf q.1 q.2 = 1}] (dev p)) (p : Mt) :
    hodgeG p * V.J * hodgeG p = V.J := by
  have hJJ : V.J * V.J = -1 := by
    have := V.J_orth
    rw [V.J_anti, Matrix.neg_mul] at this
    rw [← this, neg_neg]
  refine Matrix.ext_of_mulVec_single fun k => ?_
  have h0 : ∃ a : Fin V.N → ℝ, V.J *ᵥ (Pi.single k 1) = hodgeG p *ᵥ a ∧
    hodgeG p *ᵥ (Pi.single k 1) = V.J *ᵥ (-a) := P.star_pair hdev p (Pi.single k 1)
  obtain ⟨a, h1, h2⟩ := h0
  rw [← mulVec_mulVec, h2, ← mulVec_mulVec, mulVec_mulVec (-a), hJJ, h1]
  rw [neg_mulVec, one_mulVec, neg_neg]

end HarmIn

end Sat18Com
end RationalBilliards
