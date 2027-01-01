/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.HarmonicSplitting
import RationalBilliards.MarkedCover.KernelIsometric

/-!
# The marking and the Hodge norm in normalized coordinates

The change to symplectic coordinates of `𝒱_a` and isometric coordinates of `K` (tex 766–782,
4103–4110; `nrmV`), carried through the marking and the harmonic data of the marked cover.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat18Com

open Dynamics Moduli Thm18 Sat11Top

section Model

variable (V : VModel₀) (h : ∀ b, V.J *ᵥ b = 0 → b = 0)

/-- **the model in symplectic and isometric coordinates** -/
noncomputable def nrmV : VModel := isoV (V.nrm h)

/-- `Ω` does not change -/
theorem nrmV_Ωf (v w : Fin V.dV → ℝ) : (nrmV V h).Ωf v w = V.Ωf v w := V.nrm_Ωf h v w

/-- `K` does not change -/
theorem mem_nrmV_K (v : Fin V.dV → ℝ) : v ∈ (nrmV V h).K ↔ v ∈ V.K := V.mem_nrm_K h v

theorem relIso_nrmV : RelIso (nrmV V h) := relIso_iso _

lemma S_inj {a : Fin V.N → ℝ} (ha : V.S h *ᵥ a = 0) : a = 0 := by
  have h1 := (matE (V.S h) (V.isUnit_S h)).right_inv a
  have h2 : (V.S h)⁻¹ *ᵥ (V.S h *ᵥ a) = a := h1
  rw [← h2, ha, mulVec_zero]

lemma quad_tr {n : ℕ} (S G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    (S *ᵥ a) ⬝ᵥ (G *ᵥ (S *ᵥ a)) = a ⬝ᵥ ((Sᵀ * G * S) *ᵥ a) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, Matrix.dotProduct_mulVec a, Matrix.vecMul_transpose]

lemma pair_tr {n : ℕ} {S G J : Matrix (Fin n) (Fin n) ℝ} {a b : Fin n → ℝ}
    (h : J *ᵥ (S *ᵥ b) = G *ᵥ (S *ᵥ a)) : (Sᵀ * J * S) *ᵥ b = (Sᵀ * G * S) *ᵥ a := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, h, ← mulVec_mulVec, ← mulVec_mulVec]

end Model

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- the absolute class in the new coordinates -/
lemma hasClass_nrm {𝔐 : SurfaceModel g κ A} (V : VModel₀) (h : ∀ b, V.J *ᵥ b = 0 → b = 0)
    {inc : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
    {kap : (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
    {e : (ℝ → 𝔐.S₀) → (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ} {a : Fin V.N → ℝ}
    {F : (ℝ → 𝔐.S₀) → ℝ} :
    HasClass 𝔐 (nrmV V h).raw.toVModel₁ inc kap e a F ↔
      HasClass 𝔐 V.toVModel₁ inc kap e (V.S h *ᵥ a) F := by
  have hv : V.vec (V.S h *ᵥ a) (isoR (V.nrm h) *ᵥ 0) = V.vec (V.S h *ᵥ a) 0 :=
    congrArg _ (mulVec_zero _)
  refine exists_congr fun f => forall_congr' fun i => forall_congr' fun j => forall_congr' fun γ =>
    forall_congr' fun _ => ?_
  have h1 : e γ (inc ((nrmV V h).raw.vec a 0) + kap f) =
      e γ (inc (V.vec (V.S h *ᵥ a) 0) + kap f) :=
    congrArg (fun v => e γ (inc v + kap f)) hv
  exact ⟨fun h2 => h2.trans h1, fun h2 => h2.trans h1.symm⟩

/-- **The marking and the Hodge theorem in normalized coordinates** -/
noncomputable def HarmIn.nrm {𝔐 : SurfaceModel g κ A} {V : VModel₀} {Mt : Type}
    [TopologicalSpace Mt] [MulAction SL(2, ℝ) Mt] {pr : Mt → unitAreaLocus A}
    {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)} {hodgeG : Mt → Matrix (Fin V.N) (Fin V.N) ℝ}
    (P : HarmIn 𝔐 V pr dev hodgeG) (h : ∀ b, V.J *ᵥ b = 0 → b = 0) :
    HarmIn 𝔐 (nrmV V h).raw pr dev (fun p => (V.S h)ᵀ * hodgeG p * V.S h) where
  inc := P.inc
  kap := P.kap
  ev := P.ev
  inc_inj := P.inc_inj
  ev_dev := P.ev_dev
  inc_K_iff := fun a z => (P.inc_K_iff (V.S h *ᵥ a) (isoR (V.nrm h) *ᵥ z)).trans
    ⟨fun h1 => S_inj V h h1, fun h1 => (congrArg _ h1).trans (mulVec_zero _)⟩
  ev_inj := P.ev_inj
  ev_kap := P.ev_kap
  ev_smul := P.ev_smul
  hodge_thm := fun a => by
    obtain ⟨c, hc, h1⟩ := P.hodge_thm (V.S h *ᵥ a)
    refine ⟨c, hc, fun p => ⟨?_, (h1 p).2⟩⟩
    obtain ⟨f, hf⟩ := (h1 p).1
    refine ⟨f, hf.trans (congrArg (fun v => P.inc v + P.kap f) ?_)⟩
    exact (congrArg (V.vec (V.S h *ᵥ a)) (mulVec_zero (isoR (V.nrm h)))).symm
  energy := fun p a ϑ h1 h2 => by
    rw [P.energy p (V.S h *ᵥ a) ϑ h1 ((hasClass_nrm V h).1 h2)]
    exact congrArg ENNReal.ofReal (quad_tr (V.S h) (hodgeG p) a)
  hodge_inner := fun p a b ϑ h1 h2 h3 => pair_tr
    (P.hodge_inner p (V.S h *ᵥ a) (V.S h *ᵥ b) ϑ h1 ((hasClass_nrm V h).1 h2)
      ((hasClass_nrm V h).1 h3))
  star_flat := by
    obtain ⟨W, hW⟩ := P.star_flat
    refine ⟨W, fun p c => (hW p c).trans ⟨?_, ?_⟩⟩
    · rintro ⟨a, f, ϑ, h1, h2, h3⟩
      let a' : Fin V.N → ℝ := (V.S h)⁻¹ *ᵥ a
      refine ⟨a', f, ϑ, h1, (hasClass_nrm V h).2 ?_, h3⟩
      have h4 : V.S h *ᵥ a' = a := (matE (V.S h) (V.isUnit_S h)).left_inv a
      rwa [h4]
    · rintro ⟨a, f, ϑ, h1, h2, h3⟩
      exact ⟨V.S h *ᵥ a, f, ϑ, h1, (hasClass_nrm V h).1 h2, h3⟩

end Sat18Com
end RationalBilliards
