/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.WedgeBound
import RationalBilliards.Sec10_Mixed.VectorAtVisits

/-!
# The pairing of the transported mixed vector with `F/G`

`pair_of_termVec`: the transport to time zero of the vector `v̂ + z₀` of the earlier point of a
source, modulo `span(y, S, Ê_ℓ)`, has up to sign the pairing of the terminal vector with the
terminal representative of `F/G` (tex 4222–4226).
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat12Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix Sat9Mix StageCodingV3 Sat10Inc
  StratumCharts StratumDisc StageMixRelV9 StageMixedV6 StageDiscV7 DiscreteAssembly MixedCase
  MixedForecast

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- the deck element of the transport to the time zero is the inverse of that of the return -/
lemma γint_to_zero (j : ℕ) (ω : unitAreaLocus A) : γint I.G j 0 ω = (γret I.G j ω)⁻¹ := by
  have h1 := γret_cocycle I.G j 0 ω
  have h2 : γret I.G 0 ω = 1 := by rw [← StageCodingV3.γint_zero, γint_self]
  rw [h2] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

/-- **The pairing of the transported vector with `F/G` is that of the terminal mixed vector**, up to
sign (tex 4142–4144, 4408–4412) -/
theorem pair_of_termVec {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ}
    {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {j : ℕ} {ω : unitAreaLocus A}
    (h : TermVec lab Dl Dq j ω) {T : En K.d ≃L[ℝ] En K.d}
    (hT : ∀ v, T (toEn I.G hd v) = toEn I.G hd (I.G.ρ (γint I.G j 0 ω) v)) {V₀ w : En K.d}
    (hV : ∃ u, V₀ = toEn I.G hd (mixAt lab Dl Dq (secAtJ I.G j ω) +
      planeAt lab Dl (secAtJ I.G j ω) *ᵥ u))
    (hW : ∀ u, omCLM (omK I.G hd) (toEn I.G hd (planeAt lab Dl (I.G.sec ω) *ᵥ u)) w = 0) :
    |omCLM (omK I.G hd) (T V₀) w| =
      |omCLM (omK I.G hd) (toEn I.G hd (mixAt lab Dl Dq (I.G.sec ω))) w| := by
  obtain ⟨u, rfl⟩ := hV
  obtain ⟨r, hr, c, hc⟩ := h.vec
  obtain ⟨d, hd'⟩ := h.plane u
  have e : I.G.ρ (γint I.G j 0 ω) (mixAt lab Dl Dq (secAtJ I.G j ω) +
      planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) =
      r • mixAt lab Dl Dq (I.G.sec ω) + planeAt lab Dl (I.G.sec ω) *ᵥ (c + d) := by
    have h1 : I.G.ρ (γret I.G j ω)⁻¹ (mixAt lab Dl Dq (secAtJ I.G j ω)) =
        r • mixAt lab Dl Dq (I.G.sec ω) + planeAt lab Dl (I.G.sec ω) *ᵥ c := by
      rw [← sub_eq_iff_eq_add']; exact hc.symm
    have h2 : I.G.ρ (γret I.G j ω)⁻¹ (planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) =
        planeAt lab Dl (I.G.sec ω) *ᵥ d := hd'.symm
    rw [γint_to_zero, map_add, h1, h2, Matrix.mulVec_add, add_assoc]
  have l1 : ∀ a b, omCLM (omK I.G hd) (a + b) w = omCLM (omK I.G hd) a w +
      omCLM (omK I.G hd) b w := fun a b => by rw [map_add]; rfl
  have l2 : ∀ a, omCLM (omK I.G hd) (r • a) w = r * omCLM (omK I.G hd) a w := fun a => by
    rw [map_smul]; rfl
  rw [hT, e, map_add, l1, hW, add_zero, map_smul, l2, abs_mul, hr, one_mul]

end Sat12Mix
end RationalBilliards
