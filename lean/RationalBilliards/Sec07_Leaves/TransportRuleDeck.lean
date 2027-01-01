/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.MixedLineCoordinates

/-!
# The deck half of the transport rule (Lemma 7.9) from the compatibility of the frames

Lemma 7.9 for the coordinates (7.7) of two coordinate data, one at the earlier and one at the
terminal end: a deck change acts by `((h, t, z), u) ↦ ((h, a t, z), N u + t u_e)`, in the plain and
in the centred coordinates (`MixedLine.deck_PsiN2`, `MixedLine.deck_PsiC2`), when the frames are
compatible. Paper: tex 2554–2556.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace MixedLine

open Dynamics Moduli StratumInputs GeomCoords Stage717 SheetInputs Meas77 Top38 StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {dw dq : ℕ}

omit [IsAbelianStratum g κ A] in
/-- the linear algebra of `deck_PsiN2` (as `Stage717.deck_alg`, with two kernel frames) -/
lemma deck_alg2 {V : Type*} [AddCommGroup V] [Module ℝ V] {k q : ℕ} (ρ : V →ₗ[ℝ] V)
    (Qe QY : (Fin q → ℝ) →ₗ[ℝ] V) (Mp Mγ : (Fin k → ℝ) →ₗ[ℝ] V)
    (T : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) {ep eγ : V} {a : ℝ} {ue : Fin k → ℝ}
    (hQ : ∀ v, ρ (Qe v) = QY v) (hM : ∀ v, ρ (Mp v) = Mγ (T v)) (he : ρ ep = a • eγ + Mγ ue)
    (F E t t0 t1 : ℝ) (x0 : V) (z z0 z1 : Fin q → ℝ) (u u0 u1 : Fin k → ℝ) :
    ρ ((F * E) • (x0 - (t0 • ep + Qe z0 + Mp u0) + t • ep + Qe z + Mp u)) =
      F • (E • ρ x0 - (t1 • eγ + QY z1 + Mγ u1) + (E * a * t + (t1 - E * a * t0)) • eγ +
        QY (E • z + (z1 - E • z0)) +
        Mγ (E • T u + (u1 - E • (t0 • ue + T u0) + (E * t) • ue))) := by
  simp only [map_add, map_sub, map_smul, hQ, hM, he]
  module

/-- **A deck change in the coordinates (7.7) of two coordinate data** (`Stage717.deck_PsiN` with
the datum `De` at `p` and `DY` at `γ p`, related by `FrameCompat`; tex 2740–2741, 2543–2557):
with `r = nrm (γ p) - nrm p`, `E = e^r` and `c₀`, `c₁` the coordinates of `p`, `γ p` in their own
charts, `γ` sends the point of coordinates `((h, t, z), u)` to the point of coordinates
`((h - r, E a t + (c₁.t - E a c₀.t), E z + (c₁.z - E c₀.z)), E N u + …)`. -/
theorem deck_PsiN2 (hdeck : I.G.DeckPermutesComponents) {De DY : I.CoordData dw dq} {p : I.G.Mt}
    {γ : I.G.Γ} (hp : NFrame De p) (hγ : NFrame DY (γ • p))
    (F : FrameCompat De DY (I.G.ρ γ).toLinearMap (Zs De p) (Zs DY (γ • p)))
    (h t : ℝ) (z : Fin dq → ℝ) (u : Fin (dw + 1) → ℝ) :
    γ • PsiN De p ((h, t, z), u) = PsiN DY (γ • p)
      ((h + -(nrm I (γ • p) - nrm I p),
        Real.exp (nrm I (γ • p) - nrm I p) * F.a * t + ((coordsN DY (γ • p)).1.2.1 -
          Real.exp (nrm I (γ • p) - nrm I p) * F.a * (coordsN De p).1.2.1),
        Real.exp (nrm I (γ • p) - nrm I p) • z + ((coordsN DY (γ • p)).1.2.2 -
          Real.exp (nrm I (γ • p) - nrm I p) • (coordsN De p).1.2.2)),
       Real.exp (nrm I (γ • p) - nrm I p) • F.N u + ((coordsN DY (γ • p)).2 -
          Real.exp (nrm I (γ • p) - nrm I p) •
            ((coordsN De p).1.2.1 • F.ue + F.N (coordsN De p).2) +
          (Real.exp (nrm I (γ • p) - nrm I p) * t) • F.ue)) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = nrm I (γ • p) - nrm I p := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp r := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = coordsN De p := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = coordsN DY (γ • p) := ⟨_, rfl⟩
  rw [← hr, ← hE, ← hc0, ← hc1]
  refine I.G.eq_of_dev_fst_eq (RayStage.comp_PsiN_complete hγ _) ?_ ?_
  · -- components
    rw [hdeck γ _ _ (hp.psiN_apply h t z u).1, (hγ.psiN_apply _ _ _ _).1]
    have h1 : I.G.comp (SL2.aSL h • Zs De p) = I.G.comp (SL2.aSL h • Z0 I p) := by
      rw [I.G.comp_a, I.G.comp_a, hp.comp_Zs]
    rw [hdeck γ _ _ h1, I.G.comp_a, hγ.comp_Zs, ← I.G.comp_a, Z0, Z0,
      I.G.deck_comm γ (SL2.aSL h), I.G.deck_comm γ (SL2.aSL (nrm I p)) p, smul_smul, smul_smul,
      SL2.aSL_mul, SL2.aSL_mul]
    congr 3
    rw [hr]; ring
  · -- first rows
    have hxp : (I.G.dev (Zs De p)).1 = (I.G.dev (Z0 I p)).1 -
        (c0.1.2.1 • De.e (Zs De p) + De.ιQ *ᵥ c0.1.2.2 + Mw De (Zs De p) *ᵥ c0.2) := by
      rw [← Z_cz, hp.Z_Zs, hc0, cz_coordsN, hp.dev_Zs, cOf, StratumInputs.CoordData.Mm,
        Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have hxγ : (I.G.dev (Zs DY (γ • p))).1 = (I.G.dev (Z0 I (γ • p))).1 -
        (c1.1.2.1 • DY.e (Zs DY (γ • p)) + DY.ιQ *ᵥ c1.1.2.2 +
          Mw DY (Zs DY (γ • p)) *ᵥ c1.2) := by
      rw [← Z_cz, hγ.Z_Zs, hc1, cz_coordsN, hγ.dev_Zs, cOf, StratumInputs.CoordData.Mm,
        Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have hx0 : (I.G.dev (Z0 I (γ • p))).1 = E • I.G.ρ γ (I.G.dev (Z0 I p)).1 := by
      rw [dev_Z0, dev_Z0, I.G.dev_deck, map_smul, smul_smul, hE, ← Real.exp_add, hr,
        sub_add_cancel]
    have hEh : Real.exp h = Real.exp (h + -r) * E := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    rw [I.G.dev_deck, (hp.psiN_apply h t z u).2, (hγ.psiN_apply _ _ _ _).2, hxp, hxγ, hx0, hEh]
    have key := deck_alg2 (I.G.ρ γ).toLinearMap De.ιQ.mulVecLin DY.ιQ.mulVecLin
      (Mw De (Zs De p)).mulVecLin (Mw DY (Zs DY (γ • p))).mulVecLin F.N F.hQ F.hW F.he
      (Real.exp (h + -r)) E t
      c0.1.2.1 c1.1.2.1 (I.G.dev (Z0 I p)).1 z c0.1.2.2 c1.1.2.2 u c0.2 c1.2
    simp only [Matrix.mulVecLin_apply, LinearEquiv.coe_toLinearMap] at key
    exact key

/-- **The deck half of Lemma 7.9 in the centred coordinates, from the compatibility of the
frames**: in the centred coordinates (7.8) of `p` (datum `De`) and of `γ p` (datum `DY`) the deck
element is `((h, t, z), u) ↦ ((h, a t, z), N u + t u_e)`: centred time and the kernel coordinate
are unchanged, the scalar coordinate is multiplied by the factor `a` of `FrameCompat.he`, the free
coordinate changes by a linear map and a shear in `t`. -/
theorem deck_PsiC2 (hdeck : I.G.DeckPermutesComponents) {De DY : I.CoordData dw dq} {p : I.G.Mt}
    {γ : I.G.Γ} (hp : NFrame De p) (hγ : NFrame DY (γ • p))
    (F : FrameCompat De DY (I.G.ρ γ).toLinearMap (Zs De p) (Zs DY (γ • p)))
    (x : ℝ × ℝ × (Fin dq → ℝ)) (u : Fin (dw + 1) → ℝ) :
    PsiC DY (γ • p) (dScale F.a 1 x, F.N u + x.2.1 • F.ue) = γ • PsiC De p (x, u) := by
  obtain ⟨h, t, z⟩ := x
  have hc0 : (coordsN De p).1.1 = -nrm I p := rfl
  have hc1 : (coordsN DY (γ • p)).1.1 = -nrm I (γ • p) := rfl
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (nrm I (γ • p) - nrm I p) := ⟨_, rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ, F0 = Real.exp (nrm I p) := ⟨_, rfl⟩
  have hG : Real.exp (nrm I (γ • p)) = E * F0 := by
    rw [hE, hF0, ← Real.exp_add, sub_add_cancel]
  simp only [PsiC, cenG_smul, dScale, hc0, hc1, neg_neg]
  rw [deck_PsiN2 hdeck hp hγ F, ← hE, ← hF0, hG]
  congr 1
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · simp only; ring
  · simp only; ring
  · simp only [one_smul, smul_add, smul_smul]; module
  · simp only [map_add, map_smul, smul_add, smul_smul]; module

/-- the change of the free coordinate is invertible when the free frame of the earlier end and
the deck matrix are injective -/
lemma FrameCompat.det_N_ne_zero {De DY : I.CoordData dw dq}
    {ργ : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)} {re rY : I.G.Mt}
    (F : FrameCompat De DY ργ re rY) (hM : Function.Injective (Mw De re).mulVec)
    (hρ : Function.Injective ργ) : LinearMap.det F.N ≠ 0 := by
  have hinj : Function.Injective F.N := fun u u' h => by
    refine hM (hρ ?_)
    have h1 := F.hW u
    have h2 := F.hW u'
    rw [h] at h1
    exact h1.trans h2.symm
  intro h0
  have h1 := LinearMap.bot_lt_ker_of_det_eq_zero h0
  rw [LinearMap.ker_eq_bot.2 hinj] at h1
  exact lt_irrefl _ h1

end MixedLine
end Thm18
end RationalBilliards
