/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.StageWitnesses

/-!
# Coordinates of the relative displacements

`Sat11Disc.exists_qEmb`: if the frames span the complement `Q`, every relative displacement of a
pair of centres has coordinates in it (tex 2466–2470).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat11Disc

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageTestsV4 MixedCase Sat10Len Sat10Geom

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section New

variable (V : VModel) {q : ℕ}

variable {dq : ℕ}

lemma prS_mem (F : Matrix (Fin V.dV) (Fin q) ℝ) (y : Fin V.r → ℝ) :
    ∃ c, V.absP (F *ᵥ c) = 0 ∧ prS V F y = relP V (F *ᵥ c) := by
  obtain ⟨_, ⟨c, hc, rfl⟩, he⟩ := (kerS V F).starProjection_apply_mem
    (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin V.r))
  exact ⟨c, hc, (congrArg WithLp.ofLp he).symm⟩

lemma prS_of_mem (F : Matrix (Fin V.dV) (Fin q) ℝ) {c : Fin q → ℝ} (hc : V.absP (F *ᵥ c) = 0) :
    prS V F (relP V (F *ᵥ c)) = relP V (F *ᵥ c) := by
  have hmem : (WithLp.toLp 2 (relP V (F *ᵥ c)) : EuclideanSpace ℝ (Fin V.r)) ∈ kerS V F :=
    ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  rw [prS, Submodule.starProjection_eq_self_iff.2 hmem]

lemma prS_of_perp (F : Matrix (Fin V.dV) (Fin q) ℝ) {y : Fin V.r → ℝ}
    (hy : ∀ c, V.absP (F *ᵥ c) = 0 → relP V (F *ᵥ c) ⬝ᵥ y = 0) : prS V F y = 0 := by
  rw [prS, (Submodule.starProjection_apply_eq_zero_iff _).2]
  · rfl
  · rw [Submodule.mem_orthogonal]
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [dotProduct_comm] using hy c hc

/-- the values of `qEmb` are vectors of `K` orthogonal to `S` -/
theorem qEmb_perp (F : Matrix (Fin V.dV) (Fin q) ℝ) (ι : Matrix (Fin V.dV) (Fin dq) ℝ)
    (z : Fin dq → ℝ) : V.absP (qEmb V F ι z) = 0 ∧
      ∀ c, V.absP (F *ᵥ c) = 0 → relP V (F *ᵥ c) ⬝ᵥ relP V (qEmb V F ι z) = 0 := by
  set y := relP V (ι *ᵥ z) with hy
  have e : V.adapt (qEmb V F ι z) = (0, y - prS V F y) := by
    rw [qEmb_apply, LinearEquiv.apply_symm_apply]
  refine ⟨congrArg Prod.fst e, fun c hc => ?_⟩
  have e2 : relP V (qEmb V F ι z) = y - prS V F y := congrArg Prod.snd e
  rw [e2]
  have h := Submodule.starProjection_inner_eq_zero (K := kerS V F) (WithLp.toLp 2 y)
    (WithLp.toLp 2 (relP V (F *ᵥ c))) ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [prS] using h

/-- **Every relative displacement has coordinates** (tex 2466–2470): if the frame `ι` spans a
complement of `S = D ∩ K` in `K` (`Top38D.PosStageData`: any complement), every vector of `K`
orthogonal to `S`, so every `Δ c`, is a value of `qEmb` -/
theorem exists_qEmb (F : Matrix (Fin V.dV) (Fin q) ℝ) (ι : Matrix (Fin V.dV) (Fin dq) ℝ)
    (hK : ∀ w, V.absP w = 0 → ∃ c z, V.absP (F *ᵥ c) = 0 ∧ w = F *ᵥ c + ι *ᵥ z)
    {w : Fin V.dV → ℝ} (hw : V.absP w = 0)
    (hwS : ∀ c, V.absP (F *ᵥ c) = 0 → relP V (F *ᵥ c) ⬝ᵥ relP V w = 0) :
    ∃ z, qEmb V F ι z = w := by
  obtain ⟨c, z, hc, e⟩ := hK w hw
  refine ⟨z, ?_⟩
  have h1 : relP V (ι *ᵥ z) = relP V w - relP V (F *ᵥ c) := by rw [e, map_add, add_sub_cancel_left]
  have h2 : prS V F (relP V w - relP V (F *ᵥ c)) = -relP V (F *ᵥ c) := by
    have h3 := prS_add V F (relP V w) (-relP V (F *ᵥ c))
    have h4 := prS_smul V F (-1) (relP V (F *ᵥ c))
    rw [neg_one_smul, neg_one_smul] at h4
    rw [sub_eq_add_neg, h3, h4, prS_of_perp V F hwS, prS_of_mem V F hc, zero_add]
  rw [qEmb_apply, h1, h2, LinearEquiv.symm_apply_eq]
  refine Prod.ext hw.symm ?_
  show relP V w - relP V (F *ᵥ c) - -relP V (F *ᵥ c) = relP V w
  rw [sub_neg_eq_add, sub_add_cancel]

end New

end Sat11Disc
end RationalBilliards
