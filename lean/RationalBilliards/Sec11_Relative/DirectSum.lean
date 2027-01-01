/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PartnerBranches

/-!
# `V = D ⊕ C_j ⊕ Q` from the bound alone

The split space `C_j` has the dimension of `E_n` (`finrank_splitV`); so a bound for the components
of a sum in `D + C_j + Q` gives the direct sum decomposition of `V` (`transv_of_bd`, tex
4783–4787).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 DiscreteAssembly StratumDisc StratumDisc2
    StageRelV6 StageGraphObjs StageGoodBlocks
  RelPrefix58 Sat7Rel Sat10Rel Sat11Rel Sat13Rel

/-- three subspaces with a bounded decomposition whose dimensions add up fill the space -/
theorem sup_eq_top_of_bd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D C Q : Submodule ℝ E} {M : ℝ}
    (h : ∀ v ∈ D, ∀ c ∈ C, ∀ q ∈ Q, ‖c‖ ≤ M * ‖v + c + q‖ ∧ ‖q‖ ≤ M * ‖v + c + q‖)
    (hd : Module.finrank ℝ E ≤
      Module.finrank ℝ D + Module.finrank ℝ C + Module.finrank ℝ Q) : D ⊔ (C ⊔ Q) = ⊤ := by
  have h0 : ∀ v ∈ D, ∀ c ∈ C, ∀ q ∈ Q, v + c + q = 0 → c = 0 ∧ q = 0 := fun v hv c hc q hq e => by
    have h1 := h v hv c hc q hq
    rw [e, norm_zero, mul_zero] at h1
    exact ⟨norm_le_zero_iff.1 h1.1, norm_le_zero_iff.1 h1.2⟩
  have h1 : C ⊓ Q = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx =>
    (h0 0 D.zero_mem x hx.1 (-x) (Q.neg_mem hx.2) (by abel)).1
  have h2 : D ⊓ (C ⊔ Q) = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    obtain ⟨c, hc, q, hq, e⟩ := Submodule.mem_sup.1 hx.2
    have h3 := h0 (-x) (D.neg_mem hx.1) c hc q hq (by rw [← e]; abel)
    rw [← e, h3.1, h3.2, add_zero]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq C Q
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq D (C ⊔ Q)
  rw [h1, finrank_bot] at h3
  rw [h2, finrank_bot] at h4
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section Inj

variable {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ}

/-- the terminal splitting is a right inverse of the pairing with `E_n`, so it is injective (tex
1984–1993) -/
theorem termL_injective {Y : unitAreaLocus A} (hP : 0 < gramDet (PS Y))
    (hiso : (PS Y)ᵀ * G.V.Jb * PS Y = 0) (Hc : Matrix (Fin n) (Fin n) ℝ)
    (Kc : Matrix (Fin G.V.r) (Fin n) ℝ) :
    Function.Injective (Sat9Rel.termL G PS Hc Kc Y) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  have h1 : yv G.V.Jb (PS Y) b + PS Y *ᵥ (Hc *ᵥ b) = 0 := by
    funext i
    have h := congrFun hb (Fin.castAdd G.V.r i)
    exact ((Fin.append_left _ _ i).symm.trans h)
  have h2 : (PS Y)ᵀ *ᵥ ((G.V.Jb)ᵀ *ᵥ yv G.V.Jb (PS Y) b) = b := by
    rw [yv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have e : (PS Y)ᵀ * (G.V.Jb)ᵀ * G.V.Jb * PS Y * ((PS Y)ᵀ * PS Y)⁻¹ = 1 := by
      have e1 : (PS Y)ᵀ * (G.V.Jb)ᵀ * G.V.Jb * PS Y = (PS Y)ᵀ * PS Y := by
        rw [Matrix.mul_assoc (PS Y)ᵀ, G.V.Jb_orth, Matrix.mul_one]
      rw [e1, Matrix.mul_nonsing_inv _ (isUnit_gram hP)]
    rw [e, Matrix.one_mulVec]
  have h3 : (PS Y)ᵀ *ᵥ ((G.V.Jb)ᵀ *ᵥ (PS Y *ᵥ (Hc *ᵥ b))) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have e := congrArg Matrix.transpose hiso
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero, ← Matrix.mul_assoc] at e
    rw [e, Matrix.zero_mulVec]
  have h4 := congrArg (fun v => (PS Y)ᵀ *ᵥ ((G.V.Jb)ᵀ *ᵥ v)) h1
  simp only [Matrix.mulVec_add, Matrix.mulVec_zero] at h4
  rwa [h2, h3, add_zero] at h4

/-- **the split space `C_j` has the dimension of `E_n`** -/
theorem finrank_splitV {Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ}
    {Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ} {j : ℕ} {p : G.Mt}
    (hp : G.pr p ∈ G.good) (hP : 0 < gramDet (PS (SL2.aSL (j : ℝ) • G.pr p)))
    (hiso : (PS (SL2.aSL (j : ℝ) • G.pr p))ᵀ * G.V.Jb * PS (SL2.aSL (j : ℝ) • G.pr p) = 0) :
    Module.finrank ℝ (LinearMap.range (splitV G PS Hc Kc j p)) = n := by
  have hYg : SL2.aSL (j : ℝ) • G.pr p ∈ G.good := (G.smul_mem_good_iff _ _).2 hp
  rw [range_splitV hp hP, LinearEquiv.finrank_map_eq (G.ρ (trMat G j p)), termF,
    LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  have h1 := frV_injective (G := G) (p := G.sec (SL2.aSL (j : ℝ) • G.pr p)) (by
    rw [G.pr_sec _ hYg.2]; exact hYg)
  have e : frV G (G.sec (SL2.aSL (j : ℝ) • G.pr p)) = frS G (SL2.aSL (j : ℝ) • G.pr p) := by
    refine LinearMap.ext fun u => ?_
    have e1 : mk G (G.sec (SL2.aSL (j : ℝ) • G.pr p)) = 1 := mk_unique (by
      rw [G.pr_sec _ hYg.2]; exact hYg) (by rw [G.pr_sec _ hYg.2, one_smul])
    rw [frV_apply, e1, G.pr_sec _ hYg.2, map_one]
    rfl
  rw [e] at h1
  exact h1.comp (termL_injective hP hiso _ _)

/-- **`V = D ⊕ C_j ⊕ Q` with bound `M` from the bound alone** (tex 4783–4787) -/
theorem transv_of_bd {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s : ℕ}
    (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV)
    {Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ}
    {Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ} {j : ℕ} {a : ℕ × P.𝒜} {q : G.Mt}
    (ha : P.cmp a.2 ∈ G.completeC) (hq : G.pr q ∈ G.good)
    (hP : 0 < gramDet (PS (SL2.aSL (j : ℝ) • G.pr q)))
    (hiso : (PS (SL2.aSL (j : ℝ) • G.pr q))ᵀ * G.V.Jb * PS (SL2.aSL (j : ℝ) • G.pr q) = 0)
    (hdim : G.V.dV ≤ p₁ + 1 + n + (Module.finrank ℝ G.V.K - s)) {M : ℝ}
    (h : ∀ v ∈ colSp (coneMatK G P hd a),
      ∀ c ∈ (LinearMap.range (splitV G PS Hc Kc j q)).map (cst G hd).toLinearMap,
        ∀ w ∈ relQ G P hd s a, ‖c‖ ≤ M * ‖v + c + w‖ ∧ ‖w‖ ≤ M * ‖v + c + w‖) :
    Transv (colSp (coneMatK G P hd a))
      ((LinearMap.range (splitV G PS Hc Kc j q)).map (cst G hd).toLinearMap)
      (relQ G P hd s a) M := by
  refine ⟨sup_eq_top_of_bd h ?_, h⟩
  have h1 : Module.finrank ℝ (colSp (coneMatK G P hd a)) = p₁ + 1 := by
    rw [colSp, LinearEquiv.finrank_map_eq]
    refine (LinearMap.finrank_range_of_inj ?_).trans (Module.finrank_fin_fun _)
    have h2 := StageDiscV7.isUnit_gram_coneMatK G P hd ha
    intro u v huv
    have h3 := congrArg (fun x => ((coneMatK G P hd a)ᵀ * coneMatK G P hd a)⁻¹ *ᵥ
      ((coneMatK G P hd a)ᵀ *ᵥ x)) huv
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h2,
      Matrix.one_mulVec, Matrix.mul_assoc] using h3
  rw [h1, LinearEquiv.finrank_map_eq, finrank_splitV hq hP hiso, finrank_relQ,
    finrank_euclideanSpace_fin, hd]
  exact hdim

end Inj

end Sat14Rel
end RationalBilliards
