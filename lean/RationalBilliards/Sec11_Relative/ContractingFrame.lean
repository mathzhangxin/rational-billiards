/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.MeasurableSubspaceFrames
import RationalBilliards.Sec11_Relative.ContractingSpace

/-!
# The forward contracting space has a measurable frame

The relative cocycle is jointly measurable (`measurable_relCocycle_joint`), the forward contracting
space `N` is a Borel field of subspaces, and it has a measurable frame (`exists_isMeasNfr`), as
Section 11 needs.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat6

open Dynamics Moduli Thm18 StageRelV6 StageRelV7

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the action is jointly measurable -/
lemma measurable_smul_joint :
    Measurable fun p : SL(2, ℝ) × unitAreaLocus A => p.1 • p.2 := continuous_smul.measurable

/-- the deck element is jointly measurable -/
lemma measurable_deckElt_joint (G : Cover (g := g) (κ := κ) μ) :
    Measurable[_, ⊤] fun p : SL(2, ℝ) × unitAreaLocus A => G.deckElt p.1 p.2 := by
  let _ : MeasurableSpace G.Γ := ⊤
  refine measurable_to_countable' fun γ => ?_
  have hf : Measurable fun p : SL(2, ℝ) × unitAreaLocus A => γ • G.sec (p.1 • p.2) :=
    (G.deck_cont γ).measurable.comp (G.sec_meas.comp measurable_smul_joint)
  have hg : Measurable fun p : SL(2, ℝ) × unitAreaLocus A => p.1 • G.sec p.2 :=
    G.act_cont.measurable.comp (measurable_fst.prodMk (G.sec_meas.comp measurable_snd))
  have hgood : MeasurableSet {p : SL(2, ℝ) × unitAreaLocus A | p.2 ∈ G.good} :=
    measurable_snd G.measurableSet_good
  have e : (fun p : SL(2, ℝ) × unitAreaLocus A => G.deckElt p.1 p.2) ⁻¹' {γ} =
      ({p : SL(2, ℝ) × unitAreaLocus A | p.2 ∈ G.good} ∩
        {p | γ • G.sec (p.1 • p.2) = p.1 • G.sec p.2}) ∪
      ({p : SL(2, ℝ) × unitAreaLocus A | p.2 ∈ G.good}ᶜ ∩ {_x | γ = 1}) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_compl_iff]
    by_cases hx : p.2 ∈ G.good
    · simp only [hx, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun h' => h' ▸ G.deckElt_spec _ hx, fun h' => G.deckElt_unique hx h'⟩
    · simp only [hx, false_and, not_false_eq_true, true_and, false_or, Cover.deckElt,
        ↓reduceDIte]
      exact eq_comm
  rw [e]
  exact (hgood.inter (measurableSet_eq_fun hf hg)).union
    (hgood.compl.inter (MeasurableSet.const _))

lemma measurable_balCocycle_joint (G : Cover (g := g) (κ := κ) μ) :
    Measurable fun p : SL(2, ℝ) × unitAreaLocus A => G.balCocycle p.1 p.2 := by
  classical
  have hρ : Measurable fun p : SL(2, ℝ) × unitAreaLocus A => G.ρabs (G.deckElt p.1 p.2)⁻¹ :=
    (measurable_from_top (f := fun γ : G.Γ => G.ρabs γ⁻¹)).comp (measurable_deckElt_joint G)
  have hq : Measurable fun p : SL(2, ℝ) × unitAreaLocus A => G.sec (p.1 • p.2) :=
    G.sec_meas.comp measurable_smul_joint
  have hM : Measurable fun p : SL(2, ℝ) × unitAreaLocus A =>
      (G.bframe (G.sec (p.1 • p.2))).transpose * G.hodgeG (G.sec (p.1 • p.2)) *
        G.ρabs (G.deckElt p.1 p.2)⁻¹ * G.bframe (G.sec p.2) :=
    measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul
      (measurable_matrix_transpose (G.bframe_meas.comp hq))
      (G.hodgeG_cont.measurable.comp hq)) hρ)
      (G.bframe_meas.comp (G.sec_meas.comp measurable_snd))
  unfold Cover.balCocycle
  exact Measurable.ite (measurable_snd G.measurableSet_good) hM measurable_const

lemma measurable_shearB_joint (G : Cover (g := g) (κ := κ) μ) :
    Measurable fun p : SL(2, ℝ) × unitAreaLocus A => G.shearB p.1 p.2 := by
  classical
  have hs : Measurable fun p : SL(2, ℝ) × unitAreaLocus A => p.1 • G.sec p.2 :=
    G.act_cont.measurable.comp (measurable_fst.prodMk (G.sec_meas.comp measurable_snd))
  have hM : Measurable fun p : SL(2, ℝ) × unitAreaLocus A =>
      (G.hs (G.sec p.2) - G.hs (p.1 • G.sec p.2)) * G.bframe (G.sec p.2) := by
    refine measurable_matrix_mul ?_ (G.bframe_meas.comp (G.sec_meas.comp measurable_snd))
    have h1 : Continuous fun q : G.Mt × G.Mt => G.hs q.1 - G.hs q.2 :=
      (G.hs_cont.comp continuous_fst).sub (G.hs_cont.comp continuous_snd)
    exact h1.measurable.comp ((G.sec_meas.comp measurable_snd).prodMk hs)
  unfold Cover.shearB
  exact Measurable.ite (measurable_snd G.measurableSet_good) hM measurable_const

/-- **the relative cocycle is jointly measurable** -/
theorem measurable_relCocycle_joint (G : Cover (g := g) (κ := κ) μ) :
    Measurable fun p : SL(2, ℝ) × unitAreaLocus A => G.relCocycle.M p.1 p.2 := by
  refine measurable_pi_iff.2 fun p => measurable_pi_iff.2 fun q => ?_
  have hA := measurable_balCocycle_joint G
  have hC := measurable_shearB_joint G
  unfold RelCocycle.M
  induction p using Fin.addCases with
  | left p =>
    induction q using Fin.addCases with
    | left q =>
      simp only [extMat_castAdd_castAdd]
      exact measurable_pi_iff.1 (measurable_pi_iff.1 hA p) q
    | right q => simp only [extMat_castAdd_natAdd]; exact measurable_const
  | right p =>
    induction q using Fin.addCases with
    | left q =>
      simp only [extMat_natAdd_castAdd]
      exact measurable_pi_iff.1 (measurable_pi_iff.1 hC p) q
    | right q => simp only [extMat_natAdd_natAdd]; exact measurable_const

/-- a matrix acting on a vector, jointly measurable -/
lemma measurable_mulVec_joint {β : Type*} [MeasurableSpace β] {k l : ℕ}
    {M : β → Matrix (Fin k) (Fin l) ℝ} {v : β → Fin l → ℝ} (hM : Measurable M)
    (hv : Measurable v) : Measurable fun b => M b *ᵥ v b := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_pi_iff.1 (measurable_pi_iff.1 hM i) j).mul (measurable_pi_iff.1 hv j)

/-- the graph of the forward contracting subspace is measurable -/
theorem measurableSet_fwdSub_graph (G : Cover (g := g) (κ := κ) μ) :
    MeasurableSet {p : unitAreaLocus A × (Fin (G.V.N - 2 + G.V.r) → ℝ) | p.2 ∈ fwdSub G p.1} := by
  have e : {p : unitAreaLocus A × (Fin (G.V.N - 2 + G.V.r) → ℝ) | p.2 ∈ fwdSub G p.1} =
      ⋃ N : ℕ, ⋂ k : ℕ, {p | ‖G.relCocycle.M (SL2.aSL (k : ℝ)) p.1 *ᵥ p.2‖ ≤
        (N : ℝ) * Real.exp (-(1 / ((N : ℝ) + 1) * k))} := by
    ext ⟨x, v⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨δ, hδ, C, h⟩
      obtain ⟨N₁, hN₁⟩ := exists_nat_ge C
      obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hδ
      refine ⟨max N₁ N₂, fun k => (h k).trans ?_⟩
      have h1 : C ≤ ((max N₁ N₂ : ℕ) : ℝ) := hN₁.trans (by exact_mod_cast le_max_left _ _)
      have h2 : 1 / (((max N₁ N₂ : ℕ) : ℝ) + 1) ≤ δ := by
        refine le_trans ?_ hN₂.le
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (N₂ : ℝ) ≤ ((max N₁ N₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
        linarith
      refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Nat.cast_nonneg _)
      exact neg_le_neg (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg k))
    · rintro ⟨N, h⟩
      exact ⟨1 / ((N : ℝ) + 1), by positivity, N, h⟩
  rw [e]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => ?_
  have h1 : Measurable fun x : unitAreaLocus A => G.relCocycle.M (SL2.aSL (k : ℝ)) x :=
    (measurable_relCocycle_joint G).comp (measurable_const.prodMk measurable_id)
  exact measurableSet_le (measurable_mulVec_joint (h1.comp measurable_fst) measurable_snd).norm
    measurable_const

/-- **a measurable frame of `N = Ê^-` exists** -/
theorem exists_isMeasNfr (G : Cover (g := g) (κ := κ) μ) (n : ℕ) :
    ∃ N, IsMeasNfr G n N := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  exact exists_measurable_frame (measurableSet_fwdSub_graph G) n

theorem isMeasNfr_relNfr (G : Cover (g := g) (κ := κ) μ) (n : ℕ) :
    IsMeasNfr G n (relNfr G n) := by
  have hN := exists_isMeasNfr G n
  have e : relNfr G n = hN.choose := by
    funext x
    simp only [relNfr, hN, dite_true]
  rw [e]
  exact hN.choose_spec

/-- substitution into a jointly measurable function of two variables -/
lemma measurable_comp₂ {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {F : α → β → δ}
    (hF : Measurable fun p : α × β => F p.1 p.2) {a : γ → α} {b : γ → β} (ha : Measurable a)
    (hb : Measurable b) : Measurable fun q => F (a q) (b q) :=
  hF.comp (ha.prodMk hb)

lemma PhiH_apply (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (x : unitAreaLocus A) (h : SL(2, ℝ))
    (k : Fin n) : PhiH G n x h k = G.relCocycle.M h⁻¹ (h • x) *ᵥ relNfr G n (h • x) k := rfl

lemma measurable_PhiH_apply (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (k : Fin n) :
    Measurable fun p : unitAreaLocus A × SL(2, ℝ) => PhiH G n p.1 p.2 k := by
  have hs : Measurable fun p : unitAreaLocus A × SL(2, ℝ) => p.2 • p.1 :=
    measurable_smul_joint.comp (measurable_snd.prodMk measurable_fst)
  have hi : Measurable fun p : unitAreaLocus A × SL(2, ℝ) => p.2⁻¹ :=
    (continuous_inv (G := SL(2, ℝ))).measurable.comp measurable_snd
  have hN : Measurable (relNfr G n) := (isMeasNfr_relNfr G n).1
  have h1 : Measurable fun p : unitAreaLocus A × SL(2, ℝ) => relNfr G n (p.2 • p.1) k :=
    (measurable_pi_apply k).comp (hN.comp hs)
  have h2 : Measurable fun p : unitAreaLocus A × SL(2, ℝ) =>
      G.relCocycle.M p.2⁻¹ (p.2 • p.1) :=
    measurable_comp₂ (F := G.relCocycle.M) (measurable_relCocycle_joint G) hi hs
  have h3 := measurable_mulVec_joint h2 h1
  simp only [PhiH_apply]
  exact h3

/-- **The frame map of the forward contracting space is jointly measurable.** -/
theorem measurable_PhiH (G : Cover (g := g) (κ := κ) μ) (n : ℕ) :
    Measurable fun p : unitAreaLocus A × SL(2, ℝ) => PhiH G n p.1 p.2 :=
  measurable_pi_iff.2 fun k => measurable_PhiH_apply G n k

end Sat6
end RationalBilliards
