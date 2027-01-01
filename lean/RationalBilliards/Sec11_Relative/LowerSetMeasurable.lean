/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.ContractingFrame
import RationalBilliards.Sec11_Relative.FlatBundle

/-!
# The lower set of Lemma 11.4 is measurable

Complementarity of two Borel fields of subspaces is a condition on dimensions, hence measurable
(`measurableSet_isCompl`); the measurability descends from pairs of a marked point and a plane to
the relative flat bundle (`measurableSet_bad`). Paper: tex 4675–4678.
-/

open MeasureTheory Set Filter Topology Matrix Module
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat6

section Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- the set where a Borel field of subspaces has dimension `n` is measurable -/
theorem measurableSet_finrank_eq {F : Ω → Submodule ℝ (Fin d → ℝ)}
    (hF : MeasurableSet {p : Ω × (Fin d → ℝ) | p.2 ∈ F p.1}) (n : ℕ) :
    MeasurableSet {x | finrank ℝ (F x) = n} := by
  rcases n with _ | n
  · have e : {x | finrank ℝ (F x) = 0} = {x | 0 < finrank ℝ (F x)}ᶜ := by
      ext x; simp only [mem_ofPred_eq, mem_compl_iff]; omega
    rw [e]
    exact (measurableSet_lt_finrank hF 0).compl
  · have e : {x | finrank ℝ (F x) = n + 1} =
        {x | n < finrank ℝ (F x)} ∩ {x | n + 1 < finrank ℝ (F x)}ᶜ := by
      ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]; omega
    rw [e]
    exact (measurableSet_lt_finrank hF n).inter (measurableSet_lt_finrank hF (n + 1)).compl

/-- complementarity in terms of dimensions -/
lemma isCompl_iff_finrank (U W : Submodule ℝ (Fin d → ℝ)) :
    IsCompl U W ↔ finrank ℝ U + finrank ℝ W = d ∧ finrank ℝ (U ⊓ W : Submodule ℝ _) = 0 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  constructor
  · intro hc
    rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, finrank_fin_fun] at h
    exact ⟨by omega, by rw [hc.inf_eq_bot, finrank_bot]⟩
  · rintro ⟨h1, h2⟩
    refine IsCompl.of_eq (Submodule.finrank_eq_zero.1 h2) (Submodule.eq_top_of_finrank_eq ?_)
    rw [finrank_fin_fun]
    omega

/-- **complementarity of two Borel fields of subspaces is measurable** -/
theorem measurableSet_isCompl {F H : Ω → Submodule ℝ (Fin d → ℝ)}
    (hF : MeasurableSet {p : Ω × (Fin d → ℝ) | p.2 ∈ F p.1})
    (hH : MeasurableSet {p : Ω × (Fin d → ℝ) | p.2 ∈ H p.1}) :
    MeasurableSet {x | IsCompl (F x) (H x)} := by
  have hFH : MeasurableSet {p : Ω × (Fin d → ℝ) | p.2 ∈ F p.1 ⊓ H p.1} := hF.inter hH
  have e : {x | IsCompl (F x) (H x)} =
      (⋃ i ∈ Finset.range (d + 1), {x | finrank ℝ (F x) = i} ∩ {x | finrank ℝ (H x) = d - i}) ∩
        {x | finrank ℝ (F x ⊓ H x : Submodule ℝ _) = 0} := by
    ext x
    simp only [mem_ofPred_eq, isCompl_iff_finrank, mem_inter_iff, mem_iUnion, Finset.mem_range,
      exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨_, by omega, rfl, by omega⟩, h2⟩
    · rintro ⟨⟨i, hi, h1, h2⟩, h3⟩
      exact ⟨by omega, h3⟩
  rw [e]
  exact (Finset.measurableSet_biUnion _ fun i _ => (measurableSet_finrank_eq hF i).inter
    (measurableSet_finrank_eq hH _)).inter (measurableSet_finrank_eq hFH 0)

end Field

open Dynamics Moduli Thm18 StageRelV6 StageRelV7 FlatGr RationalBilliards.RelFlat
  RationalBilliards.RelFlat.RelBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the deck element to the fundamental domain is measurable -/
lemma measurable_dk (G : Cover (g := g) (κ := κ) μ) : Measurable[_, ⊤] (dk G) := by
  let _ : MeasurableSpace G.Γ := ⊤
  refine measurable_to_countable' fun γ => ?_
  have hgood : MeasurableSet {p : G.Mt | G.pr p ∈ G.good} :=
    G.pr_cont.measurable G.measurableSet_good
  have e : dk G ⁻¹' {γ} = ({p : G.Mt | G.pr p ∈ G.good} ∩ {p | γ • p = G.sec (G.pr p)}) ∪
      ({p : G.Mt | G.pr p ∈ G.good}ᶜ ∩ {_p | γ = 1}) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_compl_iff]
    by_cases hx : G.pr p ∈ G.good
    · simp only [hx, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro rfl; exact dk_spec G hx
      · intro h
        have h1 : (γ⁻¹ * dk G p) • p = p := by
          rw [mul_smul, dk_spec G hx, ← h, inv_smul_smul]
        exact (inv_mul_eq_one.1 (G.deck_free _ _ h1)).symm
    · simp only [hx, false_and, not_false_eq_true, true_and, false_or, dk, ↓reduceDIte]
      exact eq_comm
  rw [e]
  exact (hgood.inter (measurableSet_eq_fun (G.deck_cont γ).measurable
    (G.sec_meas.comp G.pr_cont.measurable))).union (hgood.compl.inter (MeasurableSet.const _))

/-- the matrix `Ψ` of the coordinates of `𝓑` is measurable -/
lemma measurable_Psi (G : Cover (g := g) (κ := κ) μ) : Measurable (Psi G) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have e : (fun q => Psi G q i j) = fun q => psiL G q (Pi.single j 1) i := by
    funext q
    rw [← Psi_mulVec, Matrix.mulVec_single_one]
    rfl
  rw [e]
  simp only [psiL_apply]
  have h1 : Measurable fun q => G.bframe q *ᵥ wa G (Pi.single j 1) :=
    measurable_mulVec_joint G.bframe_meas measurable_const
  have h2 : Measurable fun q => G.hs q *ᵥ (G.bframe q *ᵥ wa G (Pi.single j 1)) +
      wz G (Pi.single j 1) :=
    (measurable_mulVec_joint G.hs_cont.measurable h1).add measurable_const
  have h3 : Continuous fun w : (Fin G.V.N → ℝ) × (Fin G.V.r → ℝ) => G.V.vec w.1 w.2 :=
    (LinearMap.continuous_of_finiteDimensional G.V.adapt.symm.toLinearMap)
  exact (measurable_pi_apply i).comp (h3.measurable.comp (h1.prodMk h2))

/-- membership in the range of an orthogonal projection -/
lemma mem_range_orthProj {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ} (hP : IsOrthProj P)
    (v : Fin k → ℝ) : v ∈ LinearMap.range P.mulVecLin ↔ P *ᵥ v = v := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP.idem]
  · intro h
    exact ⟨v, h⟩

/-- the planes read in the coordinates of the relative cocycle form a Borel field -/
theorem measurableSet_readR_graph (G : Cover (g := g) (κ := κ) μ) (d : ℕ) :
    MeasurableSet {q : (G.Mt × GrV G d) × (Fin (G.V.N - 2 + G.V.r) → ℝ) | q.2 ∈ readR G q.1} := by
  have hgood : MeasurableSet {q : (G.Mt × GrV G d) × (Fin (G.V.N - 2 + G.V.r) → ℝ) |
      G.pr q.1.1 ∈ G.good} :=
    (G.pr_cont.measurable.comp (measurable_fst.comp measurable_fst)) G.measurableSet_good
  -- the coordinates of the plane before the deck change
  have hv : Measurable fun q : (G.Mt × GrV G d) × (Fin (G.V.N - 2 + G.V.r) → ℝ) =>
      ρV G (dk G q.1.1)⁻¹ *ᵥ (Psi G (G.sec (G.pr q.1.1)) *ᵥ q.2) := by
    refine measurable_mulVec_joint ?_ (measurable_mulVec_joint ?_ measurable_snd)
    · exact (measurable_from_top (f := fun γ : G.Γ => ρV G γ⁻¹)).comp
        ((measurable_dk G).comp (measurable_fst.comp measurable_fst))
    · exact (measurable_Psi G).comp (G.sec_meas.comp (G.pr_cont.measurable.comp
        (measurable_fst.comp measurable_fst)))
  have hP : Measurable fun q : (G.Mt × GrV G d) × (Fin (G.V.N - 2 + G.V.r) → ℝ) => q.1.2.1 :=
    measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)
  have e : {q : (G.Mt × GrV G d) × (Fin (G.V.N - 2 + G.V.r) → ℝ) | q.2 ∈ readR G q.1} =
      ({q | G.pr q.1.1 ∈ G.good} ∩ {q | q.1.2.1 *ᵥ
          (ρV G (dk G q.1.1)⁻¹ *ᵥ (Psi G (G.sec (G.pr q.1.1)) *ᵥ q.2)) =
            ρV G (dk G q.1.1)⁻¹ *ᵥ (Psi G (G.sec (G.pr q.1.1)) *ᵥ q.2)}) ∪
      ({q | G.pr q.1.1 ∈ G.good}ᶜ ∩ {q | q.2 ∈ P0 G d}) := by
    ext ⟨⟨p, P⟩, v⟩
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases hx : G.pr p ∈ G.good
    · simp only [hx, true_and, not_true_eq_false, false_and, or_false]
      rw [readR_good G (z := (p, P)) hx, Submodule.mem_comap, ← Psi_mulVec]
      have h1 : LinearMap.range (dk G p • P).1.mulVecLin =
          (LinearMap.range P.1.mulVecLin).map (ρV G (dk G p)).mulVecLin :=
        range_push (isUnit_ρV G _) P.2.1
      have h2 : ∀ w, ρV G (dk G p) *ᵥ (ρV G (dk G p)⁻¹ *ᵥ w) = w := fun w => by
        rw [Matrix.mulVec_mulVec, ← ρV_mul, mul_inv_cancel, ρV_one, Matrix.one_mulVec]
      have h2' : ∀ w, ρV G (dk G p)⁻¹ *ᵥ (ρV G (dk G p) *ᵥ w) = w := fun w => by
        rw [Matrix.mulVec_mulVec, ← ρV_mul, inv_mul_cancel, ρV_one, Matrix.one_mulVec]
      change _ ∈ LinearMap.range (dk G p • P).1.mulVecLin ↔ _
      rw [h1, Submodule.mem_map]
      constructor
      · rintro ⟨u, hu, hw⟩
        rw [Matrix.mulVecLin_apply] at hw
        rw [← hw, h2']
        exact (mem_range_orthProj P.2.1 u).1 hu
      · intro h
        exact ⟨_, (mem_range_orthProj P.2.1 _).2 h, h2 _⟩
    · simp only [hx, false_and, not_false_eq_true, true_and, false_or, readR, ite_false]
  rw [e]
  refine (hgood.inter (measurableSet_eq_fun (measurable_mulVec_joint hP hv) hv)).union
    (hgood.compl.inter (measurable_snd ?_))
  exact (P0 G d).isClosed_of_finiteDimensional.measurableSet

/-- **The hypothesis `hBadm` of Theorem 1.10, proved**: the lower set of Lemma 11.4 is measurable.
-/ theorem measurableSet_bad (G : Cover (g := g) (κ := κ) μ) (I7 : Sec7Inputs G) (FI : FlatInputs G)
    (n d : ℕ) : MeasurableSet (relPlaneModelFwd G n (projW FI d) (planeW FI d)
      (projW_smul FI d) (planeW_smul FI d)).Bad := by
  have := I7.standardBorel
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hGr : StandardBorelSpace (GrV G d) := (isCompact_grSet d).measurableSet.standardBorel
  -- representatives
  let Y := {w : G.Mt × GrV G d // planeInBR G w}
  have hY : StandardBorelSpace Y := (isClosed_planeInBR G d).measurableSet.standardBorel
  let q : Y → Wk FI d := fun w => ⟨RelBundle.mk FI d w.1, ⟨w.1, w.2, rfl⟩⟩
  have hqc : Continuous q :=
    ((isOpenQuotientMap_mk FI d).continuous.comp continuous_subtypeVal).subtype_mk _
  have hqs : Function.Surjective q := by
    intro z
    obtain ⟨w, hw, he⟩ := exists_rep FI d z
    exact ⟨⟨w, hw⟩, Subtype.ext he⟩
  refine (hqc.measurable.measurableSet_preimage_iff_of_surjective hqs).1 ?_
  have hpr : Measurable fun w : Y => G.pr w.1.1 :=
    G.pr_cont.measurable.comp (measurable_fst.comp measurable_subtypeVal)
  have hF : MeasurableSet {p : Y × (Fin (G.V.N - 2 + G.V.r) → ℝ) | p.2 ∈ readR G p.1.1} :=
    ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd)
      (measurableSet_readR_graph G d)
  have hH : MeasurableSet {p : Y × (Fin (G.V.N - 2 + G.V.r) → ℝ) |
      p.2 ∈ fwdSub G (G.pr p.1.1.1)} :=
    ((hpr.comp measurable_fst).prodMk measurable_snd) (measurableSet_fwdSub_graph G)
  have hreg : MeasurableSet {x : unitAreaLocus A | finrank ℝ (fwdSub G x) = n} :=
    measurableSet_finrank_eq (measurableSet_fwdSub_graph G) n
  have e : q ⁻¹' (relPlaneModelFwd G n (projW FI d) (planeW FI d)
      (projW_smul FI d) (planeW_smul FI d)).Bad =
      {w : Y | finrank ℝ (fwdSub G (G.pr w.1.1)) = n} ∩
        {w : Y | IsCompl (readR G w.1) (fwdSub G (G.pr w.1.1))}ᶜ := by
    ext w
    have hN : G.pr w.1.1 ∈ relGood G n →
        Submodule.span ℝ (range (relNfr G n (G.pr w.1.1))) = fwdSub G (G.pr w.1.1) :=
      fun h => span_relNfr G n h
    change (G.pr w.1.1 ∈ relGood G n ∧ ¬ IsCompl (readR G w.1)
      (Submodule.span ℝ (range (relNfr G n (G.pr w.1.1))))) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      rw [hN h1] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [hN h1]
      exact h2
  rw [e]
  exact (hpr hreg).inter (measurableSet_isCompl hF hH).compl

end Sat6
end RationalBilliards
