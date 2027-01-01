/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PlaneOfCentres

/-!
# The flat terminal choice, constructed

Paper, tex 1984–1996, 1936–1940, 4745–4749, 4786–4795.

The terminal right inverse `σ_*` "of norm at most `M`" has to be **flat on the components**: the
complements at two terminal points of one component are two representatives `v ↦ v - Ω(x, v) y` of
one complement in `y^⊥` (`Sat13Rel.ShearOK`), and at the same time its correction to the reference
inverse has to be bounded (`PatchIn.hcorr`).

* `TmC C`: the terminal points in the regular set of Lemma 5.7 (`Sat11Rel.Plane57`), with a
  Lagrangian frame of `E_n` and with the frame of `𝓑`, its inverse and the projection
  `v ↦ v - Ω(x, v) y` bounded by `C` ("replacing the inverse off the cutoff by the reference
  inverse", tex 2010–2011);
* in each component that meets `TmC C` one point `Y₀` of it is chosen, and the flat complement of
  the component is the reference complement at `Y₀`; its representative at `Y` is the image of a
  right inverse `σ + (P Hc, Kc)` with `‖(P Hc, Kc)‖ ≤ 2 C⁶ ‖·‖` (`exists_corr`, `exists_trans`).
  That the representative is a complement of `Ê_n + K` at `Y` is Lemma 5.7: `ℝy + Ê_n` is the same
  plane at `Y` and `Y₀`;
* off `TmC C` the correction is `0`;
* `exists_term_loss`: the points outside `TmC C` have small mass for large `C`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Rel

open Dynamics Moduli Thm18 StratumCharts StageRelV6 StageRelV7 StratumRel RelForecastTests
  MixedCase RelPins StageMixRelV9 StageChartsV2 RelCocyclePin CocyclePinS Pencils115
  RelPrefix58 Sat6RelGraph Cor59Alg Sat10Rel Sat11Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

/-- a measurable real function is bounded off a set of small mass -/
lemma exists_level {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν] {f : Ω → ℝ}
    (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧ ν {ω | C < f ω} ≤ ε := by
  have h1 : Tendsto (fun n : ℕ => ν {ω | (n : ℝ) < f ω}) atTop
      (𝓝 (ν (⋂ n : ℕ, {ω | (n : ℝ) < f ω}))) :=
    tendsto_measure_iInter_atTop (fun n => (measurableSet_lt measurable_const hf).nullMeasurableSet)
      (fun a b hab ω (hω : (b : ℝ) < f ω) =>
        show (a : ℝ) < f ω from lt_of_le_of_lt (Nat.cast_le.2 hab) hω) ⟨0, measure_ne_top _ _⟩
  have h2 : (⋂ n : ℕ, {ω | (n : ℝ) < f ω}) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun ω hω => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (f ω)
    exact absurd (mem_iInter.1 hω n) (not_lt.2 hn)
  rw [h2, measure_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  exact ⟨n, Nat.cast_nonneg n, hn⟩

/-- **deck transformations permute the components** (tex 2203–2204) -/
theorem comp_of_deck (G : Cover (g := g) (κ := κ) μ) {p q : G.Mt} (γ : G.Γ)
    (h : G.comp (γ • q) = G.comp (γ • p)) : G.comp q = G.comp p := by
  have h1 := (G.comp_iff _ _).1 h
  refine (G.comp_iff _ _).2 ?_
  set F := {r | (G.dev r).2 = (G.dev (γ • p)).2} with hF
  have h2 : (fun r => γ⁻¹ • r) '' connectedComponentIn F (γ • p) ⊆
      connectedComponentIn {r | (G.dev r).2 = (G.dev p).2} p := by
    refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image _ (G.deck_cont γ⁻¹).continuousOn)
      ⟨γ • p, mem_connectedComponentIn rfl, inv_smul_smul γ p⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have h3 : (G.dev r).2 = (G.dev (γ • p)).2 := connectedComponentIn_subset _ _ hr
    show (G.dev (γ⁻¹ • r)).2 = (G.dev p).2
    rw [G.dev_deck] at h3 ⊢
    simp only at h3 ⊢
    rw [h3, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  exact h2 ⟨_, h1, inv_smul_smul γ q⟩

section Frame

variable (I) in
/-- the frame of `𝓑` at the section point as a matrix -/
noncomputable def matF (Y : unitAreaLocus A) :
    Matrix (Fin I.G.V.dV) (Fin (I.G.V.N - 2 + I.G.V.r)) ℝ := LinearMap.toMatrix' (frS I.G Y)

variable (I) in
/-- the projection `v ↦ v - Ω(x, v) y` along the second row as a matrix (tex 1938–1940) -/
noncomputable def matP (Y : unitAreaLocus A) : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  LinearMap.toMatrix' (LinearMap.id - (I.G.V.Ωf (I.G.dev (I.G.sec Y)).1).smulRight
    (I.G.dev (I.G.sec Y)).2)

variable (I) in
/-- the size of the marked data at a terminal point -/
noncomputable def szY (Y : unitAreaLocus A) : ℝ :=
  entrySum (matF I Y) + entrySum (((matF I Y)ᵀ * matF I Y)⁻¹ * (matF I Y)ᵀ) + entrySum (matP I Y)

lemma measurable_matF : Measurable (matF I) := by
  refine Measurable.of_eval_matrix _ fun i k => ?_
  have h1 : Measurable fun Y => frS I.G Y (Pi.single k 1) := by
    have e : ∀ Y, frS I.G Y (Pi.single k 1) = I.G.V.adapt.symm
        (I.G.bframe (I.G.sec Y) *ᵥ (fun a => (Pi.single k 1 : _ → ℝ) (Fin.castAdd _ a)),
          I.G.hs (I.G.sec Y) *ᵥ (I.G.bframe (I.G.sec Y) *ᵥ
            fun a => (Pi.single k 1 : _ → ℝ) (Fin.castAdd _ a)) +
            fun a => (Pi.single k 1 : _ → ℝ) (Fin.natAdd _ a)) := fun Y => by
      conv_lhs => rw [← Fin.append_castAdd_natAdd (f := (Pi.single k 1 : _ → ℝ))]
      exact frS_append Y _ _
    simp only [e]
    have hb : Measurable fun Y => I.G.bframe (I.G.sec Y) := I.G.bframe_meas.comp I.G.sec_meas
    have hh : Measurable fun Y => I.G.hs (I.G.sec Y) := I.G.hs_cont.measurable.comp I.G.sec_meas
    have h2 : Measurable fun Y => I.G.bframe (I.G.sec Y) *ᵥ
        (fun a => (Pi.single k 1 : _ → ℝ) (Fin.castAdd _ a)) :=
      measurable_mulVec' hb measurable_const
    have h3 : Measurable fun Y => I.G.hs (I.G.sec Y) *ᵥ (I.G.bframe (I.G.sec Y) *ᵥ
        (fun a => (Pi.single k 1 : _ → ℝ) (Fin.castAdd _ a))) :=
      measurable_mulVec' hh h2
    exact (LinearMap.continuous_of_finiteDimensional
      I.G.V.adapt.symm.toLinearMap).measurable.comp (h2.prodMk (h3.add_const _))
  have h2 := (measurable_pi_apply i).comp h1
  convert h2 using 2 with Y
  simp [matF, LinearMap.toMatrix'_apply]

lemma measurable_matP : Measurable (matP I) := by
  refine Measurable.of_eval_matrix _ fun i k => ?_
  have hd : Measurable fun Y => I.G.dev (I.G.sec Y) := I.G.dev_cont.measurable.comp I.G.sec_meas
  have h1 : Measurable fun Y => I.G.V.Ωf (I.G.dev (I.G.sec Y)).1 (Pi.single k 1) :=
    (LinearMap.continuous_of_finiteDimensional
      (I.G.V.Ωf.flip (Pi.single k 1))).measurable.comp (measurable_fst.comp hd)
  have h2 : Measurable fun Y => (I.G.dev (I.G.sec Y)).2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp hd)
  convert (measurable_const (a := (Pi.single k 1 : Fin I.G.V.dV → ℝ) i)).sub (h1.mul h2) using 2
    with Y
  simp [matP, LinearMap.toMatrix'_apply]

lemma measurable_szY : Measurable (szY I) := by
  have h1 := measurable_matF (I := I)
  have h2 := measurable_matrix_transpose h1
  exact ((measurable_entrySum' h1).add (measurable_entrySum' (measurable_matrix_mul
    (StageTestsV4.measurable_matrix_inv.comp (measurable_matrix_mul h2 h1)) h2))).add
    (measurable_entrySum' measurable_matP)

lemma entrySum_nonneg' {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ entrySum M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma mk_sec {Y : unitAreaLocus A} (hY : Y ∈ I.G.good) : mk I.G (I.G.sec Y) = 1 := by
  have h : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  exact mk_unique (by rw [h]; exact hY) (by rw [h, one_smul])

lemma frV_sec {Y : unitAreaLocus A} (hY : Y ∈ I.G.good) : frV I.G (I.G.sec Y) = frS I.G Y := by
  have h : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  refine LinearMap.ext fun u => ?_
  rw [frV_apply, mk_sec hY, map_one, h]
  rfl

/-- **the frame of `𝓑` is onto the tangent space** `{v : Ω(x, v) = Ω(y, v) = 0}` (tex 1645–1652) -/
theorem range_frS {Y : unitAreaLocus A} (hY : Y ∈ I.G.good) :
    (LinearMap.range (frS I.G Y) : Set (Fin I.G.V.dV → ℝ)) =
      {v | I.G.V.Ωf (I.G.dev (I.G.sec Y)).1 v = 0 ∧ I.G.V.Ωf (I.G.dev (I.G.sec Y)).2 v = 0} := by
  have hp : I.G.pr (I.G.sec Y) ∈ I.G.good := by rw [I.G.pr_sec _ hY.2]; exact hY
  have hperp := frV_perp hp
  have hinj := frV_injective hp
  rw [frV_sec hY] at hperp hinj
  set x := (I.G.dev (I.G.sec Y)).1
  set y := (I.G.dev (I.G.sec Y)).2
  have hxy : I.G.V.Ωf x y = 1 := I.G.dev_area _
  have hyx : I.G.V.Ωf y x = -1 := by
    have h := I.G.V.Ωf_self (x + y)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, I.G.V.Ωf_self, I.G.V.Ωf_self,
      hxy] at h
    linarith
  set Φ : ((Fin (I.G.V.N - 2 + I.G.V.r) → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] (Fin I.G.V.dV → ℝ) :=
    (frS I.G Y).coprod ((LinearMap.proj 0).smulRight x + (LinearMap.proj 1).smulRight y) with hΦ
  have hΦ1 : ∀ u s, Φ (u, s) = frS I.G Y u + (s 0 • x + s 1 • y) := fun u s => rfl
  have e1 : ∀ u s, I.G.V.Ωf x (Φ (u, s)) = s 1 := fun u s => by
    rw [hΦ1, map_add, (hperp u).1, map_add, map_smul, map_smul, I.G.V.Ωf_self, hxy]; simp
  have e2 : ∀ u s, I.G.V.Ωf y (Φ (u, s)) = - s 0 := fun u s => by
    rw [hΦ1, map_add, (hperp u).2, map_add, map_smul, map_smul, I.G.V.Ωf_self, hyx]; simp
  have hs0 : ∀ s : Fin 2 → ℝ, s 0 = 0 → s 1 = 0 → s = 0 := fun s a b => by
    funext i; fin_cases i; exacts [a, b]
  have hΦi : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, s⟩ h
    have h1 := e1 u s
    have h2 := e2 u s
    rw [h, map_zero] at h1 h2
    have hs := hs0 s (by linarith) h1.symm
    subst hs
    rw [hΦ1] at h
    have h3 : u = 0 := hinj (by rw [map_zero]; simpa using h)
    rw [h3]; rfl
  have hdim : Module.finrank ℝ ((Fin (I.G.V.N - 2 + I.G.V.r) → ℝ) × (Fin 2 → ℝ)) =
      Module.finrank ℝ (Fin I.G.V.dV → ℝ) := by
    have h1 := I.dV_eq
    have h2 := I.two_le_N (I.G.sec Y)
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    omega
  have hΦs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hΦi
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact hperp u
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨u, s⟩, rfl⟩ := hΦs v
    rw [e1] at h1
    rw [e2] at h2
    have hs := hs0 s (by linarith) h1
    subst hs
    refine ⟨u, ?_⟩
    rw [hΦ1]; simp

end Frame

section Term

variable {n : ℕ} (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin n) ℝ)
  (P57 : Plane57 I.G PS)

/-- the terminal points at which the flat choice is made, without the bound -/
def TmB : Set (unitAreaLocus A) :=
  {Y | Y ∈ P57.R ∧ Y ∈ I.G.good ∧ I.G.comp (I.G.sec Y) ∈ I.G.completeC ∧ 0 < gramDet (PS Y) ∧
    (PS Y)ᵀ * I.G.V.Jb * PS Y = 0 ∧ IsLag I.G.V.Jb (PS Y)}

/-- **the retained terminal points** (tex 2010–2011, 4746–4747), see the module docstring -/
def TmC (C : ℝ) : Set (unitAreaLocus A) := TmB PS P57 ∩ {Y | szY I Y ≤ C}

variable {PS P57}

/-- the preimage of `E_n` in `𝓑` with the direction of `y`, in `V` -/
lemma map_hat_sup {Y : unitAreaLocus A} (hY : Y ∈ I.G.good) :
    (colSpan (hatFrame I.G.relCocycle Y (PS Y)) ⊔ Kspace (I.G.V.N - 2) I.G.V.r).map (frS I.G Y) ⊔
      Submodule.span ℝ {(I.G.dev (I.G.sec Y)).2} = cenPl I.G PS (I.G.sec Y) ⊔ I.G.V.K := by
  have h : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  have hp : I.G.pr (I.G.sec Y) ∈ I.G.good := by rw [h]; exact hY
  rw [cenPl, ← frV_K hp, h, frV_sec hY, Submodule.map_sup]
  rw [sup_assoc, sup_assoc, sup_comm (Submodule.map _ (Kspace _ _))]

/-- **The loss of the terminal cutoff** (tex 2010–2011): the retained terminal points have almost
full mass for a large bound -/
theorem exists_term_loss (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    (hB : ∀ᵐ Y ∂ν, Y ∈ TmB PS P57) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ν (TmC PS P57 C)ᶜ ≤ ε := by
  obtain ⟨C, hC, h⟩ := exists_level ν (measurable_szY (I := I)) hε
  refine ⟨C, hC, ?_⟩
  have h1 : (TmC PS P57 C)ᶜ ⊆ (TmB PS P57)ᶜ ∪ {Y | C < szY I Y} := fun Y hY => by
    by_cases h2 : Y ∈ TmB PS P57
    · exact Or.inr (show C < szY I Y from not_le.1 fun h3 => hY ⟨h2, h3⟩)
    · exact Or.inl h2
  calc ν (TmC PS P57 C)ᶜ ≤ ν (TmB PS P57)ᶜ + ν {Y | C < szY I Y} :=
        (measure_mono h1).trans (measure_union_le _ _)
    _ ≤ ε := by rw [show ν (TmB PS P57)ᶜ = 0 from hB, zero_add]; exact h

end Term

end Sat14Rel
end RationalBilliards
