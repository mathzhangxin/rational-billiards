/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.Continuity

/-!
# Counting from circle limits on a space with an action of `SL(2, ℝ)`

Paper v14, Proposition 14.1 (tex 5300–5463), for a family `z ↦ (vec z i)_i` of vectors on **any**
locally compact space `Y` with a continuous action and a limit measure `ν` of the circles of `y₀`.
`Sat18Cnt.prop141` is the case where `Y` is the level cover of a stratum; the space `𝒵` of the paper
is the source of the immersion of the orbit closure (`OrbitClosure/CountingFromCirclesOnM.lean`).

* `ae_continuousAt_xi`: the step "Continuity", from persistence and convergence of the vectors;
* **`counting_on_space`**: the mean measure is `c · area` with `0 < c < ∞`, and `N(L) ~ π c L²`.

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat18Cnt

open Squeeze Dynamics

set_option linter.unusedSectionVars false

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction SL(2, ℝ) Y]
  [ContinuousSMul SL(2, ℝ) Y] {Cyl : Y → Type} (vec : ∀ z, Cyl z → ℂ)

/-- `ξ_z(E)` is a Borel function of `z` -/
lemma measurable_xiM (hpers : ∀ z, PersistAt univ vec z)
    (hfin : ∀ z, ∀ L : ℝ, {i | ‖vec z i‖ ≤ L}.Finite) {E : Set ℂ} (hE : MeasurableSet E) :
    Measurable fun z => xiM (vec z) E := by
  have h := measurable_xiOn vec isClosed_univ (fun z _ => hpers z) (fun z _ => hfin z) E hE
  have e : (fun z => xiM (vec z) E) = fun z => xiOn univ vec z E := funext fun z => by
    rw [xiOn, ite_eq_left (mem_univ z)]
  rw [e]; exact h

/-- **Step "Continuity"** (tex 5354–5405): `z ↦ ξ_z(W)` is continuous at almost every point -/
lemma ae_continuousAt_xi (ν : Measure Y) [IsProbabilityMeasure ν]
    (hinv : ∀ h : SL(2, ℝ), MeasurePreserving (fun z : Y => h • z) ν ν) (hvec0 : ∀ z i, vec z i ≠ 0)
    (hsmul : ∀ z, ∀ g : SL(2, ℝ), ∃ e : Cyl (g • z) ≃ Cyl z, ∀ i,
      vec (g • z) i = matAct g (vec z (e i)) ∨ vec (g • z) i = -matAct g (vec z (e i)))
    (hpers : ∀ z, PersistAt univ vec z) (hupp : ∀ᵐ z ∂ν, UpperAt univ vec z)
    (hfin : ∀ z, ∀ L : ℝ, {i | ‖vec z i‖ ≤ L}.Finite) :
    ∀ᵐ z ∂ν, ContinuousAt (fun z => xiM (vec z) window) z := by
  have hI : SMulInvariantMeasure SL(2, ℝ) Y ν := ⟨fun h s hs => (hinv h).measure_preimage
    hs.nullMeasurableSet⟩
  have hcount : ∀ z, Countable (Cyl z) := fun z => by
    have h : (⋃ n : ℕ, {i | ‖vec z i‖ ≤ n}) = univ := by
      ext i
      simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      exact exists_nat_ge _
    have hc : (⋃ n : ℕ, {i | ‖vec z i‖ ≤ n}).Countable :=
      countable_iUnion fun n => (hfin z n).countable
    rw [h] at hc
    exact countable_univ_iff.1 hc
  have hfm : MeasurableSet (frontier window) := isClosed_frontier.measurableSet
  have hbd : ν {z | xiM (vec z) (frontier window) ≠ 0} = 0 := by
    refine measure_boundary_null ν univ (by simp) Cyl vec hvec0 (fun z _ => hcount z)
      (fun z _ g' => hsmul z g') _ ?_ fun z hz => (xiM_ne_zero_iff _ hfm).1 hz
    exact measurable_xiM vec hpers hfin hfm (measurableSet_singleton _).compl
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbd, hupp] with z hzb hzu
  have h1 : xiM (vec z) (frontier window) = 0 := by
    by_contra h; exact hzb h
  exact (continuousWithinAt_univ _ _).1 (continuousWithinAt_xiM vec (hpers z) hzu (hfin z) h1)

/-- **Proposition 14.1 on a space `Y`** (tex 5300–5463).  `ν` is an invariant probability measure of
full support and the limit of the circles of `y₀` (`hlim`); the vectors are finitely many in every
bounded set, transform by the action, persist and, at almost every point, converge; every point has
one; and `ξ(W)` has a bounded moment of order `6/5` on the circles (`hmom`).  Then the mean measure
is `c · area` with `0 < c < ∞`, and the number of vectors of `y₀` of length at most `L` is
asymptotic to `π c L²`. -/
theorem counting_on_space (y₀ : Y) (ν : Measure Y) [hν : IsProbabilityMeasure ν]
    (hinv : ∀ h : SL(2, ℝ), MeasurePreserving (fun z : Y => h • z) ν ν) (hsupp : ν.support = univ)
    (hlim : Tendsto (fun t : ℝ => circleProb t y₀) atTop (𝓝 (⟨ν, hν⟩ : ProbabilityMeasure Y)))
    (hvec0 : ∀ z i, vec z i ≠ 0)
    (hsmul : ∀ z, ∀ g : SL(2, ℝ), ∃ e : Cyl (g • z) ≃ Cyl z, ∀ i,
      vec (g • z) i = matAct g (vec z (e i)) ∨ vec (g • z) i = -matAct g (vec z (e i)))
    (hpers : ∀ z, PersistAt univ vec z) (hupp : ∀ᵐ z ∂ν, UpperAt univ vec z)
    (hfin : ∀ z, ∀ L : ℝ, {i | ‖vec z i‖ ≤ L}.Finite) (hne : ∀ z, Nonempty (Cyl z)) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hmom : ∀ t : ℝ, 1 ≤ t →
      ∫⁻ z, xiM (vec z) window ^ (6 / 5 : ℝ) ∂(circleProb t y₀ : Measure Y) ≤ C) :
    ∃ c : ℝ, 0 < c ∧ (∀ E, MeasurableSet E → ∫⁻ z, xiM (vec z) E ∂ν = ENNReal.ofReal c * volume E) ∧
      Tendsto (fun L : ℝ => (({i | ‖vec y₀ i‖ ≤ L}.encard).toNat : ℝ) / L ^ 2) atTop
        (𝓝 (π * c)) := by
  have hI : SMulInvariantMeasure SL(2, ℝ) Y ν := ⟨fun h s hs => (hinv h).measure_preimage
    hs.nullMeasurableSet⟩
  have hm : ∀ E, MeasurableSet E → Measurable fun z => xiM (vec z) E := fun E hE =>
    measurable_xiM vec hpers hfin hE
  have hwin := hm _ measurableSet_window
  have hs : ∀ z, ∀ g : SL(2, ℝ), xiM (vec (g • z)) window =
      ENNReal.ofReal (xi fun i => matAct g (vec z i)) := fun z g => by
    obtain ⟨e, he⟩ := hsmul z g
    have h1 : xiM (vec (g • z)) = xiM fun i => matAct g (vec z i) := xiM_congr _ _ e he
    rw [← xiM_window _ fun L => ?_, ← h1]
    refine ((hfin (g • z) L).image e).subset fun i hi => ⟨e.symm i, ?_, by simp⟩
    have h2 := he (e.symm i)
    rw [e.apply_symm_apply] at h2
    show ‖vec (g • z) (e.symm i)‖ ≤ L
    rcases h2 with h2 | h2 <;> rw [h2]
    · exact hi
    · rw [norm_neg]; exact hi
  obtain ⟨hI', hT⟩ := count_tendsto_of_circle_limit_within y₀ ⟨ν, hν⟩ hlim univ isClosed_univ
    (fun _ => mem_univ _) (by simp) (vec y₀) (hvec0 _) (hfin _) (fun z => xiM (vec z) window) hwin
    ((ae_continuousAt_xi vec ν hinv hvec0 hsmul hpers hupp hfin).mono
      fun z h => h.continuousWithinAt)
    (fun t θ => by rw [hs]; simp only [matAct_circle]) (p := 6 / 5) (by norm_num) hC hmom
  have hI' : ∫⁻ z, xiM (vec z) window ∂ν ≠ ⊤ := hI'
  have h0 : ∫⁻ z, xiM (vec z) window ∂ν ≠ 0 :=
    lintegral_ne_zero_of_cylinders ν univ hsupp Cyl vec hvec0 (fun z _ => hfin z) _ hwin
      (fun z _ g => hs z g) fun z _ => hne z
  have hon : ∀ z E, xiOn univ vec z E = xiM (vec z) E := fun z E => by
    rw [xiOn, ite_eq_left (mem_univ z)]
  have key := lintegral_xiM_eq ν hinv (M := univ) (fun _ _ => by simp) vec hvec0
    (fun z _ g => hsmul z g) (fun E hE => by simpa only [hon] using hm E hE)
    (by simpa only [hon] using hI')
  simp only [hon] at key
  refine ⟨(∫⁻ z, xiM (vec z) window ∂ν).toReal, ENNReal.toReal_pos h0 hI', fun E hE => ?_, hT⟩
  rw [ENNReal.ofReal_toReal hI']; exact key E hE

/-- the family of vectors may be replaced by a family with the same vectors up to sign -/
lemma PersistAt.of_equiv {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] {M : Set Z}
    {CZ : Z → Type*} {CW : W → Type*} {vZ : ∀ z, CZ z → ℂ} {vW : ∀ w, CW w → ℂ} {z : Z}
    (h : PersistAt M vZ z) {l : Filter W} {f : W → Z} (hf : Tendsto f l (𝓝[M] z)) {w : W}
    (hw : ∃ e : CW w ≃ CZ z, ∀ i, vW w i = vZ z (e i) ∨ vW w i = -vZ z (e i))
    (hl : ∀ᶠ y in l, ∃ e : CW y ≃ CZ (f y), ∀ i, vW y i = vZ _ (e i) ∨ vW y i = -vZ _ (e i))
    (F : Finset (CW w)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in l, ∃ j : CW w → CW y, InjOn j F ∧
      ∀ i ∈ F, Near (vW y (j i)) (vW w i) ε := by
  classical
  obtain ⟨e₀, he₀⟩ := hw
  filter_upwards [hf.eventually (h (F.image e₀) ε hε), hl] with y ⟨j, hj, hjn⟩ ⟨e, he⟩
  refine ⟨fun c => e.symm (j (e₀ c)), fun c hc c' hc' h => ?_, fun c hc => ?_⟩
  · exact e₀.injective (hj (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc))
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc')) (e.symm.injective h))
  · have h3 := he (e.symm (j (e₀ c)))
    rw [e.apply_symm_apply] at h3
    exact near_pm (hjn _ (Finset.mem_image_of_mem _ hc)) h3 (he₀ c)

/-- the same for the convergence of the vectors -/
lemma UpperAt.of_equiv {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] {M : Set Z}
    {CZ : Z → Type*} {CW : W → Type*} {vZ : ∀ z, CZ z → ℂ} {vW : ∀ w, CW w → ℂ} {z : Z}
    (h : UpperAt M vZ z) {l : Filter W} {f : W → Z} (hf : Tendsto f l (𝓝[M] z)) {w : W}
    (hw : ∃ e : CW w ≃ CZ z, ∀ i, vW w i = vZ z (e i) ∨ vW w i = -vZ z (e i))
    (hl : ∀ᶠ y in l, ∃ e : CW y ≃ CZ (f y), ∀ i, vW y i = vZ _ (e i) ∨ vW y i = -vZ _ (e i))
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in l, ∃ j : CW y → CW w, InjOn j {c | ‖vW y c‖ ≤ B} ∧
      ∀ c, ‖vW y c‖ ≤ B → Near (vW y c) (vW w (j c)) ε := by
  obtain ⟨e₀, he₀⟩ := hw
  filter_upwards [hf.eventually (h B ε hε), hl] with y ⟨j, hj, hjn⟩ ⟨e, he⟩
  have hn : ∀ c, ‖vZ _ (e c)‖ = ‖vW y c‖ := fun c => by
    rcases he c with h | h <;> rw [h]; rw [norm_neg]
  refine ⟨fun c => e₀.symm (j (e c)), fun c hc c' hc' h => ?_, fun c hc => ?_⟩
  · exact e.injective (hj ((hn c).trans_le hc) ((hn c').trans_le hc') (e₀.symm.injective h))
  · have h3 := he₀ (e₀.symm (j (e c)))
    rw [e₀.apply_symm_apply] at h3
    exact near_pm (hjn _ ((hn c).trans_le hc)) (he c) h3

end Sat18Cnt
end RationalBilliards
