/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.Exponents
import RationalBilliards.Sec14_Billiards.CountingOnSpace
import RationalBilliards.Sec13_MarkedPoints.QuotientWithoutLabels

/-!
# Counting cylinders from the circle limit on `M`

Paper v14, Proposition 14.1 (tex 5300–5463).  The paper starts from the circle limit on the
intrinsic orbit closure `𝒵`, the source of the immersion.  `𝒵 = MSp P'` is the space of
`OrbitClosure/Branches.lean`, `m = ν` its affine measure, and `ϖ : 𝒵 → H₁(κ)` a map to a stratum
(the immersion or the quotient map).

* (D) `xiU`: the measure `ξ_Y` at a point `Y` of the stratum without names;
* **`counting_M`**: the mean of `ξ_{ϖ(z)}` is `c · area` and `N(L) ~ π c L²`, from the circle limit
  on `𝒵` and the behaviour of the cylinders along the level cover of `𝒵`.

The proof transports persistence and convergence of cylinders from the level cover to `M` by the
marked cover `M̃ → M`, an open map, and applies `Sat18Cnt.counting_on_space` on `M` itself.

No `sorry`.  The cited theorems are [EMM15, Theorem 2.1] (the space `M`) and [NRW20, Theorems 2.2
and 2.3] (the bounds for saddle connections), as in the paper.
-/

open Set Filter Topology MeasureTheory Dynamics
open scoped ENNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat22M

open Moduli Sat19 Sat21 Sat20U Sec13 Sat13 Thm18 CoverProper Sat18Cnt Squeeze

variable {g m : ℕ} {κ : Fin m → ℕ}

/-- (D) **`ξ_Y` for a point `Y` of the stratum without names** (tex 5284–5294) -/
noncomputable def xiU (P : StratumPt g κ) (Y : UStr P.𝔐) : Measure ℂ :=
  Quotient.lift (fun x : unitAreaLocus P.A => xiM (Cylinder.vec (α := P.𝔐.α (x : P.X))))
    (fun _ _ h => by
      obtain ⟨_, h⟩ := h
      obtain ⟨e, he⟩ := exists_cyl_perm h
      exact xiM_congr _ _ e he) Y

lemma xiU_uproj (P : StratumPt g κ) (x : unitAreaLocus P.A) :
    xiU P (uproj P.𝔐 x) = xiM (Cylinder.vec (α := P.𝔐.α (x : P.X))) := rfl

/-- `ξ_Y(B̄(0, L)) = N_Y(L)`, (14.1) -/
lemma xiU_closedBall (P : StratumPt g κ) (Y : UStr P.𝔐) (L : ℝ) :
    xiU P Y (Metric.closedBall 0 L) = uN P.𝔐 Y L := by
  obtain ⟨x, rfl⟩ := (isQuotientMap_uproj P.𝔐).surjective Y
  exact xiM_closedBall _ L

lemma pm_trans {a b c : ℂ} (h : a = b ∨ a = -b) (h' : b = c ∨ b = -c) : a = c ∨ a = -c := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

lemma matAct_pm (h : SL(2, ℝ)) {a b : ℂ} (hab : a = b ∨ a = -b) :
    matAct h a = matAct h b ∨ matAct h a = -matAct h b := by
  rcases hab with rfl | rfl
  · exact Or.inl rfl
  · right
    apply Complex.ext <;> simp [matAct] <;> ring

/-- a point of `M` lies under a point of the orbit closure in the level cover -/
lemma exists_level (P : StratumPt g κ) {μ : Measure (unitAreaLocus P.A)}
    (hμ : IsOrbitMeasure g κ P.x μ) (n : MSp P) :
    ∃ y ∈ closure (MulAction.orbit SL(2, ℝ) P.x), uproj P.𝔐 y = n.imm := by
  obtain ⟨G, hG⟩ := exists_dev P hμ
  obtain ⟨p, rfl⟩ := surjective_toM P.cover.toCoverGeom hG n
  exact ⟨G.pr p, hμ.support ▸ G.pr_mem p, rfl⟩

/-- **Proposition 14.1 on `M`** (tex 5300–5463).  `P'` is the surface `Z` of the paper with its
zeros, `ν` the affine measure of `𝒵 = MSp P'`, `X₀` a point of `𝒵` over `Z`, and `hlim` the
conclusion of Theorem 1.1 for `Z` on `𝒵`.  `ϖ : 𝒵 → H₁(κ)` is a map to a stratum, given on the
level cover by surfaces `S y` (`hS`), whose cylinders transform by the action (`hsmul`), persist
(`hpers`), converge at almost every point (`hupp`), are bounded by the number of saddle connections
of the surface above (`hcharge`) and exist (`hne`). -/
theorem counting_M {g' m' : ℕ} {κ' : Fin m' → ℕ} (P' : StratumPt g' κ') (ho : IsOrdinary g' κ')
    {μ : Measure (unitAreaLocus P'.A)} (hμ : IsOrbitMeasure g' κ' P'.x μ) {ν : Measure (MSp P')}
    (hν : ν.map OrbitSrc.imm = μ.map (uproj P'.𝔐)) {X₀ : MSp P'} (hX : X₀.imm = uproj P'.𝔐 P'.x)
    (hlim : ∀ φ : MSp P' →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • X₀)) atTop (𝓝 (∫ n, φ n ∂ν)))
    {P : StratumPt g κ} {ϖ : MSp P' → UStr P.𝔐} {S : unitAreaLocus P'.A → unitAreaLocus P.A}
    (hS : ∀ n, ∀ y ∈ closure (MulAction.orbit SL(2, ℝ) P'.x), uproj P'.𝔐 y = n.imm →
      uproj P.𝔐 (S y) = ϖ n)
    (hsmul : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) P'.x), ∀ h : SL(2, ℝ),
      ∃ e : Cylinder (P.𝔐.α (S (h • z) : P.X)) ≃ Cylinder (P.𝔐.α (S z : P.X)), ∀ i,
        i.vec = matAct h (e i).vec ∨ i.vec = -matAct h (e i).vec)
    (hpers : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) P'.x),
      PersistAt (closure (MulAction.orbit SL(2, ℝ) P'.x))
        (fun z => Cylinder.vec (α := P.𝔐.α (S z : P.X))) z)
    (hupp : ∀ᵐ z ∂μ, UpperAt (closure (MulAction.orbit SL(2, ℝ) P'.x))
      (fun z => Cylinder.vec (α := P.𝔐.α (S z : P.X))) z)
    (hcharge : ∀ L : ℝ, ∃ (R : ℝ) (K : ℝ≥0∞), K ≠ ⊤ ∧
      ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) P'.x),
        (cylCount (P.𝔐.α (S z : P.X)) L : ℝ≥0∞) ≤
          K * ((saddleHol (P'.𝔐.α (z : P'.X)) ∩ Metric.closedBall 0 R).encard : ℝ≥0∞))
    (hne : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) P'.x),
      Nonempty (Cylinder (P.𝔐.α (S z : P.X)))) :
    ∃ c : ℝ, 0 < c ∧ (∀ E, MeasurableSet E → Measurable (fun n => xiU P (ϖ n) E) ∧
      ∫⁻ n, xiU P (ϖ n) E ∂ν = ENNReal.ofReal c * volume E) ∧
      (∀ L, uN P.𝔐 (ϖ X₀) L < ⊤) ∧
      Tendsto (fun L : ℝ => ((uN P.𝔐 (ϖ X₀) L).toNat : ℝ) / L ^ 2) atTop (𝓝 (Real.pi * c)) := by
  obtain ⟨G, hG⟩ := exists_dev P' hμ
  have H := P'.cover.toCoverGeom
  obtain ⟨i1, i2, i3, i4, -⟩ := space P' ho
  obtain ⟨b1, b2, b3, -⟩ := (measure P' hμ).2 ν hν
  set M := closure (MulAction.orbit SL(2, ℝ) P'.x) with hM
  have hsmM : ∀ (h : SL(2, ℝ)) z, z ∈ M → h • z ∈ M := fun h z hz =>
    map_mem_closure (continuous_const_smul h) hz fun y ⟨k, hk⟩ =>
      ⟨h * k, by rw [← hk]; exact mul_smul h k _⟩
  have hxM : P'.x ∈ M := subset_closure (MulAction.mem_orbit_self _)
  have hprM : ∀ p, G.pr p ∈ M := fun p => by
    rw [hM, ← hμ.support]; exact G.pr_mem p
  -- the family on `M`
  let u : MSp P' → unitAreaLocus P.A := fun n =>
    Function.surjInv (isQuotientMap_uproj P.𝔐).surjective (ϖ n)
  have hu : ∀ n, uproj P.𝔐 (u n) = ϖ n := fun n => Function.surjInv_eq _ _
  let vM : ∀ n, Cylinder (P.𝔐.α (u n : P.X)) → ℂ := fun n => Cylinder.vec
  let vL : ∀ z, Cylinder (P.𝔐.α (S z : P.X)) → ℂ := fun z => Cylinder.vec
  have heq : ∀ n, ∀ y ∈ M, uproj P'.𝔐 y = n.imm →
      ∃ e : Cylinder (P.𝔐.α (u n : P.X)) ≃ Cylinder (P.𝔐.α (S y : P.X)), ∀ i,
        vM n i = vL y (e i) ∨ vM n i = -vL y (e i) := fun n y hy h => by
    obtain ⟨σ, hσ⟩ := (uproj_eq_iff P.𝔐).1 ((hu n).trans (hS n y hy h).symm)
    exact exists_cyl_perm hσ
  have hxi : ∀ n, ∀ y ∈ M, uproj P'.𝔐 y = n.imm → xiM (vM n) = xiM (vL y) := fun n y hy h => by
    obtain ⟨e, he⟩ := heq n y hy h
    exact xiM_congr _ _ e he
  have hxU : ∀ n, xiU P (ϖ n) = xiM (vM n) := fun n => by rw [← hu n]; rfl
  have hNu : ∀ n L, uN P.𝔐 (ϖ n) L = {i | ‖vM n i‖ ≤ L}.encard := fun n L => by
    rw [← hu n]; rfl
  have hpr : ∀ p, Tendsto G.pr (𝓝 p) (𝓝[M] (G.pr p)) := fun p => tendsto_nhdsWithin_iff.2
    ⟨G.pr_cont.tendsto p, Eventually.of_forall hprM⟩
  -- finiteness, from the count of saddle connections
  have hfinL : ∀ z ∈ M, ∀ L : ℝ, {i | ‖vL z i‖ ≤ L}.Finite := by
    intro z hz L
    obtain ⟨R, K, hK, h⟩ := hcharge L
    obtain ⟨C, hC, hb⟩ := NRW20.thm22 g' m' κ' P'.X P'.A ho.1 ho.2 P'.𝔐 R (5 / 4) (by norm_num)
    have hsys := Sat10Top.sys_pos_of_mem_support ho.1 ho.2 P'.𝔐 hμ.affine hμ.ergodic (x₀ := z)
      (by rw [hμ.support]; exact hz)
    have h1 : P'.𝔐.sysInv (5 / 4) z ≠ ⊤ := by
      unfold SurfaceModel.sysInv
      refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
      rw [ENNReal.inv_ne_top]
      exact (ENNReal.ofReal_pos.2 hsys).ne'
    have h2 := (h z hz).trans (mul_le_mul_right (hb z) K)
    have h3 := ne_top_of_le_ne_top (ENNReal.mul_ne_top hK (ENNReal.mul_ne_top hC h1)) h2
    rw [← encard_lt_top_iff]
    exact lt_top_iff_ne_top.2 fun h => h3 (by rw [cylCount]; erw [h]; rfl)
  have hfin : ∀ n, ∀ L : ℝ, {i | ‖vM n i‖ ≤ L}.Finite := fun n L => by
    obtain ⟨y, hy, h⟩ := exists_level P' hμ n
    have h1 : xiM (vM n) (Metric.closedBall 0 L) = xiM (vL y) (Metric.closedBall 0 L) := by
      rw [hxi n y hy h]
    rw [xiM_closedBall, xiM_closedBall] at h1
    rw [← encard_lt_top_iff, ENat.toENNReal_inj.1 h1, encard_lt_top_iff]
    exact hfinL y hy L
  -- persistence and convergence, along the marked cover
  have hpersM : ∀ n, PersistAt univ vM n := by
    intro n
    obtain ⟨p, rfl⟩ := surjective_toM H hG n
    intro F ε hε
    rw [nhdsWithin_univ, ← (isOpenQuotientMap_toM H hG).map_nhds_eq p, eventually_map]
    exact PersistAt.of_equiv (vZ := vL) (vW := fun p => vM (toM H hG p)) (w := p)
      (hpers _ (hprM p)) (hpr p) (heq _ _ (hprM p) rfl)
      (Eventually.of_forall fun q => heq _ _ (hprM q) rfl) F hε
  have huppM : ∀ᵐ n ∂ν, UpperAt univ vM n := by
    filter_upwards [ae_M P' hμ hν hupp] with n hn
    obtain ⟨p, rfl⟩ := surjective_toM H hG n
    intro B ε hε
    rw [nhdsWithin_univ, ← (isOpenQuotientMap_toM H hG).map_nhds_eq p, eventually_map]
    exact UpperAt.of_equiv (vZ := vL) (vW := fun p => vM (toM H hG p)) (w := p)
      (hn _ (G.pr_mem p) rfl) (hpr p) (heq _ _ (hprM p) rfl)
      (Eventually.of_forall fun q => heq _ _ (hprM q) rfl) B hε
  have hsmulM : ∀ n, ∀ h : SL(2, ℝ),
      ∃ e : Cylinder (P.𝔐.α (u (h • n) : P.X)) ≃ Cylinder (P.𝔐.α (u n : P.X)), ∀ i,
        vM (h • n) i = matAct h (vM n (e i)) ∨ vM (h • n) i = -matAct h (vM n (e i)) := by
    intro n h
    obtain ⟨y, hy, hyn⟩ := exists_level P' hμ n
    obtain ⟨e₁, h₁⟩ := heq (h • n) (h • y) (hsmM h y hy) (by
      rw [uproj_smul, hyn]; rfl)
    obtain ⟨e₂, h₂⟩ := hsmul y hy h
    obtain ⟨e₃, h₃⟩ := heq n y hy hyn
    refine ⟨(e₁.trans e₂).trans e₃.symm, fun i => ?_⟩
    have h4 := h₃ (e₃.symm (e₂ (e₁ i)))
    rw [e₃.apply_symm_apply] at h4
    have h5 : vL y (e₂ (e₁ i)) = vM n (e₃.symm (e₂ (e₁ i))) ∨
        vL y (e₂ (e₁ i)) = -vM n (e₃.symm (e₂ (e₁ i))) := by
      rcases h4 with h | h <;> rw [h] <;> simp
    exact pm_trans (h₁ i) (pm_trans (h₂ (e₁ i)) (matAct_pm h h5))
  -- the moment bound
  have hmeas := measurable_xiOn vL (M := M) isClosed_closure hpers hfinL
  have hwin := hmeas _ measurableSet_window
  obtain ⟨R, K, hK, hch⟩ := hcharge 2
  obtain ⟨C, hC, hmom⟩ := circle_moment_of_charge NRW20.thm22 ho.1 ho.2 P'.𝔐 P'.x
    (fun z => xiOn M vL z window) hwin R K hK fun z hz => by
      refine le_trans ?_ (hch z hz)
      rw [xiOn, ite_eq_left hz]
      refine le_trans (measure_mono fun u hu => ?_) (xiM_closedBall (vL z) 2).le
      rw [mem_closedBall_zero_iff]; exact norm_le_two_of_mem_window hu
  have hmomM : ∀ t : ℝ, 1 ≤ t →
      ∫⁻ n, xiM (vM n) window ^ (6 / 5 : ℝ) ∂(circleProb t X₀ : Measure (MSp P')) ≤ C := by
    intro t ht
    refine le_trans (le_of_eq ?_) (hmom t ht)
    refine (lintegral_circleMeasure
      ((measurable_xiM vM hpersM hfin measurableSet_window).pow_const _) t X₀).trans
      (Eq.trans ?_ (lintegral_circleMeasure (hwin.pow_const _) t P'.x).symm)
    unfold circleAvg
    refine congrArg _ (lintegral_congr fun θ => ?_)
    have hy := hsmM (SL2.aSL t * SL2.rSL θ) _ hxM
    have h1 : xiOn M vL ((SL2.aSL t * SL2.rSL θ) • P'.x) window =
        xiM (vL ((SL2.aSL t * SL2.rSL θ) • P'.x)) window := by rw [xiOn, ite_eq_left hy]
    refine congrArg (· ^ (6 / 5 : ℝ)) (Eq.trans ?_ h1.symm)
    rw [hxi _ _ hy ((uproj_smul _ _ _).trans
      (congrArg (fun z => (SL2.aSL t * SL2.rSL θ) • z) hX.symm))]
  have hweak : Tendsto (fun t : ℝ => circleProb t X₀) atTop
      (𝓝 (⟨ν, b1⟩ : ProbabilityMeasure (MSp P'))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ =>
      (hlim φ).congr fun t => (integral_circleMeasure φ t X₀).symm
  obtain ⟨c, hc, h1, h2⟩ := counting_on_space vM X₀ ν
    (fun h => measurePreserving_smul h ν) b3 hweak (fun n i => i.vec_ne) hsmulM hpersM huppM hfin
    (fun n => by
      obtain ⟨y, hy, h⟩ := exists_level P' hμ n
      obtain ⟨e, -⟩ := heq n y hy h
      exact (hne y hy).map e.symm) hC hmomM
  refine ⟨c, hc, fun E hE => ?_, fun L => ?_, ?_⟩
  · simp only [hxU]
    exact ⟨measurable_xiM vM hpersM hfin hE, h1 E hE⟩
  · rw [hNu]; exact (hfin X₀ L).encard_lt_top
  · simp only [hNu]; exact h2

end Sat22M
end RationalBilliards
