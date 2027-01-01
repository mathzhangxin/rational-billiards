/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.GoodCenters

/-!
# The multiplier of Lemma 7.16 under a deck change, and one disintegration of the counting lift

One disintegration of the counting lift over the components is fixed for each label (`secDis`). In
the scalar case the leaf of the larger coset has an exponential multiplier (`exists_exp_θc`), and
its value per unit of the scalar coordinate does not change under a deck map
(`CoordData.Λc_mul_abs_eq`, tex 2634–2657).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards

/-! ### Flat volume along a subspace and constant factors -/

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The zero measure has flat volume along every subspace. -/
theorem flatAlong_zero (W : Submodule ℝ E) : FlatAlong W (0 : Measure E) :=
  flatAlong_of_map_add_eq W 0 fun _ _ => Measure.map_zero _

end Flat

namespace Thm18

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

/-- **One fixed disintegration of the counting lift over the components** (a finite transverse
measure, `exists_isFiberDisintegration`; `0` when the lift is not σ-finite). -/
noncomputable def secDis (η : Measure (unitAreaLocus A)) :
    Measure I.G.Cmp × (I.G.Cmp → Measure I.G.Mt) :=
  open Classical in
  if h : ∃ (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt), IsFiniteMeasure β ∧
      IsFiberDisintegration (I.G.lift η) I.G.comp β κ' then
    (h.choose, h.choose_spec.choose) else (0, fun _ => 0)

lemma secDis_spec (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] :
    IsFiniteMeasure (I.secDis η).1 ∧
      IsFiberDisintegration (I.G.lift η) I.G.comp (I.secDis η).1 (I.secDis η).2 := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  have h : ∃ (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt), IsFiniteMeasure β ∧
      IsFiberDisintegration (I.G.lift η) I.G.comp β κ' := by
    obtain ⟨β, κ', hβ, -, hdis, -⟩ :=
      exists_isFiberDisintegration (I.G.lift η) I.G.measurable_comp
    exact ⟨β, κ', hβ, hdis⟩
  unfold secDis
  simp only [h, ↓reduceDIte]
  exact h.choose_spec.choose_spec

/-! ### The multiplier per unit of `e_b` is deck invariant (towards `hsame`) -/

namespace CoordData

open Centered Units2 LabelMeas

variable {I} {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))

/-- the scalar direction `(0, (1, 0))` of the coordinates (7.3) -/
noncomputable abbrev uS (dw dq : ℕ) : Ew dw × Tq dq := ((0 : Ew dw), ((1 : ℝ), (0 : Fin dq → ℝ)))

lemma add_smul_uS (z : Ew dw × Tq dq) (t : ℝ) :
    z + t • uS dw dq = (z.1, z.2 + ((t : ℝ), (0 : Fin dq → ℝ))) := by
  ext <;> simp [uS]

/-- **The scalar case gives an exponential multiplier of the larger-coset leaf along the scalar
direction** (tex 2584–2586 with Lemma 7.14: "For a connected line the image multiplier is
exponential, by continuity"). -/
theorem exists_exp_θc {p : I.G.Mt} (hsc : I.ScalC (D.zetaU η) p) (h0 : D.θc η p ≠ 0) :
    ∃ lam : ℝ, ∀ t : ℝ, (D.θc η p).map (· + t • uS dw dq) =
      ENNReal.ofReal (Real.exp (lam * t)) • D.θc η p := by
  have hpG : p ∈ D.GsetU η := D.mem_GsetU_of_scal η hsc
  have hG : D.Good η p := D.GoodU_one η hpG
  have := isLocallyFiniteMeasure_of_closedBall (D.θc η p) hG.2.1
  have hmul : ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧
      (D.θc η p).map (· + t • uS dw dq) = ENNReal.ofReal c • D.θc η p := by
    intro t
    have hmemJ : ((t : ℝ), (0 : Fin dq → ℝ)) ∈ rayStab (Tq dq) (D.zetaU η p) := by
      have h1 : ((1 : ℝ), (0 : Fin dq → ℝ)) ∈ lineal (rayStab (Tq dq) (D.zetaU η p)) := by
        have := hsc
        unfold ScalC at this
        rw [this]
        exact Submodule.mem_span_singleton_self _
      have h2 := (lineal _).smul_mem t h1
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero] at h2
      exact lineal_le _ h2
    obtain ⟨c, hc0, hct, hc⟩ := D.exists_map_snd_of_rayStabU η hpG hmemJ
    refine ⟨c.toReal, ENNReal.toReal_pos hc0 hct, ?_⟩
    rw [ENNReal.ofReal_toReal hct, ← hc]
    congr 1
    funext z
    exact add_smul_uS z t
  choose cf hcf0 hcf using hmul
  obtain ⟨lam, hlam⟩ := exists_exp_multiplier (D.θc η p) h0 (uS dw dq) cf hcf0 hcf
  exact ⟨lam, fun t => by rw [hcf t, hlam t]⟩

/-- **Deck change of the multiplier per unit of the scalar coordinate**: if the leaf at `q` is the
leaf at `p` pushed by the change of coordinates `(w, (t, x)) ↦ (N₁ w + N₂ (t, x), (c t, x))`
(the conclusion of `hdeckθ`), then `Λc q · |c| = Λc p` at a center `p` in the scalar case
(computation of `Lexp` through `Lexp_eq`, with flat volume along `W`, `flat_all`). -/
theorem Λc_mul_abs_eq {p q : I.G.Mt} (hsc : I.ScalC (D.zetaU η) p) (h0 : D.θc η p ≠ 0)
    (hq : D.Good η q) (h0q : D.θc η q ≠ 0) {r : ℝ≥0∞} {N₁ : Ew dw ≃ₗ[ℝ] Ew dw}
    {N₂ : Tq dq →ₗ[ℝ] Ew dw} {c : ℝ} (hc : c ≠ 0)
    (hθ : D.θc η q = r • (D.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS c z.2))) :
    D.Λc η q * |c| = D.Λc η p := by
  have hpG : p ∈ D.GsetU η := D.mem_GsetU_of_scal η hsc
  have hG : D.Good η p := D.GoodU_one η hpG
  have hlocp := isLocallyFiniteMeasure_of_closedBall (D.θc η p) hG.2.1
  have hlocq := isLocallyFiniteMeasure_of_closedBall (D.θc η q) hq.2.1
  obtain ⟨lam, hlam⟩ := D.exists_exp_θc η hsc h0
  have hp := Lexp_eq (θ := D.θc η) (u := fun _ => uS dw dq) (b := p) hlocp h0 hlam
  set Lc : Ew dw × Tq dq → Ew dw × Tq dq := fun z => (N₁ z.1 + N₂ z.2, dilS c z.2) with hLc
  have hN₁ : Continuous (N₁ : Ew dw → Ew dw) := N₁.toLinearMap.continuous_of_finiteDimensional
  have hN₂ : Continuous (N₂ : Tq dq → Ew dw) := N₂.continuous_of_finiteDimensional
  have hLm : Measurable Lc :=
    ((hN₁.comp continuous_fst).add (hN₂.comp continuous_snd)).measurable.prodMk
      ((measurable_dilS c).comp measurable_snd)
  have hq' : ∀ t : ℝ, (D.θc η q).map (· + t • uS dw dq) =
      ENNReal.ofReal (Real.exp (lam / c * t)) • D.θc η q := by
    intro t
    set δ : Ew dw := -N₁.symm (N₂ ((t / c : ℝ), (0 : Fin dq → ℝ))) with hδ
    have e0 : ∀ z : Ew dw × Tq dq,
        Lc z + t • uS dw dq = Lc ((z + (δ, 0)) + (t / c) • uS dw dq) := by
      intro z
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [hLc, add_smul_uS, Prod.fst_add, Prod.snd_add, add_zero, map_add, hδ, map_neg,
          LinearEquiv.apply_symm_apply]
        abel
      · simp only [hLc, add_smul_uS, Prod.fst_add, Prod.snd_add, add_zero, dilS_apply]
        field_simp
      · simp only [hLc, add_smul_uS, Prod.snd_add, add_zero, dilS_apply]
    have e1 : (· + t • uS dw dq) ∘ Lc = Lc ∘ ((· + (t / c) • uS dw dq) ∘ (· + (δ, 0))) :=
      funext fun z => e0 z
    have hm1 : Measurable fun z : Ew dw × Tq dq => z + (δ, (0 : Tq dq)) := measurable_add_const _
    have hm2 : Measurable fun z : Ew dw × Tq dq => z + (t / c) • uS dw dq :=
      measurable_add_const _
    rw [hθ, Measure.map_smul _ (measurable_add_const _).aemeasurable,
      Measure.map_map (measurable_add_const _) hLm, e1, ← Measure.map_map hLm (hm2.comp hm1),
      ← Measure.map_map hm2 hm1, D.flat_all η hG δ, hlam (t / c),
      Measure.map_smul _ hLm.aemeasurable, smul_comm]
    congr 3
    ring
  have hqL := Lexp_eq (θ := D.θc η) (u := fun _ => uS dw dq) (b := q) hlocq h0q hq'
  change Lexp (D.θc η) (fun _ => uS dw dq) q * |c| = Lexp (D.θc η) (fun _ => uS dw dq) p
  rw [← hp, ← hqL, abs_div, div_mul_cancel₀ _ (abs_ne_zero.2 hc)]

end CoordData

end StratumInputs

end Thm18
end RationalBilliards
