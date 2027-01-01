/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.CylindersOfTripleCover
import RationalBilliards.Sec14_Billiards.ZerosMarked

/-!
# Theorem 1.3 with its constant, for surfaces with regular marked points

Paper, Theorem 1.3 (tex 294–303), Proposition 14.1 in situation (b) (tex 5300–5321) and the
proof of Theorem 1.3 (tex 5504–5515): `X` has at least two marked points, regular points allowed;
`X̃` is a cyclic triple cover branched over all of them, `q` the quotient map on its orbit closure
(Lemma 13.1) and `μ_X = q_* μ̃` (`Sec13.muX`, Definition 13.3).

* `cylN 𝔐 z L = N_Y(L)` for a point `z = [Y]` of the stratum;
* `theorem_1_3_marked`: `0 < c_cyl(μ_X) < ∞`, `N_X(L) ~ π c_cyl(μ_X) L²` and
  `∫ N_Y(L) dμ_X(Y) = π c_cyl(μ_X) L²` for all `L > 0`.

The linearity of `q` (Lemma 13.2 (i)) is not used: heights of cylinders are compared upstairs
(`Above.tall`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Sat18Cnt

open Dynamics Moduli Sec13 Sat13

section Down

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- (D) a representative of a point of the stratum -/
noncomputable def rep (z : 𝔐.Stratum) : unitAreaLocus A :=
  Function.surjInv 𝔐.isQuotientMap_proj.surjective z

lemma proj_rep (z : 𝔐.Stratum) : 𝔐.proj (rep 𝔐 z) = z := Function.surjInv_eq _ z

/-- (D) the cylinders of a point of the stratum -/
abbrev CylS (z : 𝔐.Stratum) : Type := Cylinder (𝔐.α (rep 𝔐 z : X))

/-- (D) **`N_Y(L)` for a point `Y` of the stratum** -/
noncomputable def cylN (z : 𝔐.Stratum) (L : ℝ) : ℕ∞ := cylCount (𝔐.α (rep 𝔐 z : X)) L

lemma equiv_rep {y : unitAreaLocus A} {z : 𝔐.Stratum} (h : 𝔐.proj y = z) :
    (𝔐.α (y : X)).IsMarkedDiffeoEquiv (𝔐.α (rep 𝔐 z : X)) :=
  𝔐.proj_eq_proj_iff.1 (h.trans (proj_rep 𝔐 z).symm)

/-- `N` does not depend on the representative -/
lemma cylN_proj (y : unitAreaLocus A) (L : ℝ) : cylN 𝔐 (𝔐.proj y) L = cylCount (𝔐.α (y : X)) L :=
  (cylCount_congr (equiv_rep 𝔐 rfl) L).symm

/-- cylinders and the action on the stratum -/
lemma smul_cylS (z : 𝔐.Stratum) (g' : SL(2, ℝ)) : ∃ e : CylS 𝔐 (g' • z) ≃ CylS 𝔐 z, ∀ i,
    i.vec = matAct g' (e i).vec ∨ i.vec = -matAct g' (e i).vec := by
  have h1 : 𝔐.proj (g' • rep 𝔐 z) = g' • z := by rw [𝔐.proj_smul, proj_rep]
  obtain ⟨e₁, h₁, -⟩ := exists_cyl_equiv (equiv_rep 𝔐 h1)
  obtain ⟨e₂, h₂⟩ := smul_cylinders 𝔐 (rep 𝔐 z) g'
  refine ⟨e₁.trans e₂, fun i => ?_⟩
  rw [Equiv.trans_apply]
  rcases h₁ i with h | h <;> rcases h₂ (e₁ i) with h' | h' <;> rw [h, h'] <;> simp

/-- cylinders persist on the stratum -/
theorem persistAt_stratum (hop : IsOpenMap 𝔐.proj) {M : Set 𝔐.Stratum}
    (hne : ∀ z ∈ M, Nonempty (CylS 𝔐 z)) (z : 𝔐.Stratum) :
    PersistAt M (fun z : 𝔐.Stratum => Cylinder.vec (α := 𝔐.α (rep 𝔐 z : X))) z := by
  have hm : Nonempty (Fin m) := ⟨⟨0, hS.admissible.2.1⟩⟩
  intro F ε hε
  by_contra hcon
  have h1 := frequently_nhdsWithin_iff.1 (not_eventually.1 hcon)
  have h2 : 𝓝 z ≤ map 𝔐.proj (𝓝 (rep 𝔐 z)) := by
    have := hop.nhds_le (rep 𝔐 z)
    rwa [proj_rep] at this
  obtain ⟨y, hy, hyP⟩ := Filter.exists_seq_forall_of_frequently (frequently_map.1 (h1.filter_mono
      h2))
  obtain ⟨n, j, hj, hjn⟩ := exists_lower_seq 𝔐 hy (Eventually.of_forall fun n => by
    obtain ⟨c⟩ := hne _ (hyP n).2
    obtain ⟨e, -⟩ := exists_cyl_equiv (equiv_rep 𝔐 (y := y n) rfl)
    exact ⟨e c⟩) F hε
  obtain ⟨e, he, -⟩ := exists_cyl_equiv (equiv_rep 𝔐 (y := y n) rfl)
  refine (hyP n).1 ⟨fun c => e.symm (j c), fun c hc c' hc' h => hj hc hc' (e.symm.injective h),
    fun c hc => ?_⟩
  have h3 := he (e.symm (j c))
  rw [e.apply_symm_apply] at h3
  exact near_pm (hjn c hc) h3 (Or.inl rfl)

/-- (D) the cylinders of circumference at most `B` contain strips of height `2 r` -/
def TallS (B r : ℝ) (z : 𝔐.Stratum) : Prop := ∀ 𝓛, IsNatural (𝔐.α (rep 𝔐 z : X)) 𝓛 →
  ∀ c : CylS 𝔐 z, ‖c.vec‖ ≤ B → Tall 𝓛 c r

/-- cylinders of bounded circumference converge on the stratum, if their heights do not tend to
zero -/
theorem upper_stratum (hop : IsOpenMap 𝔐.proj) {z : 𝔐.Stratum} (hne : Nonempty (CylS 𝔐 z))
    {B r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 z, TallS 𝔐 B r w → ∃ j : CylS 𝔐 w → CylS 𝔐 z, InjOn j {c | ‖c.vec‖ ≤ B} ∧
      ∀ c, ‖c.vec‖ ≤ B → Near c.vec (j c).vec ε := by
  have hm : Nonempty (Fin m) := ⟨⟨0, hS.admissible.2.1⟩⟩
  by_contra hcon
  have h2 : 𝓝 z ≤ map 𝔐.proj (𝓝 (rep 𝔐 z)) := by
    have := hop.nhds_le (rep 𝔐 z)
    rwa [proj_rep] at this
  obtain ⟨y, hy, hyP⟩ := Filter.exists_seq_forall_of_frequently
    (frequently_map.1 ((not_eventually.1 hcon).filter_mono h2))
  obtain ⟨n, j, hj, hjn⟩ := exists_upper_seq 𝔐 hy hne (B := B) hr hε
    (Eventually.of_forall fun n 𝓛 h𝓛 c hc => by
      have hT := (not_imp.1 (hyP n)).1
      obtain ⟨𝓛', h𝓛'⟩ := exists_natural (𝔐.α (rep 𝔐 (𝔐.proj (y n)) : X))
      obtain ⟨e, he, heT⟩ := exists_cyl_equiv
        (TranslationStructure.IsMarkedDiffeoEquiv.symm (equiv_rep 𝔐 (y := y n) rfl))
      refine heT h𝓛' h𝓛 c hr (hT 𝓛' h𝓛' (e c) ?_)
      have h3 : ‖c.vec‖ = ‖(e c).vec‖ := by rcases he c with h | h <;> rw [h]; rw [norm_neg]
      rw [← h3]; exact hc)
  obtain ⟨e, he, -⟩ := exists_cyl_equiv (equiv_rep 𝔐 (y := y n) rfl)
  have hen : ∀ c, ‖(e c).vec‖ = ‖c.vec‖ := fun c => by
    rcases he c with h | h <;> rw [h]; rw [norm_neg]
  refine (not_imp.1 (hyP n)).2 ⟨fun c => j (e c), fun c hc c' hc' h => e.injective
    (hj ((hen c).trans_le hc) ((hen c').trans_le hc') h), fun c hc => ?_⟩
  exact near_pm (hjn (e c) ((hen c).trans_le hc)) (he c) (Or.inl rfl)

/-- the counts of an ordinary stratum are finite on the support of an ergodic affine measure -/
lemma cylCount_lt_top (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) {z : unitAreaLocus A} (hz : z ∈ μ.support)
    (L : ℝ) : cylCount (𝔐.α (z : X)) L < ⊤ := by
  have hm : Nonempty (Fin m) := ⟨⟨0, hS.admissible.2.1⟩⟩
  obtain ⟨C, hC, hb⟩ := NRW20.saddle_count_bound hg hκ 𝔐 L (5 / 4) (by norm_num)
  have hsys := Sat10Top.sys_pos_of_mem_support hg hκ 𝔐 hμ herg hz
  have h1 : 𝔐.sysInv (5 / 4) z ≠ ⊤ := by
    unfold SurfaceModel.sysInv
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [ENNReal.inv_ne_top]
    exact (ENNReal.ofReal_pos.2 hsys).ne'
  have h3 := ne_top_of_le_ne_top (ENNReal.mul_ne_top hC h1) (hb z)
  have h4 : (saddleHol (𝔐.α (z : X)) ∩ closedBall 0 L).encard ≠ ⊤ := fun h => h3 (by rw [h]; rfl)
  refine (cylCount_le (α := 𝔐.α (z : X)) 𝔐.spec.1 L).trans_lt ?_
  exact lt_top_iff_ne_top.2 (WithTop.mul_ne_top h4 (ENat.natCast_ne_top _))

end Down

section Setting

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  {𝔐 : SurfaceModel g κ A} {𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A'}
  {x' : unitAreaLocus A'} {x : unitAreaLocus A} {q : OrbCl x' → 𝔐.Stratum}
  {μ' : Measure (unitAreaLocus A')}

open Classical in
/-- (D) the quotient map, extended by a constant -/
noncomputable def Qx (q : OrbCl x' → 𝔐.Stratum) (z : unitAreaLocus A') : 𝔐.Stratum :=
  if h : z ∈ closure (MulAction.orbit SL(2, ℝ) x') then q ⟨z, h⟩ else q (base x')

lemma Qx_of_mem {z : unitAreaLocus A'} (h : z ∈ closure (MulAction.orbit SL(2, ℝ) x')) :
    Qx q z = q ⟨z, h⟩ := by simp only [Qx, h, ↓reduceDIte]

lemma tendsto_Qx (hq : IsQuotMap 𝔐 𝔐' x' x q) {z : unitAreaLocus A'}
    (hz : z ∈ closure (MulAction.orbit SL(2, ℝ) x')) :
    Tendsto (Qx q) (𝓝[closure (MulAction.orbit SL(2, ℝ) x')] z) (𝓝 (Qx q z)) := by
  rw [Qx_of_mem hz]
  have h1 := hq.continuous.tendsto ⟨z, hz⟩
  rw [← map_nhds_subtypeVal ⟨z, hz⟩] at *
  refine tendsto_map'_iff.2 (h1.congr fun y => ?_)
  exact (Qx_of_mem y.2).symm

/-- **Theorem 1.3 for surfaces with at least two marked points** (tex 294–303, 5300–5321,
5504–5515),
from the quotient map of Section 13 (`hq`, `hprop`: Lemmas 13.1, 13.2 (ii)), Theorem 1.1 at the
triple cover (`hlim`) and the linearity of periods in period coordinates upstairs (`hper`). -/
theorem theorem_1_3_marked (hg : 1 ≤ g) (hm : 2 ≤ m) (hop : IsOpenMap 𝔐.proj)
    (hper : PeriodsLinear 𝔐') (hq : IsQuotMap 𝔐 𝔐' x' x q) (hprop : IsProperMap q)
    (hμ : IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ')
    (hlim : Tendsto (fun t : ℝ => circleProb t x') atTop
      (𝓝 (⟨μ', hμ.affine.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus A')))) :
    CylAsymptotics (muX q μ') (cylN 𝔐) (𝔐.proj x) := by
  have hm0 : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hg' : 2 ≤ upGenus g m := by have := three_le_upGenus hg hm; omega
  have hκ' : ∀ i, 1 ≤ upOrder κ i := one_le_upOrder κ
  set M := closure (MulAction.orbit SL(2, ℝ) x') with hM
  have hx'M : x' ∈ M := subset_closure (MulAction.mem_orbit_self _)
  have hsmM : ∀ (g' : SL(2, ℝ)) z, z ∈ M → g' • z ∈ M := fun g' z hz => smul_mem_orbCl g' hz
  -- the surface below
  have hbelow : ∀ z ∈ M, ∃ y, Covers 𝔐 𝔐' z y ∧ Qx q z = 𝔐.proj y := fun z hz => by
    obtain ⟨y, hy, hqy⟩ := hq.quot ⟨z, hz⟩
    exact ⟨y, hy, (Qx_of_mem hz).trans hqy⟩
  have hQs : ∀ z ∈ M, ∀ g' : SL(2, ℝ), Qx q (g' • z) = g' • Qx q z := fun z hz g' => by
    rw [Qx_of_mem hz, Qx_of_mem (hsmM g' z hz)]
    exact hq.equivariant g' ⟨z, hz⟩
  have hne : ∀ z ∈ M, Nonempty (CylS 𝔐 (Qx q z)) := fun z hz => by
    obtain ⟨y, ⟨pr, τ, hc⟩, hqy⟩ := hbelow z hz
    obtain ⟨c'⟩ := nonempty_cylinder 𝔐' hg' hκ' z
    obtain ⟨c⟩ := nonempty_down hc c'
    obtain ⟨e, -⟩ := exists_cyl_equiv
      (TranslationStructure.IsMarkedDiffeoEquiv.symm (equiv_rep 𝔐 hqy.symm))
    exact ⟨e c⟩
  have hcount : ∀ z ∈ M, ∀ L, cylN 𝔐 (Qx q z) L ≤ cylCount (𝔐'.α (z : X')) (√3 * L) :=
      fun z hz L => by
    obtain ⟨y, ⟨pr, τ, hc⟩, hqy⟩ := hbelow z hz
    rw [hqy, cylN_proj]
    exact cylCount_le_up hc L
  -- heights below, from heights above
  have htall : ∀ z ∈ M, ∀ B r, 0 < r → (∀ 𝓛, IsNatural (𝔐'.α (z : X')) 𝓛 →
      ∀ c : Cylinder (𝔐'.α (z : X')), ‖c.vec‖ ≤ √3 * B → Tall 𝓛 c r) → TallS 𝔐 B r (Qx q z) := by
    intro z hz B r hr h 𝓛 h𝓛 c hcB
    obtain ⟨y, ⟨pr, τ, hc⟩, hqy⟩ := hbelow z hz
    obtain ⟨𝓛', h𝓛'⟩ := exists_natural (𝔐'.α (z : X'))
    obtain ⟨𝓛₁, h𝓛₁⟩ := exists_natural (𝔐.α (y : X))
    obtain ⟨e, he, heT⟩ := exists_cyl_equiv (equiv_rep 𝔐 hqy.symm)
    obtain ⟨c', hA, hc'n⟩ := exists_above hc (e c)
    have h3 : ‖(e c).vec‖ = ‖c.vec‖ := by rcases he c with h | h <;> rw [h]; rw [norm_neg]
    refine heT h𝓛₁ h𝓛 c hr (hA.tall hc h𝓛' h𝓛₁ hr (h 𝓛' h𝓛' c' (hc'n.trans ?_)))
    rw [h3]
    exact mul_le_mul_of_nonneg_left hcB (Real.sqrt_nonneg _)
  -- the hypotheses of Proposition 14.1
  have hpersS := persistAt_stratum 𝔐 hop (M := range q) (fun z hz => by
    obtain ⟨v, rfl⟩ := hz
    have := hne v.1 v.2
    rwa [Qx_of_mem v.2] at this)
  have hQr : ∀ z ∈ M, Qx q z ∈ range q := fun z hz => ⟨⟨z, hz⟩, (Qx_of_mem hz).symm⟩
  have hpers : ∀ z ∈ M, PersistAt M
      (fun z : unitAreaLocus A' => Cylinder.vec (α := 𝔐.α (rep 𝔐 (Qx q z) : X))) z := by
    intro z hz F ε hε
    exact (tendsto_nhdsWithin_iff.2 ⟨tendsto_Qx hq hz,
      eventually_nhdsWithin_of_forall hQr⟩).eventually (hpersS (Qx q z) F ε hε)
  have hae : μ' Mᶜ = 0 := compl_null hμ.support
  have hupp : ∀ᵐ z ∂μ', UpperAt M
      (fun z : unitAreaLocus A' => Cylinder.vec (α := 𝔐.α (rep 𝔐 (Qx q z) : X))) z := by
    filter_upwards [ae_tall 𝔐' hper μ' hμ.affine, measure_eq_zero_iff_ae_notMem.1 hae] with z h1 h2
    rw [notMem_compl_iff] at h2
    rw [hμ.support] at h1
    intro B ε hε
    obtain ⟨r, hr, hT⟩ := h1 h2 (√3 * B)
    filter_upwards [hT, self_mem_nhdsWithin,
      (tendsto_Qx hq h2).eventually (upper_stratum 𝔐 hop (hne z h2) (B := B) hr hε)] with y k1 k2 k3
    exact k3 (htall y k2 B r hr k1)
  obtain ⟨h1, h2, h3, h4, h5⟩ := prop141 hg' hκ' 𝔐' x' μ' hμ.affine hμ.support hμ.ergodic hlim
    (fun z => CylS 𝔐 (Qx q z)) (fun z => Cylinder.vec) (fun z i => i.vec_ne)
    (fun z hz g' => by
      show ∃ e : CylS 𝔐 (Qx q (g' • z)) ≃ CylS 𝔐 (Qx q z), ∀ i : CylS 𝔐 (Qx q (g' • z)),
        i.vec = matAct g' (e i).vec ∨ i.vec = -matAct g' (e i).vec
      rw [hQs z hz g']; exact smul_cylS 𝔐 _ g') hpers hupp
    (fun L => ⟨√3 * L, ((m * (∑ i, upOrder κ i + 1) : ℕ) : ℝ≥0∞), ENNReal.natCast_ne_top _,
      fun z hz => by
        have h := (hcount z hz L).trans (cylCount_le (α := 𝔐'.α (z : X')) 𝔐'.spec.1 (√3 * L))
        have h' := ENat.toENNReal_le.2 h
        rw [ENat.toENNReal_mul, mul_comm] at h'
        exact h'⟩) hne
  -- the counting function is measurable for `μ_X`
  have hcl : IsClosed (range q) := hprop.isClosedMap.isClosed_range
  have hprob := isProbabilityMeasure_muX hq hμ
  have hXn : ∀ᵐ w ∂(muX q μ'), w ∈ range q := by
    rw [muX, MarkedPoints.muX]
    exact (ae_map_iff hq.continuous.measurable.aemeasurable hcl.measurableSet).2
      (Eventually.of_forall fun v => mem_range_self v)
  have hmeasX : ∀ L, AEMeasurable (fun w => (cylN 𝔐 w L : ℝ≥0∞)) (muX q μ') := by
    intro L
    have hm1 := measurable_xiOn (M := range q)
      (fun w : 𝔐.Stratum => Cylinder.vec (α := 𝔐.α (rep 𝔐 w : X))) hcl (fun w _ => hpersS w)
      (by
        rintro w ⟨v, rfl⟩ L
        rw [← encard_lt_top_iff]
        have h6 := (hcount v.1 v.2 L).trans_lt (cylCount_lt_top 𝔐' hg' hκ' hμ.affine hμ.ergodic
          (by rw [hμ.support]; exact v.2) _)
        rwa [Qx_of_mem v.2] at h6) (closedBall 0 L) isClosed_closedBall.measurableSet
    refine ⟨_, hm1, ?_⟩
    filter_upwards [hXn] with w hw
    rw [xiOn, ite_eq_left hw, xiM_closedBall]; rfl
  have hint : ∀ L, ∫⁻ z, (cylN 𝔐 (Qx q z) L : ℝ≥0∞) ∂μ' = ∫⁻ w,
      (cylN 𝔐 w L : ℝ≥0∞) ∂(muX q μ') := by
    intro L
    have e1 : ∫⁻ w, (cylN 𝔐 w L : ℝ≥0∞) ∂(muX q μ') =
        ∫⁻ v, (cylN 𝔐 (q v) L : ℝ≥0∞) ∂(onOrbCl x' μ') :=
      lintegral_map' (hmeasX L) hq.continuous.measurable.aemeasurable
    rw [e1]
    conv_lhs => rw [← onOrbCl_map hae]
    rw [(MeasurableEmbedding.subtypeVal isClosed_closure.measurableSet).lintegral_map]
    exact lintegral_congr fun v => by rw [Qx_of_mem v.2]
  have hc : ccyl μ' (fun z L => {i : CylS 𝔐 (Qx q z) | ‖i.vec‖ ≤ L}.encard) =
      ccyl (muX q μ') (cylN 𝔐) := by
    rw [ccyl, ccyl, ← hint 1]; rfl
  have hbase : Qx q x' = 𝔐.proj x := (Qx_of_mem hx'M).trans hq.base
  rw [hc] at h1 h2 h3 h5
  refine ⟨h1, h2, fun L hL => ?_, fun L => ?_, ?_⟩
  · rw [← hint L]; exact h3 L hL
  · rw [← hbase]; exact h4 L
  · rw [← hbase]; exact h5

end Setting

end Sat18Cnt
end RationalBilliards
