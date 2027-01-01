/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Main

/-!
# Section 14: from circle limits to cylinders and billiards, the numbered statements

Paper v14, tex 5276–5615.  One theorem for each numbered statement of Section 14, with the number of
the paper in its name and no hypothesis besides those of the paper.  The proofs are in the files
`Sec14_Billiards/Squeeze.lean`, `Sec14_Billiards/Tori.lean`, `Sec14_Billiards/*.lean`,
`Sec01_Theorems/*.lean`.

How the objects are read: `X = Z` is a `MarkedSurface`, `P` a point of a finite level cover of its
stratum with `P.IsPt Z` (it exists, `Sat19.strataFacts`), `P.𝔐.Stratum` is the stratum.  `Z.N L` is
`N_X(L)` and `cylN P.𝔐 Y L` is `N_Y(L)` for a point `Y` of the stratum.

| paper | theorem |
|---|---|
| `ξ_X` (tex 5289–5292), (14.1) | `xi`, `display_14_1` |
| Proposition 14.1, situation (a), (b) | `proposition_14_1_a`, `proposition_14_1_b` |
| the same for every `X`, with Theorem 1.1 inserted | `mean_xi` |
| Lemma 14.2 | `lemma_14_2` |
| Proposition 14.3, (14.2) | `proposition_14_3` |
| Example 14.4 | `example_14_4` |

Theorems 1.3 and 1.4, which are proved in this section, are `Main.theorem_1_3` and
`Main.theorem_1_4`.  No `sorry`.  The cited theorems used in Proposition 14.1 are [NRW20, Theorems
2.2 and 2.3] and [Vo03, Theorem 1.3], as in the paper; Lemma 14.2 and Proposition 14.3 use none.
-/

open MeasureTheory Set Filter Topology Dynamics Metric
open scoped MatrixGroups ENNReal BoundedContinuousFunction Real

namespace RationalBilliards
namespace Paper

open Moduli Sec13 Sat13 Sat18Cnt Sat19

/-! ### The measure `ξ_X` -/

/-- (D) **`ξ_X = ½ ∑_C (δ_{v_C} + δ_{-v_C})`** (tex 5284–5294): the sum is over the cylinders `C` of
`X`, `v_C` is a primitive core vector; "different cylinders with the same vector are counted
separately" -/
noncomputable def xi (Z : MarkedSurface) : Measure ℂ := xiM (Cylinder.vec (α := Z.β))

/-- (D) `ξ_Y` for a point `Y` of the stratum -/
noncomputable def xiAt {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ) (Y : P.𝔐.Stratum) :
    Measure ℂ := xiM (Cylinder.vec (α := P.𝔐.α (rep P.𝔐 Y : P.X)))

/-- **(14.1)** (tex 5295–5298): `ξ_X(B̄(0, L)) = N_X(L)`; the second clause is the same for a point
of the stratum -/
theorem display_14_1 (L : ℝ) : (∀ Z : MarkedSurface, xi Z (closedBall 0 L) = Z.N L) ∧
    ∀ {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ) (Y : P.𝔐.Stratum),
      xiAt P Y (closedBall 0 L) = cylN P.𝔐 Y L :=
  ⟨fun _ => xiM_closedBall _ L, fun _ _ => xiM_closedBall _ L⟩

section Points

variable {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ)

/-- an ergodic action preserves the measure -/
lemma preserving_of_ergodic {P : StratumPt g κ} {ν : Measure P.𝔐.Stratum}
    (h : ErgodicSMul SL(2, ℝ) P.𝔐.Stratum ν) (k : SL(2, ℝ)) : MeasurePreserving (k • ·) ν ν :=
  ⟨P.𝔐.measurable_const_smul_stratum k, Measure.ext fun s hs => by
    rw [Measure.map_apply (P.𝔐.measurable_const_smul_stratum k) hs]
    exact h.measure_preimage_smul k hs⟩

/-- a point of the orbit closure has a cylinder, and finitely many of bounded circumference (tex
5330–5342, 5437–5440) -/
def Good (z : P.𝔐.Stratum) : Prop := Nonempty (CylS P.𝔐 z) ∧ ∀ L, cylN P.𝔐 z L < ⊤

lemma good_a (ho : IsOrdinary g κ) {μ : Measure (unitAreaLocus P.A)}
    (hμ : IsOrbitMeasure g κ P.x μ) {z : P.𝔐.Stratum}
    (hz : z ∈ closure (MulAction.orbit SL(2, ℝ) P.pt)) : Good P z := by
  have hD := P.cover.toCoverGeom.deckQuotient
  have hcl : IsClosed (P.𝔐.proj '' μ.support) :=
    hD.isClosedMap _ (Measure.isClosed_support (μ := μ))
  have h1 : closure (MulAction.orbit SL(2, ℝ) P.pt) ⊆ P.𝔐.proj '' μ.support := by
    refine closure_minimal ?_ hcl
    rintro _ ⟨h, rfl⟩
    exact ⟨h • P.x, by rw [hμ.support]; exact subset_closure ⟨h, rfl⟩, P.𝔐.proj_smul h P.x⟩
  obtain ⟨y, hy, rfl⟩ := h1 hz
  exact ⟨nonempty_cylinder P.𝔐 ho.1 ho.2 _, fun L => by
    rw [cylN_proj]; exact cylCount_lt_top P.𝔐 ho.1 ho.2 hμ.affine hμ.ergodic hy L⟩

lemma good_b (hm : 2 ≤ m) {P' : StratumPt (upGenus g m) (upOrder κ)}
    {q : OrbCl P'.x → P.𝔐.Stratum} (hq : IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q)
    {μ' : Measure (unitAreaLocus P'.A)}
    (hμ' : IsOrbitMeasure (upGenus g m) (upOrder κ) P'.x μ') {z : P.𝔐.Stratum}
    (hz : z ∈ closure (MulAction.orbit SL(2, ℝ) P.pt)) : Good P z := by
  have ho := isOrdinary_up P.admissible.1 hm (κ := κ)
  have hm0 : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have h1 : z ∈ range q := by
    rw [lemma132_iii hq (isProperMap_quot' P.cover.toCoverGeom hq)]; exact hz
  obtain ⟨y', rfl⟩ := h1
  obtain ⟨y, ⟨pr, τ, hc⟩, hqy⟩ := hq.quot y'
  constructor
  · obtain ⟨c'⟩ := nonempty_cylinder P'.𝔐 ho.1 ho.2 y'.1
    obtain ⟨c⟩ := nonempty_down hc c'
    obtain ⟨e, -⟩ := exists_cyl_equiv
      (TranslationStructure.IsMarkedDiffeoEquiv.symm (equiv_rep P.𝔐 hqy.symm))
    exact ⟨e c⟩
  · intro L
    rw [hqy, cylN_proj]
    exact (cylCount_le_up hc L).trans_lt (cylCount_lt_top P'.𝔐 ho.1 ho.2 hμ'.affine hμ'.ergodic
      (by rw [hμ'.support]; exact y'.2) _)

variable {P} {ν : Measure P.𝔐.Stratum}

/-- the mean of `ξ` from the mean of the counts -/
lemma mean_of_asymptotics [IsProbabilityMeasure ν]
    (hinv : ∀ h : SL(2, ℝ), MeasurePreserving (h • ·) ν ν)
    (hsupp : ν.support = closure (MulAction.orbit SL(2, ℝ) P.pt))
    (hg : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) P.pt), Good P z)
    (hA : CylAsymptotics ν (cylN P.𝔐) P.pt) (E : Set ℂ) (hE : MeasurableSet E) :
    ∫⁻ Y, xiAt P Y E ∂ν = ccyl ν (cylN P.𝔐) * volume E := by
  set M := closure (MulAction.orbit SL(2, ℝ) P.pt) with hM
  have hsm : ∀ (h : SL(2, ℝ)) z, z ∈ M → h • z ∈ M := fun h z hz =>
    map_mem_closure (P.𝔐.continuous_const_smul_stratum h) hz (by
      rintro _ ⟨k, rfl⟩; exact ⟨h * k, mul_smul h k _⟩)
  have hMinv : ∀ (h : SL(2, ℝ)) z, h • z ∈ M ↔ z ∈ M := fun h z =>
    ⟨fun hz => by have := hsm h⁻¹ _ hz; rwa [inv_smul_smul] at this, hsm h z⟩
  have : SecondCountableTopology P.𝔐.Stratum :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      (⟨P.𝔐.isQuotientMap_proj.surjective, P.𝔐.continuous_proj, fun s hs =>
        P.cover.toCoverGeom.deckQuotient.isOpen_image hs⟩ : IsOpenQuotientMap P.𝔐.proj)
  have hMc : ν Mᶜ = 0 := by rw [← hsupp]; exact Measure.measure_compl_support
  have hae : ∀ E, ∫⁻ Y, xiAt P Y E ∂ν =
      ∫⁻ Y, xiOn M (fun z : P.𝔐.Stratum => Cylinder.vec (α := P.𝔐.α (rep P.𝔐 z : P.X))) Y E ∂ν :=
    fun E => lintegral_congr_ae (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hMc] with Y hY
      rw [xiOn, ite_eq_left (notMem_compl_iff.1 hY)]; rfl)
  have hmeas := measurable_xiOn
    (fun z : P.𝔐.Stratum => Cylinder.vec (α := P.𝔐.α (rep P.𝔐 z : P.X))) isClosed_closure
    (fun z _ => persistAt_stratum P.𝔐 (fun s hs => P.cover.toCoverGeom.deckQuotient.isOpen_image hs)
      (fun w hw => (hg w hw).1) z)
    (fun z hz L => encard_lt_top_iff.1 ((hg z hz).2 L))
  have hball : ∀ L : ℝ, 0 < L → ∫⁻ Y, xiAt P Y (closedBall 0 L) ∂ν =
      ENNReal.ofReal (π * L ^ 2) * ccyl ν (cylN P.𝔐) := fun L hL => by
    rw [← hA.mean L hL]; exact lintegral_congr fun Y => (display_14_1 L).2 P Y
  have hW : ∫⁻ Y, xiOn M (fun z : P.𝔐.Stratum =>
      Cylinder.vec (α := P.𝔐.α (rep P.𝔐 z : P.X))) Y Squeeze.window ∂ν ≠ ⊤ := by
    rw [← hae]
    refine ne_top_of_le_ne_top (b := ∫⁻ Y, xiAt P Y (closedBall 0 2) ∂ν) ?_
      (lintegral_mono fun Y => measure_mono fun u hu => ?_)
    · rw [hball 2 two_pos]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.lt_top.ne
    · rw [mem_closedBall_zero_iff]; exact norm_le_two_of_mem_window hu
  have key := lintegral_xiM_eq ν hinv hMinv _ (fun z i => i.vec_ne)
    (fun z _ h => smul_cylS P.𝔐 z h) hmeas hW
  have h1 := key (closedBall 0 1) isClosed_closedBall.measurableSet
  rw [← hae, hball 1 one_pos, Complex.volume_closedBall] at h1
  have h2 : ccyl ν (cylN P.𝔐) = ∫⁻ Y, xiOn M (fun z : P.𝔐.Stratum =>
      Cylinder.vec (α := P.𝔐.α (rep P.𝔐 z : P.X))) Y Squeeze.window ∂ν := by
    have hπ : ENNReal.ofReal π ≠ 0 := (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
    have e : ENNReal.ofReal (π * 1 ^ 2) = ENNReal.ofReal 1 ^ 2 * NNReal.pi := by
      rw [one_pow, mul_one, ENNReal.ofReal_one, one_pow, one_mul]
      exact ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le
    rw [← e, mul_comm] at h1
    simp only [one_pow, mul_one] at h1
    exact (ENNReal.mul_left_inj hπ ENNReal.ofReal_ne_top).1 h1
  rw [hae, key E hE, h2]

end Points

section Statements

variable {Z : MarkedSurface} {g : ℕ} {P : StratumPt g Z.κ}

/-- `ξ_X` is `ξ` at the point of the stratum -/
theorem xiAt_pt (hP : P.IsPt Z) : xiAt P P.pt = xi Z := by
  have hv : ∀ {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
      [ChartedSpace ℂ T] [IsManifold (modelWithCornersSelf ℝ ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T]
      {n : ℕ} {q : Fin n → T} {k : Fin n → ℕ} (α : TranslationStructure T q k) (C : Sat18.Cyl α),
      (cylEquiv α C).vec = Sat18.cvec C ∨ (cylEquiv α C).vec = -Sat18.cvec C := by
    intro T _ _ _ _ _ _ n q k α C
    obtain ⟨q, rfl⟩ := Sat18.cyl_surjective C
    have h1 : (cylEquiv α (Sat18.cyl q)).vec = q.c ∨ (cylEquiv α (Sat18.cyl q)).vec = -q.c :=
      mkCyl_vec q.ne (mem_core_of q)
    rcases h1 with h1 | h1 <;> rcases Sat18.cvec_cyl q with h2 | h2 <;> rw [h1, h2] <;> simp
  have hc : ∀ {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
      [ChartedSpace ℂ T] [IsManifold (modelWithCornersSelf ℝ ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T]
      {n : ℕ} {q : Fin n → T} {k : Fin n → ℕ} (α : TranslationStructure T q k),
      xiM (Cylinder.vec (α := α)) = xiM (Sat18.cvec (α := α)) := by
    intro T _ _ _ _ _ _ n q k α
    exact (xiM_congr _ _ (cylEquiv α) fun C => by
      rcases hv α C with h | h <;> rw [h] <;> simp).symm
  obtain ⟨Φ, h⟩ := exists_geoEquiv hP
  obtain ⟨e, he, -⟩ := exists_cyl_equiv (equiv_rep P.𝔐 (y := P.x) rfl)
  have h1 : xiAt P P.pt = xiM (Cylinder.vec (α := P.𝔐.α (P.x : P.X))) := xiM_congr _ _ e he
  rw [h1, xi, hc, hc]
  exact xiM_congr _ _ h.cylEquiv fun C => by
    rcases h.cvec_cylEquiv C with h2 | h2 <;> rw [h2] <;> simp

/-- a circle limit for bounded continuous functions is weak convergence of the distributions -/
lemma weak_of_circleLimit {g m : ℕ} {κ : Fin m → ℕ} {P : StratumPt g κ}
    {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ P.x μ)
    (h : CircleLimit g κ P.x μ) : Tendsto (fun t : ℝ => circleProb t P.x) atTop
      (𝓝 (⟨μ, hμ.affine.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus P.A))) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ =>
    (h φ).congr fun t => ?_
  exact (integral_circleMeasure φ t P.x).symm

/-- the conclusion of Proposition 14.1 from its parts -/
lemma conclusion (hP : P.IsPt Z) {ν : Measure P.𝔐.Stratum}
    (hA : CylAsymptotics ν (cylN P.𝔐) P.pt)
    (hE : ∀ E, MeasurableSet E → ∫⁻ Y, xiAt P Y E ∂ν = ccyl ν (cylN P.𝔐) * volume E) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c = ccyl ν (cylN P.𝔐) ∧
      (∀ E, MeasurableSet E → ∫⁻ Y, xiAt P Y E ∂ν = ENNReal.ofReal c * volume E) ∧
      (∀ L, Z.N L < ⊤) ∧
      Tendsto (fun L : ℝ => ((Z.N L).toNat : ℝ) / L ^ 2) atTop (𝓝 (π * c)) := by
  have h1 := ENNReal.ofReal_toReal hA.lt_top.ne
  refine ⟨(ccyl ν (cylN P.𝔐)).toReal, ENNReal.toReal_pos hA.pos.ne' hA.lt_top.ne, h1,
    fun E h => by rw [h1, hE E h], fun L => by rw [← hP.count L]; exact hA.finite L, ?_⟩
  exact hA.asymptotic.congr fun L => by rw [hP.count L]

/-- **Proposition 14.1 (counting from circle limits), situation (a)** (tex 5300–5328): "Every
obstacle of `X` is a zero and `X` has genus at least two".  `μ` is the affine measure `m` of the
orbit closure of `X`, and `ν = ϖ_* m` its image in the stratum, which is `μ_X`.  "Suppose that the
conclusion of Theorem 1.1 holds for" `X` (`hlim`).  Then the mean measure is
`∫ ξ_Y dν(Y) = c dv`, `dv` the area, with a constant `0 < c < ∞`, and `N_X(L) ~ π c L²`; and
`c = c_cyl(μ_X)`.

Difference: `hlim` is the convergence of the circles for the bounded continuous functions on the
orbit closure **in the level cover**.  The paper asks for it on the intrinsic orbit closure, the
source of the immersion in the stratum; with that hypothesis the proposition is
`proposition_14_1_a_M` (`Statements/Sec14_Proposition141_OnM.lean`).  Both hypotheses are proved for
every such `X`: this one is `StratumPt.circleLimit`, that of the paper is `Sat22M.theorem_1_1_M`. -/
theorem proposition_14_1_a (hP : P.IsPt Z) (ho : IsOrdinary g Z.κ)
    {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g Z.κ P.x μ)
    (hlim : CircleLimit g Z.κ P.x μ) :
    IsMuX P (μ.map P.𝔐.proj) ∧
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c = ccyl (μ.map P.𝔐.proj) (cylN P.𝔐) ∧
      (∀ E, MeasurableSet E →
        ∫⁻ Y, xiAt P Y E ∂(μ.map P.𝔐.proj) = ENNReal.ofReal c * volume E) ∧
      (∀ L, Z.N L < ⊤) ∧
      Tendsto (fun L : ℝ => ((Z.N L).toNat : ℝ) / L ^ 2) atTop (𝓝 (π * c)) := by
  have hν : IsMuX P (μ.map P.𝔐.proj) := Or.inl ⟨ho, μ, hμ, rfl⟩
  have i1 := hν.isProbabilityMeasure
  have i2 := hμ.ergodic
  have i3 : ErgodicSMul SL(2, ℝ) P.𝔐.Stratum (μ.map P.𝔐.proj) :=
    ergodicSMul_map P.𝔐.measurable_proj P.𝔐.proj_smul P.𝔐.measurable_const_smul_stratum
  have hA := theorem_1_3_zeros_stratum P.𝔐 ho.1 ho.2 P.cover.toCoverGeom P.x μ hμ.affine
    hμ.ergodic hμ.support (weak_of_circleLimit hμ hlim)
  exact ⟨hν, conclusion hP hA (mean_of_asymptotics (preserving_of_ergodic i3) (IsMuX.support_map hμ)
    (fun z hz => good_a P ho hμ hz) hA)⟩

/-- **Proposition 14.1, situation (b)** (tex 5300–5328): "`X` has at least two obstacles".
`X̃ = P'` is a triple cover of `X` as in Section 13.1, `μ'` the affine measure `m = μ̃` of its orbit
closure, `ϖ = q` the quotient map of Lemma 13.1, and `ν = q_* μ̃` is `μ_X`.  "Suppose that the
conclusion of Theorem 1.1 holds for" `X̃` (`hlim`).  The conclusion is that of situation (a).  As
there, `hlim` is the convergence in the level cover; on the source of the immersion the proposition
is `proposition_14_1_b_M`. -/
theorem proposition_14_1_b (hP : P.IsPt Z) (hm : 2 ≤ Z.m)
    {P' : StratumPt (upGenus g Z.m) (upOrder Z.κ)} {q : OrbCl P'.x → P.𝔐.Stratum}
    (hq : IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q) {μ' : Measure (unitAreaLocus P'.A)}
    (hμ' : IsOrbitMeasure (upGenus g Z.m) (upOrder Z.κ) P'.x μ')
    (hlim : CircleLimit (upGenus g Z.m) (upOrder Z.κ) P'.x μ') :
    IsMuX P (muX q μ') ∧
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c = ccyl (muX q μ') (cylN P.𝔐) ∧
      (∀ E, MeasurableSet E →
        ∫⁻ Y, xiAt P Y E ∂(muX q μ') = ENNReal.ofReal c * volume E) ∧
      (∀ L, Z.N L < ⊤) ∧
      Tendsto (fun L : ℝ => ((Z.N L).toNat : ℝ) / L ^ 2) atTop (𝓝 (π * c)) := by
  have hν : IsMuX P (muX q μ') := Or.inr (Or.inr ⟨hm, P', q, μ', hq, hμ', rfl⟩)
  have i1 := isProbabilityMeasure_muX hq hμ'
  obtain ⟨i3, hs⟩ := prop134_i hq (isProperMap_quot' P.cover.toCoverGeom hq) hμ'
  have hA := theorem_1_3_marked P.admissible.1 hm
    (fun s hs => P.cover.toCoverGeom.deckQuotient.isOpen_image hs) (periodsLinear P'.𝔐) hq
    (isProperMap_quot' P.cover.toCoverGeom hq) hμ' (weak_of_circleLimit hμ' hlim)
  exact ⟨hν, conclusion hP hA (mean_of_asymptotics (preserving_of_ergodic i3) hs
    (fun z hz => good_b P hm hq hμ' hz) hA)⟩

/-- **The mean measure for every marked surface** (tex 5323–5328, 5504–5515): for `μ_X = ν`,
`∫ ξ_Y dμ_X(Y) = c_cyl(μ_X) dv`.  This is Proposition 14.1 with Theorem 1.1 inserted, and Lemma 14.2
for the tori with one marked point.  With `E = B̄(0, L)` and (14.1) it is the formula (1.2),
`∫ N_Y(L) dμ_X(Y) = π c_cyl(μ_X) L²`. -/
theorem mean_xi {g m : ℕ} {κ : Fin m → ℕ} {P : StratumPt g κ} {ν : Measure P.𝔐.Stratum}
    (hν : IsMuX P ν) (E : Set ℂ) (hE : MeasurableSet E) :
    ∫⁻ Y, xiAt P Y E ∂ν = ccyl ν (cylN P.𝔐) * volume E := by
  have i1 := hν.isProbabilityMeasure
  obtain ⟨i3, hs⟩ := hν.ergodic
  refine mean_of_asymptotics (preserving_of_ergodic i3) hs (fun z hz => ?_) hν.theorem_1_3 E hE
  rcases hν with ⟨ho, μ, hμ, rfl⟩ | ⟨⟨hm1, h0⟩, -, -⟩ | ⟨hm, P', q, μ', hq, hμ', rfl⟩
  · exact good_a P ho hμ hz
  · subst hm1
    obtain rfl : g = 1 := genus_one P.admissible h0
    obtain ⟨k, T, hT⟩ := exists_torus P.𝔐 h0 z
    refine ⟨?_, fun L => (hT.toNat_cylCount L).1⟩
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := hT.two_mul_cylCount ‖Sat18Cnt.col k 0‖
    have h2 : cylCount (P.𝔐.α (rep P.𝔐 z : P.X)) ‖Sat18Cnt.col k 0‖ = 0 := by
      rw [cylCount, encard_eq_zero]; exact eq_empty_of_isEmpty _
    rw [h2, mul_zero, eq_comm, encard_eq_zero] at h1
    have h3 : Sat18Cnt.col k 0 ∈ planarLatticePrim (Sat18Cnt.col k 0) (Sat18Cnt.col k 1) ∩
        closedBall 0 ‖Sat18Cnt.col k 0‖ :=
      ⟨mem_planarLatticePrim_iff.2 ⟨(1, 0), by simp, by simp [planarLatticeVec]⟩, by simp⟩
    rw [h1] at h3
    exact h3
  · exact good_b P hm hq hμ' hz

end Statements

/-! ### Tori -/

/-- the cylinders of the surface with lengths multiplied by `r` -/
lemma cylCount_scaled {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T]
    [IsManifold (modelWithCornersSelf ℝ ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T] {n : ℕ} {q : Fin n → T}
    {k : Fin n → ℕ} {α β : TranslationStructure T q k} {r : ℝ} (hr : 0 < r)
    (h : ∀ (x : T) (v : TangentSpace (modelWithCornersSelf ℝ ℂ) x),
      β.complexCovector x v = r * α.complexCovector x v) (L : ℝ) :
    cylCount β (r * L) = cylCount α L :=
  (Sat19.cylCount_scaled hr (geoEquiv_scaled hr h) L).symm

/-- a torus of a lattice of covolume one has area one -/
lemma flatArea_torTS (k : SL(2, ℝ)) : flatArea (torTS k) = 1 := by
  set α := torTS k
  have h0 := Sat19.flatArea_pos α
  have h1 := (Sat19.flatArea_lt_top α).ne
  set A := (flatArea α).toReal
  have hA : 0 < A := ENNReal.toReal_pos h0.ne' h1
  have hr : 0 < (√A)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hA)
  obtain ⟨β, hβ, hβA⟩ := exists_scaled α hr
  have h2 : flatArea β = 1 := by
    rw [hβA, ← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_mul (sq_nonneg _), inv_pow,
      Real.sq_sqrt hA.le, inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one]
  obtain ⟨k', T, -, hT⟩ := exists_isTorus β (fun _ => rfl) (q := org 0) (by
    ext y; constructor
    · rintro ⟨i, rfl⟩; rw [Subsingleton.elim i 0]; rfl
    · rintro rfl; exact ⟨0, rfl⟩) h2
  have a1 := Torus.tendsto_cylCount (v₁ := Sat18Cnt.col k 0) (v₂ := Sat18Cnt.col k 1)
    (by rw [planarBasisDet_col, abs_one])
  have a2 := (Torus.tendsto_cylCount (v₁ := Sat18Cnt.col k' 0) (v₂ := Sat18Cnt.col k' 1)
    (by rw [planarBasisDet_col, abs_one])).comp (tendsto_id.const_mul_atTop hr)
  have a3 := a2.mul_const ((√A)⁻¹ ^ 2)
  have h3 := tendsto_nhds_unique a1 (a3.congr' (by
    filter_upwards [eventually_gt_atTop 0] with L hL
    have e := cylCount_scaled hr hβ L
    rw [Function.comp_apply, id_eq, ← (hT.toNat_cylCount _).2, e,
      ((isTorus_torTS k).toNat_cylCount L).2]
    field_simp))
  have h4 : (√A)⁻¹ ^ 2 = 1 := by
    have hπ : 3 / π ≠ 0 := by positivity
    exact (mul_right_eq_self₀.1 h3.symm).resolve_right hπ
  rw [inv_pow, Real.sq_sqrt hA.le, inv_eq_one] at h4
  rw [← ENNReal.ofReal_toReal h1]
  change ENNReal.ofReal A = 1
  rw [h4, ENNReal.ofReal_one]

/-- every lattice of covolume one gives a torus as in Lemma 14.2: a surface of area one with one
marked point, of order zero, that is `ℝ²/Λ` marked at the origin, `Λ` spanned by the columns of
`k` -/
theorem exists_torus_of_lattice (k : SL(2, ℝ)) : ∃ Z : MarkedSurface, Z.m = 1 ∧ (∀ i, Z.κ i = 0) ∧
    ∃ T, IsTorus Z.β (Sat18Cnt.col k 0) (Sat18Cnt.col k 1) T :=
  ⟨⟨Tor, 1, fun _ => 0, org, torTS k, fun _ _ _ => Subsingleton.elim _ _, le_rfl,
    flatArea_torTS k⟩, rfl, fun _ => rfl, _, isTorus_torTS k⟩

/-- the asymptotic, the mean and the constant for a torus with one marked point -/
lemma torus_asymptotics {g m : ℕ} {κ : Fin m → ℕ} {P : StratumPt g κ} {ν : Measure P.𝔐.Stratum}
    (hν : IsMuX P ν) (ht : IsTorusOne κ) : CylAsymptotics ν (cylN P.𝔐) P.pt := by
  rcases hν with ⟨ho, -⟩ | ⟨⟨hm1, h0⟩, hp, h⟩ | ⟨hm, -⟩
  · exact absurd ht (IsMuX.not_torus_of (Or.inl ho) P.admissible.2.1)
  · subst hm1
    obtain rfl : g = 1 := genus_one P.admissible h0
    exact (theorem_1_3_torus_stratum P.𝔐 h0 ν h P.pt).1
  · exact absurd ht (IsMuX.not_torus_of (g := g) (Or.inr hm) P.admissible.2.1)

/-- **Lemma 14.2 (tori with one marked point)** (tex 5465–5475).  `Z = X` is a surface of area one
with one marked point, of order zero.
* It is `ℝ²/Λ`, marked at the origin, for a lattice `Λ` of covolume one (`IsTorus`; conversely every
  such lattice occurs, `exists_torus_of_lattice`).
* For every such description, `Λ = ℤ v₁ + ℤ v₂`: `N_X(L) = ½ #{v ∈ Λ primitive : |v| ≤ L}`, and
  `N_X(L) = π/(2 ζ(2)) L² + O_Λ(L log(2 L))` for `L ≥ 1`.
* "Moreover (1.2) holds for `μ_X`, with `c_cyl(μ_X) = 1/(2 ζ(2)) = 3/π²`". -/
theorem lemma_14_2 (Z : MarkedSurface) (hm : Z.m = 1) (hκ : ∀ i, Z.κ i = 0) :
    (∃ (k : SL(2, ℝ)) (T : ℂ → Z.T₀), IsTorus Z.β (Sat18Cnt.col k 0) (Sat18Cnt.col k 1) T) ∧
    (∀ (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (T : ℂ → Z.T₀), IsTorus Z.β v₁ v₂ T →
      |planarBasisDet v₁ v₂| = 1 →
      (∀ L, 2 * Z.N L = (planarLatticePrim v₁ v₂ ∩ closedBall 0 L).encard) ∧
      ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → |((Z.N L).toNat : ℝ) - π / (2 * (riemannZeta 2).re) * L ^ 2| ≤
        C * (L * Real.log (2 * L))) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), IsMuX P ν →
      (∀ L : ℝ, 0 < L → ∫⁻ y, (cylN P.𝔐 y L : ℝ≥0∞) ∂ν =
        ENNReal.ofReal (π * L ^ 2) * ccyl ν (cylN P.𝔐)) ∧
      ccyl ν (cylN P.𝔐) = ENNReal.ofReal (1 / (2 * (riemannZeta 2).re)) ∧
      1 / (2 * (riemannZeta 2).re) = 3 / π ^ 2 := by
  have hz : (riemannZeta 2).re = π ^ 2 / 6 := by
    rw [riemannZeta_two]
    have : (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hπ := Real.pi_pos
  have h3 : 1 / (2 * (riemannZeta 2).re) = 3 / π ^ 2 := by rw [hz]; field_simp; norm_num
  have h4 : π / (2 * (riemannZeta 2).re) = 3 / π := by rw [hz]; field_simp; norm_num
  refine ⟨?_, fun v₁ v₂ T hT hd => ⟨fun L => hT.two_mul_cylCount L, ?_⟩, fun g P ν hν =>
    ⟨(torus_asymptotics hν ⟨hm, hκ⟩).mean, ?_, h3⟩⟩
  · obtain ⟨k, T, -, hT⟩ := exists_isTorus Z.β hκ (q := Z.q₀ ⟨0, Z.pos⟩) (by
      ext y; constructor
      · rintro ⟨i, rfl⟩
        rw [show i = ⟨0, Z.pos⟩ from Fin.ext (by have := i.2; omega)]; rfl
      · rintro rfl; exact ⟨_, rfl⟩) Z.area
    exact ⟨k, T, hT⟩
  · obtain ⟨C, hC⟩ := Torus.cylCount_sub_le hd
    refine ⟨C, fun L hL => ?_⟩
    rw [h4, MarkedSurface.N, (hT.toNat_cylCount L).2]; exact hC L hL
  · rw [h3]; exact hν.ccyl_torus ⟨hm, hκ⟩

/-! ### Billiards -/

/-- **Proposition 14.3 (unfolding identity)**, (14.2) (tex 5519–5530).  `Q` is any rational
polygonal domain, slits and holes allowed; `|G_Q| = Q.groupOrder` and `A = |G_Q| area(Q)`;
`X_Q = surfQ hQ hr` is "the standard unfolding of `Q`, normalized to area one, with every vertex
image marked".  The numbers `N_Q(R)` and `N_{X_Q}(L)` are finite, and
`N_Q(R) = |G_Q|⁻¹ N_{X_Q}(R/√A) + O_Q(1)`. -/
theorem proposition_14_3 (Q : Table) (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) :
    (∀ R, (Q.billiard.familiesUpTo R).Finite) ∧ (∀ L, (surfQ hQ hr).N L < ⊤) ∧
    ∃ K : ℝ, ∀ R : ℝ, |(Q.N R : ℝ) - (Q.groupOrder : ℝ)⁻¹ *
      ((surfQ hQ hr).N (R / √(Q.groupOrder * Q.area))).toNat| ≤ K := by
  obtain ⟨-, K, hK⟩ := Main.unfolding_identity Q hQ hr
  have h0 : 0 < √(Q.groupOrder * Q.area) := Real.sqrt_pos.2 (unitArea_pos hQ hr)
  refine ⟨(Table.unfolding_identityG hQ hr).1, fun L => ?_, K, fun R => ?_⟩
  · have h := surfQ_count hQ hr (L * √(Q.groupOrder * Q.area))
    rw [mul_div_cancel_right₀ _ h0.ne'] at h
    rw [← h]; exact ENat.natCast_lt_top _
  · rw [inv_mul_eq_div]; exact hK R

/-- **Example 14.4 (a rectangle)** (tex 5602–5614), for the sides `a, b`: `|G_Q| = 4`, `X_Q` is a
torus (genus one) "with its four points of order dividing two as obstacles" (four marked points of
order zero); "`c_cyl(μ_{X_Q}) = 6/π²`, twice the value for a torus with one marked point";
`N_Q(R)` is exactly the number of coprime pairs `(m, n)` of natural numbers with
`(2 a m)² + (2 b n)² ≤ R²` (the pairs `(1, 0)`, `(0, 1)` of the two axes included), and
`N_Q(R) ~ 3/(8 π a b) R²`.  The clause that the counts are finite is added. -/
theorem example_14_4 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let Z := surfQ (Table.rect_isPolygonalDomain a b ha hb) (Table.rect_isRational a b ha hb)
    (Table.rect a b).groupOrder = 4 ∧ Z.m = 4 ∧ (∀ i, Z.κ i = 0) ∧
    (∀ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z → IsMuX P ν →
      g = 1 ∧ ccyl ν (cylN P.𝔐) = ENNReal.ofReal (6 / π ^ 2)) ∧
    (∀ R, ((Table.rect a b).billiard.familiesUpTo R).Finite) ∧ (∀ L, Z.N L < ⊤) ∧
    (∀ R : ℝ, 0 ≤ R → (Table.rect a b).N R = Set.ncard
      {p : ℕ × ℕ | Nat.Coprime p.1 p.2 ∧ (2 * a * p.1) ^ 2 + (2 * b * p.2) ^ 2 ≤ R ^ 2}) ∧
    Tendsto (fun R => ((Table.rect a b).N R : ℝ) / R ^ 2) atTop (𝓝 (3 / (8 * π * a * b))) := by
  intro Z
  obtain ⟨h1, h2, h3, h4, -, h5⟩ := Main.remark_1_5_3 ha hb
  obtain ⟨f1, f2, -⟩ := proposition_14_3 _ (Table.rect_isPolygonalDomain a b ha hb)
    (Table.rect_isRational a b ha hb)
  refine ⟨h1, h2, h3, fun g P ν hP hν => ⟨(h5 g P ν hP hν).1, (h5 g P ν hP hν).2.1⟩, f1, f2,
    fun R hR => ?_, h4⟩
  rw [Rect.N_eq_ncard ha hb]
  congr 1
  ext p
  exact and_congr_right fun _ => Rect.two_len0_le_iff hR _ _

end Paper
end RationalBilliards
