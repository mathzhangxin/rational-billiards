/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.Incidence
import RationalBilliards.Sec05_Flags.PlaneOpNorm
import RationalBilliards.Sec04_Walks.RateConull
import RationalBilliards.Sec04_Walks.DualityOnStratum

/-!
# Section 5 on the stratum: duality, the canonical flag and Lemma 5.7

`‖∧^{d-b} A‖ = ‖∧^b A‖` for a symplectic matrix (`extNormSq_symplectic_dual`), frames of symplectic
complements (`exists_perp_frame`), the transport on `𝒱_a` in Hodge-orthonormal symplectic frames
(`Cover.trA`), and the charts along the segment between two points with one second row, as Lemma
5.7 uses them (`Cover.SecondRowCharts`). Paper: tex 1375–1381.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped Matrix MatrixGroups ENNReal

namespace RationalBilliards

/-! ### Symplectic duality of exterior norms and Jacobians -/

section Duality

open FlatGr

/-- a symplectic matrix (for a form `J` with `Jᵀ J = 1`) is invertible -/
lemma isUnit_det_of_symp {d : ℕ} {J A : Matrix (Fin d) (Fin d) ℝ} (hJ : J.transpose * J = 1)
    (hA : A.transpose * J * A = J) : IsUnit A.det := by
  have hJ0 : J.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hJ
    rw [det_mul, det_transpose, h0, mul_zero, det_one] at h
    exact zero_ne_one h
  have h := congrArg Matrix.det hA
  rw [det_mul, det_mul, det_transpose] at h
  refine isUnit_iff_ne_zero.2 fun h0 => hJ0 ?_
  rw [h0, zero_mul, zero_mul] at h
  exact h.symm

/-- **a frame of the `J`-orthogonal complement** of a nondegenerate `b`-frame, with `d - b`
columns -/
lemma exists_perp_frame {d b : ℕ} (hb : b ≤ d) {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J.transpose * J = 1) {P : Matrix (Fin d) (Fin b) ℝ} (hP : 0 < gramDet P) :
    ∃ Ψ : Matrix (Fin d) (Fin (d - b)) ℝ, 0 < gramDet Ψ ∧ Ψ.transpose * J * P = 0 := by
  have hJP : 0 < gramDet (J * P) := by rw [gramDet_orthogonal_mul hJ]; exact hP
  have hPr := projOf_mem hJP
  have hQ : IsOrthProj (1 - projOf (J * P)) := hPr.1.compl
  have htr : (1 - projOf (J * P)).trace = ((d - b : ℕ) : ℝ) := by
    rw [Matrix.trace_sub, Matrix.trace_one, hPr.2, Fintype.card_fin, Nat.cast_sub hb]
  refine ⟨colFrame (d - b) (1 - projOf (J * P)),
    (gramDet_pos_iff _).2 (colFrame_injective hQ htr), ?_⟩
  obtain ⟨M, hM⟩ := exists_colFrame_eq_mul (d - b) (1 - projOf (J * P))
  have key : (1 - projOf (J * P)) * (J * P) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, projOf_mul_self hJP, sub_self]
  rw [hM, Matrix.transpose_mul, hQ.symm]
  simp only [Matrix.mul_assoc, key, Matrix.mul_zero]

/-- `gramDet_mul_symplectic_perp` (Lemma 9.2's symplectic duality) for any splitting
`m + b = d` of the dimension -/
lemma gramDet_mul_perp_eq {d b m : ℕ} (hm : m + b = d) {J A : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J.transpose * J = 1) (hA : A.transpose * J * A = J)
    {P : Matrix (Fin d) (Fin b) ℝ} {Ψ : Matrix (Fin d) (Fin m) ℝ}
    (hΨP : Ψ.transpose * J * P = 0) (hP : 0 < gramDet P) (hΨ : 0 < gramDet Ψ) :
    gramDet (A * Ψ) * gramDet P = gramDet (A * P) * gramDet Ψ := by
  subst hm
  exact gramDet_mul_symplectic_perp hJ hA hΨP hP hΨ

/-- the symplectic complement has the same logarithmic Jacobian -/
theorem logJac_perp_eq {d b m : ℕ} (hm : m + b = d) {J A : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J.transpose * J = 1) (hA : A.transpose * J * A = J)
    {P : Matrix (Fin d) (Fin b) ℝ} {Ψ : Matrix (Fin d) (Fin m) ℝ}
    (hΨP : Ψ.transpose * J * P = 0) (hP : 0 < gramDet P) (hΨ : 0 < gramDet Ψ) :
    logJac A Ψ = logJac A P := by
  have hdet := isUnit_det_of_symp hJ hA
  have hAP := gramDet_mul_left_pos hdet ((gramDet_pos_iff P).1 hP)
  have hAΨ := gramDet_mul_left_pos hdet ((gramDet_pos_iff Ψ).1 hΨ)
  have hlog := congrArg Real.log (gramDet_mul_perp_eq hm hJ hA hΨP hP hΨ)
  rw [Real.log_mul hAΨ.ne' hP.ne', Real.log_mul hAP.ne' hΨ.ne'] at hlog
  unfold logJac
  linarith

/-- one half of the duality of exterior norms -/
lemma extNormSq_le_dual {d b : ℕ} (hb : b ≤ d) {J A : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J.transpose * J = 1) (hA : A.transpose * J * A = J) :
    extNormSq b A ≤ extNormSq (d - b) A := by
  refine extNormSq_le_of_forall (extNormSq_nonneg A) fun P => ?_
  rcases (gramDet_nonneg P).eq_or_lt with h0 | hP
  · rw [← h0, mul_zero, gramDet_mul_left_eq_zero A h0.symm]
  obtain ⟨Ψ, hΨ, hΨP⟩ := exists_perp_frame hb hJ hP
  have key := gramDet_mul_perp_eq (m := d - b) (by omega) hJ hA hΨP hP hΨ
  have h1 := gramDet_mul_le_extNormSq (l := d - b) A Ψ
  have h2 : gramDet (A * P) * gramDet Ψ ≤ (extNormSq (d - b) A * gramDet P) * gramDet Ψ := by
    rw [← key]
    calc gramDet (A * Ψ) * gramDet P ≤ (extNormSq (d - b) A * gramDet Ψ) * gramDet P :=
          mul_le_mul_of_nonneg_right h1 (gramDet_nonneg P)
      _ = (extNormSq (d - b) A * gramDet P) * gramDet Ψ := by ring
  exact le_of_mul_le_mul_right h2 hΨ

/-- **Symplectic duality of exterior norms**: for `A` symplectic with respect to a form `J` with
`Jᵀ J = 1`, `‖∧^{d-b} A‖ = ‖∧^b A‖` (the singular values of a symplectic matrix are symmetric
about `1`).  Proof: the `J`-orthogonal complement of a `b`-plane is a `(d-b)`-plane with the
same Jacobian (`gramDet_mul_symplectic_perp`, "Symplectic duality between `V_a/P` and `F`"). -/
theorem extNormSq_symplectic_dual {d b : ℕ} (hb : b ≤ d) {J A : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J.transpose * J = 1) (hA : A.transpose * J * A = J) :
    extNormSq (d - b) A = extNormSq b A := by
  refine le_antisymm ?_ (extNormSq_le_dual hb hJ hA)
  have h := extNormSq_le_dual (b := d - b) (Nat.sub_le d b) hJ hA
  rwa [Nat.sub_sub_self hb] at h

end Duality

/-! ### Duality for bundles of planes -/

namespace PlaneBundle

variable {Ω Z Z'' ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MulAction SL(2, ℝ) Ω] [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] [MetricSpace Z''] [SecondCountableTopology Z'']
  [MeasurableSpace Z''] [BorelSpace Z''] [MulAction SL(2, ℝ) Z''] {d k m : ℕ}

/-- the cocycle of the growth lemma takes the same value on a plane and on its symplectic
complement -/
theorem c_perp (hdim : k + m = d) (B : PlaneBundle Ω Z ι d k) (B'' : PlaneBundle Ω Z'' ι d m)
    (hA : B''.A = B.A) (perp : Z → Z'') (hπperp : ∀ z, B''.π (perp z) = B.π z)
    (horth : ∀ z, (B''.frame (perp z)).transpose * B.J * B.frame z = 0)
    (g : SL(2, ℝ)) (z : Z) : B''.c g (perp z) = B.c g z := by
  rw [B''.c_eq, B.c_eq, hA, hπperp]
  exact logJac_perp_eq (by omega) B.J_orth (B.A_symp g _) (horth z) (B.frame_pos z)
    (B''.frame_pos _)

/-- **The rate hypothesis passes to complementary degrees** (Lemma 4.1, case `l > n`, by duality,
tex 1375–1381): if the bundle of `m`-planes has rate `Λ`, so has the bundle of `k`-planes,
`k + m = d`, provided both have the same cocycle and heights.  The image of an admissible
measure under the symplectic complement is admissible (`perp_smul`), and the cocycles agree
(`c_perp`). -/
theorem hasRate_of_perp (hdim : k + m = d) (B : PlaneBundle Ω Z ι d k)
    (B'' : PlaneBundle Ω Z'' ι d m) (hA : B''.A = B.A) (perp : Z → Z'') (hperp : Measurable perp)
    (hπperp : ∀ z, B''.π (perp z) = B.π z)
    (horth : ∀ z, (B''.frame (perp z)).transpose * B.J * B.frame z = 0)
    (hf : ∀ a z, B''.f a (perp z) = B.f a z) {Λ : ℝ} (h : B''.HasRate Λ) : B.HasRate Λ := by
  intro ν hν hU ha hN
  have hZm : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (B.act_cont g).measurable
  have hZ''m : ∀ g : SL(2, ℝ), Measurable fun z : Z'' => g • z := fun g =>
    (B''.act_cont g).measurable
  have hsmul := perp_smul hdim B B'' hA perp hπperp horth
  have hmapg : ∀ g : SL(2, ℝ), ν.map (fun z => g • z) = ν →
      (ν.map perp).map (fun z => g • z) = ν.map perp := by
    intro g hg
    rw [Measure.map_map (hZ''m g) hperp]
    have e : (fun z => g • z) ∘ perp = perp ∘ fun z => g • z :=
      funext fun z => (hsmul g z).symm
    rw [e, ← Measure.map_map hperp (hZm g), hg]
  have hν' : IsProbabilityMeasure (ν.map perp) :=
    (Measure.isProbabilityMeasure_map_iff hperp.aemeasurable).2 hν
  have hN' : ∀ a, (ν.map perp) {z | B''.f a z = ∞} = 0 := by
    intro a
    have hfm : Measurable (B''.f a) := by
      have e : B''.f a = B''.fΩ a ∘ B''.π := funext (B''.f_eq a)
      rw [e]
      exact (B''.fΩ_meas a).comp B''.π_cont.measurable
    rw [Measure.map_apply hperp (measurableSet_eq_fun hfm measurable_const)]
    have e : perp ⁻¹' {z | B''.f a z = ∞} = {z | B.f a z = ∞} := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, hf]
    rw [e]
    exact hN a
  have h' := h (ν.map perp) hν' (fun t => hmapg _ (hU t)) (hmapg _ ha) hN'
  filter_upwards [ae_of_ae_map hperp.aemeasurable h'] with z hz
  simpa only [c_perp hdim B B'' hA perp hπperp horth] using hz

end PlaneBundle

namespace Thm18

open Dynamics Moduli FlatGr

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-! ### Symmetry of the spectrum on `B` -/

/-- **Symmetry of the partial sums of the exponents on `B`**: `Λ_{2n-l} = Λ_l` ("Symplecticity",
tex 1301; `λ_{2n+1-j} = -λ_j`).  Derived, not assumed: the frame-form Oseledets input
`StratumInputs.rates` gives `Λ_l` and `Λ_{2n-l}` as the rates of `‖∧^l T_n‖` and
`‖∧^{2n-l} T_n‖` for the same symplectic transport `T_n` (`trB_symp`) at one regular point, and
these norms are equal by symplectic duality (`extNormSq_symplectic_dual`). -/
theorem StratumInputs.Λ_symm [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
    {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) [IsProbabilityMeasure μ] {l : ℕ}
    (hl : l ≤ SI.G.V.N - 2) : SI.Λ (SI.G.V.N - 2 - l) = SI.Λ l := by
  have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x, hx, hxs⟩ := (SI.rates.and (Measure.support_mem_ae (μ := μ))).exists
  have hp := SI.G.pr_sec x hxs
  obtain ⟨h1, -⟩ := hx (SI.G.sec x) hp l hl
  obtain ⟨h2, -⟩ := hx (SI.G.sec x) hp (SI.G.V.N - 2 - l) (Nat.sub_le _ _)
  refine tendsto_nhds_unique (h2.congr fun n => ?_) h1
  have e := extNormSq_symplectic_dual (A := SI.G.trB (SL2.aSL n) (SI.G.sec x)) hl
    SI.G.V.Jb_orth (SI.G.trB_symp _ _)
  unfold Cover.trB at e
  rw [e]

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

namespace FlatBundle

variable (I : FlatInputs G) (k : ℕ)

/-- the frames of planes of `B` are nondegenerate -/
lemma frS_pos (z : bSub I k) : 0 < gramDet (frS I k z.1) := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨⟨p, P⟩, rfl⟩ := mk_surjective I k z
  exact (gramDet_pos_iff _).2 (frL_injective I k ((mem_bSub_mk I k _).1 hz))

/-- the symplectic complement `perpB` is `J_B`-orthogonal to the plane, in the frames -/
lemma perpB_orth (hk : k ≤ G.V.N - 2) (z : bSub I k) :
    (frS I (G.V.N - 2 - k) (perpB I k z).1).transpose * G.V.Jb * frS I k z.1 = 0 := by
  obtain ⟨hpos, horth⟩ := perpFrame_spec hk (frS_pos I k z)
  obtain ⟨c, hc, he⟩ := frS_ofFrame I (G.V.N - 2 - k) (Nat.sub_le _ _) (piB I k z.1)
    (perpFrame (frS I k z.1))
  have hpos' : 0 < gramDet (perpFrame (G := G) (frS I k z.1)) := hpos
  have horth' : (perpFrame (G := G) (frS I k z.1)).transpose * G.V.Jb * frS I k z.1 = 0 :=
    horth
  rw [perpB, he, defFrame]
  simp only [hpos', ↓reduceIte]
  rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ G.V.Jb,
    horth', Matrix.mul_zero]

/-- **Lemma 4.2's rate hypothesis in degree `k` from degree `2n - k`** (Lemma 4.1, "The case
`l > n` follows by duality", tex 1375–1381): the symplectic complement maps admissible measures
on `k`-planes of `B` to admissible measures on `(2n-k)`-planes, with the same cocycle. -/
theorem hrate_dual {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι)
    (hk : k ≤ G.V.N - 2) {Λ : ℝ}
    (h : ∀ ν : Measure (bSub I (G.V.N - 2 - k)), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | (bGrowthSetup I (G.V.N - 2 - k) Nset F hF a₀).f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ =>
        (bGrowthSetup I (G.V.N - 2 - k) Nset F hF a₀).c (SL2.aSL n) z / n) atTop (𝓝 Λ)) :
    ∀ ν : Measure (bSub I k), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | (bGrowthSetup I k Nset F hF a₀).f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => (bGrowthSetup I k Nset F hF a₀).c (SL2.aSL n) z / n)
        atTop (𝓝 Λ) :=
  PlaneBundle.hasRate_of_perp (by omega) (stratumPlaneBundle I k Nset F hF a₀ hk)
    (stratumPlaneBundle I (G.V.N - 2 - k) Nset F hF a₀ (Nat.sub_le _ _)) rfl (perpB I k)
    (measurable_perpB I k) (fun z => piB_ofFrame I _ _ _ _) (perpB_orth I k hk)
    (fun a z => by
      rw [(stratumPlaneBundle I (G.V.N - 2 - k) Nset F hF a₀ (Nat.sub_le _ _)).f_eq,
        (stratumPlaneBundle I k Nset F hF a₀ hk).f_eq]
      change F a (proj I 0 (piB I _ (perpB I k z).1)) = F a (proj I 0 (piB I k z.1))
      rw [perpB, piB_ofFrame]) h

/-- **Lemma 4.2's rate hypothesis in every degree `b ≤ 2n` from the Oseledets input** (tex 1386:
"Let `1 ≤ l ≤ 2n`"; tex 1500–1516).  Degrees `2b ≤ 2n` are `hrate_of_oseledets_ae`; a degree
`b > n` is reduced to `2n - b < n` by `hrate_dual`, and the rate `Λ_{2n-b}` equals `Λ_b` by the
symmetry of the spectrum (`StratumInputs.Λ_symm`).  Hypotheses: those of
`hrate_of_oseledets_ae` (Theorem 1.10 setting; Lemma 2.1, Lemma 2.3 inputs), with the Oseledets
input `O b` (external, MET in frame form) only in the degrees `2b ≤ 2n`. -/
theorem hrate_all_of_oseledets {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts] (SI : StratumInputs 𝔐 μ)
    (FI : FlatInputs SI.G) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b) :
    ∀ b ≤ SI.G.V.N - 2, ∀ ν : Measure (bSub FI b), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | (bGrowthSetup FI b (fun a => a.1) F hF a₀).f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ =>
        (bGrowthSetup FI b (fun a => a.1) F hF a₀).c (SL2.aSL n) z / n) atTop
        (𝓝 (SI.Λ b)) := by
  intro b hb
  by_cases h2 : 2 * b ≤ SI.G.V.N - 2
  · exact hrate_of_oseledets_ae b SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ h2
      (O b h2)
  · have h2' : 2 * (SI.G.V.N - 2 - b) ≤ SI.G.V.N - 2 := by omega
    have hr := hrate_of_oseledets_ae (SI.G.V.N - 2 - b) SI FI hg hκ x₀ hμ herg hsupp hdec hdich
      huniq F hF a₀ h2' (O _ h2')
    have : IsProbabilityMeasure μ := hμ.2.1
    rw [SI.Λ_symm hb] at hr
    exact hrate_dual FI b (fun a => a.1) F hF a₀ hb hr

/-- **`NormRates` on the stratum from the Oseledets input** (hypothesis `hnorm` of
`StratumInputs.ae_eventually_contraction`, `ae_yperpEventually`, `ae_complete`): the conclusion of
`normRates_relCocycle` with its hypothesis `hrate` discharged by `hrate_all_of_oseledets`. -/
theorem normRates_relCocycle_of_oseledets {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ)
    [𝔐.CoverFacts]
    (FI : FlatInputs SI.G) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b)
    (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (Good : Measure (unitAreaLocus A) → Prop)
    (hGood : ∀ ρ, Good ρ → IsProbabilityMeasure ρ ∧
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) ∧ (∀ᵐ x ∂ρ, x ∈ SI.G.good) ∧
      ∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
        ∫⁻ x, F a x ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a) :
    SI.G.relCocycle.NormRates Good SI.Λ :=
  normRates_relCocycle FI (fun a => a.1) F hF a₀ SI.Λ
    (hrate_all_of_oseledets SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O) Cb hCb
    Good hGood

/-- **Almost sure backward exterior norms on `M̃/Γ` from the Oseledets input** (Lemma 4.2, (4.1)
almost surely, all degrees `l ≤ 2n`): `ae_tendsto_backward_norm_stratum` with `hrate`
discharged. -/
theorem ae_tendsto_backward_norm_of_oseledets {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts]
    (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b)
    (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (ρ : Measure (FlatBundle FI 0))
    [IsProbabilityMeasure ρ] (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ)
    (hH : ∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
      ∫⁻ x, F a (proj FI 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a) :
    ∀ᵐ ω ∂ρ, ∀ l ≤ SI.G.V.N - 2, Tendsto
      (fun N : ℕ => Real.log (extNormSq l (cocB FI (SL2.aSL (-(N : ℝ))) ω)) / (2 * N))
      atTop (𝓝 (SI.Λ l)) :=
  ae_tendsto_backward_norm_stratum FI (fun a => a.1) F hF a₀ SI.Λ
    (hrate_all_of_oseledets SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O) Cb hCb ρ
    hρ hH

/-- **Proposition 5.3 (i)–(ii) on the stratum from the Oseledets input**: the canonical `k`-plane
field (`canonical_plane_stratum`) with `hrate` discharged and the symmetry `hsymm` derived
(`StratumInputs.Λ_symm`); only the gap `hgap` (Theorem 1.11/3.1, "`λ_i > λ_{i+1}` by Theorem 3.1",
tex 1717–1718) remains among the spectral hypotheses. -/
theorem canonical_plane_of_oseledets {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts]
    (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b) (k : ℕ) (hk : k ≤ SI.G.V.N - 2)
    (hgap : 0 < k → k < SI.G.V.N - 2 →
      SI.Λ (SI.G.V.N - 2 - k - 1) + SI.Λ (SI.G.V.N - 2 - k + 1) < 2 * SI.Λ (SI.G.V.N - 2 - k))
    (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (ρ : Measure (FlatBundle FI 0))
    [IsProbabilityMeasure ρ] (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ)
    (hH : ∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
      ∫⁻ x, F a (proj FI 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a) :
    ∃ Fk : FlatBundle FI 0 → bSub FI k, Measurable Fk ∧ (∀ ω, piB FI k (Fk ω).1 = ω) ∧
      (∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk) ∧
      (∀ᵐ ω ∂ρ, Tendsto (fun N : ℕ =>
        (bGrowthSetup FI k (fun a => a.1) F hF a₀).c (SL2.aSL (-(N : ℝ))) (Fk ω) / N) atTop
        (𝓝 (-SI.Λ k))) ∧
      (∀ t : ℝ, ∀ᵐ ω ∂ρ, Fk (SL2.uSL t • ω) = SL2.uSL t • Fk ω) ∧
      ∀ ν : Measure (bSub FI k), IsProbabilityMeasure ν →
        (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) →
        ν.map (fun z => piB FI k z.1) = ρ → ν = ρ.map Fk := by
  have : IsProbabilityMeasure μ := hμ.2.1
  have hsymm : SI.Λ k = SI.Λ (SI.G.V.N - 2 - k) := (SI.Λ_symm hk).symm
  obtain ⟨Fk, h1, h2, h3, h4, h5, h6⟩ := canonical_plane_stratum FI k (fun a => a.1) F hF a₀ hk
    SI.Λ (hrate_all_of_oseledets SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O) hsymm
    hgap Cb hCb ρ hρ hH
  refine ⟨Fk, h1, h2, h3, ?_, h5, h6⟩
  rw [← hsymm] at h4
  exact h4

end FlatBundle

/-! ### The class of backward push-forwards satisfies the hypotheses of `NormRates` -/

/-- **`backwardClass ρ` satisfies the hypothesis `hGood` of `normRates_relCocycle`**.  For a
`U`-invariant probability `ρ` on `M` carried by the single-branch locus and with the height bounds
(4.4) at integer times, every `ρ_s = (a_{-s})_* ρ` (`s ≥ 0` real) is a `U`-invariant probability
measure carried by the single-branch locus, and the bounds (4.4) hold for `ρ_s` with one constant
`Cb'` for all `s`: push-forwards of `U`-invariant measures by `a_{-s}` are `U`-invariant ("`a_{-s}`
normalizes `U`", `map_uSL_bwd`), the good locus is invariant, and the bounds at real times follow
from those at integer times by "bounded distortion over one unit of time … finitely many
applications of the local height comparison" (tex 911–913; `lintegral_bwd_le_of_nat`,
`exists_pow_distortion`, from the field `distortion` of the regularized heights, Lemma 2.1).

Hypotheses on `ρ`: `hU` (D: "`U`-invariant probability measure", tex 1306); `hgood` ("Its
multiple-branch set can be discarded on every limit considered here", tex 1008–1012); `hH` ((4.4),
"`sup_{i ≥ 0} ∫ f_𝒩 dρ_i < ∞`", tex 1308–1311). -/
theorem hGood_backwardClass {ι : Type*} {Nset : ι → Set (unitAreaLocus A)}
    {F : ι → unitAreaLocus A → ℝ≥0∞} (hF : ∀ a, IsRegularHeight (Nset a) (F a))
    (ρ : Measure (unitAreaLocus A)) [IsProbabilityMeasure ρ]
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (hgood : ∀ᵐ x ∂ρ, x ∈ G.good)
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (hH : ∀ (j : ℕ) (a : ι), ∫⁻ x, F a x ∂(ρ.map fun x => SL2.aSL (-(j : ℝ)) • x) ≤ Cb a) :
    ∃ Cb' : ι → ℝ≥0∞, (∀ a, Cb' a ≠ ∞) ∧ ∀ ρ', backwardClass ρ ρ' →
      IsProbabilityMeasure ρ' ∧ (∀ t : ℝ, ρ'.map (fun x => SL2.uSL t • x) = ρ') ∧
      (∀ᵐ x ∂ρ', x ∈ G.good) ∧
      ∀ (s : ℕ) (a : ι), ∫⁻ x, F a x ∂(ρ'.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb' a := by
  choose σ _ hσtop hdist using fun a => (hF a).distortion
  choose n hn using fun a =>
    BackwardMoments.exists_pow_distortion ((hdist a).mono fun h hh x => (hh x).2)
  refine ⟨fun a => σ a ^ n a * Cb a,
    fun a => ENNReal.mul_ne_top (ENNReal.pow_ne_top (hσtop a)) (hCb a), ?_⟩
  rintro ρ' ⟨s, hs, rfl⟩
  have hact : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x :=
    measurable_smul_unitArea
  refine ⟨backwardClass_prob hact ρ ⟨s, hs, rfl⟩,
    fun t => BackwardMoments.map_uSL_bwd ρ hU s t, ?_, fun s' a => ?_⟩
  · refine (ae_map_iff (hact _).aemeasurable G.measurableSet_good).2 ?_
    filter_upwards [hgood] with x hx
    exact (G.smul_mem_good_iff _ x).2 hx
  · have e : (ρ.map fun x => SL2.aSL (-s) • x).map (fun x => SL2.aSL (-(s' : ℝ)) • x) =
        BackwardMoments.bwd ρ (s + s') := by
      rw [Measure.map_map (hact _) (hact _), BackwardMoments.bwd]
      congr 1
      funext x
      simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul]
      congr 2
      ring
    rw [e]
    exact BackwardMoments.lintegral_bwd_le_of_nat ρ (hF a).lsc.measurable (hn a)
      (fun j => hH j a) (by positivity)

/-- **`NormRates` over the class `{ρ_s : s ≥ 0}` from the Oseledets input**: the hypothesis
`hnorm` of `StratumInputs.ae_eventually_contraction` / `ae_yperpEventually` / `ae_complete` for
`Good := backwardClass ρ` (the class for which `stepTails_backwardClass` gives the shear tails),
with no rate hypothesis left: `normRates_relCocycle_of_oseledets` and `hGood_backwardClass`.
Hypotheses on `ρ` as in `hGood_backwardClass`. -/
theorem normRates_backwardClass_of_oseledets {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts]
    (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b)
    (ρ : Measure (unitAreaLocus A)) [IsProbabilityMeasure ρ]
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (hgood : ∀ᵐ x ∂ρ, x ∈ SI.G.good)
    (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (hH : ∀ (j : ℕ) (a : 𝔐.excludedLoci x₀),
      ∫⁻ x, F a x ∂(ρ.map fun x => SL2.aSL (-(j : ℝ)) • x) ≤ Cb a) :
    SI.G.relCocycle.NormRates (backwardClass ρ) SI.Λ := by
  obtain ⟨Cb', hCb', hGood⟩ := hGood_backwardClass (G := SI.G) hF ρ hU hgood Cb hCb hH
  exact FlatBundle.normRates_relCocycle_of_oseledets SI FI hg hκ x₀ hμ herg hsupp hdec hdich
    huniq F hF a₀ O Cb' hCb' _ hGood

end Cover

end Thm18

/-! ### The bundle of incident pairs of planes (for the nestedness of the flag) -/

section Push

open FlatGr

/-- the deck push of planes preserves incidence: `P ⊂ Q ⇒ ρP ⊂ ρQ` -/
lemma push_incid {N : ℕ} {ρ P Q : Matrix (Fin N) (Fin N) ℝ} (hρ : IsUnit ρ.det)
    (hQ : IsOrthProj Q) (hPQ : Q * P = P) : push ρ Q * push ρ P = push ρ P := by
  have e : push ρ Q * (ρ * P) = ρ * P := by
    calc push ρ Q * (ρ * P) = push ρ Q * (ρ * Q) * P := by
          rw [Matrix.mul_assoc (push ρ Q) (ρ * Q) P, Matrix.mul_assoc ρ Q P, hPQ]
      _ = ρ * P := by rw [push_mul_self hρ hQ, Matrix.mul_assoc, hPQ]
  rw [push_eq ρ P, ← Matrix.mul_assoc, e]

/-- **a frame of a subplane is a combination of the chosen frame of the bigger plane** -/
lemma exists_colFrame_mul_of_le {N a b : ℕ} {P Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : IsOrthProj Q) (htr : Q.trace = b) (hPQ : Q * P = P) (X : Matrix (Fin N) (Fin a) ℝ)
    (hX : ∃ M : Matrix (Fin N) (Fin a) ℝ, X = P * M) :
    ∃ c : Matrix (Fin b) (Fin a) ℝ, X = colFrame b Q * c := by
  obtain ⟨M, rfl⟩ := hX
  have hrange : LinearMap.range (colFrame b Q).mulVecLin = LinearMap.range Q.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact colFrame_mem Q v
    · rw [LinearMap.finrank_range_of_inj (colFrame_injective hQ htr), Module.finrank_fin_fun,
        finrank_range_of_isOrthProj hQ htr]
  have hQPM : Q * (P * M) = P * M := by rw [← Matrix.mul_assoc, hPQ]
  have hcol : ∀ j : Fin a, ∃ w : Fin b → ℝ, colFrame b Q *ᵥ w = fun i => (P * M) i j := by
    intro j
    have hmem : (fun i => (P * M) i j) ∈ LinearMap.range Q.mulVecLin := by
      refine ⟨fun i => (P * M) i j, funext fun i => ?_⟩
      change (Q *ᵥ fun i => (P * M) i j) i = (P * M) i j
      conv_rhs => rw [← hQPM]
      rw [Matrix.mul_apply]
      rfl
    rw [← hrange] at hmem
    obtain ⟨w, hw⟩ := hmem
    exact ⟨w, hw⟩
  choose w hw using hcol
  refine ⟨Matrix.of fun i j => w j i, ?_⟩
  ext i j
  have h : (colFrame b Q *ᵥ w j) i = (P * M) i j := congrFun (hw j) i
  rw [← h]
  rfl

end Push

namespace Thm18

open Dynamics Moduli FlatGr

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

namespace FlatBundle

variable (I : FlatInputs G) (k : ℕ)

/-- **The flat bundle of pairs of planes** `(M̃ × Gr_k × Gr_{k+1}) / Γ` (the flag manifold
bundle of the paper's "measure on complete flags of `B`", tex 1718–1719, for two consecutive
dimensions). -/
noncomputable def PairBundle (_I : FlatInputs G) (k : ℕ) : Type :=
  Quotient (MulAction.orbitRel G.Γ (G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1))))

instance : TopologicalSpace (PairBundle I k) :=
  inferInstanceAs (TopologicalSpace
    (Quotient (MulAction.orbitRel G.Γ (G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1))))))

/-- the class of a point of the marked cover with two planes -/
noncomputable def mkP : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1)) → PairBundle I k :=
  Quotient.mk _

lemma isOpenQuotientMap_mkP : IsOpenQuotientMap (mkP I k) :=
  MulAction.isOpenQuotientMap_quotientMk

lemma continuous_mkP : Continuous (mkP I k) := (isOpenQuotientMap_mkP I k).continuous

lemma mkP_smul (γ : G.Γ) (t : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1))) :
    mkP I k (γ • t) = mkP I k t :=
  Quotient.sound ⟨γ, rfl⟩

lemma mkP_surjective : Function.Surjective (mkP I k) := Quotient.mk_surjective

instance : T2Space (PairBundle I k) := by
  have := I.properDisc
  have : ProperlyDiscontinuousSMul G.Γ (G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1))) :=
    properlyDiscontinuousSMul_prod
  exact t2Space_of_properlyDiscontinuousSMul_of_t2Space

instance : SecondCountableTopology (PairBundle I k) :=
  ContinuousConstSMul.secondCountableTopology

instance : LocallyCompactSpace (PairBundle I k) :=
  (isOpenQuotientMap_mkP I k).locallyCompactSpace

noncomputable instance : MetricSpace (PairBundle I k) :=
  TopologicalSpace.metrizableSpaceMetric _

instance : MeasurableSpace (PairBundle I k) := borel _

instance : BorelSpace (PairBundle I k) := ⟨rfl⟩

/-- `h · [p, P, Q] = [h p, P, Q]` -/
noncomputable instance : MulAction SL(2, ℝ) (PairBundle I k) where
  smul h := Quotient.map' (fun t : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1)) => (h • t.1, t.2))
    fun a b hab => by
      obtain ⟨γ, hγ⟩ := hab
      refine ⟨γ, ?_⟩
      rw [← hγ]
      change (γ • h • b.1, γ • b.2) = (h • (γ • b.1), γ • b.2)
      rw [G.deck_comm]
  one_smul := by
    rintro ⟨t⟩
    change mkP I k ((1 : SL(2, ℝ)) • t.1, t.2) = mkP I k t
    rw [one_smul]
  mul_smul h h' := by
    rintro ⟨t⟩
    change mkP I k ((h * h') • t.1, t.2) = mkP I k (h • h' • t.1, t.2)
    rw [mul_smul]

instance : ContinuousSMul SL(2, ℝ) (PairBundle I k) := by
  refine ⟨?_⟩
  have hq := (IsOpenQuotientMap.id (X := SL(2, ℝ))).prodMap (isOpenQuotientMap_mkP I k)
  rw [← hq.continuous_comp_iff]
  exact (continuous_mkP I k).comp ((G.act_cont.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))

/-- incident pairs of planes of `B` -/
def IncB (t : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1))) : Prop :=
  G.planeInB (t.1, t.2.1) ∧ G.planeInB (t.1, t.2.2) ∧ t.2.2.1 * t.2.1.1 = t.2.1.1

lemma incB_deck (γ : G.Γ) {t : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1))} (ht : IncB k t) :
    IncB k (γ • t) := by
  obtain ⟨h1, h2, h3⟩ := ht
  refine ⟨(G.planeInB_deck γ (t.1, t.2.1)).2 h1, (G.planeInB_deck γ (t.1, t.2.2)).2 h2, ?_⟩
  change push (G.ρabs γ) t.2.2.1 * push (G.ρabs γ) t.2.1.1 = push (G.ρabs γ) t.2.1.1
  exact push_incid (G.isUnit_ρabs γ) t.2.2.2.1 h3

lemma isClosed_incB : IsClosed {t : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1)) | IncB k t} := by
  have h1 := (G.isClosed_planeInB k).preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd) :
      Continuous fun t : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1)) => (t.1, t.2.1))
  have h2 := (G.isClosed_planeInB (k + 1)).preimage
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd) :
      Continuous fun t : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1)) => (t.1, t.2.2))
  have hP : Continuous fun t : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1)) => t.2.1.1 :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
  have hQ : Continuous fun t : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1)) => t.2.2.1 :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
  exact h1.inter (h2.inter (isClosed_eq (hQ.matrix_mul hP) hP))

/-- **The bundle `W` of incident pairs `F ⊂ F'` of planes of `B`** of dimensions `k`, `k + 1`
(hypothesis data `W, p, q` of `PlaneBundle.ae_nested`). -/
noncomputable def wSub : SubMulAction SL(2, ℝ) (PairBundle I k) where
  carrier := mkP I k '' {t | IncB k t}
  smul_mem' h := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(h • t.1, t.2), ⟨(G.planeInB_smul h t.1 t.2.1).2 ht.1,
      (G.planeInB_smul h t.1 t.2.2).2 ht.2.1, ht.2.2⟩, rfl⟩

lemma mem_wSub_mk (t : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1))) :
    mkP I k t ∈ wSub I k ↔ IncB k t := by
  refine ⟨?_, fun ht => ⟨t, ht, rfl⟩⟩
  rintro ⟨t', ht', he⟩
  obtain ⟨γ, hγ⟩ := Quotient.exact he
  have hγ' : γ • t = t' := hγ
  have := incB_deck k γ⁻¹ ht'
  rwa [← hγ', inv_smul_smul] at this

lemma isClosed_wSub : IsClosed (wSub I k : Set (PairBundle I k)) := by
  rw [← (isOpenQuotientMap_mkP I k).isQuotientMap.isClosed_preimage]
  have e : mkP I k ⁻¹' (wSub I k : Set (PairBundle I k)) = {t | IncB k t} := by
    ext t
    exact mem_wSub_mk I k t
  rw [e]
  exact isClosed_incB k

/-- the smaller plane of a pair -/
noncomputable def pk : PairBundle I k → FlatBundle I k :=
  Quotient.lift (fun t : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1)) => mk I k (t.1, t.2.1))
    fun a b hab => by
      obtain ⟨γ, hγ⟩ := hab
      rw [← hγ]
      exact mk_smul I k γ (b.1, b.2.1)

/-- the bigger plane of a pair -/
noncomputable def qk : PairBundle I k → FlatBundle I (k + 1) :=
  Quotient.lift (fun t : G.Mt × (Gr G.V.N k × Gr G.V.N (k + 1)) => mk I (k + 1) (t.1, t.2.2))
    fun a b hab => by
      obtain ⟨γ, hγ⟩ := hab
      rw [← hγ]
      exact mk_smul I (k + 1) γ (b.1, b.2.2)

lemma continuous_pk : Continuous (pk I k) :=
  (continuous_mk I k).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    |>.quotient_lift _

lemma continuous_qk : Continuous (qk I k) :=
  (continuous_mk I (k + 1)).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    |>.quotient_lift _

lemma pk_mem (w : wSub I k) : pk I k w.1 ∈ bSub I k := by
  obtain ⟨t, ht, he⟩ := w.2
  rw [← he]
  exact (mem_bSub_mk I k _).2 ht.1

lemma qk_mem (w : wSub I k) : qk I k w.1 ∈ bSub I (k + 1) := by
  obtain ⟨t, ht, he⟩ := w.2
  rw [← he]
  exact (mem_bSub_mk I (k + 1) _).2 ht.2.1

/-- the projection `(F, F') ↦ F` -/
noncomputable def pW (w : wSub I k) : bSub I k := ⟨pk I k w.1, pk_mem I k w⟩

/-- the projection `(F, F') ↦ F'` -/
noncomputable def qW (w : wSub I k) : bSub I (k + 1) := ⟨qk I k w.1, qk_mem I k w⟩

lemma continuous_pW : Continuous (pW I k) :=
  ((continuous_pk I k).comp continuous_subtypeVal).subtype_mk _

lemma continuous_qW : Continuous (qW I k) :=
  ((continuous_qk I k).comp continuous_subtypeVal).subtype_mk _

lemma pW_smul (h : SL(2, ℝ)) (w : wSub I k) : pW I k (h • w) = h • pW I k w := by
  obtain ⟨x, hx⟩ := w
  obtain ⟨t, rfl⟩ := mkP_surjective I k x
  rfl

lemma qW_smul (h : SL(2, ℝ)) (w : wSub I k) : qW I k (h • w) = h • qW I k w := by
  obtain ⟨x, hx⟩ := w
  obtain ⟨t, rfl⟩ := mkP_surjective I k x
  rfl

lemma piB_qW (w : wSub I k) : piB I (k + 1) (qW I k w).1 = piB I k (pW I k w).1 := by
  obtain ⟨x, hx⟩ := w
  obtain ⟨t, rfl⟩ := mkP_surjective I k x
  rfl

lemma continuous_smul_wSub (h : SL(2, ℝ)) : Continuous fun w : wSub I k => h • w :=
  ((continuous_const_smul h).comp continuous_subtypeVal).subtype_mk _

lemma continuous_uSL_wSub : Continuous fun a : ℝ × wSub I k => SL2.uSL a.1 • a.2 :=
  ((SL2.continuous_uSL.comp continuous_fst).smul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

/-- **properness of `(F, F') ↦ F`** ("using compactness of the fibers", tex 1719) -/
lemma isCompact_preimage_pW {K : Set (bSub I k)} (hK : IsCompact K) :
    IsCompact (pW I k ⁻¹' K) := by
  have hK' : IsCompact ((fun z : bSub I k => proj I k z.1) '' K) :=
    hK.image ((continuous_proj I k).comp continuous_subtypeVal)
  obtain ⟨L, hL, hLK⟩ := I.proper _ hK'
  set C : Set (PairBundle I k) := mkP I k '' (L ×ˢ univ) with hC
  have hCc : IsCompact C := (hL.prod isCompact_univ).image (continuous_mkP I k)
  have hemb := (isClosed_wSub I k).isClosedEmbedding_subtypeVal
  refine (hemb.isCompact_preimage hCc).of_isClosed_subset
    (hK.isClosed.preimage (continuous_pW I k)) fun w hw => ?_
  obtain ⟨x, hx⟩ := w
  obtain ⟨t, rfl⟩ := mkP_surjective I k x
  have hpr : G.pr t.1 ∈ (fun z : bSub I k => proj I k z.1) '' K := ⟨pW I k ⟨_, hx⟩, hw, rfl⟩
  obtain ⟨γ, hγ⟩ := hLK t.1 hpr
  exact ⟨γ • t, ⟨hγ, mem_univ _⟩, mkP_smul I k γ t⟩

/-- **incidence in the frames** (hypothesis `hinc` of `PlaneBundle.ae_nested`): the frame of the
smaller plane is a combination of the frame of the bigger one -/
lemma frS_pW_eq_mul (w : wSub I k) :
    ∃ c : Matrix (Fin (k + 1)) (Fin k) ℝ,
      frS I k (pW I k w).1 = frS I (k + 1) (qW I k w).1 * c := by
  obtain ⟨x, hx⟩ := w
  obtain ⟨t, rfl⟩ := mkP_surjective I k x
  have ht : IncB k t := (mem_wSub_mk I k t).1 hx
  change ∃ c, frL I k (t.1, t.2.1) = frL I (k + 1) (t.1, t.2.2) * c
  set γ := dkB I t.1
  have hQ := (canS I (k + 1) (t.1, t.2.2)).2.1
  have htr := (canS I (k + 1) (t.1, t.2.2)).2.2
  have hinc : (canS I (k + 1) (t.1, t.2.2)).1 * (canS I k (t.1, t.2.1)).1 =
      (canS I k (t.1, t.2.1)).1 := by
    change push (G.ρabs γ) t.2.2.1 * push (G.ρabs γ) t.2.1.1 = push (G.ρabs γ) t.2.1.1
    exact push_incid (G.isUnit_ρabs γ) t.2.2.2.1 ht.2.2
  obtain ⟨c, hc⟩ := exists_colFrame_mul_of_le hQ htr hinc (colFrame k (canS I k (t.1, t.2.1)).1)
    (exists_colFrame_eq_mul k _)
  refine ⟨c, ?_⟩
  simp only [frL]
  rw [hc]
  simp only [Matrix.mul_assoc]

/-! #### A measurable section of the bundle of pairs: coordinate flags -/

/-- `e_1, …, e_k` is the start of `e_1, …, e_{k+1}` -/
lemma stdFrame_mul (n : ℕ) :
    stdFrame n (k + 1) * stdFrame (k + 1) k = stdFrame n k := by
  ext i j
  simp only [stdFrame, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨j, by omega⟩]
  · by_cases h : (i : ℕ) = j <;> simp [h]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ j := fun h => hb (Fin.ext h)
    simp [hb']
  · simp

/-- the projection onto a smaller span is absorbed by the bigger one -/
lemma projOf_incid {N a b : ℕ} {M' : Matrix (Fin N) (Fin b) ℝ} (hM' : 0 < gramDet M')
    (E : Matrix (Fin b) (Fin a) ℝ) :
    projOf M' * projOf (M' * E) = projOf (M' * E) := by
  have h : projOf M' * (M' * E) = M' * E := by rw [← Matrix.mul_assoc, projOf_mul_self hM']
  have e : projOf (M' * E) =
      (M' * E) * (((M' * E).transpose * (M' * E))⁻¹ * (M' * E).transpose) := by
    rw [projOf, Matrix.mul_assoc]
  rw [e, ← Matrix.mul_assoc, h]

lemma gramDet_bframe_std_pos {j : ℕ} (hj : j ≤ G.V.N - 2) (q : G.Mt) :
    0 < gramDet (G.bframe q * stdFrame (G.V.N - 2) j) := by
  refine (gramDet_pos_iff _).2 fun v w hvw => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hvw
  exact stdFrame_injective hj (G.bframe_injective q hvw)

/-- the coordinate plane `span(Ψ_B(q) e_1, …, Ψ_B(q) e_j)` of `B_q` -/
noncomputable def stdPlane (j : ℕ) (hj : j ≤ G.V.N - 2) (q : G.Mt) : Gr G.V.N j :=
  ⟨projOf (G.bframe q * stdFrame (G.V.N - 2) j), projOf_mem (gramDet_bframe_std_pos hj q)⟩

lemma planeInB_stdPlane (j : ℕ) (hj : j ≤ G.V.N - 2) (q : G.Mt) :
    G.planeInB (q, stdPlane j hj q) := by
  intro v
  change G.inB q (projOf (G.bframe q * stdFrame (G.V.N - 2) j) *ᵥ v)
  rw [projOf, ← Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  exact G.bframe_perp _ _

lemma stdPlane_incid (hk : k + 1 ≤ G.V.N - 2) (q : G.Mt) :
    (stdPlane (k + 1) hk q).1 * (stdPlane k (by omega) q).1 = (stdPlane k (by omega) q).1 := by
  change projOf (G.bframe q * stdFrame (G.V.N - 2) (k + 1)) *
    projOf (G.bframe q * stdFrame (G.V.N - 2) k) = projOf (G.bframe q * stdFrame (G.V.N - 2) k)
  rw [← stdFrame_mul k (G.V.N - 2), ← Matrix.mul_assoc]
  exact projOf_incid (gramDet_bframe_std_pos hk q) _

/-- **a measurable section of the bundle of incident pairs** (data `sec` of
`PlaneBundle.ae_nested`): the coordinate pair at the section point `σ(ω)` -/
noncomputable def secW (hk : k + 1 ≤ G.V.N - 2) (ω : FlatBundle I 0) : wSub I k :=
  ⟨mkP I k (secB I ω, (stdPlane k (by omega) (secB I ω), stdPlane (k + 1) hk (secB I ω))),
    (mem_wSub_mk I k _).2 ⟨planeInB_stdPlane k (by omega) _, planeInB_stdPlane (k + 1) hk _,
      stdPlane_incid k hk _⟩⟩

lemma measurable_stdPlane (j : ℕ) (hj : j ≤ G.V.N - 2) :
    Measurable fun ω : FlatBundle I 0 => stdPlane j hj (secB I ω) :=
  Measurable.subtype_mk (measurable_projOf (measurable_matrix_mul
    (G.bframe_meas.comp (measurable_secB I)) measurable_const))

lemma measurable_secW (hk : k + 1 ≤ G.V.N - 2) : Measurable (secW I k hk) :=
  Measurable.subtype_mk ((continuous_mkP I k).measurable.comp ((measurable_secB I).prodMk
    ((measurable_stdPlane I k (by omega)).prodMk (measurable_stdPlane I (k + 1) hk))))

lemma piB_pW_secW (hk : k + 1 ≤ G.V.N - 2) (ω : FlatBundle I 0) :
    piB I k (pW I k (secW I k hk ω)).1 = ω :=
  toBase_secB I ω

/-! #### Nestedness of the canonical flag on the stratum -/

/-- **Proposition 5.3 (i) on the stratum: the canonical flag is nested**, `F_k ⊂ F_{k+1}`
almost surely (tex 1718–1728: "Obtain a `U`-invariant measure on complete flags of `B` over `ρ`
by averaging over intervals and using compactness of the fibers … any two lifts coupled over the
same point agree almost surely").  `PlaneBundle.ae_nested` applied to the bundles of `k`- and
`(k+1)`-planes of `B` over `M̃/Γ` (`stratumPlaneBundle`) and the bundle `wSub` of incident pairs
built here (continuous action, equivariant continuous projections, properness of
`(F, F') ↦ F` from the properness of `M̃ → M` modulo deck transformations, coordinate pairs as a
measurable section).  The incidence is stated in the frames: `frS F_k = frS F_{k+1} · c`.

Hypotheses: `hFk, hπFk, huniq` and `hFk1, hπFk1, huniq1` (Proposition 5.3 (i), conclusions of
`canonical_plane_stratum` in dimensions `k` and `k + 1`); `Nset, F, hF, a₀, Cb, hCb, hρ, hH` (Lemma
2.1, (4.4); D: `ρ` is a `U`-invariant probability measure, tex 1306); `hk` (D). -/
theorem ae_nested_stratum {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι)
    (hk : k + 1 ≤ G.V.N - 2) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (ρ : Measure (FlatBundle I 0)) [IsProbabilityMeasure ρ]
    (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ)
    (hH : ∀ (s : ℕ) (a : ι),
      ∫⁻ x, F a (proj I 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a)
    {Fk : FlatBundle I 0 → bSub I k} (hFk : Measurable Fk) (hπFk : ∀ ω, piB I k (Fk ω).1 = ω)
    (huniq : ∀ ν : Measure (bSub I k), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) →
      ν.map (fun z => piB I k z.1) = ρ → ν = ρ.map Fk)
    {Fk1 : FlatBundle I 0 → bSub I (k + 1)} (hFk1 : Measurable Fk1)
    (hπFk1 : ∀ ω, piB I (k + 1) (Fk1 ω).1 = ω)
    (huniq1 : ∀ ν : Measure (bSub I (k + 1)), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) →
      ν.map (fun z => piB I (k + 1) z.1) = ρ → ν = ρ.map Fk1) :
    ∀ᵐ ω ∂ρ, ∃ c : Matrix (Fin (k + 1)) (Fin k) ℝ,
      frS I k (Fk ω).1 = frS I (k + 1) (Fk1 ω).1 * c :=
  PlaneBundle.ae_nested (stratumPlaneBundle I k Nset F hF a₀ (by omega))
    (stratumPlaneBundle I (k + 1) Nset F hF a₀ hk) (pW I k) (qW I k) (continuous_pW I k)
    (continuous_qW I k) (pW_smul I k) (qW_smul I k) (piB_qW I k) (continuous_smul_wSub I k)
    (continuous_uSL_wSub I k) (fun K hK => isCompact_preimage_pW I k hK) (frS_pW_eq_mul I k)
    (secW I k hk) (measurable_secW I k hk) (piB_pW_secW I k hk) Cb hCb ρ hρ hH hFk hπFk huniq
    hFk1 hπFk1 huniq1

/-! #### Proposition 5.3 (ii) (operator norm) and Corollary 5.9 (5.11) on the stratum -/

/-- **Proposition 5.3 (ii) on the stratum, the backward operator norm on `i`-planes, from the
Oseledets input** ("the backward operator norm on `F_i` is at most `exp(-jλ_i+o(j))` … by
dividing the volume by the least `(i-1)`-volume", tex 1700–1703, 1729–1730): for every
`U`-invariant lift `ν` of `ρ` to `i`-planes of `B` (in particular the graph of `F_i`), outside
`ν`-probability `C e^{-cN}`, `|A(a_{-N}) w|² ≤ e^{2N(-λ_i + ε)} |w|²` on the plane, with
`λ_i = Λ_i - Λ_{i-1}`.  `PlaneBundle.backward_opNorm_bound` with both rate hypotheses discharged
(`hrate_all_of_oseledets`, and `growth_norm_stratum` in degree `2n - i + 1`, whose rate is
`Λ_{i-1}` by `StratumInputs.Λ_symm`). -/
theorem backward_opNorm_of_oseledets {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts]
    (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b) (i : ℕ) (hi : 0 < i)
    (hiN : i ≤ SI.G.V.N - 2) (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ρ : Measure (FlatBundle FI 0)), IsProbabilityMeasure ρ →
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) →
      (∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
        ∫⁻ x, F a (proj FI 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a) →
      ∀ ν : Measure (bSub FI i), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => piB FI i z.1) = ρ →
      ν.real {z | ∃ v : Fin i → ℝ,
        Real.exp (2 * N * (SI.Λ (i - 1) - SI.Λ i + ε)) * ((frS FI i z.1 *ᵥ v) ⬝ᵥ
          (frS FI i z.1 *ᵥ v)) <
        (cocB FI (SL2.aSL (-(N : ℝ))) (piB FI i z.1) *ᵥ (frS FI i z.1 *ᵥ v)) ⬝ᵥ
          (cocB FI (SL2.aSL (-(N : ℝ))) (piB FI i z.1) *ᵥ (frS FI i z.1 *ᵥ v))} ≤
        C * Real.exp (-c * N) := by
  have hall := hrate_all_of_oseledets SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O
  have : IsProbabilityMeasure μ := hμ.2.1
  have hΛ : SI.Λ (SI.G.V.N - 2 - i + 1) = SI.Λ (i - 1) := by
    have e : SI.G.V.N - 2 - i + 1 = SI.G.V.N - 2 - (i - 1) := by omega
    rw [e, SI.Λ_symm (by omega)]
  refine (stratumPlaneBundle FI i (fun a => a.1) F hF a₀ hiN).backward_opNorm_bound hi hiN
    (SI.Λ i) (SI.Λ (i - 1)) (hall i hiN) Cb hCb (fun ε' hε' => ?_) hε
  have h := growth_norm_stratum FI (SI.G.V.N - 2 - i + 1) (fun a => a.1) F hF a₀ (by omega)
    (SI.Λ (SI.G.V.N - 2 - i + 1)) (hall _ (by omega)) hε' Cb hCb
  rw [hΛ] at h
  exact h

end FlatBundle

/-! ### Lemma 5.7 on the stratum (absolute planes) -/

section SecondRow

variable (G : Cover (g := g) (κ := κ) μ)

/-- **The transport on `𝒱_a` in Hodge-orthonormal symplectic frames** from `p` to `h p` (flat
transport is the identity in the marked cover, tex 2202–2203): `T = L(h p) Ψ(p)`, `L = Ψ⁻¹`.
For `h = a_{-l}` this is the matrix `T = A(a_{-l}, Z)` "in fixed starting and compact return
norms" of Lemma 5.7 (tex 1916–1917), with the Hodge norms at both ends. -/
noncomputable def trA (h : SL(2, ℝ)) (p : G.Mt) : Matrix (Fin G.V.N) (Fin G.V.N) ℝ :=
  G.hL (h • p) * G.hframe p

lemma hframe_mul_hL (p : G.Mt) : G.hframe p * G.hL p = 1 :=
  Matrix.mul_nonsing_inv _ (G.isUnit_det_hframe p)

lemma hL_mul_hframe (p : G.Mt) : G.hL p * G.hframe p = 1 :=
  Matrix.nonsing_inv_mul _ (G.isUnit_det_hframe p)

lemma hL_symp (p : G.Mt) : (G.hL p).transpose * G.V.J * G.hL p = G.V.J := by
  calc (G.hL p).transpose * G.V.J * G.hL p
      = (G.hL p).transpose * ((G.hframe p).transpose * G.V.J * G.hframe p) * G.hL p := by
        rw [G.hframe_symp]
    _ = (G.hframe p * G.hL p).transpose * G.V.J * (G.hframe p * G.hL p) := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = G.V.J := by rw [hframe_mul_hL, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- the transport in Hodge-orthonormal symplectic frames is symplectic -/
lemma trA_symp (h : SL(2, ℝ)) (p : G.Mt) :
    (G.trA h p).transpose * G.V.J * G.trA h p = G.V.J := by
  calc (G.trA h p).transpose * G.V.J * G.trA h p
      = (G.hframe p).transpose * ((G.hL (h • p)).transpose * G.V.J * G.hL (h • p)) *
          G.hframe p := by
        rw [trA, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = G.V.J := by rw [hL_symp, G.hframe_symp]

lemma det_sq_trA (h : SL(2, ℝ)) (p : G.Mt) : (G.trA h p).det ^ 2 = 1 := by
  have hJ0 : G.V.J.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det G.V.J_orth
    rw [det_mul, det_transpose, h0, mul_zero, det_one] at h1
    exact zero_ne_one h1
  have h1 := congrArg Matrix.det (G.trA_symp h p)
  rw [det_mul, det_mul, det_transpose] at h1
  have h2 : ((G.trA h p).det ^ 2 - 1) * G.V.J.det = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exact absurd h3 hJ0

/-- **The path-and-chart half of Lemma 5.7** (G), for two centers `p`, `p'` of the marked cover
(`p'` on the component of `p`, or `p' = a_s Z'` with `Z'` on it): "At arbitrarily late backward
integer returns `l` of `Z` to one compact set, (5.4) sends the whole path inside one enlarged
return chart with the same flat matrix `T = A(a_{-l}, Z)`. … By local inversion, a first exit
would still lie inside the chart. A finite chart cover gives a uniform margin, with the
appropriate sheet chosen at each return. Applying `a_s` at that end also keeps the endpoints in a
compact set, depending on `s`. Thus the estimates at the second original center apply with the
same matrix in the common marking, up to bounded endpoint comparisons" (tex 1901–1913).

In the marked cover the flat matrix is the identity of `V` (tex 2202–2203); what the charts
provide is the bounded comparison of the Hodge norms at the two returning endpoints
`a_{-l_j} p`, `a_{-l_j} p'` (field `comp`), along arbitrarily late returns (`l`, `tendsto_l`).
(That such returns exist almost surely is `ae_lateCompactReturns`; the comparison is flat
geometry and Hodge continuity on the return chart.) -/
structure SecondRowCharts (p p' : G.Mt) where
  /-- The late backward integer return times of `p` -/
  l : ℕ → ℕ
  /-- "arbitrarily late" -/
  tendsto_l : Tendsto l atTop atTop
  /-- (G) the comparison constant of the return chart -/
  C : ℝ
  /-- (G) "up to bounded endpoint comparisons": the Hodge norm at `a_{-l_j} p` is at most `C`
  times the Hodge norm at `a_{-l_j} p'` (squared, absolute coordinates) -/
  comp : ∀ (j : ℕ) (a : Fin G.V.N → ℝ),
    a ⬝ᵥ (G.hodgeG (SL2.aSL (-(l j : ℝ)) • p) *ᵥ a) ≤
      C * a ⬝ᵥ (G.hodgeG (SL2.aSL (-(l j : ℝ)) • p') *ᵥ a)

variable {G}

end SecondRow

end Cover

end Thm18

end RationalBilliards
