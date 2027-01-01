/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Lemma52_FullKernel
import RationalBilliards.Statements.Sec05_Lemma55_CompactEndpoints_Growth
import RationalBilliards.Statements.Sec11_Lemmas112_114

/-!
# Consequence (2) of Lemma 5.5: the multiplicative ergodic theorem in both relative norms

Paper, tex 1839-1847: "Under the affine measure, the one-step logarithmic bounds imply the
multiplicative ergodic theorem in both relative norms.  Their growth rates agree at regular points,
by recurrence to a compact set where the norms are uniformly equivalent.  The triangular cocycle
adds precisely `r` zero exponents."

* `relMultiplicity`: the exponents of the relative cocycle on `π⁻¹ B`, with multiplicities;
* `Setting.integrable_logPlus`: the integrability that the one-step bounds of Lemma 5.2 give;
* `Setting.ergodic_theorem_relative`: the statement.

"`M_i` is the sum of the largest `i` exponents" is `Setting.Mrate_eq` in
`Statements/Sec05_Lemma55_CompactEndpoints_Growth.lean`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Ruelle79 (METData METStatement iter iterZ logPlusNorm)
open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle

section Multiplicity

open OseledetsAE Ruelle79 StageRelV6 StageRelV7 FrameDensity Sat6

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **the exponents on `π⁻¹ B`** (tex 1842-1844): the multiplicity of a number `t` as an exponent of
the relative cocycle is the number of `l`, `1 ≤ l ≤ 2n`, with `λ_l = Λ_l - Λ_{l-1} = t`, and `r`
more for `t = 0`.  The proof is the count of slow vectors of `Sat6.relSpectrum_of_bSpectrum`. -/
theorem relMultiplicity (hMET : METStatement) (G : Cover (g := g) (κ := κ) μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) {Λ : ℕ → ℝ} (hB : BSpectrum G Λ)
    (D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
      (G.relCocycle.M (SL2.aSL 1))) :
    ∀ᵐ x ∂μ, ∀ t : ℝ,
      ∑ r ∈ (Finset.range (D.s x)).filter (fun r => D.lam x r = t), finrank ℝ (D.W x r) =
        ((Finset.Icc 1 (G.V.N - 2)).filter fun l => Λ l - Λ (l - 1) = t).card +
          if t = 0 then G.V.r else 0 := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨DB⟩ := G.nonempty_metData hMET hμ
  have hΔ : ∀ᵐ x ∂μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
  have hΔB : ∀ᵐ x ∂μ, x ∈ DB.Δ := by rw [ae_iff]; exact DB.null_compl
  filter_upwards [hΔ, hΔB, hB.simple DB, hB.topSum DB] with x hx hxB hs htop
  -- the basis of `B`
  obtain ⟨EB, ρB, hEB, hρB, hEWB, hgroupB, hspanB⟩ := OseledetsAE.exists_adapted_basis DB hxB
  set b : Fin (G.V.N - 2) → ℝ := fun i => DB.lam x (ρB i) with hb
  -- the basis of `𝓑`
  obtain ⟨E, ρr, hE, hρs, hEW, hgroup, -⟩ := OseledetsAE.exists_adapted_basis D hx
  set a : Fin (G.V.N - 2 + G.V.r) → ℝ := fun i => D.lam x (ρr i) with ha
  have hcolne : ∀ {k : ℕ} {F : Matrix (Fin k) (Fin k) ℝ}, F.det ≠ 0 → ∀ i,
      (fun r => F r i) ≠ 0 := by
    intro k F hF i h0
    have hFinj : Function.Injective F.mulVec := Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hF))
    have h1 : F *ᵥ Pi.single i 1 = F *ᵥ 0 := by
      rw [Matrix.mulVec_single_one, Matrix.mulVec_zero]
      exact h0
    have h2 := congrFun (hFinj h1) i
    simp at h2
  have hrate : ∀ i, Tendsto (fun k : ℕ => Real.log (Ruelle79.eucl
      (G.relCocycle.M (SL2.aSL (k : ℝ)) x *ᵥ fun r => E r i)) / k) atTop (𝓝 (a i)) := by
    intro i
    refine (D.rate_nat hx (hEW i) (hcolne hE i)).congr fun k => ?_
    have e : iter (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
        (G.relCocycle.M (SL2.aSL 1)) k x = G.relCocycle.M (SL2.aSL (k : ℝ)) x :=
      G.iter_relM x k
    rw [e]
  have hbwd : ∀ i, Tendsto (fun k : ℕ => Real.log (Ruelle79.eucl
      (G.relCocycle.M (SL2.aSL (-(k : ℝ))) x *ᵥ fun r => E r i)) / k) atTop (𝓝 (-a i)) := by
    intro i
    have h := (D.rate_atBot x hx (ρr i) _ (hEW i) (hcolne hE i)).comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℤ)))
    refine h.neg.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [G.iterZ_neg_relM x k]
    push_cast
    rw [div_neg, neg_neg]
  have hsuma : ∑ i, a i ≤ 0 := by
    have h := OseledetsAE.sum_rates_nonneg (fun k => G.relCocycle.M (SL2.aSL (-(k : ℝ))) x)
      (fun k => G.abs_det_relM _ x) E hE (fun i => -a i) hbwd
    simp only [Finset.sum_neg_distrib] at h
    linarith
  have hrateB : ∀ i, Tendsto (fun k : ℕ => Real.log (Ruelle79.eucl
      (G.balCocycle (SL2.aSL (k : ℝ)) x *ᵥ fun r => EB r i)) / k) atTop (𝓝 (b i)) := by
    intro i
    refine (DB.rate_nat hxB (hEWB i) (hcolne hEB i)).congr fun k => ?_
    have e : iter (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
        (G.balCocycle (SL2.aSL 1)) k x = G.balCocycle (SL2.aSL (k : ℝ)) x :=
      G.iter_balCocycle x k
    rw [e]
  have hsumb : 0 ≤ ∑ i, b i :=
    OseledetsAE.sum_rates_nonneg (fun k => G.balCocycle (SL2.aSL (k : ℝ)) x)
      (fun k => abs_det_balCocycle G _ x) EB hEB b hrateB
  -- the comparison list: the exponents of `B` and `r` zeros
  set c : Fin (G.V.N - 2 + G.V.r) → ℝ := Fin.append b 0 with hc
  have hsumc : ∑ i, c i = ∑ i, b i := by
    rw [Fin.sum_univ_add]
    simp [hc]
  have hcountc : ∀ (p : ℝ → Prop) [DecidablePred p] (f : ℝ → ℝ),
      ∑ i ∈ Finset.univ.filter (fun i => p (c i)), f (c i) =
        ∑ i ∈ Finset.univ.filter (fun i => p (b i)), f (b i) +
          if p 0 then (G.V.r : ℝ) * f 0 else 0 := by
    intro p _ f
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by simp only [hc, Fin.append_left]
    · simp only [hc, Fin.append_right, Pi.zero_apply]
      split_ifs with h <;> simp
  have hcardc : ∀ θ, ((Finset.univ.filter fun i => c i ≤ θ).card : ℝ) =
      (Finset.univ.filter fun i => b i ≤ θ).card + if (0 : ℝ) ≤ θ then (G.V.r : ℝ) else 0 := by
    intro θ
    have h := hcountc (fun t => t ≤ θ) fun _ => 1
    simpa using h
  -- counting the exponents below a threshold
  have hEinj : Function.Injective E.mulVec := Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hE))
  have hli : LinearIndependent ℝ E.col := Matrix.mulVec_injective_iff.1 hEinj
  have hcount : ∀ θ, (Finset.univ.filter fun i => a i ≤ θ).card ≤
      (Finset.univ.filter fun i => c i ≤ θ).card := by
    intro θ
    set F := Submodule.span ℝ (Set.range (E.col ∘ (Subtype.val : {i // a i ≤ θ} → _))) with hF
    have hFdim : finrank ℝ F = (Finset.univ.filter fun i => a i ≤ θ).card := by
      rw [hF, finrank_span_eq_card (hli.comp _ Subtype.val_injective), Fintype.card_subtype]
    have hmapF : F ≤ (slowSub G θ x).comap (pi0 G) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      change pi0 G (fun r => E r i) ∈ G.slowB θ x
      refine G.mem_slowB_of_nat fun ε hε => ⟨1, ?_⟩
      filter_upwards [(hrate i).eventually (gt_mem_nhds (show a i < θ + ε by linarith)),
        eventually_gt_atTop 0] with k hk hk0
      have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
      rw [one_mul, ← pi0_relArel]
      refine (eucl_pi0_le G _).trans ?_
      rw [relArel_apply]
      rcases (Ruelle79.eucl_nonneg
        (G.relCocycle.M (SL2.aSL (k : ℝ)) x *ᵥ fun r => E r i)).lt_or_eq with hpos | hz
      · rw [div_lt_iff₀ hk'] at hk
        rw [← Real.log_le_iff_le_exp hpos]
        exact hk.le
      · rw [← hz]; exact (Real.exp_pos _).le
    -- rank and kernel of the restriction of `π`
    let φ : F →ₗ[ℝ] slowSub G θ x := (pi0 G).restrict hmapF
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have h1 : finrank ℝ (LinearMap.range φ) ≤ (Finset.univ.filter fun i => b i ≤ θ).card :=
      (Submodule.finrank_le _).trans (finrank_slowSub_le G DB hxB hspanB θ)
    have hkerval : ∀ v : LinearMap.ker φ, pi0 G ((v : F) : Vrel G) = 0 := fun v =>
      congrArg Subtype.val (LinearMap.mem_ker.1 v.2)
    have h2 : (finrank ℝ (LinearMap.ker φ) : ℝ) ≤ if (0 : ℝ) ≤ θ then (G.V.r : ℝ) else 0 := by
      split_ifs with hθ
      · let ψ : LinearMap.ker φ →ₗ[ℝ] LinearMap.ker (pi0 G) :=
          LinearMap.codRestrict _ (F.subtype.comp (Submodule.subtype _)) fun v =>
            LinearMap.mem_ker.2 (hkerval v)
        have hψ : Function.Injective ψ := fun u v h =>
          Subtype.ext (Subtype.ext (congrArg (fun w : LinearMap.ker (pi0 G) => (w : Vrel G)) h))
        exact_mod_cast (LinearMap.finrank_le_finrank_of_injective hψ).trans
          (finrank_ker_pi0_le G)
      · have hFf : F ≤ fwdSub G x := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨⟨i, hi⟩, rfl⟩
          exact Cover.mem_fwdSub_of_rate (show a i < 0 by linarith) (hrate i)
        have h3 : LinearMap.ker φ = ⊥ := by
          rw [eq_bot_iff]
          intro v hv
          have h4 : pi0 G (v : Vrel G) = 0 := hkerval ⟨v, hv⟩
          obtain ⟨δ, hδ, C, hC⟩ := mem_fwdSub.1 (hFf v.2)
          have h5 : ∀ k : ℕ, ‖(v : Vrel G)‖ ≤ C * Real.exp (-(δ * k)) := fun k => by
            have := hC k
            rwa [relArel_of_pi0_eq_zero G _ x h4] at this
          have h6 : Tendsto (fun k : ℕ => C * Real.exp (-(δ * (k : ℝ)))) atTop (𝓝 (C * 0)) :=
            (Real.tendsto_exp_neg_atTop_nhds_zero.comp
              (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)).const_mul C
          have h7 : ‖(v : Vrel G)‖ ≤ C * 0 := ge_of_tendsto' h6 h5
          rw [mul_zero] at h7
          exact (Submodule.mem_bot ℝ).2 (Subtype.ext (norm_le_zero_iff.1 h7))
        rw [h3, finrank_bot, Nat.cast_zero]
    have h8 : ((Finset.univ.filter fun i => a i ≤ θ).card : ℝ) ≤
        (Finset.univ.filter fun i => c i ≤ θ).card := by
      rw [hcardc θ, ← hFdim, ← hrk]
      push_cast
      exact add_le_add (by exact_mod_cast h1) h2
    exact_mod_cast h8
  obtain ⟨e, he⟩ := exists_perm_of_count_le a c hcount (by rw [hsumc]; linarith)
  have htransfer : ∀ (p : ℝ → Prop) [DecidablePred p] (f : ℝ → ℝ),
      ∑ i ∈ Finset.univ.filter (fun i => p (a i)), f (a i) =
        ∑ i ∈ Finset.univ.filter (fun i => p (c i)), f (c i) := by
    intro p _ f
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ => by rw [he i]
  have hfr : ∀ r < G.V.N - 2, finrank ℝ (DB.W x r) = 1 := Cover.finrank_W_eq_one DB hxB hs
  have hlam : ∀ r < G.V.N - 2, DB.lam x r = Λ (G.V.N - 2 - r) - Λ (G.V.N - 2 - 1 - r) :=
    fun r hr => lam_eq_of_topSum (DB.lam x) Λ htop hr
  intro t
  have h1 := hgroup (fun r => D.lam x r = t) fun _ => 1
  have h2 := htransfer (fun s => s = t) fun _ => 1
  have h3 := hcountc (fun s => s = t) fun _ => 1
  have h4 := hgroupB (fun r => DB.lam x r = t) fun _ => 1
  have h5 : ∑ r ∈ (Finset.range (DB.s x)).filter (fun r => DB.lam x r = t),
      (finrank ℝ (DB.W x r) : ℝ) * 1 =
        ((Finset.Icc 1 (G.V.N - 2)).filter fun l => Λ l - Λ (l - 1) = t).card := by
    rw [hs, Finset.sum_congr rfl fun r hr => by
      rw [hfr r (Finset.mem_range.1 (Finset.mem_filter.1 hr).1), Nat.cast_one, one_mul]]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun r _ => G.V.N - 2 - r) (fun r hr => ?_) (fun r hr r' hr' h => ?_)
      (fun l hl => ?_)
    · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hr
      rw [Finset.mem_range] at h5
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      rw [← h6, hlam r h5]
      congr 2; omega
    · have h5 := Finset.mem_range.1 (Finset.mem_filter.1 hr).1
      have h6 := Finset.mem_range.1 (Finset.mem_filter.1 hr').1
      omega
    · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hl
      rw [Finset.mem_Icc] at h5
      refine ⟨G.V.N - 2 - l, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩, by
        omega⟩
      rw [hlam _ (by omega), ← h6]
      congr 2 <;> omega
  have h6 : ((∑ r ∈ (Finset.range (D.s x)).filter (fun r => D.lam x r = t),
      finrank ℝ (D.W x r) : ℕ) : ℝ) =
        (((Finset.Icc 1 (G.V.N - 2)).filter fun l => Λ l - Λ (l - 1) = t).card : ℝ) +
          if t = 0 then (G.V.r : ℝ) else 0 := by
    rw [← h5]
    simp only [mul_one] at h1 h2 h3 h4 ⊢
    push_cast
    rw [← h1, ← h4]
    refine (h2.trans h3).trans ?_
    simp only [eq_comm (a := (0 : ℝ)) (b := t)]
    rfl
  have h7 : ((if t = 0 then G.V.r else 0 : ℕ) : ℝ) = if t = 0 then (G.V.r : ℝ) else 0 := by
    split_ifs <;> simp
  rw [← h7] at h6
  exact_mod_cast h6

end Multiplicity

/-! ### The cocycles along integer times -/

section Cocycle

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {d r : ℕ} (Q : RelCocycle Ω d r)

theorem relM_measurable (h : SL(2, ℝ)) : Measurable (Q.M h) := by
  refine measurable_pi_iff.2 fun p => measurable_pi_iff.2 fun q => ?_
  have hA := Q.A_meas h
  have hC := Q.C_meas h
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

theorem relM_isUnit_det (h : SL(2, ℝ)) (x : Ω) : IsUnit (Q.M h x).det := by
  rw [RelCocycle.M, RelPlanes.det_extMat]
  exact isUnit_det_of_symp Q.J_orth (Q.A_symp _ _)

theorem relM_inv (t : ℝ) (x : Ω) :
    (Q.M (SL2.aSL t) x)⁻¹ = Q.M (SL2.aSL (-t)) (SL2.aSL t • x) := by
  have e := RelCocycle.M_mul Q (SL2.aSL (-t)) (SL2.aSL t) x
  rw [SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, RelCocycle.M_one] at e
  exact Matrix.inv_eq_left_inv e.symm

/-- the iterates over `a_σ` are the cocycle at the times `n σ` -/
theorem relM_iter (σ : ℝ) (x : Ω) : ∀ n : ℕ,
    iter (fun y : Ω => SL2.aSL σ • y) (Q.M (SL2.aSL σ)) n x = Q.M (SL2.aSL (n * σ)) x
  | 0 => by simp [iter, SL2.aSL_zero, RelCocycle.M_one]
  | n + 1 => by
    have hit : ∀ k : ℕ, (fun y : Ω => SL2.aSL σ • y)^[k] x = SL2.aSL (k * σ) • x := by
      intro k
      induction k with
      | zero => simp [SL2.aSL_zero]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, smul_smul, SL2.aSL_mul]
        congr 2; push_cast; ring
    rw [iter, relM_iter σ x n, hit, ← RelCocycle.M_mul, SL2.aSL_mul]
    congr 2; push_cast; ring

end Cocycle

/-- exponential tails of `log ‖f‖` give `log⁺ ‖f‖ ∈ L¹` -/
theorem integrable_logPlusNorm_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {f : Ω → Matrix (Fin d) (Fin d) ℝ} (hf : Measurable f) {C c : ℝ}
    (hc : 0 < c) (h : ∀ t : ℝ, 0 ≤ t → μ {x | t < Real.log (entrySum (f x))} ≤
      ENNReal.ofReal (C * Real.exp (-c * t))) : Integrable (fun x => logPlusNorm (f x)) μ := by
  have hm : Measurable fun x => logPlusNorm (f x) := Ruelle79.measurable_logPlusNorm_comp hf
  have h0 : ∀ x, 0 ≤ logPlusNorm (f x) := fun x => Real.log_nonneg (le_max_left _ _)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0),
    lintegral_eq_lintegral_meas_lt μ (ae_of_all _ h0) hm.aemeasurable]
  have hint : IntegrableOn (fun t : ℝ => C * Real.exp (-c * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0).const_mul C
  refine lt_of_le_of_lt (setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht => ?_))
    (lt_of_le_of_lt (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (le_abs_self _))
      ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => abs_nonneg _)).1 hint.abs.2))
  have ht0 : (0 : ℝ) < t := ht
  refine le_trans (measure_mono fun x hx => ?_) (h t ht0.le)
  have hx' : t < Real.log (max 1 (entrySum (f x))) := hx
  rcases le_total (entrySum (f x)) 1 with h1 | h1
  · rw [max_eq_left h1, Real.log_one] at hx'
    exact absurd hx' (not_lt.2 ht0.le)
  · rw [max_eq_right h1] at hx'
    exact hx'

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {R : ℕ} (c : S.KallCoord R)

/-- **"the one-step logarithmic bounds"** for the cocycle in the ambient norm: under the affine
measure `log⁺` of the norms of the transport at the times `±1` and of its inverse is integrable -/
theorem integrable_logPlus {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Integrable (fun Z => logPlusNorm ((relFull c).M (SL2.aSL σ) Z)) S.μ ∧
    Integrable (fun Z => logPlusNorm ((relFull c).M (SL2.aSL σ) Z)⁻¹) S.μ := by
  have := S.isProb
  have := S.coverFacts
  have hinv : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus S.P.A) S.μ :=
    S.hμ.affine.smulInvariantMeasure_sl2
  obtain ⟨C, c', hc, h⟩ := lemma_5_2_tails_full c S.initial_μ
  have e0 : (fun y : unitAreaLocus S.P.A => SL2.aSL (-0) • y) = id := by
    funext y; simp [SL2.aSL_zero]
  have h1 : ∀ t : ℝ, 0 ≤ t → S.μ {Z | t < Real.log (entrySum ((relFull c).M (SL2.aSL (-1)) Z))} ≤
      ENNReal.ofReal (C * Real.exp (-c' * t)) := fun t ht => by
    have := (h 0 le_rfl t ht).1
    rwa [e0, Measure.map_id] at this
  have h2 : ∀ t : ℝ, 0 ≤ t → S.μ {Z | t < Real.log (entrySum ((relFull c).M (SL2.aSL 1) Z))} ≤
      ENNReal.ofReal (C * Real.exp (-c' * t)) := fun t ht => by
    have := (h 0 le_rfl t ht).2
    rw [e0, Measure.map_id] at this
    rw [← measure_preimage_smul S.μ (SL2.aSL (-1))]
    exact this
  have hσt : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ t : ℝ, 0 ≤ t →
      S.μ {Z | t < Real.log (entrySum ((relFull c).M (SL2.aSL σ) Z))} ≤
        ENNReal.ofReal (C * Real.exp (-c' * t)) := by
    rintro σ (rfl | rfl)
    exacts [h2, h1]
  refine ⟨integrable_logPlusNorm_of_tail (relM_measurable _ _) hc (hσt hσ), ?_⟩
  have hm : Measurable fun Z : unitAreaLocus S.P.A => ((relFull c).M (SL2.aSL σ) Z)⁻¹ := by
    simp only [relM_inv]
    exact (relM_measurable _ _).comp (measurable_const_smul _)
  refine integrable_logPlusNorm_of_tail (C := C) hm hc fun t ht => ?_
  have h3 := hσt (σ := -σ) (by rcases hσ with rfl | rfl <;> simp) t ht
  rw [← measure_preimage_smul S.μ (SL2.aSL σ)] at h3
  refine le_trans (le_of_eq ?_) h3
  congr 1
  ext Z
  simp only [relM_inv, mem_preimage, Set.mem_ofPred_eq]

/-- the kernel coordinate of the ambient norm does not depend on the marking -/
theorem ambRes_deck (γ : S.I.G.Γ) (p : S.I.G.Mt) (w : Fin S.I.G.V.dV → ℝ) :
    ambRes c (γ • p) (S.I.G.ρ γ w) = ambRes c p w := by
  obtain ⟨T, hT, hK, h, -⟩ :=
    Sat11Top.HarmData.harm_deck S.deckM S.I.G.pr_deck γ p (S.I.G.V.absP w) 0
  rw [S.I.G.absP_ρ, S.I.G.V.absP_vec] at h
  obtain ⟨f, hf⟩ := S.inc_sub_harmR_mem p w
  change c.pA (S.per.inc (S.I.G.ρ γ w) - S.harmR (γ • p) (S.I.G.V.absP (S.I.G.ρ γ w))) =
    c.pA (S.per.inc w - S.harmR p (S.I.G.V.absP w))
  rw [S.I.G.absP_ρ, S.harmR_eq, ← h, ← hT, ← map_sub, ← S.harmR_eq, ← hf, hK]

/-- **the two cocycles are the same transport**: `ambM` maps the coordinates of the `J` norm to the
coordinates of the ambient norm, and commutes with the transports -/
theorem ambM_relM (h : SL(2, ℝ)) {Z : unitAreaLocus S.P.A} (hZ : Z ∈ S.I.G.good) :
    ambM c (h • Z) * S.I.G.relCocycle.M h Z = (relFull c).M h Z * ambM c Z := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  obtain ⟨α, z, hv⟩ : ∃ α z, (Pi.single j 1 : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) =
      Fin.append α z :=
    ⟨fun i => (Pi.single j 1 : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) (Fin.castAdd _ i),
      fun i => (Pi.single j 1 : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) (Fin.natAdd _ i), by
      funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp⟩
  rw [hv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ambM_mulVec, RelCocycle.M, RelCocycle.M,
    extMat_mulVec, extMat_mulVec, ambM_mulVec]
  change Fin.append (S.I.G.balCocycle h Z *ᵥ α) _ = Fin.append (S.I.G.balCocycle h Z *ᵥ α) _
  congr 1
  have h1 := S.I.G.transport_harmonic h hZ α z
  have h2 : S.I.harmVec (h • Z) (S.I.G.balCocycle h Z *ᵥ α) (S.I.G.relCocycle.C h Z *ᵥ α + z) =
      S.I.G.ρ (S.I.G.deckElt h Z)⁻¹ (S.I.harmVec Z α z) := by
    rw [StratumInputs.harmVec, StratumInputs.harmVec, h1]
    congr 2
    exact add_comm _ _
  change ambRes c (S.I.G.sec (h • Z)) (S.I.harmVec (h • Z) (S.I.G.balCocycle h Z *ᵥ α)
    (S.I.G.relCocycle.C h Z *ᵥ α + z)) = _
  rw [h2, S.I.G.sec_smul_eq h hZ, ambRes_deck]
  have habs : S.I.G.V.absP (S.I.harmVec Z α z) = S.I.G.bframe (S.I.G.sec Z) *ᵥ α := by
    rw [StratumInputs.harmVec, S.I.G.V.absP_vec]
  change c.pA (S.per.inc _ - S.harmR _ (S.I.G.V.absP _)) =
    FullKernel.shearAll c.pA S.harmR h Z *ᵥ α +
      c.pA (S.per.inc _ - S.harmR _ (S.I.G.V.absP _))
  rw [habs, FullKernel.shearAll, ite_eq_left hZ, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    FullKernel.hAll_mulVec, FullKernel.hAll_mulVec, map_sub, map_sub]
  abel

/-- two sequences of vectors whose logarithms differ by a bounded amount infinitely often have the
same exponential growth rate, if both rates exist -/
theorem rate_unique_of_frequently {f h : ℕ → ℝ} {a b B : ℝ}
    (hf : Tendsto (fun j : ℕ => f j / j) atTop (𝓝 a))
    (hh : Tendsto (fun j : ℕ => h j / j) atTop (𝓝 b)) (hB : ∃ᶠ j in atTop, |f j - h j| ≤ B) :
    a = b := by
  by_contra hne
  have hd : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hne)
  have h1 : Tendsto (fun j : ℕ => |f j / j - h j / j|) atTop (𝓝 |a - b|) := (hf.sub hh).abs
  have h2 : Tendsto (fun j : ℕ => B / (j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat B
  have h3 := h1.eventually (lt_mem_nhds (half_lt_self hd))
  have h4 := h2.eventually (gt_mem_nhds (half_pos hd))
  obtain ⟨j, hj, h5, h6, h7⟩ := (hB.and_eventually (h3.and (h4.and (eventually_gt_atTop 0)))).exists
  have hj0 : (0 : ℝ) < j := by exact_mod_cast h7
  rw [← sub_div, abs_div, abs_of_pos hj0] at h5
  have := div_le_div_of_nonneg_right hj hj0.le
  linarith

/-- **Consequence (2) of Lemma 5.5** (tex 1839-1847): "Under the affine measure, the one-step
logarithmic bounds imply the multiplicative ergodic theorem in both relative norms.  Their growth
rates agree at regular points, by recurrence to a compact set where the norms are uniformly
equivalent.  The triangular cocycle adds precisely `r` zero exponents."

`D` is the multiplicative ergodic theorem (`METData`: the exponents `D.lam Z 0 < D.lam Z 1 < …`, the
splitting `D.W Z r` of `π⁻¹ B`, its measurability and invariance, the rates in both directions of
time) for the transport of `π⁻¹ B` over `a_1`, in the coordinates of the `J` norm.  For `μ`-almost
every `Z`:

1. the exponents with their multiplicities are `λ_1, …, λ_{2n}` and `r` zeros;
2. a vector `u ≠ 0` of the summand `D.W Z r` has the growth rate `±D.lam Z r` along `a_{±j}`,
   `j → ∞`, in the `J` norm, and it has the same rates in the ambient harmonic norm, `|ambM c Z u|`
   (`ambM_norm`).  So the same splitting and the same exponents serve for the ambient norm.

The paper's proof is the one used: in the ambient norm the rates exist by the multiplicative
ergodic theorem for the cocycle with the kernel `K_all`, and they agree by recurrence.

The hypotheses of Lemma 5.5 for the measure `μ` itself are taken from `Setting.initial_μ`, whose
proof uses Theorem 1.10.  In the paper they are known before (tex 1312–1318).  This is not circular:
the proof of Theorem 1.10 does not use this statement. -/
theorem ergodic_theorem_relative :
    ∃ D : METData S.μ (MeasurableEquiv.smul (SL2.aSL 1) :
        unitAreaLocus S.P.A ≃ᵐ unitAreaLocus S.P.A) (S.I.G.relCocycle.M (SL2.aSL 1)),
      ∀ᵐ Z ∂S.μ, Z ∈ D.Δ ∧
        (∀ t : ℝ, ∑ r ∈ (Finset.range (D.s Z)).filter (fun r => D.lam Z r = t),
            finrank ℝ (D.W Z r) =
          ((Finset.Icc 1 S.dimB).filter fun l => S.lam l = t).card +
            if t = 0 then S.I.G.V.r else 0) ∧
        ∀ r, ∀ u ∈ D.W Z r, u ≠ 0 →
          (Tendsto (fun j : ℕ => Real.log (Ruelle79.eucl
              (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z *ᵥ u)) / j) atTop (𝓝 (D.lam Z r)) ∧
            Tendsto (fun j : ℕ => Real.log (Ruelle79.eucl
              (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Z *ᵥ u)) / j) atTop (𝓝 (-D.lam Z r))) ∧
          (Tendsto (fun j : ℕ => Real.log (Ruelle79.eucl (ambM c (SL2.aSL (j : ℝ) • Z) *ᵥ
              (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z *ᵥ u))) / j) atTop (𝓝 (D.lam Z r)) ∧
            Tendsto (fun j : ℕ => Real.log (Ruelle79.eucl (ambM c (SL2.aSL (-(j : ℝ)) • Z) *ᵥ
              (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Z *ᵥ u))) / j) atTop
                (𝓝 (-D.lam Z r))) := by
  classical
  have := S.isProb
  have := S.coverFacts
  have hinv : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus S.P.A) S.μ :=
    S.hμ.affine.smulInvariantMeasure_sl2
  have hlc : LocallyCompactSpace (unitAreaLocus S.P.A) :=
    Sheets717.locallyCompact_base (κ := κ) (g := g)
  have hpres : ∀ σ : ℝ, MeasurePreserving (MeasurableEquiv.smul (SL2.aSL σ) :
      unitAreaLocus S.P.A ≃ᵐ unitAreaLocus S.P.A) S.μ S.μ := fun σ =>
    ⟨(MeasurableEquiv.smul (SL2.aSL σ)).measurable, Thm18.hinvR_of_affine (g := g) (κ := κ) S.μ
      S.hμ.affine _⟩
  have O := S.relOselA
  obtain ⟨D⟩ := S.I.G.nonempty_metData_rel S.T.hMET S.hμ.affine O.int_pos O.int_neg
  -- the ergodic theorem in the ambient norm, in each direction of time
  have hamb : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ᵐ Z ∂S.μ, ∀ w : Fin (S.I.G.V.N - 2 + R) → ℝ, w ≠ 0 →
      ∃ a : ℝ, Tendsto (fun j : ℕ => Real.log (Ruelle79.eucl
        ((relFull c).M (SL2.aSL (j * σ)) Z *ᵥ w)) / j) atTop (𝓝 a) := by
    intro σ hσ
    obtain ⟨D'⟩ := S.T.hMET (unitAreaLocus S.P.A) S.μ _ (hpres σ) _ ((relFull c).M (SL2.aSL σ))
      (relM_measurable _ _) (relM_isUnit_det _ _) (integrable_logPlus c hσ).1
      (integrable_logPlus c hσ).2
    have hΔ : ∀ᵐ x ∂S.μ, x ∈ D'.Δ := by rw [ae_iff]; exact D'.null_compl
    filter_upwards [hΔ] with Z hZ w hw
    obtain ⟨r0, -, -, -, hrate⟩ := D'.exists_rate hZ hw
    refine ⟨D'.lam Z r0, hrate.congr fun j => ?_⟩
    have e : iter (MeasurableEquiv.smul (SL2.aSL σ) : unitAreaLocus S.P.A ≃ᵐ unitAreaLocus S.P.A)
        ((relFull c).M (SL2.aSL σ)) j Z = (relFull c).M (SL2.aSL (j * σ)) Z :=
      relM_iter (relFull c) σ Z j
    rw [e]
  -- recurrence in each direction of time
  have hrec : ∀ σ : ℝ, ∀ᵐ Z ∂S.μ, ∀ s ∈ 𝓝 Z, ∃ᶠ j : ℕ in atTop, SL2.aSL (j * σ) • Z ∈ s := by
    intro σ
    filter_upwards [Ruelle79.ae_frequently_mem_nhds (hpres σ)] with Z hZ s hs
    refine (hZ s hs).mono fun j hj => ?_
    have hit : ∀ k : ℕ, (MeasurableEquiv.smul (SL2.aSL σ) :
        unitAreaLocus S.P.A ≃ᵐ unitAreaLocus S.P.A)^[k] Z = SL2.aSL (k * σ) • Z := by
      intro k
      induction k with
      | zero => simp [SL2.aSL_zero]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        change SL2.aSL σ • SL2.aSL (k * σ) • Z = _
        rw [smul_smul, SL2.aSL_mul]
        congr 2; push_cast; ring
    rwa [hit] at hj
  obtain ⟨F, hF⟩ := exists_ambM_leftInverse c
  have hΔ : ∀ᵐ x ∂S.μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
  refine ⟨D, ?_⟩
  filter_upwards [hΔ, relMultiplicity S.T.hMET S.I.G S.hμ.affine
    (Sat6.bSpectrum_of_rates S.I S.hμ.affine) D, hamb (Or.inl rfl), hamb (Or.inr rfl), hrec 1,
    hrec (-1), S.initial_μ.ae_good] with Z hZ hmult hap han hrp hrn hgood
  refine ⟨hZ, hmult, fun r u hu hu0 => ?_⟩
  have hp : Tendsto (fun j : ℕ => Real.log (Ruelle79.eucl
      (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z *ᵥ u)) / j) atTop (𝓝 (D.lam Z r)) := by
    refine (D.rate_nat hZ hu hu0).congr fun j => ?_
    have e : iter (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus S.P.A ≃ᵐ unitAreaLocus S.P.A)
        (S.I.G.relCocycle.M (SL2.aSL 1)) j Z = S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z :=
      S.I.G.iter_relM Z j
    rw [e]
  have hn : Tendsto (fun j : ℕ => Real.log (Ruelle79.eucl
      (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Z *ᵥ u)) / j) atTop (𝓝 (-D.lam Z r)) := by
    refine (D.rate_neg_nat hZ hu hu0).congr fun j => ?_
    rw [S.I.G.iterZ_neg_relM Z j]
  -- a compact neighbourhood of `Z`
  obtain ⟨K, hK, hKZ⟩ := exists_compact_mem_nhds Z
  obtain ⟨B, hB⟩ := exists_ambM_bound c hK
  -- the comparison of the norms at the returns
  have hcmp : ∃ B' : ℝ, ∀ q ∈ K, q ∈ S.I.G.good →
      ∀ v : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ, v ≠ 0 →
        |Real.log (Ruelle79.eucl (ambM c q *ᵥ v)) - Real.log (Ruelle79.eucl v)| ≤ B' := by
    set b₁ : ℝ := ∑ _i : Fin (S.I.G.V.N - 2 + R), ∑ _j : Fin (S.I.G.V.N - 2 + S.I.G.V.r), |B|
    have hb₁ : 0 ≤ b₁ := by positivity
    have hFn := entrySum_nonneg F
    refine ⟨Real.log (1 + b₁) + Real.log (1 + entrySum F), fun q hq hqg v hv => ?_⟩
    have hX : entrySum (ambM c q) ≤ b₁ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (hB q hq hqg i j).trans (le_abs_self _)
    have hv0 : 0 < Ruelle79.eucl v := Ruelle79.eucl_pos hv
    have hw0 : 0 < Ruelle79.eucl (ambM c q *ᵥ v) := Ruelle79.eucl_pos fun h0 => hv (by
      rw [← Matrix.one_mulVec v, ← hF q, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])
    have i1 : Ruelle79.eucl (ambM c q *ᵥ v) ≤ (1 + b₁) * Ruelle79.eucl v :=
      (RelPrefix58.eucl_mulVec_le _ v).trans (mul_le_mul_of_nonneg_right (by linarith) hv0.le)
    have i2 : Ruelle79.eucl v ≤ (1 + entrySum F) * Ruelle79.eucl (ambM c q *ᵥ v) := by
      have := RelPrefix58.eucl_mulVec_le F (ambM c q *ᵥ v)
      rw [Matrix.mulVec_mulVec, hF q, Matrix.one_mulVec] at this
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hw0.le)
    have l1 := Real.log_le_log hw0 i1
    have l2 := Real.log_le_log hv0 i2
    rw [Real.log_mul (by positivity) hv0.ne'] at l1
    rw [Real.log_mul (by positivity) hw0.ne'] at l2
    have l3 : 0 ≤ Real.log (1 + b₁) := Real.log_nonneg (by linarith)
    have l4 : 0 ≤ Real.log (1 + entrySum F) := Real.log_nonneg (by linarith)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨B', hB'⟩ := hcmp
  have hu1 : ambM c Z *ᵥ u ≠ 0 := by
    intro h0
    apply hu0
    rw [← Matrix.one_mulVec u, ← hF Z, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hne : ∀ h : SL(2, ℝ), S.I.G.relCocycle.M h Z *ᵥ u ≠ 0 := fun h h0 =>
    hu0 (S.I.G.injective_relM h Z (by rw [h0, Matrix.mulVec_zero]))
  -- both directions
  have key : ∀ (σ : ℝ) (lam : ℝ), (∀ w : Fin (S.I.G.V.N - 2 + R) → ℝ, w ≠ 0 →
      ∃ a : ℝ, Tendsto (fun j : ℕ => Real.log (Ruelle79.eucl
        ((relFull c).M (SL2.aSL (j * σ)) Z *ᵥ w)) / j) atTop (𝓝 a)) →
      (∀ s ∈ 𝓝 Z, ∃ᶠ j : ℕ in atTop, SL2.aSL (j * σ) • Z ∈ s) →
      Tendsto (fun j : ℕ => Real.log (Ruelle79.eucl
        (S.I.G.relCocycle.M (SL2.aSL (j * σ)) Z *ᵥ u)) / j) atTop (𝓝 lam) →
      Tendsto (fun j : ℕ => Real.log (Ruelle79.eucl (ambM c (SL2.aSL (j * σ) • Z) *ᵥ
        (S.I.G.relCocycle.M (SL2.aSL (j * σ)) Z *ᵥ u))) / j) atTop (𝓝 lam) := by
    intro σ lam h1 h2 h3
    obtain ⟨a, ha⟩ := h1 _ hu1
    have ha' : Tendsto (fun j : ℕ => Real.log (Ruelle79.eucl (ambM c (SL2.aSL (j * σ) • Z) *ᵥ
        (S.I.G.relCocycle.M (SL2.aSL (j * σ)) Z *ᵥ u))) / j) atTop (𝓝 a) := by
      refine ha.congr fun j => ?_
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ambM_relM c _ hgood]
    have hal : a = lam := by
      refine rate_unique_of_frequently ha' h3 (B := B') ((h2 K hKZ).mono fun j hj => ?_)
      exact hB' _ hj ((S.I.G.smul_mem_good_iff _ Z).2 hgood) _ (hne _)
    rwa [hal] at ha'
  refine ⟨⟨hp, hn⟩, ?_, ?_⟩
  · have := key 1 _ hap hrp (by simpa only [mul_one] using hp)
    simpa only [mul_one] using this
  · have := key (-1) _ han hrn (by simpa only [mul_neg, mul_one] using hn)
    simpa only [mul_neg, mul_one] using this

end Setting

end Sat21
end RationalBilliards
