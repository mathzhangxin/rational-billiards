/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Lyapunov.BalancedSpectrumFromGrowth
import RationalBilliards.Sec04_Walks.OseledetsData
import RationalBilliards.Sec04_Walks.FrameDensity
import RationalBilliards.Sec11_Relative.RelativeCocycle

/-!
# The spectrum of the relative cocycle on `𝓑 = π⁻¹B`

`relSpectrum_of_bSpectrum` (tex 4541–4581): the forward contracting space of `𝓑` has dimension `n`,
and the exponents `≥ 0` sum to `Λ_n`. This follows from the spectrum of `B` and the triangular form
of the cocycle ("the exponents on `K` vanish", tex 785–786): for every `θ` the projection `𝓑 → B`
maps the vectors of forward rate `≤ θ` to such vectors, with kernel in `K`, which is `0` for
`θ < 0`.
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat6

/-- two finite families of reals, the first with fewer values below every threshold and not larger
in sum, agree up to a permutation -/
theorem exists_perm_of_count_le {M : ℕ} (a c : Fin M → ℝ)
    (hN : ∀ θ, (Finset.univ.filter fun i => a i ≤ θ).card ≤
      (Finset.univ.filter fun i => c i ≤ θ).card) (hsum : ∑ i, a i ≤ ∑ i, c i) :
    ∃ e : Equiv.Perm (Fin M), ∀ i, a (e i) = c i := by
  classical
  set σ := Tuple.sort a
  set τ := Tuple.sort c
  have hσ : Monotone (a ∘ σ) := Tuple.monotone_sort a
  have hτ : Monotone (c ∘ τ) := Tuple.monotone_sort c
  have hle : ∀ i, c (τ i) ≤ a (σ i) := by
    intro i
    by_contra hlt
    push Not at hlt
    have h1 : (i : ℕ) + 1 ≤ (Finset.univ.filter fun j => a j ≤ a (σ i)).card := by
      have h2 : (Finset.Iic i).image σ ⊆ Finset.univ.filter fun j => a j ≤ a (σ i) := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ (Finset.mem_Iic.1 hk)⟩
      have h3 := Finset.card_le_card h2
      rwa [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic] at h3
    have h4 : (Finset.univ.filter fun j => c j ≤ a (σ i)).card ≤ i := by
      have h2 : (Finset.univ.filter fun j => c j ≤ a (σ i)) ⊆ (Finset.Iio i).image τ := by
        intro j hj
        refine Finset.mem_image.2 ⟨τ.symm j, Finset.mem_Iio.2 ?_, τ.apply_symm_apply j⟩
        by_contra hk
        have h5 : c (τ i) ≤ c (τ (τ.symm j)) := hτ (not_lt.1 hk)
        rw [τ.apply_symm_apply] at h5
        exact absurd (h5.trans (Finset.mem_filter.1 hj).2) (not_le.2 hlt)
      have h3 := Finset.card_le_card h2
      rwa [Finset.card_image_of_injective _ τ.injective, Fin.card_Iio] at h3
    have := hN (a (σ i))
    omega
  have hs1 : ∑ i, a (σ i) = ∑ i, a i := Equiv.sum_comp σ a
  have hs2 : ∑ i, c (τ i) = ∑ i, c i := Equiv.sum_comp τ c
  have heq : ∑ i, c (τ i) = ∑ i, a (σ i) :=
    le_antisymm (Finset.sum_le_sum fun i _ => hle i) (by rw [hs1, hs2]; exact hsum)
  have hpt := (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 heq
  refine ⟨τ.symm.trans σ, fun i => ?_⟩
  have := hpt (τ.symm i) (Finset.mem_univ _)
  rw [τ.apply_symm_apply] at this
  exact this.symm

open OseledetsAE Ruelle79 Dynamics Moduli Thm18 StageRelV6 StageRelV7 FrameDensity

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the slow set of `B` at the threshold `θ` has dimension at most the number of exponents `≤ θ` -/
lemma finrank_slowSub_le (G : Cover (g := g) (κ := κ) μ)
    (D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
      (G.balCocycle (SL2.aSL 1))) {x : unitAreaLocus A} (hx : x ∈ D.Δ)
    {E : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ} {ρr : Fin (G.V.N - 2) → ℕ}
    (hspan : ∀ r < D.s x, ∀ w ∈ D.W x r,
      w ∈ Submodule.span ℝ ((fun i => fun k => E k i) '' {i | ρr i = r})) (θ : ℝ) :
    finrank ℝ (slowSub G θ x) ≤ (Finset.univ.filter fun i => D.lam x (ρr i) ≤ θ).card := by
  classical
  set T := Finset.univ.filter fun i => D.lam x (ρr i) ≤ θ with hT
  have hle : slowSub G θ x ≤ Submodule.span ℝ
      ((T.image fun i => fun k => E k i : Finset (Fin (G.V.N - 2) → ℝ)) : Set _) := by
    intro v hv
    by_cases hv0 : v = 0
    · rw [hv0]; exact Submodule.zero_mem _
    obtain ⟨r0, hr0, hmem, -, hrate⟩ := D.exists_rate hx hv0
    have hrate' : Tendsto (fun n : ℕ =>
        Real.log (Ruelle79.eucl (G.balCocycle (SL2.aSL n) x *ᵥ v)) / n) atTop
          (𝓝 (D.lam x r0)) := by
      refine hrate.congr fun n => ?_
      have e : iter (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
          (G.balCocycle (SL2.aSL 1)) n x = G.balCocycle (SL2.aSL (n : ℝ)) x :=
        G.iter_balCocycle x n
      rw [e]
    have hpos : ∀ n : ℕ, 0 < Ruelle79.eucl (G.balCocycle (SL2.aSL n) x *ᵥ v) := by
      intro n
      refine Ruelle79.eucl_pos fun h0 => hv0 ?_
      refine G.injective_balCocycle (SL2.aSL n) x ?_
      rw [h0, Matrix.mulVec_zero]
    have hr0θ : D.lam x r0 ≤ θ := by
      by_contra h
      exact G.not_mem_slowB_of_rate hpos hrate' (not_le.1 h) hv
    rw [Cover.fwd_eq_iSup_W D hx (by omega)] at hmem
    refine (iSup₂_le fun r hr => ?_ : (⨆ (r : ℕ) (_ : r < r0 + 1), D.W x r) ≤ _) hmem
    intro w hw
    refine Submodule.span_mono ?_ (hspan r (by omega) w hw)
    rintro _ ⟨i, hi, rfl⟩
    have hi' : ρr i = r := hi
    refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, ?_⟩))
    rw [hi']
    rcases (Nat.lt_succ_iff.1 hr).lt_or_eq with h | h
    · exact (D.lam_strictMono x hx r r0 h hr0).le.trans hr0θ
    · rw [h]; exact hr0θ
  exact (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card _).trans
    Finset.card_image_le)

/-- the projection `𝓑 → B` does not increase the Euclidean norm -/
lemma eucl_pi0_le (G : Cover (g := g) (κ := κ) μ) (v : Vrel G) :
    Ruelle79.eucl (pi0 G v) ≤ Ruelle79.eucl v := by
  unfold Ruelle79.eucl
  refine Real.sqrt_le_sqrt ?_
  simp only [dotProduct]
  rw [Fin.sum_univ_add]
  have : 0 ≤ ∑ i : Fin G.V.r, v (Fin.natAdd (G.V.N - 2) i) * v (Fin.natAdd (G.V.N - 2) i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp only [pi0_apply]
  linarith

/-- the kernel of `𝓑 → B` has dimension `r` -/
lemma finrank_ker_pi0_le (G : Cover (g := g) (κ := κ) μ) :
    finrank ℝ (LinearMap.ker (pi0 G)) ≤ G.V.r := by
  let f : LinearMap.ker (pi0 G) →ₗ[ℝ] (Fin G.V.r → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Fin.natAdd (G.V.N - 2))).comp (Submodule.subtype _)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ h
    ext j
    induction j using Fin.addCases with
    | left j => exact congrFun (LinearMap.mem_ker.1 hv) j
    | right j => exact congrFun h j
  have := LinearMap.finrank_le_finrank_of_injective hf
  rwa [finrank_fin_fun] at this

/-- **`RelSpectrum` from `BSpectrum`.** -/
theorem relSpectrum_of_bSpectrum (hMET : METStatement) (G : Cover (g := g) (κ := κ) μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) {Λ : ℕ → ℝ}
    (hB : BSpectrum G Λ) : RelSpectrum G ((G.V.N - 2) / 2) (Λ ((G.V.N - 2) / 2)) := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨DB⟩ := G.nonempty_metData hMET hμ
  obtain ⟨n, hn⟩ := even_of_anti G.V.Jb G.V.Jb_anti G.V.Jb_orth
  have hn2 : (G.V.N - 2) / 2 = n := by omega
  have key : ∀ D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) (G.relCocycle.M (SL2.aSL 1)),
      ∀ᵐ x ∂μ, (∑ r ∈ (Finset.range (D.s x)).filter (fun r => D.lam x r < 0),
          finrank ℝ (D.W x r) = (G.V.N - 2) / 2) ∧
        ∑ r ∈ (Finset.range (D.s x)).filter (fun r => 0 ≤ D.lam x r),
          (finrank ℝ (D.W x r) : ℝ) * D.lam x r = Λ ((G.V.N - 2) / 2) := by
    intro D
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
    -- the exponents of `B`
    have hdet : ∀ x, IsUnit (G.balCocycle (SL2.aSL 1) x).det := fun x =>
      G.isUnit_det_balCocycle _ x
    have hJdet : IsUnit G.V.Jb.det := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      have := congrArg Matrix.det G.V.Jb_orth
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    obtain ⟨-, -, -, hsym, -, -⟩ := DB.simple_basis hdet G.V.Jb hJdet
      (fun y => G.balCocycle_symp _ y) hxB hs
    have hneg : ∀ r < G.V.N - 2, (DB.lam x r < 0 ↔ r < n) := by
      intro r hr
      have h1 := hsym ⟨r, hr⟩
      rw [Fin.val_rev] at h1
      simp only at h1
      constructor
      · intro h
        by_contra hge
        have h2 : DB.lam x (G.V.N - 2 - (r + 1)) < DB.lam x r :=
          DB.lam_strictMono x hxB _ _ (by omega) (by rw [hs]; exact hr)
        linarith
      · intro h
        have h2 : DB.lam x r < DB.lam x (G.V.N - 2 - (r + 1)) :=
          DB.lam_strictMono x hxB _ _ (by omega) (by rw [hs]; omega)
        linarith
    have hfr : ∀ r < G.V.N - 2, finrank ℝ (DB.W x r) = 1 := Cover.finrank_W_eq_one DB hxB hs
    refine ⟨?_, ?_⟩
    · have h1 := hgroup (fun r => D.lam x r < 0) fun _ => 1
      have h2 := htransfer (fun t => t < 0) fun _ => 1
      have h3 := hcountc (fun t => t < 0) fun _ => 1
      have h4 := hgroupB (fun r => DB.lam x r < 0) fun _ => 1
      simp only [lt_irrefl, ite_false, add_zero] at h3
      have h5 : ∑ r ∈ (Finset.range (DB.s x)).filter (fun r => DB.lam x r < 0),
          (finrank ℝ (DB.W x r) : ℝ) * 1 = n := by
        rw [hs]
        have h6 : (Finset.range (G.V.N - 2)).filter (fun r => DB.lam x r < 0) =
            Finset.range n := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨h, h'⟩; exact (hneg r h).1 h'
          · intro h; exact ⟨by omega, (hneg r (by omega)).2 h⟩
        rw [h6, Finset.sum_congr rfl fun r hr => by
          rw [hfr r (by have := Finset.mem_range.1 hr; omega)]]
        simp
      have h7 : (∑ r ∈ (Finset.range (D.s x)).filter (fun r => D.lam x r < 0),
          (finrank ℝ (D.W x r) : ℝ) * 1) = n := by
        rw [← h1, ← h5, ← h4]
        exact h2.trans h3
      rw [hn2]
      simp only [mul_one] at h7
      exact_mod_cast h7
    · have h1 := hgroup (fun r => 0 ≤ D.lam x r) fun r => D.lam x r
      have h2 := htransfer (fun t => 0 ≤ t) fun t => t
      have h3 := hcountc (fun t => 0 ≤ t) fun t => t
      have h4 := hgroupB (fun r => 0 ≤ DB.lam x r) fun r => DB.lam x r
      simp only [le_refl, ite_true, mul_zero, add_zero] at h3
      rw [← h1]
      refine (h2.trans h3).trans (h4.trans ?_)
      rw [hs, hn2, ← htop n (by omega)]
      rw [Finset.sum_congr rfl fun r hr => by
        rw [hfr r (Finset.mem_range.1 (Finset.mem_filter.1 hr).1), Nat.cast_one, one_mul]]
      symm
      refine Finset.sum_bij (fun i _ => G.V.N - 2 - 1 - i) (fun i _ => ?_) (fun i _ j _ h => ?_)
        (fun r hr => ?_) (fun i _ => ?_)
      · have hi := i.2
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
        exact not_lt.1 fun h => by
          have := (hneg _ (by omega)).1 h
          omega
      · have := i.2; have := j.2
        ext; omega
      · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hr
        rw [Finset.mem_range] at h5
        have h7 : ¬ r < n := fun h => absurd ((hneg r h5).2 h) (not_lt.2 h6)
        exact ⟨⟨G.V.N - 2 - 1 - r, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
      · congr 1
        rw [Fin.val_rev, Fin.val_castLE]
        omega
  exact ⟨fun D => (key D).mono fun x h => h.1, fun D => (key D).mono fun x h => h.2⟩

end Sat6
end RationalBilliards
