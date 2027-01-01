/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.HodgeNormDeck
import RationalBilliards.Lyapunov.ChartHodgeFrames

/-!
# Hodge norms and period charts at the return times

The chart comparison of `Lyapunov/ChartSpectrum.lean` (tex 766–773, 812) for the constructed marked
cover,
without the symplectic form on `𝒱_a` and without the Hodge star:

* `eqL`: linear maps that agree on the developed rows near a point agree;
* `chartK`: in a period chart the relative directions in the developed row space are the image of
  `K`
  (from the Hodge norm: a class in the radical of `Ω` is a coboundary);
* `exists_cmp`: the chart distance of a transported vector to the relative directions is comparable
  to its Hodge norm at every return time.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards

namespace Sat19Br

open Dynamics Moduli Thm18 Sat7 Sat15 Sat18Com Sat13

lemma quad_le {T : Type*} [TopologicalSpace T] {N : ℕ} {H : T → Matrix (Fin N) (Fin N) ℝ}
    (hH : Continuous H) (p : T) {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ b : Fin N → ℝ, lam * ‖b‖ ^ 2 ≤ b ⬝ᵥ (H p *ᵥ b)) :
    ∀ᶠ q in 𝓝 p, ∀ b : Fin N → ℝ,
      b ⬝ᵥ (H q *ᵥ b) ≤ 2 * (b ⬝ᵥ (H p *ᵥ b)) ∧
        b ⬝ᵥ (H p *ᵥ b) ≤ 2 * (b ⬝ᵥ (H q *ᵥ b)) := by
  set δ := lam / (2 * ((N : ℝ) * N + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hent : ∀ᶠ q in 𝓝 p, ∀ i j, |H q i j - H p i j| < δ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have hc : Continuous fun q => H q i j :=
      (continuous_apply j).comp ((continuous_apply i).comp hH)
    have := (hc.tendsto p).eventually (Metric.ball_mem_nhds (H p i j) hδpos)
    filter_upwards [this] with q hq
    rwa [Real.dist_eq] at hq
  filter_upwards [hent] with q hq b
  set D := H q - H p with hDdef
  have hD : ∀ i j, |D i j| ≤ δ := fun i j => by
    rw [hDdef, Matrix.sub_apply]; exact (hq i j).le
  have hbi : ∀ i, |b i| ≤ ‖b‖ := fun i => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm b i
  have hrow : ∀ i, |(D *ᵥ b) i| ≤ N * δ * ‖b‖ := fun i => by
    calc |(D *ᵥ b) i| = |∑ j, D i j * b j| := rfl
      _ ≤ ∑ j, |D i j * b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, δ * ‖b‖ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul (hD i j) (hbi j) (abs_nonneg _) hδpos.le
      _ = N * δ * ‖b‖ := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hdiff : |b ⬝ᵥ (H q *ᵥ b) - b ⬝ᵥ (H p *ᵥ b)| ≤
      N * N * δ * ‖b‖ ^ 2 := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    calc |b ⬝ᵥ (D *ᵥ b)| = |∑ i, b i * (D *ᵥ b) i| := rfl
      _ ≤ ∑ i, |b i * (D *ᵥ b) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, ‖b‖ * (N * δ * ‖b‖) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hbi i) (hrow i) (abs_nonneg _) (norm_nonneg _)
      _ = N * N * δ * ‖b‖ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ]; ring
  have hNδ : (N : ℝ) * N * δ ≤ lam / 2 := by
    have hNN : (0 : ℝ) ≤ (N : ℝ) * N := by positivity
    rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hb2 : 0 ≤ ‖b‖ ^ 2 := by positivity
  have h3 : (N : ℝ) * N * δ * ‖b‖ ^ 2 ≤ lam / 2 * ‖b‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hNδ hb2
  have hlb := hlow b
  obtain ⟨h1, h2⟩ := abs_le.1 hdiff
  constructor <;> nlinarith

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable (G : MarkedCover (g := g) (κ := κ) μ)

theorem eq_top_of_eventually (p : G.Mt) (S : Submodule ℝ (Fin G.V₀.dV → ℝ))
    (h : ∀ᶠ q in 𝓝 p, (G.dev q).1 ∈ S) : S = ⊤ := by
  obtain ⟨O, hOsub, hOopen, hpO⟩ := mem_nhds_iff.1 h
  let F : G.Mt → {q : (Fin G.V₀.dV → ℝ) × (Fin G.V₀.dV → ℝ) // G.V₀.Ωf q.1 q.2 = 1} :=
    fun q => ⟨G.dev q, area G q⟩
  have hFO : IsOpen (F '' O) := (locHom G).isOpenMap O hOopen
  have hx0 : (G.dev p).1 ∈ S := hOsub hpO
  have hker : ∀ u, G.V₀.Ωf u (G.dev p).2 = 0 → u ∈ S := by
    intro u hu
    let path : ℝ → {q : (Fin G.V₀.dV → ℝ) × (Fin G.V₀.dV → ℝ) // G.V₀.Ωf q.1 q.2 = 1} :=
      fun t => ⟨((G.dev p).1 + t • u, (G.dev p).2), by
        simp only [LinearMap.map_add₂, LinearMap.map_smul₂, hu, area G p, smul_zero,
          add_zero]⟩
    have hpc : Continuous path := Continuous.subtype_mk (by fun_prop) _
    have h0 : path 0 = F p := Subtype.ext (by simp [path, F])
    have hmem : path ⁻¹' (F '' O) ∈ 𝓝 (0 : ℝ) :=
      hpc.continuousAt.preimage_mem_nhds (by rw [h0]; exact hFO.mem_nhds ⟨p, hpO, rfl⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    obtain ⟨q, hqO, hq⟩ := hball ht
    have h1 : (G.dev q).1 = (G.dev p).1 + (ε / 2) • u := congrArg (fun z => z.1.1) hq
    have h2 : (ε / 2) • u ∈ S := by
      have := S.sub_mem (hOsub hqO) hx0
      rwa [h1, add_sub_cancel_left] at this
    exact (S.smul_mem_iff (ne_of_gt (by linarith))).1 h2
  refine eq_top_iff.2 fun u _ => ?_
  have hdec : u = (u - G.V₀.Ωf u (G.dev p).2 • (G.dev p).1) +
      G.V₀.Ωf u (G.dev p).2 • (G.dev p).1 := by abel
  rw [hdec]
  refine S.add_mem (hker _ ?_) (S.smul_mem _ hx0)
  simp only [LinearMap.map_sub₂, LinearMap.map_smul₂, area G p, smul_eq_mul, mul_one,
    sub_self]

/-- two linear maps agreeing on the developed first rows near `p` agree -/
theorem linearMap_eq_of_eventually {F : Type*} [AddCommGroup F] [Module ℝ F] (p : G.Mt)
    (L L' : (Fin G.V₀.dV → ℝ) →ₗ[ℝ] F) (h : ∀ᶠ q in 𝓝 p, L (G.dev q).1 = L' (G.dev q).1) :
    L = L' := by
  have hS := eq_top_of_eventually G p (LinearMap.ker (L - L'))
    (h.mono fun q hq => by rw [LinearMap.mem_ker, LinearMap.sub_apply, hq, sub_self])
  refine LinearMap.ext fun w => ?_
  have hw : w ∈ LinearMap.ker (L - L') := by rw [hS]; trivial
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hw
  exact hw

/-- **the matrix of the Kontsevich–Zorich cocycle in a chart is the deck matrix** on the developed
row space (tex 786, 2187) -/
theorem coc_deck (hd : ∀ (γ : G.Γ) p, (G.dev (γ • p)).1 = G.ρ γ (G.dev p).1)
    (ha : ∀ (t : ℝ) p, (G.dev (SL2.aSL t • p)).1 = Real.exp t • (G.dev p).1) {p : G.Mt}
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    {ι : (Fin G.V₀.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
    (hev : ∀ᶠ q in 𝓝 p, e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2)) {O : Set G.Mt} {t : ℝ}
    {γ : G.Γ} (hO : O ∈ 𝓝 (γ • SL2.aSL t • p))
    (hO' : ∀ q ∈ O, e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2))
    {M : Matrix (Fin (abelianPeriodDim g m)) (Fin (abelianPeriodDim g m)) ℝ}
    (hM : KZ.IsCocycleMatrix e e (SL2.aSL t) (G.pr p : X) M) (u : Fin G.V₀.dV → ℝ) :
    M *ᵥ ι u = ι (G.ρ γ u) := by
  have htpr : Tendsto (fun q : G.Mt => (G.pr q : X)) (𝓝 p) (𝓝 (G.pr p : X)) :=
    (continuous_subtypeVal.comp G.pr_cont).tendsto p
  have hL := linearMap_eq_of_eventually G p (M.mulVecLin ∘ₗ ι)
    (ι ∘ₗ (G.ρ γ).toLinearMap) (by
      have h1 : ∀ᶠ q' in 𝓝 p, γ • SL2.aSL t • q' ∈ O := by
        have hc : Continuous fun q' : G.Mt => γ • SL2.aSL t • q' :=
          (G.deck_cont γ).comp (G.act_cont.comp (continuous_const.prodMk continuous_id))
        exact hc.continuousAt.preimage_mem_nhds hO
      have h2 := htpr.eventually hM.2.2
      filter_upwards [h1, h2, hev] with q' hq1 hq2 hq3
      have hA := hO' _ hq1
      rw [G.pr_deck, G.pr_smul, coe_smul, hq2, hq3] at hA
      have h1st := congrArg Prod.fst hA
      simp only [hd, ha] at h1st
      simp [SL2.aSL, SL2.a] at h1st
      simpa using h1st)
  exact LinearMap.congr_fun hL u

end Sat19Br

namespace Sat19St

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface Sat19Com Sat17

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

lemma ic_dev (p : C.mc.Mt) : (C.inc (C.mc.dev p).1, C.inc (C.mc.dev p).2) = p.1.dv :=
  ic_devM C.L p

lemma dev_deck (γ : C.mc.Γ) (p : C.mc.Mt) : (C.mc.dev (γ • p)).1 = C.mc.ρ γ (C.mc.dev p).1 := by
  refine C.L.inc_injective ?_
  have h1 := congrArg Prod.fst (ic_dev C (γ • p))
  have h2 := congrArg Prod.fst (ic_dev C p)
  have h3 : ((γ • p : C.mc.Mt)).1.dv = pm (gl _ γ.1) p.1.dv := Fr.dv_smul γ.1 p.1
  have h4 : C.L.inc (C.mc.ρ γ (C.mc.dev p).1) = gl _ γ.1 (C.L.inc (C.mc.dev p).1) :=
    inc_rho C.L γ _
  rw [h3] at h1
  rw [h4]
  exact h1.trans (congrArg (gl _ γ.1) h2.symm)

lemma dev_aSL (t : ℝ) (p : C.mc.Mt) :
    (C.mc.dev (SL2.aSL t • p)).1 = Real.exp t • (C.mc.dev p).1 := by
  refine C.L.inc_injective ?_
  have h1 := congrArg Prod.fst (ic_dev C (SL2.aSL t • p))
  have h2 := congrArg Prod.fst (ic_dev C p)
  have h3 : ((SL2.aSL t • p : C.mc.Mt)).1.dv = sl (SL2.aSL t) p.1.dv :=
      Fr.dv_act hS.periodManifold _ p.1
  rw [h3] at h1
  have h4 : (sl (SL2.aSL t) p.1.dv).1 = Real.exp t • p.1.dv.1 := by
    simp [sl, SL2.aSL, SL2.a]
  exact (h1.trans h4).trans ((congrArg (fun z => Real.exp t • z) h2.symm).trans
    (map_smul C.L.inc _ _).symm)

/-- **in a period chart the relative directions in the developed row space are the image of `K`**
(tex 770–772) -/
theorem chartK (p : C.mc.Mt) {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hx : (C.mc.pr p : X) ∈ e.source) :
    ∃ ι : (Fin C.mc.V₀.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ), Function.Injective ι ∧
      (∀ᶠ q in 𝓝 p, e (C.mc.pr q : X) = (ι (C.mc.dev q).1, ι (C.mc.dev q).2)) ∧
      ∀ w, ι w ∈ KZ.relDirections A e (C.mc.pr p : X) ↔ C.mc.V₀.absP w = 0 := by
  obtain ⟨ι, hι, hev, hK⟩ := C.mc.chart p e he hx
  refine ⟨ι, hι, hev, fun w => ⟨fun hw => ?_, fun hw => hK ⟨w, hw, rfl⟩⟩⟩
  -- the area in the chart and in the marking
  obtain ⟨T, h1, h2⟩ : ∃ T : GZ (abelianPeriodDim g m),
      (∀ᶠ q in 𝓝 p, q.1.dv = pm (gl _ T) (e (C.mc.pr q : X))) ∧
        ∀ᶠ y in 𝓝 (C.mc.pr p : X), A y = stdOm (g := g) hS.admissible.2.1 (gl _ T (e y).1)
          (gl _ T (e y).2) := by
    obtain ⟨p, hp⟩ := p
    induction p using Fr.ind with
    | h f x hf =>
    have hs := (mem_MtSet.1 hp).1
    have hx' : x ∈ e.source := hx
    obtain ⟨T, hT⟩ := hf.chart hS.periodManifold he hx'
    refine ⟨T, ?_, ?_⟩
    · refine (eventually_MT (isLocallyConstant_kD (mkData 𝔐)) hp).2 ?_
      filter_upwards [hT, eventually_mem (isLocallyConstant_kD (mkData 𝔐)) hp, hf.eventually]
        with y h1 h2 h3 h4 h5
      exact ⟨h3, (h2 h3).2 ⟨h4, h5⟩, h1⟩
    · filter_upwards [hT, hs.2.2.1] with y h1 h2
      have h3 : f y = pm (gl _ T) (e y) := h1
      rw [h2, h3]; rfl
  -- the chart rows are the marked rows
  have h3 : (gl _ T).toLinearMap ∘ₗ ι = C.inc := by
    refine Sat19Br.linearMap_eq_of_eventually C.mc p _ _ ?_
    filter_upwards [h1, hev] with q h4 h5
    have h6 := congrArg Prod.fst ((ic_dev C q).trans h4)
    rw [h5] at h6
    exact h6.symm
  let β := (stdOm (g := g) hS.admissible.2.1).compl₁₂ (gl _ T).toLinearMap (gl _ T).toLinearMap
  have h4 := Sat18Com.relDirections_le (β := β) hx h2 hw
  have h5 : ∀ u, Om (hS := hS) (C.inc w) u = 0 := fun u => by
    have h6 : β (ι w) ((gl _ T).symm u) = 0 := by rw [LinearMap.mem_ker.1 h4, LinearMap.zero_apply]
    have h7 : β (ι w) ((gl _ T).symm u) = Om (hS := hS) (gl _ T (ι w)) u := by
      show stdOm (g := g) hS.admissible.2.1 (gl _ T (ι w)) (gl _ T ((gl _ T).symm u)) = _
      rw [LinearEquiv.apply_symm_apply]
    rw [h7] at h6
    rw [← h3]; exact h6
  have h6 : FL C p (C.inc w) = 0 := by
    have h7 := h5 (st C (C.inc w) p)
    rw [om_st, real_inner_self_eq_norm_sq] at h7
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7)
  rw [FL_inc] at h6
  exact Va_inj C p h6

/-- the Hodge norm of a class of `𝒱_a` -/
noncomputable def nq (q : C.mc.Mt) (b : Fin C.mc.V₀.N → ℝ) : ℝ := ‖FL C q (Va C b)‖

lemma nq_sq (q : C.mc.Mt) (b : Fin C.mc.V₀.N → ℝ) : nq C q b ^ 2 = b ⬝ᵥ (Gm C q *ᵥ b) := by
  rw [Gm_form, real_inner_self_eq_norm_sq]; rfl

lemma nq_nonneg (q : C.mc.Mt) (b : Fin C.mc.V₀.N → ℝ) : 0 ≤ nq C q b := norm_nonneg _

lemma nq_pos (q : C.mc.Mt) {b : Fin C.mc.V₀.N → ℝ} (hb : b ≠ 0) : 0 < nq C q b :=
  norm_pos_iff.2 fun h => hb (Va_inj C q h)

lemma nq_smul (q : C.mc.Mt) (r : ℝ) (b : Fin C.mc.V₀.N → ℝ) : nq C q (r • b) = |r| * nq C q b := by
  unfold nq; rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]

lemma nq_cont (q : C.mc.Mt) : Continuous (nq C q) := by
  have h : nq C q = fun b => √(b ⬝ᵥ (Gm C q *ᵥ b)) := funext fun b => by
    rw [← nq_sq, Real.sqrt_sq (nq_nonneg C q b)]
  rw [h]
  exact Real.continuous_sqrt.comp (continuous_id.dotProduct
    (continuous_const.matrix_mulVec continuous_id))

/-- the deck matrix on `𝒱_a` is the action on the absolute parts -/
lemma absP_rho (γ : C.mc.Γ) (w : Fin C.mc.V₀.dV → ℝ) :
    C.mc.V₀.absP (C.mc.ρ γ w) = rA C γ (C.mc.V₀.absP w) := by
  obtain ⟨p⟩ := C.mc.neMt
  have h1 := FL_inc C (γ • p) (C.mc.ρ γ w)
  have h2 : C.inc (C.mc.ρ γ w) = gD C γ (C.inc w) := inc_rho C.L γ w
  have h4 : FL C (γ • p) (gD C γ (C.inc w)) =
      FL C (γ • p) (gD C γ (Va C (C.mc.V₀.absP w))) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    have h5 : FL C p (C.inc w - Va C (C.mc.V₀.absP w)) = 0 := by
      rw [map_sub, FL_inc, sub_self]
    rw [← norm_eq_zero, FL_deck, h5, norm_zero]
  rw [h2, h4, ← FL_rA] at h1
  have h5 : FL C (γ • p) (Va C (C.mc.V₀.absP (C.mc.ρ γ w) - rA C γ (C.mc.V₀.absP w))) = 0 := by
    rw [map_sub, map_sub, ← h1, sub_self]
  exact sub_eq_zero.1 (Va_inj C _ h5)

set_option maxHeartbeats 1000000 in
/-- **the chart comparison at a point with one branch, for all return times** (tex 766–773, 812) -/
theorem exists_cmp {p : C.mc.Mt} (hx : Sat19Br.Sng C.mc (C.mc.pr p))
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hxe : (C.mc.pr p : X) ∈ e.source) :
    ∃ (V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ))
      (π : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin C.mc.V₀.N → ℝ)) (U : Set X) (Cc : ℝ),
      KZ.IsTangentSpace A μ.support e (C.mc.pr p : X) V ∧
      IsOpen U ∧ (C.mc.pr p : X) ∈ U ∧ V.map π = ⊤ ∧
      (∀ v ∈ V, π v = 0 ↔ v ∈ KZ.relDirections A e (C.mc.pr p : X)) ∧
      ∀ t : ℝ, SL2.aSL t • (C.mc.pr p : X) ∈ U →
        ∀ M, KZ.IsCocycleMatrix e e (SL2.aSL t) (C.mc.pr p : X) M → ∀ v ∈ V,
          nq C (SL2.aSL t • p) (π v) ≤
            Cc * Metric.infDist (M.mulVec v) (KZ.relDirections A e (C.mc.pr p : X) : Set _) ∧
          Metric.infDist (M.mulVec v) (KZ.relDirections A e (C.mc.pr p : X) : Set _) ≤
            Cc * nq C (SL2.aSL t • p) (π v) := by
  obtain ⟨ι, hι, hev, hK⟩ := chartK C p he hxe
  have htan := hx.tangent he hxe hι hev
  set W := KZ.relDirections A e (C.mc.pr p : X) with hW
  have htpr : Tendsto (fun q : C.mc.Mt => (C.mc.pr q : X)) (𝓝 p) (𝓝 (C.mc.pr p : X)) :=
    (continuous_subtypeVal.comp C.mc.pr_cont).tendsto p
  obtain ⟨ιl, hιl⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  set π := C.mc.V₀.absP ∘ₗ ιl with hπdef
  have hπι : ∀ w, π (ι w) = C.mc.V₀.absP w := fun w => by
    have : ιl (ι w) = w := by rw [← LinearMap.comp_apply ιl ι, hιl, LinearMap.id_apply]
    simp only [hπdef, LinearMap.comp_apply, this]
  let inc₀ : (Fin C.mc.V₀.N → ℝ) →ₗ[ℝ] (Fin C.mc.V₀.dV → ℝ) :=
    C.mc.V₀.adapt.symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
  have hinc : ∀ b, C.mc.V₀.absP (inc₀ b) = b := fun b => C.mc.V₀.absP_vec b 0
  have hWc : IsClosed (W : Set (Fin (abelianPeriodDim g m) → ℝ)) :=
    Submodule.isClosed_of_finiteDimensional W
  obtain ⟨c₁, C₁, hc₁, hC₁, hb₁⟩ := Thm18.ChartCmp.homog_bounds (nq C p) (nq_cont C p)
    (by unfold nq; simp) (fun t ht b => by rw [nq_smul, abs_of_pos ht])
    (fun b hb => nq_pos C p hb)
  obtain ⟨c₂, C₂, hc₂, hC₂, hb₂⟩ := Thm18.ChartCmp.homog_bounds
    (fun b : Fin C.mc.V₀.N → ℝ => Metric.infDist (ι (inc₀ b)) (W : Set _))
    (by
      have := (Metric.continuous_infDist_pt (W : Set (Fin (abelianPeriodDim g m) → ℝ))).comp
        (ι ∘ₗ inc₀).continuous_of_finiteDimensional
      exact this)
    (by simp only [map_zero]; exact Metric.infDist_zero_of_mem W.zero_mem)
    (fun t ht b => by
      simp only [map_smul]
      exact Thm18.ChartCmp.infDist_smul_pos W ht _)
    (fun b hb => by
      refine lt_of_le_of_ne Metric.infDist_nonneg fun h => hb ?_
      have hmem : ι (inc₀ b) ∈ W := (hWc.mem_iff_infDist_zero ⟨0, W.zero_mem⟩).2 h.symm
      have h0 := (hK _).1 hmem
      rwa [hinc] at h0)
  have hlow : ∀ b : Fin C.mc.V₀.N → ℝ, c₁ ^ 2 * ‖b‖ ^ 2 ≤ b ⬝ᵥ (Gm C p *ᵥ b) := fun b => by
    rw [← nq_sq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hb₁ b).1 2
  set O₀ := interior {q : C.mc.Mt | e (C.mc.pr q : X) = (ι (C.mc.dev q).1, ι (C.mc.dev q).2)}
    with hO₀def
  have hO₀ : IsOpen O₀ := isOpen_interior
  have hpO₀ : p ∈ O₀ := mem_interior_iff_mem_nhds.2 hev
  set O₁ := O₀ ∩ {q : C.mc.Mt | ∀ b : Fin C.mc.V₀.N → ℝ,
      b ⬝ᵥ (Gm C q *ᵥ b) ≤ 2 * (b ⬝ᵥ (Gm C p *ᵥ b)) ∧
        b ⬝ᵥ (Gm C p *ᵥ b) ≤ 2 * (b ⬝ᵥ (Gm C q *ᵥ b))} with hO₁def
  have hO₁ : O₁ ∈ 𝓝 p := Filter.inter_mem (hO₀.mem_nhds hpO₀)
    (Sat19Br.quad_le (Gm_cont C) p (pow_pos hc₁ 2) hlow)
  have h3 := hx.lift hO₁
  obtain ⟨S', hS', hVs⟩ := mem_nhds_subtype _ _ _ |>.1 h3
  obtain ⟨U', hUV, hU', hxU'⟩ := mem_nhds_iff.1 hS'
  refine ⟨LinearMap.range ι, π, U' ∩ e.source, 2 * C₁ / c₂ + 2 * C₂ / c₁, htan,
    hU'.inter e.open_source, ⟨hxU', hxe⟩, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro c -
    exact Submodule.mem_map.2 ⟨ι (inc₀ c), LinearMap.mem_range_self ι _, by rw [hπι, hinc]⟩
  · rintro _ ⟨w, rfl⟩
    rw [hπι]; exact (hK w).symm
  · intro t hk M hM v hv
    obtain ⟨w, rfl⟩ := hv
    have hkx : SL2.aSL t • C.mc.pr p ∈ μ.support := Sat19Br.supp_smul _ hx.1 C.mc
    obtain ⟨q, hqO₁, hqpr⟩ := hVs (hUV (by rw [coe_smul]; exact hk.1) :
      ((SL2.aSL t • C.mc.pr p : unitAreaLocus A) : X) ∈ S') hkx
    obtain ⟨γ, hγ⟩ := (hx.smul (SL2.aSL t)).fib (C.mc.pr_smul _ p) hqpr
    -- the cocycle matrix is the deck transport on `ι V`
    have hMι : ∀ u, M *ᵥ ι u = ι (C.mc.ρ γ u) :=
      Sat19Br.coc_deck C.mc (dev_deck C) (dev_aSL C) hev (by rw [hγ]; exact hO₀.mem_nhds hqO₁.1)
        (fun q' hq' => interior_subset hq') hM
    set b := rA C γ (C.mc.V₀.absP w) with hbdef
    have hT : nq C (SL2.aSL t • p) (π (ι w)) = nq C q b := by
      rw [hπι, ← hγ, hbdef]; exact (Va_deck C γ _ _).symm
    have hbabs : C.mc.V₀.absP (C.mc.ρ γ w) = b := absP_rho C γ w
    have hD : Metric.infDist (M *ᵥ ι w) (W : Set _) =
        Metric.infDist (ι (inc₀ b)) (W : Set _) := by
      rw [hMι]
      have hsplit : ι (C.mc.ρ γ w) = ι (inc₀ b) + ι (C.mc.ρ γ w - inc₀ b) := by
        rw [← map_add, add_sub_cancel]
      rw [hsplit, Thm18.ChartCmp.infDist_add_mem W _ _ ?_]
      exact (hK _).2 (by rw [map_sub, hinc, hbabs, sub_self])
    obtain ⟨hqq1, hqq2⟩ := hqO₁.2 b
    rw [← nq_sq, ← nq_sq] at hqq1 hqq2
    rw [hT, hD]
    set s := nq C q b
    set r := nq C p b
    set d := Metric.infDist (ι (inc₀ b)) (W : Set _) with hddef
    have hs0 : 0 ≤ s := nq_nonneg C q b
    have hr0 : 0 ≤ r := nq_nonneg C p b
    have hd0 : 0 ≤ d := Metric.infDist_nonneg
    have hsr : s ≤ 2 * r := by nlinarith
    have hrs : r ≤ 2 * s := by nlinarith
    obtain ⟨hr1, hr1'⟩ := hb₁ b
    obtain ⟨hd1, hd1'⟩ := hb₂ b
    have hnb_d : ‖b‖ ≤ d / c₂ := by rw [le_div_iff₀ hc₂]; linarith
    have hnb_r : ‖b‖ ≤ r / c₁ := by rw [le_div_iff₀ hc₁]; linarith
    have hk1 : 0 ≤ 2 * C₂ / c₁ * d := by positivity
    have hk2 : 0 ≤ 2 * C₁ / c₂ * s := by positivity
    constructor
    · calc s ≤ 2 * r := hsr
        _ ≤ 2 * (C₁ * ‖b‖) := by linarith
        _ ≤ 2 * (C₁ * (d / c₂)) := by gcongr
        _ = 2 * C₁ / c₂ * d := by ring
        _ ≤ (2 * C₁ / c₂ + 2 * C₂ / c₁) * d := by
          rw [add_mul]; linarith
    · calc d ≤ C₂ * ‖b‖ := hd1'
        _ ≤ C₂ * (r / c₁) := by gcongr
        _ ≤ C₂ * (2 * s / c₁) := by gcongr
        _ = 2 * C₂ / c₁ * s := by ring
        _ ≤ (2 * C₁ / c₂ + 2 * C₂ / c₁) * s := by
          rw [add_mul]; linarith

end Sat19St
end RationalBilliards
