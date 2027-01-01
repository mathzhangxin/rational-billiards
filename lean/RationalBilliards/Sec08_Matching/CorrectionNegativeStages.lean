/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.CorrectionLateVisits

/-!
# Lemma 8.3 at the negative stages, `S = K`

Paper, tex 3093–3104: "When `S = K` this follows by pairing against `F_Y` and eq:FYGY, since
`T D = π⁻¹ F_Y^⊥`."

* `pyt_visit_neg`: the estimate at one visit, from the bound of the pull-back on `F_Y`;
* `exists_FY`: eq:FYGY for `F_Y`: `b_j ‖T⁻¹ f‖ ≤ C ‖f‖` on `F_Y`, off small mass at every late visit
  (`r > 0`: `lastQuotient_F_stratum`; `r = 0`: an identity);
* `exists_pyt_neg`: **Lemma 8.3 for `S = K`** (there eq:PYT is the whole
  lemma), the stages `k = r + 1`, `1 ≤ k ≤ n`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase Cor59Alg Sat14Com RelPrefix58
open Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageCodingV3 Sat10Inc Sat10Rel Sat13Rel
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Visit

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}

/-- the pairing does not see the kernel part of a harmonic vector -/
lemma pair_ker (Y : unitAreaLocus A) (u : Fin I.G.V.dV → ℝ) (β : Fin (I.G.V.N - 2) → ℝ)
    (z z' : Fin I.G.V.r → ℝ) : I.G.V.Ωf u (Sat10Rel.frS I.G Y (Fin.append β z)) =
      I.G.V.Ωf u (Sat10Rel.frS I.G Y (Fin.append β z')) := by
  rw [frS_append, frS_append, VModel.Ωf_apply, VModel.Ωf_apply, VModel.absP_vec, VModel.absP_vec]

/-- **eq:PYT at one visit for `S = K`** (tex 3101–3104): `D ⊇ π⁻¹F^⊥` at the visit -/
theorem pyt_visit_neg {k : ℕ} (hk : k ≤ I.G.V.N - 2) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good)
    (hs : I.G.sec (I.G.pr p) = p) (j : ℕ) {Y : unitAreaLocus A}
    (hYd : Y = SL2.aSL (j : ℝ) • I.G.pr p) {a b Cs : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hCs0 : 0 ≤ Cs) (hFp : FrBd I.G a b p) (hFY : FrBd I.G a b (I.G.sec Y))
    (hCs : ∀ v, eucl (v - (I.G.V.Ωf v (I.G.dev p).2 • (I.G.dev p).1 +
      I.G.V.Ωf (I.G.dev p).1 v • (I.G.dev p).2)) ≤ Cs * eucl v)
    (hπ : ∀ i hi ω, piB FI i (Fl i hi ω).1 = ω)
    (hrel : LinearMap.range (I.relPl FI Fl k p).mulVecLin =
      (LinearMap.range (I.relPl FI Fl k (I.G.sec Y)).mulVecLin).map
        (I.G.ρ (trMat I.G j p)).toLinearMap)
    {D : Submodule ℝ (Fin I.G.V.dV → ℝ)}
    (hD : ∀ v, (∀ u, I.G.V.Ωf v (I.ptLift FI Fl k p *ᵥ u) = 0) → v ∈ D)
    {PY : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)} {CP : ℝ} (hCP : 0 ≤ CP)
    (hPY : ∀ v, eucl (PY v) ≤ CP * eucl v)
    (hker : ∀ v ∈ D, PY (I.G.ρ (trMat I.G j p)⁻¹ v) = 0) {bj Cθ : ℝ} (hbj : 0 ≤ bj) (hCθ : 0 ≤ Cθ)
    (hθ : ∀ u, bj * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
      (I.canonFrames FI Fl k Y *ᵥ u)) ≤ Cθ * eucl (I.canonFrames FI Fl k Y *ᵥ u))
    (v : Fin I.G.V.dV → ℝ) :
    bj * eucl (PY (I.G.ρ (trMat I.G j p)⁻¹ v)) ≤ CP * (a * (b⁻¹ * Cs * Cθ)) * eucl v := by
  have hY : Y ∈ I.G.good := by rw [hYd]; exact (I.G.smul_mem_good_iff _ _).2 hp
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  have hzg : I.G.pr (I.G.sec Y) ∈ I.G.good := by rw [hprY]; exact hY
  set γ := trMat I.G j p with hγ
  set u := I.G.ρ γ⁻¹ v with hu
  set P := onFrame I FI Fl k Y with hP
  -- the pairings with an orthonormal frame of `F_Y`
  let φ : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun c => I.G.V.Ωf u (Sat10Rel.frS I.G Y (Fin.append (P *ᵥ c) 0))
      map_add' := fun c c' => by
        rw [← map_add, ← map_add]; congr 2
        funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [mulVec_add]
      map_smul' := fun t c => by
        rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul]; congr 2
        funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [mulVec_smul] }
  set c₀ : Fin k → ℝ := fun i => φ (Pi.single i 1) with hc₀
  have hφ : ∀ c, φ c = c₀ ⬝ᵥ c := fun c => by
    have h : c = ∑ i, c i • (Pi.single i (1 : ℝ) : Fin k → ℝ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, hc₀]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hPo : ∀ c, eucl (P *ᵥ c) = eucl c := fun c => eucl_onFrame hk Y c
  set u' := Sat10Rel.frS I.G Y (Fin.append (I.G.V.Jb *ᵥ (P *ᵥ c₀)) 0) with hu'
  have hdiff : ∀ c, I.G.V.Ωf (u - u') (Sat10Rel.frS I.G Y (Fin.append (P *ᵥ c) 0)) = 0 :=
    fun c => by
    have h1 : I.G.V.Ωf u' (Sat10Rel.frS I.G Y (Fin.append (P *ᵥ c) 0)) = c₀ ⬝ᵥ c := by
      rw [hu', pair_frS, dot_mulVec_l, mulVec_mulVec, I.G.V.Jb_orth, one_mulVec, dot_mulVec_l,
        mulVec_mulVec, hP, onFrame_orth hk, one_mulVec]
    rw [map_sub, LinearMap.sub_apply, h1, ← hφ]
    exact sub_self _
  -- the difference lies in `T D`
  obtain ⟨C, t1, -⟩ := flag_visit (FI := FI) (Fl := Fl) hk hp hs j (hπ k hk)
    (by rw [← hYd]; exact hrel)
  rw [← hYd] at t1
  have hγγ : ∀ x, I.G.ρ γ⁻¹ (I.G.ρ γ x) = x := fun x => by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hmem : I.G.ρ γ (u - u') ∈ D := hD _ fun x => by
    have hR := isUnit_onR (FI := FI) (Fl := Fl) hk (I.G.pr p)
    have e1 : I.ptLift FI Fl k p *ᵥ x = liftFr I FI Fl k p *ᵥ ((onR I FI Fl k (I.G.pr p))⁻¹ *ᵥ x)
        := by
      rw [liftFr, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]
    set x' := (onR I FI Fl k (I.G.pr p))⁻¹ *ᵥ x
    have e2 : I.G.ρ γ⁻¹ (liftFr I FI Fl k p *ᵥ x') = liftFr I FI Fl k (I.G.sec Y) *ᵥ (C *ᵥ x') := by
      rw [← flatHom_mulVec, mulVec_mulVec, t1, ← mulVec_mulVec]
    rw [e1, ← I.G.ρ_symp γ⁻¹, hγγ, e2, liftFr_eq k hzg, frV_sec' hY, hprY,
      pair_ker Y _ _ _ 0]
    exact hdiff _
  have h2 : PY u = PY u' := by
    have h3 := hker _ hmem
    rw [hγγ, map_sub, sub_eq_zero] at h3
    exact h3
  -- the size of the dual vector
  have h4 : eucl u' ≤ a * eucl c₀ := by
    have h5 := (hFY (Fin.append (I.G.V.Jb *ᵥ (P *ᵥ c₀)) 0)).2
    rw [frV_sec' hY] at h5
    have h6 := eucl_append_sq (I.G.V.Jb *ᵥ (P *ᵥ c₀)) (0 : Fin I.G.V.r → ℝ)
    rw [RelPrefix58.eucl_orth_mulVec I.G.V.Jb_orth, hPo, eucl_sq (0 : Fin I.G.V.r → ℝ)] at h6
    have h7 : eucl (Fin.append (I.G.V.Jb *ᵥ (P *ᵥ c₀)) (0 : Fin I.G.V.r → ℝ)) = eucl c₀ :=
      (pow_left_inj₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 (by rw [h6]; simp)
    rwa [h7] at h5
  have hv := eucl_nonneg v
  have hc := eucl_nonneg c₀
  have h8 : bj * eucl c₀ ^ 2 ≤ b⁻¹ * Cs * Cθ * eucl v * eucl c₀ := by
    have h9 := pair_term hp j hb (fun u => (hFp u).1) hCs (P *ᵥ c₀) v
    rw [← hYd] at h9
    have h10 : eucl c₀ ^ 2 = I.G.V.Ωf u (Sat10Rel.frS I.G Y (Fin.append (P *ᵥ c₀) 0)) := by
      rw [eucl_sq, ← hφ]; rfl
    have h11 : bj * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ (P *ᵥ c₀)) ≤ Cθ * eucl c₀ := by
      have := hθ (onR I FI Fl k Y *ᵥ c₀)
      rw [← hPo c₀, hP, onFrame, ← mulVec_mulVec]
      exact this
    have hbi : 0 ≤ b⁻¹ * Cs := mul_nonneg (inv_nonneg.2 hb.le) hCs0
    calc bj * eucl c₀ ^ 2 ≤ bj * (b⁻¹ * Cs *
          eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ (P *ᵥ c₀)) * eucl v) := by
          rw [h10]; exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h9) hbj
      _ = b⁻¹ * Cs * eucl v *
          (bj * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ (P *ᵥ c₀))) := by ring
      _ ≤ b⁻¹ * Cs * eucl v * (Cθ * eucl c₀) :=
          mul_le_mul_of_nonneg_left h11 (mul_nonneg hbi hv)
      _ = _ := by ring
  have h12 : bj * eucl c₀ ≤ b⁻¹ * Cs * Cθ * eucl v := by
    rcases hc.eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hb.le) hCs0) hCθ) hv
    · refine le_of_mul_le_mul_right ?_ h
      calc _ = bj * eucl c₀ ^ 2 := by ring
        _ ≤ _ := h8
  rw [h2]
  calc bj * eucl (PY u') ≤ bj * (CP * (a * eucl c₀)) :=
        mul_le_mul_of_nonneg_left ((hPY u').trans (mul_le_mul_of_nonneg_left h4 hCP)) hbj
    _ = CP * a * (bj * eucl c₀) := by ring
    _ ≤ CP * a * (b⁻¹ * Cs * Cθ * eucl v) := mul_le_mul_of_nonneg_left h12 (mul_nonneg hCP ha)
    _ = _ := by ring

end Visit

/-- **eq:FYGY for `F_Y`** (tex 2066–2077): off mass `ε` at every late visit,
`b_j ‖A(a_{-j}, Y) f‖ ≤ C_θ ‖f‖` for all `f` in the plane `F_{r+1}(Y)` -/
theorem exists_FY [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} (hFl : I.IsCanonFlag FI ν Fl)
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (Cθ : ℝ) (j₀ : ℕ), 0 ≤ Cθ ∧ ∀ j, j₀ ≤ j → ν {Y | ¬ ∀ u,
      bT I FI Fl hr1 j Y * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
        (I.canonFrames FI Fl (r + 1) Y *ᵥ u)) ≤
          Cθ * eucl (I.canonFrames FI Fl (r + 1) Y *ᵥ u)} ≤ ε := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hr' : r ≤ I.G.V.N - 2 := Nat.le_of_succ_le hr1
  -- the two sides in the frames of the flat bundle
  have key : ∀ Y ∈ I.G.good, ∀ (j : ℕ) u, eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
      (I.canonFrames FI Fl (r + 1) Y *ᵥ u)) =
        eucl (Abw FI j (τB FI Y) *ᵥ (frS FI (r + 1) (Fl (r + 1) hr1 (τB FI Y)).1 *ᵥ u)) ∧
      eucl (I.canonFrames FI Fl (r + 1) Y *ᵥ u) =
        eucl (frS FI (r + 1) (Fl (r + 1) hr1 (τB FI Y)).1 *ᵥ u) := fun Y hY j u => by
    have q1 : orthB FI Y * (orthB FI Y).transpose = 1 := orthB_mul_transpose FI Y
    have hcan : I.canonFrames FI Fl (r + 1) Y *ᵥ u = (orthB FI Y).transpose *ᵥ
        (frS FI (r + 1) (Fl (r + 1) hr1 (τB FI Y)).1 *ᵥ u) := by
      rw [Sat13Disc.canonFrames_eq I FI Fl hr1, mulVec_mulVec]
    have hb : I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y = (orthB FI (SL2.aSL (-(j : ℝ)) •
        Y)).transpose *
        (Abw FI j (τB FI Y) * orthB FI Y) := by
      rw [Abw, cocB_mul_orthB FI _ hY, ← Matrix.mul_assoc, orthB_orth, Matrix.one_mul]
    constructor
    · rw [hcan, hb, ← mulVec_mulVec, ← mulVec_mulVec, RelPrefix58.eucl_orth_mulVec (by
        rw [transpose_transpose]; exact orthB_mul_transpose FI _), mulVec_mulVec _ (orthB FI Y),
        q1, one_mulVec]
    · rw [hcan, RelPrefix58.eucl_orth_mulVec (by rw [transpose_transpose]; exact q1)]
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · subst h0
    refine ⟨1, 0, zero_le_one, fun j _ => ?_⟩
    have hae := (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight hgood hFl hr1
      one_pos).2
    refine le_trans (le_of_eq (ae_iff.1 ?_)) (zero_le (a := ε))
    filter_upwards [hae, hgood] with Y ⟨⟨a1, _⟩, a3, u₀, a4⟩ hY u
    obtain ⟨k1, k2⟩ := key Y hY j u
    rw [k1, k2, one_mul]
    set W := I.wCan FI (Fl 0 hr') (Fl (0 + 1) hr1) (τB FI Y) with hW
    have hi : ∀ i : Fin (0 + 1), i = 0 := fun i => Fin.ext (by have := i.2; simp)
    have hu0 : u₀ 0 ≠ 0 := fun h => by
      have : u₀ = 0 := funext fun i => by rw [hi i, h]; rfl
      rw [this, mulVec_zero] at a4
      rw [a4] at a1; simp [eucl] at a1
    have hu : u = (u 0 / u₀ 0) • u₀ := funext fun i => by
      rw [hi i, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu0]
    have hres : ∀ v : Fin (I.G.V.N - 2) → ℝ, ∀ M : Matrix (Fin (I.G.V.N - 2)) (Fin 0) ℝ,
        res M v = v := fun v M => by
      rw [res]; have : M *ᵥ coef M v = 0 := by ext i; simp [mulVec, dotProduct]
      rw [this, sub_zero]
    have hD : DqΩ (Abw FI) (fun ω => frS FI 0 (Fl 0 hr' ω).1)
        (I.wCan FI (Fl 0 hr') (Fl (0 + 1) hr1)) j (τB FI Y) = eucl (Abw FI j (τB FI Y) *ᵥ W) := by
      rw [DqΩ, Dq, resT, hres]
    have hD0 := a3 j
    rw [hD] at hD0
    rw [hu, mulVec_smul, ← a4, mulVec_smul, eucl_smul, eucl_smul, bT, hD]
    refine le_of_eq ?_
    show eucl W / _ * _ = _
    field_simp
  · have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
    obtain ⟨F, hF, Cb, hCb, hρp, hρ, hHB⟩ := Sat10Mix.flat_heights hg hκ x₀ I FI ν hgood hU hheight
    have hgap := I.Λ_gap (I.G.V.N - 2 - r) (by omega) (by omega)
    have e : I.G.V.N - 2 - (I.G.V.N - 2 - r) = r := by omega
    rw [e] at hgap
    have hpos := (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight hgood hFl hr1
      one_pos).2
    obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
    have hnest := ae_nested_stratum FI r (fun a : 𝔐.excludedLoci x₀ => a.1) F hF
      ⟨∅, Or.inl rfl⟩ hr1 Cb hCb (ν.map (τB FI)) hρ hHB (hm _ hr') (hπ _ hr') (hun _ hr')
      (hm _ hr1) (hπ _ hr1) (hun _ hr1)
    set w := I.wCan FI (Fl r hr') (Fl (r + 1) hr1) with hw
    have hw0 : ∀ ω, (frS FI r (Fl r hr' ω).1).transpose *ᵥ w ω = 0 := fun ω =>
      termRep_orth (frS_pos FI r (Fl r hr' ω)) _
    have hwF : ∀ᵐ ω ∂(ν.map (τB FI)), ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
        snocCol (frS FI r (Fl r hr' ω).1) (w ω) = frS FI (r + 1) (Fl (r + 1) hr1 ω).1 * E := by
      filter_upwards [hnest] with ω ⟨c, hc⟩
      exact termRep_frame (frS_pos FI r (Fl r hr' ω)) (frS_pos FI (r + 1) (Fl (r + 1) hr1 ω)) hc
    obtain ⟨K, hK⟩ := lastQuotient_F_stratum I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
      ⟨∅, Or.inl rfl⟩ O Cb hCb (ν.map (τB FI)) hρ hHB hr hr1 hgap (hm _ hr') (hπ _ hr') (hFU _ hr')
      (hm _ hr1) (hπ _ hr1) (hFU _ hr1) (I.measurable_wCan FI (hm _ hr') (hm _ hr1)) hw0 hwF ε
      (pos_iff_ne_zero.2 hε)
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hK
    refine ⟨|K|, j₀, abs_nonneg _, fun j hj => ?_⟩
    refine le_trans ?_ ((Measure.le_map_apply (μ := ν) (measurable_τB FI).aemeasurable _).trans
      (hj₀ j hj))
    refine measure_mono_ae ?_
    filter_upwards [hgood, hpos] with Y hY ⟨⟨a1, _⟩, a3, _⟩ hYn
    obtain ⟨u, hu⟩ := not_forall.1 hYn
    obtain ⟨k1, k2⟩ := key Y hY j u
    rw [k1, k2, not_le] at hu
    refine ⟨u, ?_⟩
    have h2 := pow_lt_pow_left₀ hu (mul_nonneg (abs_nonneg _) (eucl_nonneg _)) two_ne_zero
    rw [mul_pow, mul_pow, sq_abs, eucl_sq (frS FI (r + 1) _ *ᵥ u),
      eucl_sq (Abw FI j _ *ᵥ _)] at h2
    exact h2

/-- **Lemma 8.3 for `S = K`** (tex 3093–3104, eq:PYT; the second
sentence is for `S ≠ K` only), at the flag index `k = r + 1 ≤ n`.  Order of
the constants and conclusion as in `exists_pyt`; `D` is any plane containing `π⁻¹F_k^⊥` at the
visit (tex 3103: `T D = π⁻¹F_Y^⊥`). -/
theorem exists_pyt_neg [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) {r : ℕ} (hrn : r + 1 ≤ (I.G.V.N - 2) / 2)
    (hr1 : r + 1 ≤ I.G.V.N - 2) {K L : Set I.G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    {CP : ℝ} (hCP : 0 ≤ CP) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C₈ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ C₈ ∧ (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧
      ∀ (j : ℕ) (Y : unitAreaLocus A), Y ∉ Bad j → ∀ p ∈ K, I.G.pr p ∈ I.G.good →
        I.G.sec (I.G.pr p) = p → Y = SL2.aSL (j : ℝ) • I.G.pr p → I.G.sec Y ∈ L →
        ∀ D : Submodule ℝ (Fin I.G.V.dV → ℝ),
          (∀ v, (∀ u, I.G.V.Ωf v (I.ptLift FI Fl (r + 1) p *ᵥ u) = 0) → v ∈ D) →
        ∀ PY : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ), (∀ v, ‖PY v‖ ≤ CP * ‖v‖) →
          (∀ v ∈ D, PY (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ v) = 0) →
        ∀ v, bT I FI Fl hr1 j Y * ‖PY (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ v)‖ ≤ C₈ * ‖v‖ := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hF₁⟩ := exists_frBd I.G (hK.union hL)
  obtain ⟨B, Cs, hB, hCs0, hΩ, hCs⟩ := exists_splitBd I.G hK
  obtain ⟨Cθ, j₀, hCθ, hFY⟩ := exists_FY hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight
      hgood
    hFl.1 hr1 hε
  have hnull := (ae_relPl hRd hgap hFl hgood).and (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI
      O ν hU hheight hgood hFl.1 hr1 one_pos).2
  set N0 : Set (unitAreaLocus A) := {Y | ¬ ((∀ j : ℕ, ∀ i ≤ (I.G.V.N - 2) / 2, ∀ p : I.G.Mt,
      I.G.sec (I.G.pr p) = p → Y = SL2.aSL (j : ℝ) • I.G.pr p →
        LinearMap.range (I.relPl FI Fl i p).mulVecLin =
          (LinearMap.range (I.relPl FI Fl i (I.G.sec Y)).mulVecLin).map
            (I.G.ρ (Sat13Rel.trMat I.G j p)).toLinearMap) ∧ ∀ j, 0 ≤ bT I FI Fl hr1 j Y)} with hN0
  have hN0m : ν N0 = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [hnull] with Y ⟨h2, ⟨h3, _⟩, h4, _⟩
    exact ⟨h2, fun j => div_nonneg h3.le (h4 j).le⟩
  set d₁ : ℝ := (I.G.V.dV : ℝ) + 1 with hd₁
  have hd₁0 : 0 < d₁ := by positivity
  refine ⟨d₁ * CP * (a₁ * (b₁⁻¹ * Cs * Cθ)) * d₁, j₀, fun j => {Y | ¬ ∀ u,
      bT I FI Fl hr1 j Y * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
        (I.canonFrames FI Fl (r + 1) Y *ᵥ u)) ≤
          Cθ * eucl (I.canonFrames FI Fl (r + 1) Y *ᵥ u)} ∪ N0, by positivity,
    fun j hj => ?_, fun j Y hYB p hpK hpg hps hYp hYL D hD PY hPY hker v => ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [hN0m, add_zero]; exact hFY j hj
  · rw [mem_union, not_or, mem_ofPred_eq, not_not, hN0, mem_ofPred_eq, not_not] at hYB
    obtain ⟨h1, h5, h6⟩ := hYB
    have hYg : Y ∈ I.G.good := by rw [hYp]; exact (I.G.smul_mem_good_iff _ _).2 hpg
    have hPY' : ∀ u, eucl (PY u) ≤ d₁ * CP * eucl u := fun u => by
      refine (eucl_le_norm _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hPY u).trans
        (mul_le_mul_of_nonneg_left (norm_le_eucl u) hCP)) hd₁0.le
    have key := pyt_visit_neg (FI := FI) (Fl := Fl) hr1 hpg hps j hYp ha₁.le hb₁ hCs0
      (hF₁ p (Or.inl hpK) hpg) (hF₁ _ (Or.inr hYL) (by rw [I.G.pr_sec _ hYg.2]; exact hYg))
      (hCs p hpK) hFl.1.2.1 (h5 j _ hrn p hps hYp) hD (by positivity) hPY' hker (h6 j) hCθ h1 v
    calc bT I FI Fl hr1 j Y * ‖PY (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ v)‖
        ≤ bT I FI Fl hr1 j Y * eucl (PY (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ v)) :=
          mul_le_mul_of_nonneg_left (norm_le_eucl _) (h6 j)
      _ ≤ d₁ * CP * (a₁ * (b₁⁻¹ * Cs * Cθ)) * eucl v := key
      _ ≤ d₁ * CP * (a₁ * (b₁⁻¹ * Cs * Cθ)) * (d₁ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (eucl_le_norm v) (by positivity)
      _ = _ := by ring

end Sat15Com
end RationalBilliards
