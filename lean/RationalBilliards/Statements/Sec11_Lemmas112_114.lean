/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Lemma58_Corollary59
import RationalBilliards.Sec12_Closing.PropositionsFromStages

/-!
# Lemmas 11.2 and 11.4 for the points of a stratum

For every orbit closure of every stratum (`Setting`), with no further premise.

* `Setting.lemma_11_2` (tex 4584–4589): transversality in degree `d₀ = n + r`, with
  `rel_lower_space`, the description of the lower space;
* `Setting.lemma_11_4` (tex 4661–4668), with (11.2): forward growth in degree `d₀`, in the Hodge
  norm, uniformly over the measures with given bounds.

`vol_two_sided` is the change from the star norm of the walk to the Hodge norm.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10
open FlatGr StratumRel RelDirections StageRelV6 StageRelV7 RelFlat RelFlat.RelBundle Sat8Rel

section Volume

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-- the star increment and the `J`-volume growth differ by at most the logarithms of the star
constant at the two ends -/
lemma abs_c_sub_log_jB (RW : RelWalk G) (h : SL(2, ℝ)) (z : RW.Z) :
    |RW.Gw.c h z - Real.log (jB RW.FI h z.1)| ≤ max (Real.log (RW.SI.Cz (h • projW RW.FI _ z)))
      (Real.log (RW.SI.Cz (projW RW.FI _ z))) := by
  have h1 : RW.Gw.c h z = RelFlat.RelBundle.c RW.SI h z.1 := rfl
  have a1 := Real.log_nonneg (one_le_ratB RW.SI 1 z.1)
  have a2 := Real.log_nonneg (one_le_ratB RW.SI h z.1)
  have a3 := Real.log_le_log (lt_of_lt_of_le one_pos (one_le_ratB RW.SI h z.1))
    (ratB_le RW.SI h z.1)
  have a4 := Real.log_le_log (lt_of_lt_of_le one_pos (one_le_ratB RW.SI 1 z.1))
    (ratB_le RW.SI 1 z.1)
  rw [RelFlat.RelBundle.proj_smul] at a3 a4
  rw [one_smul] at a4
  change _ ≤ Real.log (RW.SI.Cz (h • projW RW.FI _ z)) at a3
  change _ ≤ Real.log (RW.SI.Cz (projW RW.FI _ z)) at a4
  rw [h1, c_eq_log, abs_le]
  have m1 := le_max_left (Real.log (RW.SI.Cz (h • projW RW.FI _ z)))
    (Real.log (RW.SI.Cz (projW RW.FI _ z)))
  have m2 := le_max_right (Real.log (RW.SI.Cz (h • projW RW.FI _ z)))
    (Real.log (RW.SI.Cz (projW RW.FI _ z)))
  constructor <;> linarith

/-- **Lemma 11.4 for frames, in the Hodge norm** (tex 4661–4688): the change from the star norm.
The constants depend on the walk, on the bound `C₀ e^{q ℓ}` of the star constant and on the bound
`Mm` of the moments of `e^ℓ`, not on the measure `ρ`. -/
theorem vol_two_sided (RW : RelWalk G) {Λ : ℝ} (HL : L114 RW Λ) {ℓ : unitAreaLocus A → ℝ}
    (hℓ : Measurable ℓ) {C₀ q p : ℝ} (hC₀ : 0 < C₀) (hq : 0 < q) (hp : 0 < p) {Mm : ℝ≥0∞}
    (hMm : Mm ≠ ⊤) (hCz : ∀ x, RW.SI.Cz x ≤ C₀ * Real.exp (q * ℓ x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ BL : BaseLaw RW,
      (∀ M : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (p * ℓ x))
        ∂(BL.ρ.map fun x => SL2.aSL (-(M : ℝ)) • x) ≤ Mm) →
      ∀ (N J : ℕ), N ≤ J → ∀ (Y : Type) [MeasurableSpace Y]
      (νY : Measure Y) [IsProbabilityMeasure νY] (x : Y → unitAreaLocus A),
      Measurable x → (∀ y, x y ∈ G.good) →
      νY.map x = (BL.ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) →
      ∀ F : Y → Fr0 G, Measurable F → (∀ y, 0 < gramDet (F y)) →
      (unifShear.prod νY) {r : ℝ × Y | ε * N < |1 / 2 * Real.log (gramDet (G.relCocycle.M
        (SL2.aSL N * SL2.uSL r.1) (x r.2) * F r.2) / gramDet (F r.2)) - N * Λ|} ≤
        ENNReal.ofReal (C * Real.exp (-c * N)) := by
  obtain ⟨C₁, c₁, hc₁, h114⟩ := HL (ε / 2) (by positivity)
  have hr : 0 < p * (ε / 2) / q := by positivity
  set K := Mm.toReal * Real.exp (p * Real.log C₀ / q) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max C₁ 0 + (K + K), min c₁ (p * (ε / 2) / q), by positivity, lt_min hc₁ hr, ?_⟩
  intro BL hmom N J hNJ Y _ νY _ x hx hxg hlaw F hF hFp
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 := l114_pull RW BL h114 hNJ νY hx hxg hlaw hF
  have h2 := mom_tail BL.hU hℓ hp hMm hmom hNJ νY hx hlaw unifShear (sh := id) measurable_id
    ((ε / 2 * N - Real.log C₀) / q)
  have h2' := mom_tail BL.hU hℓ hp hMm hmom (Nat.zero_le J) νY hx hlaw unifShear
    (sh := fun _ => 0) measurable_const ((ε / 2 * N - Real.log C₀) / q)
  simp only [Nat.cast_zero, SL2.aSL_zero, SL2.uSL_zero, mul_one, one_smul] at h2'
  have hsub : {r : ℝ × Y | ε * N < |1 / 2 * Real.log (gramDet (G.relCocycle.M
        (SL2.aSL N * SL2.uSL r.1) (x r.2) * F r.2) / gramDet (F r.2)) - N * Λ|} ⊆
      {q : ℝ × Y | ε / 2 * N < |RW.Gw.c (SL2.aSL N * SL2.uSL q.1)
        (wkOf G (d0_le G) RW.FI (x q.2) (F q.2)) - N * Λ|} ∪
      ({r : ℝ × Y | (ε / 2 * N - Real.log C₀) / q <
        ℓ ((SL2.aSL N * SL2.uSL (id r.1)) • x r.2)} ∪
      {r : ℝ × Y | (ε / 2 * N - Real.log C₀) / q < ℓ (x r.2)}) := by
    intro r hr
    by_contra hno
    rw [mem_union, mem_union, not_or, not_or] at hno
    obtain ⟨n1, n2, n3⟩ := hno
    simp only [mem_ofPred_eq, not_lt, id] at n1 n2 n3
    simp only [mem_ofPred_eq] at hr
    refine absurd hr (not_lt.2 ?_)
    set z := wkOf G (d0_le G) RW.FI (x r.2) (F r.2) with hz
    have hbz : projW RW.FI _ z = x r.2 := projW_wkOf (d0_le G) RW.FI (hxg r.2) (F r.2)
    have h3 := abs_c_sub_log_jB RW (SL2.aSL N * SL2.uSL r.1) z
    have h4 := Cz_pos RW (SL2.aSL N * SL2.uSL r.1) z
    have h4' := Cz_pos RW 1 z
    rw [one_smul] at h4'
    rw [hbz] at h3 h4 h4'
    have h5 := Real.log_le_log h4 (hCz _)
    have h5' := Real.log_le_log h4' (hCz _)
    rw [Real.log_mul hC₀.ne' (Real.exp_pos _).ne', Real.log_exp] at h5 h5'
    rw [le_div_iff₀ hq] at n2 n3
    have hj := jB_pos (FI := RW.FI) (SL2.aSL N * SL2.uSL r.1) z.1
    have h6 : 1 / 2 * Real.log (gramDet (G.relCocycle.M (SL2.aSL N * SL2.uSL r.1) (x r.2) *
        F r.2) / gramDet (F r.2)) = Real.log (jB RW.FI (SL2.aSL N * SL2.uSL r.1) z.1) := by
      rw [← jB_wkOf (d0_le G) RW.FI _ (hxg r.2) (hFp r.2), mul_div_assoc,
        div_self (hFp r.2).ne', mul_one, Real.log_pow]
      push_cast
      ring
    rw [h6]
    have h7 : max (Real.log (RW.SI.Cz ((SL2.aSL N * SL2.uSL r.1) • x r.2)))
        (Real.log (RW.SI.Cz (x r.2))) ≤ ε / 2 * N := max_le (by nlinarith) (by nlinarith)
    have h8 := abs_sub_le (Real.log (jB RW.FI (SL2.aSL N * SL2.uSL r.1) z.1))
      (RW.Gw.c (SL2.aSL N * SL2.uSL r.1) z) (N * Λ)
    rw [abs_sub_comm (Real.log _) (RW.Gw.c _ z)] at h8
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1
    ((measure_union_le _ _).trans (add_le_add h2 h2'))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h9 : Mm.toReal * Real.exp (-(p * ((ε / 2 * N - Real.log C₀) / q))) ≤
      K * Real.exp (-min c₁ (p * (ε / 2) / q) * N) := by
    rw [hK, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg
    have h9 := mul_le_mul_of_nonneg_right (min_le_right c₁ (p * (ε / 2) / q)) hN0
    have e : -(p * ((ε / 2 * N - Real.log C₀) / q)) =
        p * Real.log C₀ / q - p * (ε / 2) / q * N := by field_simp; ring
    rw [e]
    linarith
  have h10 : max C₁ 0 * Real.exp (-c₁ * N) ≤
      max C₁ 0 * Real.exp (-min c₁ (p * (ε / 2) / q) * N) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ (p * (ε / 2) / q)) hN0
    linarith
  rw [add_mul, add_mul]
  linarith

end Volume

section Upper

variable {m k : ℕ}

/-- **an upper bound for the volume growth of all planes** (deterministic): if the vectors of a
basis `E` have forward rates `a_i` and `L` bounds every sum of distinct `a_i`, then the volume of
every frame grows at most with the rate `L` -/
theorem gramDet_upper (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (E : Matrix (Fin m) (Fin m) ℝ)
    (hE : E.det ≠ 0) (a : Fin m → ℝ)
    (hrate : ∀ i, Tendsto (fun n : ℕ => Real.log (Ruelle79.eucl (A n *ᵥ fun r => E r i)) / n) atTop
      (𝓝 (a i))) {L : ℝ} (hL : ∀ T : Finset (Fin m), ∑ i ∈ T, a i ≤ L)
    (F : Matrix (Fin m) (Fin k) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, gramDet (A n * F) ≤ K * Real.exp (2 * n * (L + δ)) := by
  classical
  have hEu : IsUnit E.det := isUnit_iff_ne_zero.2 hE
  refine ⟨(m.choose k : ℝ) * gramDet (E⁻¹ * F), mul_nonneg (Nat.cast_nonneg _) (gramDet_nonneg _),
    ?_⟩
  have hδ' : 0 < δ / (k + 1) := by positivity
  have hcolb : ∀ᶠ n : ℕ in atTop, ∀ i, OseledetsAE.colNorm (A n * E) i ^ 2 ≤
      Real.exp (2 * n * (a i + δ / (k + 1))) := by
    refine Filter.eventually_all.2 fun i => ?_
    filter_upwards [(hrate i).eventually (gt_mem_nhds (show a i < a i + δ / (k + 1) by linarith)),
      eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hle : Ruelle79.eucl (A n *ᵥ fun r => E r i) ≤ Real.exp (n * (a i + δ / (k + 1))) := by
      rcases (Ruelle79.eucl_nonneg (A n *ᵥ fun r => E r i)).lt_or_eq with hpos | hz
      · rw [div_lt_iff₀ hn'] at hn
        rw [← Real.log_le_iff_le_exp hpos]
        nlinarith
      · rw [← hz]; exact (Real.exp_pos _).le
    rw [OseledetsAE.colNorm, OseledetsAE.col_mul_eq]
    calc Ruelle79.eucl (A n *ᵥ fun r => E r i) ^ 2 ≤ Real.exp (n * (a i + δ / (k + 1))) ^ 2 :=
          pow_le_pow_left₀ (Ruelle79.eucl_nonneg _) hle 2
      _ = Real.exp (2 * n * (a i + δ / (k + 1))) := by rw [sq, ← Real.exp_add]; ring_nf
  filter_upwards [hcolb] with n hn
  have e : A n * F = (A n * E) * (E⁻¹ * F) := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hEu]
  have h := det_gram_mul_le (A n * E) (E⁻¹ * F) (M := Real.exp (2 * n * (L + δ))) fun T => by
    refine (Ruelle79.gramDet_le_prod_col ((A n * E).submatrix id (subsetEmb T))).trans ?_
    calc ∏ j, (fun r => (A n * E).submatrix id (subsetEmb T) r j) ⬝ᵥ
          (fun r => (A n * E).submatrix id (subsetEmb T) r j)
        ≤ ∏ j, Real.exp (2 * n * (a (subsetEmb T j) + δ / (k + 1))) := by
          refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
          · exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          · refine le_trans (le_of_eq ?_) (hn (subsetEmb T j))
            rw [OseledetsAE.colNorm, Ruelle79.eucl, Real.sq_sqrt]
            · rfl
            · exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      _ = Real.exp (2 * n * (∑ i ∈ T.1, a i + k * (δ / (k + 1)))) := by
          rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 3
          rw [← image_subsetEmb T, Finset.sum_image (fun x _ y _ h => subsetEmb_injective T h)]
      _ ≤ Real.exp (2 * n * (L + δ)) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (add_le_add (hL _) ?_)
            (by positivity))
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  rw [e]
  refine h.trans (le_of_eq ?_)
  change _ * _ * gramDet (E⁻¹ * F) = _
  ring

/-- a frame of a plane that contains the vector `F u ≠ 0`: the volume of its images is bounded by
the length of the image of `F u` times the volume of the image of a frame with one vector less -/
theorem gramDet_le_of_vec (F : Matrix (Fin m) (Fin k) ℝ) {u : Fin k → ℝ} (hu : u ≠ 0) :
    ∃ (k' : ℕ) (F' : Matrix (Fin m) (Fin k') ℝ) (K : ℝ), 0 ≤ K ∧
      ∀ B : Matrix (Fin m) (Fin m) ℝ, gramDet (B * F) ≤
        K * (gramDet (B * F') * ((B *ᵥ (F *ᵥ u)) ⬝ᵥ (B *ᵥ (F *ᵥ u)))) := by
  cases k with
  | zero => exact absurd (Subsingleton.elim u 0) hu
  | succ k' =>
    obtain ⟨j₀, hj₀⟩ : ∃ j, u j ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    set c : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℝ :=
      MixedCase.snocCol ((1 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℝ).submatrix id j₀.succAbove) u
      with hc
    have hFc : F * c = MixedCase.snocCol (F.submatrix id j₀.succAbove) (F *ᵥ u) := by
      rw [hc, CD2.mul_snocCol']
      congr 1
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    have hdet : c.det ≠ 0 := by
      intro h0
      obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      rw [hc, CD2.snocCol_mulVec] at hw
      have h1 : w (Fin.last k') = 0 := by
        have h1 := congrFun hw j₀
        simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, (Fin.succAbove_ne j₀ _).symm, hj₀]
          using h1
      refine hw0 (funext fun j => Fin.lastCases h1 (fun j => ?_) j)
      have h2 := congrFun hw (j₀.succAbove j)
      simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, h1] using h2
    refine ⟨k', F.submatrix id j₀.succAbove, (c.det ^ 2)⁻¹, by positivity, fun B => ?_⟩
    have h1 := gramDet_mul_right (B * F) c
    rw [Matrix.mul_assoc, hFc, CD2.mul_snocCol'] at h1
    have h2 := gramDet_snocCol_le (B * F.submatrix id j₀.succAbove) (B *ᵥ (F *ᵥ u))
    rw [h1] at h2
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith

end Upper

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) `n = dim B / 2` -/
noncomputable abbrev nB : ℕ := S.dimB / 2

/-- (D) the fibre `𝓑 = π⁻¹ B = B ⊕ K` of the relative cocycle (tex 4539–4541), in coordinates that
are Hodge orthonormal at good points -/
noncomputable abbrev VB := Vrel S.I.G

/-- (D) the relative cocycle `A(h, x)` on `𝓑` -/
noncomputable abbrev Arel (h : SL(2, ℝ)) (x : unitAreaLocus S.P.A) : S.VB ≃ₗ[ℝ] S.VB :=
  relArel S.I.G h x

/-- (D) `N = Ê^-(x)`, the forward contracting subspace of `𝓑` (tex 4543–4544) -/
noncomputable abbrev Nsub (x : unitAreaLocus S.P.A) : Submodule ℝ S.VB := fwdSub S.I.G x

/-- (D) `d₀`-frames of `𝓑`, `d₀ = n + r`: matrices whose columns span a `d₀`-plane -/
noncomputable abbrev Fr0 := Matrix (Fin (S.I.G.V.N - 2 + S.I.G.V.r)) (Fin (S.nB + S.I.G.V.r)) ℝ

/-- the spectrum of `𝓑` and the integrability of the relative cocycle -/
theorem relOselA : OseledetsRelA S.I.G S.nB (S.nB + S.I.G.V.r) (S.Λ S.nB) := by
  obtain ⟨C₁, hC₁⟩ := Sat10Top.relArel_bound S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I
  exact Sat10Top.oseledetsRelA S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I.G zero_le_two hC₁
    (Sat6.relSpectrum_of_bSpectrum S.T.hMET S.I.G S.hμ.affine
      (Sat6.bSpectrum_of_rates S.I S.hμ.affine))

theorem relOsel : OseledetsRelX S.I.G S.μ S.nB (S.nB + S.I.G.V.r) (S.Λ S.nB) :=
  S.relOselA.toX S.T.hMET S.hμ.affine

/-- at almost every point the volume of every plane of `𝓑` grows at most with the rate `Λ_n` -/
theorem rel_upper : ∀ᵐ x ∂S.μ, ∀ (k : ℕ)
    (F : Matrix (Fin (S.I.G.V.N - 2 + S.I.G.V.r)) (Fin k) ℝ) (δ : ℝ), 0 < δ →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j : ℕ in atTop, gramDet (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) x * F) ≤
      K * Real.exp (2 * j * (S.Λ S.nB + δ)) := by
  classical
  have O := S.relOselA
  obtain ⟨D⟩ := S.I.G.nonempty_metData_rel S.T.hMET S.hμ.affine O.int_pos O.int_neg
  have hΔ : ∀ᵐ x ∂S.μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
  filter_upwards [hΔ, O.spec.topSum D] with x hx htop k F δ hδ
  obtain ⟨E, ρr, hE, -, hEW, hgroup, -⟩ := OseledetsAE.exists_adapted_basis D hx
  have hEinj : Function.Injective E.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hE))
  have hcol0 : ∀ i, (fun k => E k i) ≠ 0 := fun i h0 => by
    have h1 : E *ᵥ Pi.single i 1 = E *ᵥ 0 := by
      rw [Matrix.mulVec_single_one, Matrix.mulVec_zero]
      exact h0
    have h2 := congrFun (hEinj h1) i
    simp at h2
  refine gramDet_upper (fun j => S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) x) E hE
    (fun i => D.lam x (ρr i)) (fun i => ?_) (fun T => ?_) F hδ
  · refine (D.rate_nat hx (hEW i) (hcol0 i)).congr fun j => ?_
    have e : Ruelle79.iter (MeasurableEquiv.smul (SL2.aSL 1) :
        unitAreaLocus S.P.A ≃ᵐ unitAreaLocus S.P.A) (S.I.G.relCocycle.M (SL2.aSL 1)) j x =
          S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) x := S.I.G.iter_relM x j
    rw [e]
  · rw [← htop, ← hgroup (fun r => 0 ≤ D.lam x r) (fun r => D.lam x r)]
    calc ∑ i ∈ T, D.lam x (ρr i)
        ≤ ∑ i ∈ T.filter (fun i => 0 ≤ D.lam x (ρr i)), D.lam x (ρr i) := by
          rw [← Finset.sum_filter_add_sum_filter_not T (fun i => 0 ≤ D.lam x (ρr i))]
          have : ∑ i ∈ T.filter (fun i => ¬ 0 ≤ D.lam x (ρr i)), D.lam x (ρr i) ≤ 0 :=
            Finset.sum_nonpos fun i hi => (not_le.1 (Finset.mem_filter.1 hi).2).le
          linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.subset_univ T))
          fun i hi _ => (Finset.mem_filter.1 hi).2

/-- **the lower space** (tex 4585–4587): at almost every point, the volume of a `d₀`-plane that is
not complementary to `N` grows with a rate less than `Λ_n` -/
theorem rel_lower_space : ∀ᵐ x ∂S.μ, ∀ F : S.Fr0, 0 < gramDet F →
    ¬ IsCompl (colSpan F) (S.Nsub x) → ∃ Λ' < S.Λ S.nB, ∀ᶠ k : ℕ in atTop,
      Real.log (gramDet (S.I.G.relCocycle.M (SL2.aSL (k : ℝ)) x * F)) / (2 * k) ≤ Λ' := by
  filter_upwards [S.rel_upper, S.relOsel.hdim] with x hup hdim F hF hc
  have hFinj := (gramDet_pos_iff F).1 hF
  -- the plane meets `N`
  have hfin : Module.finrank ℝ (colSpan F) = S.nB + S.I.G.V.r := by
    rw [← range_mulVecLin_eq_colSpan, LinearMap.finrank_range_of_inj hFinj, Module.finrank_fin_fun]
  have hdim' : Module.finrank ℝ (S.Nsub x) = S.nB := hdim
  have hinf : colSpan F ⊓ S.Nsub x ≠ ⊥ := by
    intro h0
    refine hc ((Submodule.isCompl_iff_disjoint _ _ ?_).2 (disjoint_iff.2 h0))
    rw [Module.finrank_fin_fun, hfin, hdim']
    have := S.relOselA.hdim₀
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hvF, hvN⟩ := hv
  rw [← range_mulVecLin_eq_colSpan] at hvF
  obtain ⟨u, rfl⟩ := hvF
  have hu : u ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  obtain ⟨δ₀, hδ₀, C, hC⟩ := hvN
  obtain ⟨k', F', K, hK, hle⟩ := gramDet_le_of_vec F hu
  obtain ⟨K₂, hK₂, hup'⟩ := hup k' F' (δ₀ / 2) (by positivity)
  set D : ℝ := ((S.I.G.V.N - 2 + S.I.G.V.r : ℕ) : ℝ) with hD
  set K₃ : ℝ := K * (K₂ * (D * C ^ 2)) + 1 with hK₃
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hK₃0 : 0 < K₃ := by positivity
  refine ⟨S.Λ S.nB - δ₀ / 4, by linarith, ?_⟩
  have hz : Tendsto (fun k : ℕ => Real.log K₃ / 2 / k) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [hup', hz.eventually (gt_mem_nhds (show (0 : ℝ) < δ₀ / 4 by positivity)),
    eventually_gt_atTop 0] with k h1 h2 h3
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 h3
  set B := S.I.G.relCocycle.M (SL2.aSL (k : ℝ)) x with hB
  have hBu : IsUnit B.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have := S.I.G.abs_det_relM (SL2.aSL (k : ℝ)) x
    rw [← hB, h0, abs_zero] at this
    exact zero_ne_one this
  have hpos : 0 < gramDet (B * F) := gramDet_mul_left_pos hBu hFinj
  have hv1 : ‖B *ᵥ (F *ᵥ u)‖ ≤ C * Real.exp (-(δ₀ * k)) := hC k
  have hv2 : (B *ᵥ (F *ᵥ u)) ⬝ᵥ (B *ᵥ (F *ᵥ u)) ≤ D * (C * Real.exp (-(δ₀ * k))) ^ 2 := by
    calc (B *ᵥ (F *ᵥ u)) ⬝ᵥ (B *ᵥ (F *ᵥ u))
        ≤ ∑ _i : Fin (S.I.G.V.N - 2 + S.I.G.V.r), (C * Real.exp (-(δ₀ * k))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h4 := (norm_le_pi_norm (B *ᵥ (F *ᵥ u)) i).trans hv1
          rw [Real.norm_eq_abs] at h4
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h4 2
      _ = D * (C * Real.exp (-(δ₀ * k))) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 : gramDet (B * F) ≤ K₃ * Real.exp (2 * k * (S.Λ S.nB - δ₀ / 2)) := by
    calc gramDet (B * F) ≤ K * (gramDet (B * F') * ((B *ᵥ (F *ᵥ u)) ⬝ᵥ (B *ᵥ (F *ᵥ u)))) := hle B
      _ ≤ K * ((K₂ * Real.exp (2 * k * (S.Λ S.nB + δ₀ / 2))) *
          (D * (C * Real.exp (-(δ₀ * k))) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h1 hv2 ?_ (by positivity)) hK
          exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      _ = (K * (K₂ * (D * C ^ 2))) * Real.exp (2 * k * (S.Λ S.nB - δ₀ / 2)) := by
          have e : Real.exp (2 * k * (S.Λ S.nB - δ₀ / 2)) =
              Real.exp (2 * k * (S.Λ S.nB + δ₀ / 2)) * (Real.exp (-(δ₀ * k))) ^ 2 := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]
            ring_nf
          rw [e]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hK₃]; linarith) (Real.exp_pos _).le
  have h6 := Real.log_le_log hpos h5
  rw [Real.log_mul hK₃0.ne' (Real.exp_pos _).ne', Real.log_exp] at h6
  rw [div_lt_iff₀ hk] at h2
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- a uniform moment of `sys⁻¹` for `μ` -/
private lemma momTop : (1 : ℝ≥0∞) + ∫⁻ x, S.P.𝔐.sysInv 1 x ∂S.μ ≠ ⊤ :=
  haveI := S.coverFacts
  ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    NRW20.systole_integrable S.hg S.hκ S.P.𝔐 S.μ S.hμ.affine S.hμ.ergodic 1 le_rfl one_lt_two⟩

/-- Remark 11.3: the essential span over the group is the one over the horocycle -/
theorem relHoro : ∀ᵐ x ∂S.μ, essAnn HaarCells.ηSL (PhiH S.I.G S.nB x) =
    essAnn volume (fun s : ℝ => PhiH S.I.G S.nB x (SL2.uSL s)) := by
  have := S.isProb
  obtain ⟨C₁, hC₁⟩ := Sat10Top.relArel_bound S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I
  exact Top17.hhoro_of_cell S.I.G S.nB _ _ S.relOsel (hinvR_of_affine S.μ S.hμ.affine)
    (Sat10Top.logSys S.P.𝔐) (Sat10Top.measurable_logSys_smul S.hg S.hκ S.P.𝔐) one_pos S.momTop
    (Sat10Top.hmom_logSys S.P.𝔐 S.μ S.hμ.affine) zero_le_two hC₁ HaarCells.ηSL HaarCells.hcell_ηSL
    (Sat6.measurable_PhiH S.I.G _)

/-- the projected pulled-back planes are Zariski dense among the Lagrangians (tex 4597–4603) -/
theorem relDense : ∀ᵐ x ∂S.μ, FrameDense (relJ S.I) volume (fun s => frameOf (fun k => relPi S.I
    ((relPlaneModelFwd S.I.G S.nB (projW S.FI (S.nB + S.I.G.V.r)) (planeW S.FI (S.nB + S.I.G.V.r))
      (projW_smul S.FI _) (planeW_smul S.FI _)).Ψ x s k))) := by
  have := S.isProb
  obtain ⟨C₁, hC₁⟩ := Sat10Top.relArel_bound S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I
  exact hdense_of_inputs S.I S.hμ.affine S.FI S.relOsel (Sat10Top.logSys S.P.𝔐)
    (Sat10Top.measurable_logSys_smul S.hg S.hκ S.P.𝔐) one_pos S.momTop
    (Sat10Top.hmom_logSys S.P.𝔐 S.μ S.hμ.affine) zero_le_two hC₁ (Sat6.measurable_PhiH S.I.G _)

/-- **Lemma 11.2 (Transversality in degree `d₀`)** (tex 4584–4589), `d₀ = n + r`.

"At an affine regular point the unique fastest `d₀`-wedge in `𝓑` has exponent `Λ_n`, and the lower
space consists of the wedges whose exterior product with the volume line of `N = Ê^-` vanishes.  For
almost every affine center there is no nonzero simple wedge in the common lower space along the
horocycle."

A nonzero simple wedge is given by a `d₀`-plane `P ⊂ 𝓑`; its exterior product with the volume line
of `N` vanishes exactly when `P` is not complementary to `N`.  For `μ`-almost every `x`:
`dim N = n`; the volume of every `P` complementary to `N` grows with the exact rate `Λ_n` along
`a_k`, and that of every other `P` with a rate less than `Λ_n`; and for every `P` it is false that
`A(u_s, x) P` is in the lower space at `u_s x` for almost every `s`. -/
theorem lemma_11_2 : ∀ᵐ x ∂S.μ, Module.finrank ℝ (S.Nsub x) = S.nB ∧
    (∀ F : S.Fr0, 0 < gramDet F → IsCompl (colSpan F) (S.Nsub x) →
      Tendsto (fun k : ℕ => Real.log (gramDet (S.I.G.relCocycle.M (SL2.aSL (k : ℝ)) x * F)) /
        (2 * k)) atTop (𝓝 (S.Λ S.nB))) ∧
    (∀ F : S.Fr0, 0 < gramDet F → ¬ IsCompl (colSpan F) (S.Nsub x) →
      ∃ Λ' < S.Λ S.nB, ∀ᶠ k : ℕ in atTop,
        Real.log (gramDet (S.I.G.relCocycle.M (SL2.aSL (k : ℝ)) x * F)) / (2 * k) ≤ Λ') ∧
    ∀ P : Submodule ℝ S.VB, Module.finrank ℝ P = S.nB + S.I.G.V.r →
      ¬ ∀ᵐ s ∂(volume : Measure ℝ),
        ¬ IsCompl (P.map (S.Arel (SL2.uSL s) x : S.VB →ₗ[ℝ] S.VB)) (S.Nsub (SL2.uSL s • x)) := by
  have := S.isProb
  have hsh := hshear_of_EFW18 S.I S.μ S.nB (EFW18.EFW_of_axiom S.hg S.hκ S.hμ.affine S.I _)
    (hinvR_of_affine S.μ S.hμ.affine) S.hμ.ergodic HaarCells.ηSL HaarCells.hqi_ηSL
    (Sat6.measurable_PhiH S.I.G _) S.relHoro
  have hgood := (S.I.hullSetup S.hμ.affine).ae_ae_uSL_mem (E := relGood S.I.G S.nB) S.relOsel.hdim
  filter_upwards [S.relOsel.hdim, S.relOsel.hvol, hsh, S.relDense, hgood,
    S.rel_lower_space] with x h1 h2 h3 h4 h5 h6
  refine ⟨h1, h2, h6, fun P hP hall => ?_⟩
  refine rel_transversality_of_frameDense (volume : Measure ℝ) (relJ S.I) (relJ_anti S.I)
    (relJ_det S.I) (relPi S.I) (relPi_range S.I) (relPi_ker S.I)
    (fun s => PhiH S.I.G S.nB x (SL2.uSL s))
    (essAnn volume (fun s : ℝ => PhiH S.I.G S.nB x (SL2.uSL s)))
    (ae_forall_mem_essAnn _ _) (fun a ha => ha) h3 h4 P hP ?_
  filter_upwards [hall, h5] with s hs hg hc
  refine hs ?_
  rw [isCompl_map_left_iff, Setting.Nsub, ← span_relNfr S.I.G S.nB hg, Submodule.map_span,
    ← range_comp]
  exact hc

/-- (D) the walk of Lemma 11.4 on the `d₀`-planes of `𝓑`, with the heights `f_N`, `N ∈ 𝒜_M`, and
bounds `Cb` for them -/
noncomputable def relWalk (Cb : S.Loci → ℝ≥0∞) : RelWalk S.I.G where
  FI := S.FI
  SI := Sat10Top.starSI S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I
  ι := S.Loci
  Nset := fun a => a.1
  F := S.ht
  hF := S.ht_reg
  a₀ := S.loc₀
  Cb := Cb

/-- Lemma 11.4 in the star norm -/
theorem relL114 (Cb : S.Loci → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    L114 (S.relWalk Cb) (S.Λ S.nB) := by
  have := S.isProb
  have := S.coverFacts
  obtain ⟨C₀, qm, hC₀, hqm, hCz⟩ := Sat10Top.starSI_Cz_le S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I
  refine l114_of_flat S.I (S.relWalk Cb) hCb
    (fun a h x => excludedLoci_smul_iff a h x) S.μ (RelFlat.ae_good S.I.G)
    (Sat6.measurableSet_bad S.I.G (Sat8.sec7Inputs S.T.C.G S.T.C₀.G.stdCmp) S.FI _ _) _ S.relOsel
    (Sat10Top.logSys S.P.𝔐)
    (Sat10Top.measurable_logSys_smul S.hg S.hκ S.P.𝔐) hC₀ hqm hCz one_pos S.momTop
    (Sat10Top.hmom_logSys S.P.𝔐 S.μ S.hμ.affine)
    (EFW18.EFW_of_axiom S.hg S.hκ S.hμ.affine S.I _) (hinvR_of_affine S.μ S.hμ.affine)
    S.hμ.ergodic HaarCells.ηSL HaarCells.hqi_ηSL (Sat6.measurable_PhiH S.I.G _) S.relHoro
    S.relDense ?_
  exact Top18.hclass_relWalkPin S.hg S.hκ S.P.𝔐 S.x₀ S.μ S.hμ.affine S.hμ.ergodic S.hμ.support 0
    (fun N _ => ⟨0, ENNReal.zero_ne_top, fun j => by simp⟩) S.hdich S.huniq S.I S.FI
    (Sat10Top.starSI S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I)

/-- **Lemma 11.4 (Forward growth in degree `d₀`), with (11.2)** (tex 4661–4668): "For every initial
distribution of `d₀`-planes in `𝓑` over `ρ_{i+N}`, chosen before an independent shear `s` uniform on
`[-1, 1]`, and for a nonzero volume wedge `w` of that plane,
`|log (‖⋀^{d₀} A(a_N u_s, Z) w‖_J / ‖w‖_J) - Λ_n N| ≤ ε N` off mass `C_ε e^{-c_ε N}`."

`ρ` is a measure with the hypotheses of Theorem 1.10 and the bounds `Cb` for the heights and `Ms`
for `∫ sys^{-3/2} dρ_j`; the constants depend on these bounds and on `ε`, not on `ρ`.  The
distribution of planes is a probability space `(Y, νY)` with a base point `x` of law `ρ_J`, `J ≥ N`,
and a frame `F` of a `d₀`-plane over it, both arbitrary measurable functions.  The coordinates of
`𝓑` are Hodge orthonormal, so `(gramDet (A F) / gramDet F)^{1/2}` is the ratio of the Hodge norms of
the wedge. The points `x` are taken in the set `good` of the points with one branch, which has full
`ρ_J`-measure (`Initial.ae_good`). -/
theorem lemma_11_4 (Cb : S.Loci → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) {Ms : ℝ≥0∞} (hMs : Ms ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ρ : Measure (unitAreaLocus S.P.A), S.Initial ρ →
      (∀ (j : ℕ) (a : S.Loci), ∫⁻ x, S.ht a x ∂(ρ.map fun x => SL2.aSL (-(j : ℝ)) • x) ≤ Cb a) →
      (∀ j : ℕ, ∫⁻ x, S.P.𝔐.sysInv (3 / 2) x ∂(ρ.map fun x => SL2.aSL (-(j : ℝ)) • x) ≤ Ms) →
      ∀ (N J : ℕ), N ≤ J → ∀ (Y : Type) [MeasurableSpace Y] (νY : Measure Y)
        [IsProbabilityMeasure νY] (x : Y → unitAreaLocus S.P.A), Measurable x →
        (∀ y, x y ∈ S.I.G.good) → νY.map x = (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) →
        ∀ F : Y → S.Fr0, Measurable F → (∀ y, 0 < gramDet (F y)) →
        (unifShear.prod νY) {q : ℝ × Y | ε * N < |1 / 2 * Real.log (gramDet
          (S.I.G.relCocycle.M (SL2.aSL N * SL2.uSL q.1) (x q.2) * F q.2) / gramDet (F q.2)) -
            N * S.Λ S.nB|} ≤ ENNReal.ofReal (C * Real.exp (-c * N)) := by
  obtain ⟨C₀, qm, hC₀, hqm, hCz⟩ := Sat10Top.starSI_Cz_le S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I
  have hℓ : Measurable (Sat10Top.logSys S.P.𝔐) := by
    have h := Sat10Top.measurable_logSys_smul S.hg S.hκ S.P.𝔐 0
    simpa only [Nat.cast_zero, SL2.aSL_zero, one_smul] using h
  have h0 : ∀ x : unitAreaLocus S.P.A, 0 ≤ Sat10Top.logSys S.P.𝔐 x := fun x => le_max_right _ _
  obtain ⟨C, c, hC, hc, H⟩ := vol_two_sided (S.relWalk Cb) (S.relL114 Cb hCb) hℓ hC₀
    (by linarith : 0 < qm + 1) (by norm_num : (0 : ℝ) < 3 / 2)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hMs⟩)
    (fun x => (hCz x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
      have := h0 x
      nlinarith)) hC₀.le)) hε
  refine ⟨C, c, hC, hc, fun ρ hρ hH hsys N J hNJ Y _ νY _ x hx hxg hlaw F hF hFp => ?_⟩
  have := hρ.prob
  refine H ⟨ρ, hρ.uInv, hH⟩ (fun M => ?_) N J hNJ Y νY x hx hxg hlaw F hF hFp
  have hpr : IsProbabilityMeasure (ρ.map fun x : unitAreaLocus S.P.A => SL2.aSL (-(M : ℝ)) • x) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const_smul _).measurable.aemeasurable).2 inferInstance
  refine (lintegral_mono fun x => Sat10Top.ofReal_exp_logSys_le S.P.𝔐 (by norm_num) x).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add le_rfl (hsys M)

end Setting

end Sat21
end RationalBilliards
