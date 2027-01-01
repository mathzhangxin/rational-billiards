/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.CorrectionLateVisits

/-!
# Lemma 8.3, second sentence: the lifted line

Paper, tex 3097–3100 (statement), 3102–3117 (proof), `S ≠ K` (`ℓ < n`): "when `S ≠ K`, the
operator `b_j T` modulo `T D` has image in the terminal lifted next line up to `o(1)`, with zero
limiting `Q` component in eq:quotient".

* `line_core`: linear algebra at the two ends (`LinearCorrectionRel.rel_lifted_line`), with the
  coefficient on the line explicit: it is the pairing `b_j Ω(T v, f_Y)`;
* `line_visit`: the same at one visit of a positive stage;
* `wN`, `ae_termRep_wN`: the paper's unit representative `f_Y` of `F_Y/G_Y` (explicit);
* `exists_line`: **the second sentence of Lemma 8.3**, with the error `C₉ e^{-ε₁ j} ‖v‖` at every
  visit off a set of small mass;
* `displ_of_line`: the coordinates of the terminal displacement (tex 3143–3146, 3425–3436).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Cor59Alg Sat14Com RelPrefix58 Sat10Rel Sat13Rel Sat15Com

section Core

variable {d ℓ : ℕ}

/-- **The lifted line, from the frames at the two ends** (tex 3097–3117).  Notation of
`Sat15Com.pyt_core`.  Modulo `T span(x, y, Ê_ℓ)` the vector `b T w` is `b Ω(T w, f)` times the
terminal lifted vector `E₁' e`, up to `(1 + C_e C_f) C_s b N / Jac`. -/
theorem line_core (T T' Jm : Matrix (Fin d) (Fin d) ℝ) (hT : T.transpose * Jm * T = Jm)
    (hT' : T' * T = 1) (W : Submodule ℝ (Fin d → ℝ)) (x y : Fin d → ℝ)
    {E₀ E₀' : Matrix (Fin d) (Fin ℓ) ℝ} {E₁ E₁' : Matrix (Fin d) (Fin (ℓ + 1)) ℝ}
    {C₀ : Matrix (Fin ℓ) (Fin ℓ) ℝ} {C₁ : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ}
    (hE₁W : ∀ a, E₁ *ᵥ a ∈ W) (ht₀ : T * E₀ = E₀' * C₀)
    (hC₀ : IsUnit C₀.det) (ht₁ : T * E₁ = E₁' * C₁) (h₀' : 0 < gramDet E₀')
    (hsub : ∀ a, ∃ b, E₀' *ᵥ a = E₁' *ᵥ b) {f : Fin d → ℝ}
    (hxf : form Jm (T *ᵥ x) f = 0) (hyf : form Jm (T *ᵥ y) f = 0)
    (hf₀ : ∀ a, form Jm (E₀' *ᵥ a) f = 0) {e : Fin (ℓ + 1) → ℝ} (he : form Jm (E₁' *ᵥ e) f = 1)
    {Cg Cf Ce Cs N bj g₀ g₁ c : ℝ} (hCg : 0 ≤ Cg) (hCf : 0 ≤ Cf) (hCe : 0 ≤ Ce)
    (hN : 0 ≤ N) (hbj : 0 ≤ bj) (hg₀ : 0 < g₀) (hc : 0 < c)
    (hee : eucl (E₁' *ᵥ e) ≤ Ce)
    (hfT : ∀ v, |form Jm (T *ᵥ v) f| ≤ Cg * eucl v) (hf : ∀ v, |form Jm v f| ≤ Cf * eucl v)
    (hsplit : ∀ w, ∃ s t : ℝ, ∃ b ∈ W, w = s • x + t • y + b ∧ eucl b ≤ Cs * eucl w)
    (hwedge : ∀ M : Matrix (Fin d) (Fin (ℓ + 1 + 1)) ℝ, (∀ a, M *ᵥ a ∈ W) →
      gramDet (T * M) ≤ N ^ 2 * gramDet M)
    (hE₁p : 0 < gramDet E₁) (hE₁ : gramDet E₁ ≤ g₁) (hE₁' : g₀ ≤ gramDet E₁')
    (hdet : c ^ 2 ≤ C₁.det ^ 2) (w : Fin d → ℝ) :
    ∃ u ∈ Submodule.span ℝ {x, y} ⊔ LinearMap.range E₀.mulVecLin,
      eucl (bj • (T *ᵥ w) - (bj * form Jm (T *ᵥ w) f) • (E₁' *ᵥ e) - T *ᵥ u) ≤
        (1 + Ce * Cf) * Cs * (bj * N / (c * Real.sqrt (g₀ / g₁))) * eucl w := by
  have hTT : T * T' = 1 := mul_eq_one_comm.1 hT'
  have hinj : Function.Injective T.mulVec := fun u v h => by
    have := congrArg (T' *ᵥ ·) h
    simpa only [mulVec_mulVec, hT', one_mulVec] using this
  have hgT : T *ᵥ (T' *ᵥ f) = f := by rw [mulVec_mulVec, hTT, one_mulVec]
  have hfm : ∀ v, form Jm v (T' *ᵥ f) = form Jm (T *ᵥ v) f := fun v => by
    rw [← form_mulVec Jm T hT, hgT]
  have hg₁ : 0 < g₁ := hE₁p.trans_le hE₁
  have ho := onz_spec hE₁p
  set F := E₁ * onz (E₁.transpose * E₁) with hF
  have hFo : F.transpose * F = 1 := by
    rw [hF, transpose_mul]
    calc _ = (onz (E₁.transpose * E₁)).transpose * (E₁.transpose * E₁) *
          onz (E₁.transpose * E₁) := by simp only [Matrix.mul_assoc]
      _ = 1 := ho
  set J := c * Real.sqrt (g₀ / g₁) with hJd
  have hJ : 0 < J := mul_pos hc (Real.sqrt_pos.2 (div_pos hg₀ hg₁))
  have h₁' : 0 < gramDet E₁' := hg₀.trans_le hE₁'
  set D := Submodule.span ℝ {x, y} ⊔ LinearMap.range E₀.mulVecLin with hD
  have hTe : T *ᵥ (T' *ᵥ (E₁' *ᵥ e)) = E₁' *ᵥ e := by rw [mulVec_mulVec, hTT, one_mulVec]
  have hE0 : ∀ v ∈ LinearMap.range E₀.mulVecLin, form Jm v (T' *ᵥ f) = 0 := by
    rintro _ ⟨a, rfl⟩
    rw [hfm, mulVecLin_apply, mulVec_mulVec, ht₀, ← mulVec_mulVec]
    exact hf₀ _
  have key := rel_lifted_line T Jm hT D (LinearMap.range E₀.mulVecLin) W x y
    (T' *ᵥ (E₁' *ᵥ e)) (T' *ᵥ f) le_sup_right
    (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
    (Submodule.mem_sup_left (Submodule.subset_span (by simp))) hE0
    (by rw [hfm, hTe, he]) F hFo
    (by
      intro a
      set v := C₁ *ᵥ (onz (E₁.transpose * E₁) *ᵥ a) with hv
      have h1 : T *ᵥ (F *ᵥ a) = E₁' *ᵥ v := by
        rw [hF, ← mulVec_mulVec, mulVec_mulVec, ht₁, ← mulVec_mulVec]
      set t := form Jm (E₁' *ᵥ v) f with ht
      have h2 : form Jm (E₁' *ᵥ (v - t • e)) f = 0 := by
        rw [mulVec_sub, mulVec_smul, sub_eq_add_neg, ← neg_smul, form_add_left, form_smul_left, he]
        ring
      obtain ⟨u, hu⟩ := mem_lower Jm E₀' E₁' h₀' h₁' hsub hf₀ he h2
      refine ⟨_, ⟨C₀⁻¹ *ᵥ u, rfl⟩, t, hinj ?_⟩
      show T *ᵥ (F *ᵥ a) = T *ᵥ _
      have h3 : T *ᵥ (E₀ *ᵥ (C₀⁻¹ *ᵥ u)) = E₀' *ᵥ u := by
        rw [mulVec_mulVec, ht₀, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hC₀,
          Matrix.mul_one]
      rw [h1, mulVec_add, mulVec_smul, mulVecLin_apply, h3, hTe, ← hu, mulVec_sub, mulVec_smul]
      abel)
    (fun a => by rw [hF, ← mulVec_mulVec]; exact hE₁W _) hCg hCf hN hJ hbj
    (fun v => by rw [hfm]; exact hfT v) (fun v => by rw [hgT]; exact hf v) hsplit hwedge
    (by
      have h1 : gramDet (T * F) =
          (onz (E₁.transpose * E₁)).det ^ 2 * (C₁.det ^ 2 * gramDet E₁') := by
        rw [hF, ← Matrix.mul_assoc, ht₁]
        rw [← gd_fin, gd_mul, gd_mul, gd_fin]
      have h2 : (onz (E₁.transpose * E₁)).det ^ 2 * gramDet E₁ = 1 := by
        rw [← gd_fin E₁, ← gd_mul, ← hF, gd, hFo, det_one]
      have h3 : 1 / g₁ ≤ (onz (E₁.transpose * E₁)).det ^ 2 := by
        rw [div_le_iff₀ hg₁, ← h2]
        exact mul_le_mul_of_nonneg_left hE₁ (sq_nonneg _)
      rw [h1, hJd, mul_pow, Real.sq_sqrt (div_pos hg₀ hg₁).le]
      calc c ^ 2 * (g₀ / g₁) = 1 / g₁ * (c ^ 2 * g₀) := by ring
        _ ≤ _ := mul_le_mul h3 (mul_le_mul hdet hE₁' hg₀.le (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) hg₀.le) (sq_nonneg _)) w
  obtain ⟨u, hu, c', h1, -⟩ := key
  rw [hTe] at h1
  refine ⟨u, hu, ?_⟩
  -- the displacement along `T D₀` pairs to zero with `f`
  have hu0 : form Jm (T *ᵥ u) f = 0 := by
    let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v => form Jm (T *ᵥ v) f
        map_add' := fun u v => by rw [mulVec_add, form_add_left]
        map_smul' := fun c v => by rw [mulVec_smul, form_smul_left]; rfl }
    have hle : D ≤ LinearMap.ker φ := by
      refine sup_le (Submodule.span_le.2 ?_) fun v hv => ?_
      · rintro v (rfl | rfl)
        · exact hxf
        · exact hyf
      · have := hE0 v hv
        rw [hfm] at this
        exact this
    exact hle hu
  set ρ := bj • (T *ᵥ w) - c' • (E₁' *ᵥ e) - T *ᵥ u with hρ
  have hρ1 : eucl ρ ≤ bj * N / J * Cs * eucl w := by
    have h2 : eucl ρ ≤ bj * N * Cs * eucl w / J := by
      rw [le_div_iff₀ hJ, mul_comm]; exact h1
    calc _ ≤ _ := h2
      _ = _ := by ring
  have hρf : form Jm ρ f = bj * form Jm (T *ᵥ w) f - c' := by
    rw [hρ, sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ (T *ᵥ u), ← neg_smul, form_add_left,
      form_add_left, form_smul_left, form_smul_left, form_smul_left, he, hu0]
    ring
  have h3 : bj • (T *ᵥ w) - (bj * form Jm (T *ᵥ w) f) • (E₁' *ᵥ e) - T *ᵥ u =
      ρ + (-form Jm ρ f) • (E₁' *ᵥ e) := by
    rw [hρf, hρ]; module
  have hρ0 := eucl_nonneg ρ
  rw [h3]
  calc _ ≤ eucl ρ + eucl ((-form Jm ρ f) • (E₁' *ᵥ e)) := eucl_add_le _ _
    _ ≤ eucl ρ + Cf * eucl ρ * Ce := by
        rw [eucl_smul, abs_neg]
        exact add_le_add_right (mul_le_mul (hf ρ) hee (eucl_nonneg _) (by positivity)) _
    _ = (1 + Ce * Cf) * eucl ρ := by ring
    _ ≤ (1 + Ce * Cf) * (bj * N / J * Cs * eucl w) :=
        mul_le_mul_of_nonneg_left hρ1 (by positivity)
    _ = _ := by ring

end Core

open Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageCodingV3 Sat10Inc
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Visit

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}

/-- the plane `span(x, y, Ê_ℓ)` at a marked point: the part of `D` in eq:WDP without `S` -/
noncomputable def coreD (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (ℓ : ℕ) (p : I.G.Mt) :
    Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  Submodule.span ℝ {(I.G.dev p).1, (I.G.dev p).2} ⊔
    LinearMap.range (I.ptLift FI Fl ℓ p).mulVecLin

/-- the rows at the earlier point pair to zero with every vector of the harmonic frame at the
terminal point (tex 778–780, 3104) -/
lemma row_perp {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) (j : ℕ) {Y : unitAreaLocus A}
    (hYd : Y = SL2.aSL (j : ℝ) • I.G.pr p) (z : Fin (I.G.V.N - 2 + I.G.V.r) → ℝ) :
    I.G.V.Ωf (I.G.ρ (trMat I.G j p)⁻¹ (I.G.dev p).1) (frS I.G Y z) = 0 ∧
      I.G.V.Ωf (I.G.ρ (trMat I.G j p)⁻¹ (I.G.dev p).2) (frS I.G Y z) = 0 := by
  subst hYd
  set γ := trMat I.G j p with hγ
  have hY : I.G.pr (SL2.aSL (j : ℝ) • p) ∈ I.G.good := by
    rw [I.G.pr_smul]; exact (I.G.smul_mem_good_iff _ _).2 hp
  obtain ⟨z', hz⟩ : ∃ z', I.G.ρ γ (frS I.G (SL2.aSL (j : ℝ) • I.G.pr p) z) = frV I.G p z' := by
    have h1 := frV_smul hY (SL2.aSL (-(j : ℝ))) z
    rw [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul, I.G.pr_smul] at h1
    refine ⟨_, Eq.trans ?_ h1.symm⟩
    rw [frV_apply, I.G.pr_smul]; rfl
  have h3 : ∀ v, I.G.V.Ωf (I.G.ρ γ⁻¹ v) (frS I.G (SL2.aSL (j : ℝ) • I.G.pr p) z) =
      I.G.V.Ωf v (frV I.G p z') := fun v => by
    rw [← hz, ← I.G.ρ_symp γ, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  rw [h3, h3]
  exact frV_perp hp z'

/-- **the second sentence of Lemma 8.3 at one visit** (tex 3097–3117).  Notation of
`Sat15Com.pyt_visit`; `f_Y = frS Y (w, 0)` the terminal unit representative of `F_Y/G_Y`,
`ê = Ê_{ℓ+1,Y} e'` the vector of the terminal lifted plane dual to it. -/
theorem line_visit {ℓ : ℕ} (hℓ : ℓ + 1 ≤ I.G.V.N - 2) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good)
    (hs : I.G.sec (I.G.pr p) = p) (j : ℕ) {Y : unitAreaLocus A}
    (hYd : Y = SL2.aSL (j : ℝ) • I.G.pr p) {a b C B Cs : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hCs0 : 0 ≤ Cs) (hFp : FrBd I.G a b p) (hFY : FrBd I.G a b (I.G.sec Y))
    (hsp : SlopeLe I FI Fl (ℓ + 1) C (I.G.pr p)) (hsY : SlopeLe I FI Fl (ℓ + 1) C Y)
    (hΩ : ∀ u v, |I.G.V.Ωf u v| ≤ B * eucl u * eucl v)
    (hCs : ∀ v, eucl (v - (I.G.V.Ωf v (I.G.dev p).2 • (I.G.dev p).1 +
      I.G.V.Ωf (I.G.dev p).1 v • (I.G.dev p).2)) ≤ Cs * eucl v)
    (hπ : ∀ i hi ω, piB FI i (Fl i hi ω).1 = ω)
    (hrel : ∀ i ≤ ℓ + 1, LinearMap.range (I.relPl FI Fl i p).mulVecLin =
      (LinearMap.range (I.relPl FI Fl i (I.G.sec Y)).mulVecLin).map
        (I.G.ρ (trMat I.G j p)).toLinearMap)
    {w : Fin (I.G.V.N - 2) → ℝ} (hw : TermRep I FI Fl ℓ Y w) {e : Fin (ℓ + 1) → ℝ}
    (he : I.canonFrames FI Fl (ℓ + 1) Y *ᵥ e = I.G.V.Jb *ᵥ w) {bj : ℝ} (hbj : 0 ≤ bj)
    (v : Fin I.G.V.dV → ℝ) :
    ∃ u ∈ coreD I FI Fl ℓ p,
      eucl (bj • I.G.ρ (trMat I.G j p)⁻¹ v -
        (bj * I.G.V.Ωf (I.G.ρ (trMat I.G j p)⁻¹ v) (frS I.G Y (Fin.append w 0))) •
          (I.ptLift FI Fl (ℓ + 1) (I.G.sec Y) *ᵥ e) - I.G.ρ (trMat I.G j p)⁻¹ u) ≤
        (1 + a * (1 + C) * (B * a)) * Cs * (bj * ((a / b) ^ (ℓ + 2) *
          Real.sqrt (extNormSq (ℓ + 2) (I.G.relCocycle.M (SL2.aSL (j : ℝ)) (I.G.pr p)))) /
          (Real.exp (-(c FI (ℓ + 1) (SL2.aSL (-(j : ℝ))) (Fl (ℓ + 1) hℓ (τB FI Y)).1)) *
            Real.sqrt (b ^ (2 * (ℓ + 1)) / (a * (1 + C)) ^ (2 * (ℓ + 1))))) * eucl v := by
  have hℓ' : ℓ ≤ I.G.V.N - 2 := by omega
  have hY : Y ∈ I.G.good := by rw [hYd]; exact (I.G.smul_mem_good_iff _ _).2 hp
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  have hzg : I.G.pr (I.G.sec Y) ∈ I.G.good := by rw [hprY]; exact hY
  have hsY' : SlopeLe I FI Fl (ℓ + 1) C (I.G.pr (I.G.sec Y)) := by rw [hprY]; exact hsY
  obtain ⟨cn, hn1, hn2⟩ := hw.nest
  have hsY0 : SlopeLe I FI Fl ℓ C Y := fun u => by
    rw [hn2, hn1, ← mulVec_mulVec, ← mulVec_mulVec]; exact hsY _
  obtain ⟨C₀, t0, d0⟩ := flag_visit (FI := FI) (Fl := Fl) hℓ' hp hs j (hπ ℓ hℓ')
    (by rw [← hYd]; exact hrel ℓ (by omega))
  obtain ⟨C₁, t1, d1⟩ := flag_visit (FI := FI) (Fl := Fl) hℓ hp hs j (hπ (ℓ + 1) hℓ)
    (by rw [← hYd]; exact hrel (ℓ + 1) le_rfl)
  rw [← hYd] at t0 t1 d1 d0
  have hTv : ∀ u, flatHom I.G (trMat I.G j p)⁻¹ *ᵥ u = I.G.ρ (trMat I.G j p)⁻¹ u :=
    fun u => flatHom_mulVec _ _ _
  set W : Submodule ℝ (Fin I.G.V.dV → ℝ) :=
    LinearMap.ker (I.G.V.Ωf (I.G.dev p).1) ⊓ LinearMap.ker (I.G.V.Ωf (I.G.dev p).2) with hW
  set f := frS I.G Y (Fin.append w 0) with hf
  have hfe : eucl f ≤ a := by
    have h1 := (hFY (Fin.append w 0)).2
    rw [frV_sec' hY] at h1
    have h2 := eucl_append_sq w (0 : Fin I.G.V.r → ℝ)
    rw [hw.unit, eucl_sq (0 : Fin I.G.V.r → ℝ)] at h2
    have h3 : eucl (Fin.append w (0 : Fin I.G.V.r → ℝ)) = 1 :=
      (pow_left_inj₀ (eucl_nonneg _) zero_le_one two_ne_zero).1 (by rw [h2]; simp)
    rwa [h3, mul_one] at h1
  have hE : ∀ i (u : Fin i → ℝ), ∃ z, liftFr I FI Fl i (I.G.sec Y) *ᵥ u =
      frS I.G Y (Fin.append (I.canonFrames FI Fl i Y *ᵥ (onR I FI Fl i Y *ᵥ u)) z) := fun i u => by
    refine ⟨I.G.relCocycle.lift Y (I.canonFrames FI Fl i Y) *ᵥ (onR I FI Fl i Y *ᵥ u), ?_⟩
    rw [liftFr_eq i hzg, frV_sec' hY, onFrame, ← mulVec_mulVec, hprY]
  have hR1 := isUnit_onR (FI := FI) (Fl := Fl) hℓ Y
  set e' := (onR I FI Fl (ℓ + 1) Y)⁻¹ *ᵥ e with he'
  have hee' : onR I FI Fl (ℓ + 1) Y *ᵥ e' = e := by
    rw [he', mulVec_mulVec, Matrix.mul_nonsing_inv _ hR1, one_mulVec]
  have hel := (eucl_liftFr hℓ hzg ha hb.le hC hFY hsY' e').2
  have hen : eucl e' = 1 := by
    rw [← eucl_onFrame (FI := FI) (Fl := Fl) hℓ Y e', onFrame, ← mulVec_mulVec, hee', he,
      RelPrefix58.eucl_orth_mulVec I.G.V.Jb_orth, hw.unit]
  rw [hen, mul_one] at hel
  have hle' : liftFr I FI Fl (ℓ + 1) (I.G.sec Y) *ᵥ e' =
      I.ptLift FI Fl (ℓ + 1) (I.G.sec Y) *ᵥ e := by
    rw [liftFr, hprY, ← mulVec_mulVec, hee']
  have g1 := gram_liftFr hℓ hzg ha hb.le hC hFY hsY'
  have g2 := gram_liftFr hℓ hp ha hb.le hC hFp hsp
  have g3 := gram_liftFr hℓ' hzg ha hb.le hC hFY (by rw [hprY]; exact hsY0)
  have hpos : ∀ n : ℕ, 0 < b ^ (2 * n) := fun n => pow_pos hb _
  obtain ⟨u, hu, key⟩ := line_core (flatHom I.G (trMat I.G j p)⁻¹) (flatHom I.G (trMat I.G j p))
    (omM I.G.V)
    (omM_deck I.G _) (by rw [← map_mul, mul_inv_cancel, map_one]) W (I.G.dev p).1 (I.G.dev p).2
    (E₀ := liftFr I FI Fl ℓ p) (E₀' := liftFr I FI Fl ℓ (I.G.sec Y))
    (E₁ := liftFr I FI Fl (ℓ + 1) p) (E₁' := liftFr I FI Fl (ℓ + 1) (I.G.sec Y))
    (C₀ := C₀) (C₁ := C₁)
    (fun u => by rw [liftFr_eq _ hp]; exact frV_perp hp _) t0
    (isUnit_iff_ne_zero.2 fun h => by
      rw [h] at d0; exact (Real.exp_pos _).ne (by rw [← d0]; simp)) t1
    ((hpos ℓ).trans_le g3.1)
    (fun u => by
      refine ⟨(onR I FI Fl (ℓ + 1) Y)⁻¹ *ᵥ (cn *ᵥ (onR I FI Fl ℓ Y *ᵥ u)), ?_⟩
      rw [liftFr_eq _ hzg, liftFr_eq _ hzg, hprY, onFrame, onFrame, ← mulVec_mulVec,
        ← mulVec_mulVec, mulVec_mulVec _ (onR I FI Fl (ℓ + 1) Y), Matrix.mul_nonsing_inv _ hR1,
        one_mulVec, hn2, ← mulVec_mulVec, mulVec_mulVec _ (I.canonFrames FI Fl (ℓ + 1) Y), ← hn1])
    (f := f)
    (by rw [form_omM, hTv]; exact (row_perp hp j hYd _).1)
    (by rw [form_omM, hTv]; exact (row_perp hp j hYd _).2)
    (fun u => by
      obtain ⟨z, hz⟩ := hE ℓ u
      rw [form_omM, hz, pair_frS]; exact hw.perp _)
    (e := e')
    (by
      obtain ⟨z, hz⟩ := hE (ℓ + 1) e'
      rw [form_omM, hz, pair_frS, hee', he, ← eucl_sq,
        RelPrefix58.eucl_orth_mulVec I.G.V.Jb_orth, hw.unit, one_pow])
    (Cg := b⁻¹ * Cs * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ w)) (Cf := B * a)
    (Ce := a * (1 + C)) (Cs := Cs) (N := (a / b) ^ (ℓ + 2) *
      Real.sqrt (extNormSq (ℓ + 2) (I.G.relCocycle.M (SL2.aSL (j : ℝ)) (I.G.pr p))))
    (bj := bj) (g₀ := b ^ (2 * (ℓ + 1))) (g₁ := (a * (1 + C)) ^ (2 * (ℓ + 1)))
    (c := Real.exp (-(c FI (ℓ + 1) (SL2.aSL (-(j : ℝ))) (Fl (ℓ + 1) hℓ (τB FI Y)).1)))
    (mul_nonneg (mul_nonneg (inv_nonneg.2 hb.le) hCs0) (eucl_nonneg _)) (mul_nonneg hB ha)
    (by positivity) (by positivity) hbj (hpos _) (Real.exp_pos _) hel
    (fun u => by
      rw [form_omM, hTv, hf]
      have := pair_term hp j hb (fun u => (hFp u).1) hCs w u
      rwa [← hYd] at this)
    (fun u => by
      rw [form_omM]
      refine (hΩ u f).trans ?_
      calc B * eucl u * eucl f ≤ B * eucl u * a :=
            mul_le_mul_of_nonneg_left hfe (mul_nonneg hB (eucl_nonneg _))
        _ = B * a * eucl u := by ring)
    (fun u => by
      obtain ⟨b', hb', hu⟩ := split_rows p u
      refine ⟨_, _, b', hb', hu, ?_⟩
      have : b' = u - (I.G.V.Ωf u (I.G.dev p).2 • (I.G.dev p).1 +
        I.G.V.Ωf (I.G.dev p).1 u • (I.G.dev p).2) := by
        rw [eq_sub_iff_add_eq, add_comm]; exact hu.symm
      rw [this]; exact hCs u)
    (fun M hM => wedge_visit hp j ha hb (fun u => by
        have := (hFY u).2
        rwa [frV_sec' hY, hYd] at this) (fun u => (hFp u).1) M hM)
    ((hpos _).trans_le g2.1) g2.2 g1.1
    (by rw [d1, ← Real.exp_natCast_mul]; exact le_of_eq (by congr 1; push_cast; ring)) v
  refine ⟨u, ?_, ?_⟩
  · refine (sup_le_sup le_rfl ?_ : _ ≤ coreD I FI Fl ℓ p) hu
    rintro _ ⟨a, rfl⟩
    exact ⟨onR I FI Fl ℓ (I.G.pr p) *ᵥ a, by
      rw [mulVecLin_apply, mulVecLin_apply, liftFr, ← mulVec_mulVec]⟩
  · rwa [hle', hTv, hTv, form_omM] at key

end Visit

/-- the paper's unit representative of `F_Y/G_Y` (`F = F_{r+1}`, `G = F_r`; tex 1946–1956), read in
the Hodge frame at the section point: the normalized `StratumInputs.wCan` -/
noncomputable def wN (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (Y : unitAreaLocus A) : Fin (I.G.V.N - 2) → ℝ :=
  (eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y)))⁻¹ •
    ((orthB FI Y).transpose *ᵥ I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y))

/-- the representative as a vector of `V` -/
noncomputable def fN (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (Y : unitAreaLocus A) : Fin I.G.V.dV → ℝ :=
  frS I.G Y (Fin.append (wN I FI Fl hr1 Y) 0)

open Classical in
/-- **the terminal lifted next line** `Ê_{ℓ+1,Y}/Ê_{ℓ,Y}` (tex 3097–3099): the vector of the plane
`Ê_{ℓ+1}` at the section point over `Y` whose absolute part is dual to `f_Y` -/
noncomputable def eH (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (ℓ : ℕ) (Y : unitAreaLocus A) : Fin I.G.V.dV → ℝ :=
  I.ptLift FI Fl (ℓ + 1) (I.G.sec Y) *ᵥ
    if h : ∃ e, I.canonFrames FI Fl (ℓ + 1) Y *ᵥ e = I.G.V.Jb *ᵥ wN I FI Fl hr1 Y then
      h.choose else 0

/-- **the terminal representative of `F_Y/G_Y`** (tex 1946–1956, 3112–3114), with the explicit
vector `wN` (`Sat15Com.ae_termRep` has it under an existential) -/
theorem ae_termRep_wN [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    {ℓ r : ℕ} (hℓ : 2 * (ℓ + 1) ≤ I.G.V.N - 2) (hr : r + (ℓ + 1) = I.G.V.N - 2)
    (hr1 : r + 1 ≤ I.G.V.N - 2) :
    ∀ᵐ Y ∂ν, TermRep I FI Fl ℓ Y (wN I FI Fl hr1 Y) ∧ ∀ j : ℕ, bT I FI Fl hr1 j Y *
      eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ wN I FI Fl hr1 Y) =
        I.qnPin FI Fl hr1 j Y := by
  have hr' : r ≤ I.G.V.N - 2 := Nat.le_of_succ_le hr1
  have hℓ' : ℓ ≤ I.G.V.N - 2 := by omega
  have hℓ1 : ℓ + 1 ≤ I.G.V.N - 2 := by omega
  have h1 := (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight hgood hFl hr1
    one_pos).2
  filter_upwards [h1, hgood, ae_perp hg hκ x₀ I FI ν hFl hℓ' hr1 (by omega),
    ae_perp hg hκ x₀ I FI ν hFl hℓ1 hr' (by omega), hFl.2.2.2.2.2] with Y ⟨⟨a1, a2⟩, a3, u, a4⟩ hY
      b1 b2 b3
  set W := I.wCan FI (Fl r hr') (Fl (r + 1) hr1) (τB FI Y) with hW
  set Q := orthB FI Y with hQ
  have q1 : Q * Q.transpose = 1 := orthB_mul_transpose FI Y
  have q2 : Q.transpose * Q = 1 := orthB_orth FI Y
  have q3 : ∀ a b, (Q.transpose *ᵥ a) ⬝ᵥ (I.G.V.Jb *ᵥ (Q.transpose *ᵥ b)) = a ⬝ᵥ (I.G.V.Jb *ᵥ b) :=
    fun a b => by
    rw [dot_mulVec_l, transpose_transpose, mulVec_mulVec, mulVec_mulVec, I.orthB_Jb FI Y]
  have hcan : ∀ k (hk : k ≤ I.G.V.N - 2) (c : Fin k → ℝ), I.canonFrames FI Fl k Y *ᵥ c =
      Q.transpose *ᵥ (frS FI k (Fl k hk (τB FI Y)).1 *ᵥ c) := fun k hk c => by
    rw [Sat13Disc.canonFrames_eq I FI Fl hk, mulVec_mulVec]
  have hb : ∀ h, I.G.balCocycle h Y = (orthB FI (h • Y)).transpose * (cocB FI h (τB FI Y) * Q) :=
    fun h => by
    rw [cocB_mul_orthB FI h hY, ← Matrix.mul_assoc, orthB_orth, Matrix.one_mul]
  have hWn : eucl W ≠ 0 := a1.ne'
  have hwN : wN I FI Fl hr1 Y = (eucl W)⁻¹ • (Q.transpose *ᵥ W) := rfl
  rw [hwN]
  refine ⟨⟨?_, fun c => ?_, ?_, ?_⟩, fun j => ?_⟩
  · rw [eucl_smul, abs_of_pos (inv_pos.2 a1), RelPrefix58.eucl_orth_mulVec
      (by rw [transpose_transpose]; exact q1), inv_mul_cancel₀ hWn]
  · rw [hcan ℓ hℓ', mulVec_smul, dotProduct_smul, q3, a4, b1, smul_zero]
  · obtain ⟨e, he⟩ := annih_frame I.G.V.Jb_orth (frS_pos FI r (Fl r hr' (τB FI Y)))
      (frS_pos FI (ℓ + 1) (Fl (ℓ + 1) hℓ1 (τB FI Y))) b2 (by omega) (α := I.G.V.Jb *ᵥ W)
      (fun v => by
        rw [dot_mulVec_l, mulVec_mulVec, I.G.V.Jb_orth, one_mulVec, dotProduct_comm, dot_mulVec_l,
          a2, dotProduct_zero])
    refine ⟨(eucl W)⁻¹ • e, ?_⟩
    rw [mulVec_smul, hcan (ℓ + 1) hℓ1, he, mulVec_smul]
    congr 1
    have h2 : I.G.V.Jb *ᵥ W = Q *ᵥ (I.G.V.Jb *ᵥ (Q.transpose *ᵥ W)) := by
      rw [mulVec_mulVec, mulVec_mulVec, I.orthB_Jb FI Y]
    rw [h2, mulVec_mulVec, q2, one_mulVec]
  · have h2 := b3.2 ℓ hℓ
    have e : ∀ k (hk : k ≤ I.G.V.N - 2), I.canonFrames FI Fl k Y = relFrame FI k (Fl k hk) Y :=
      fun k hk => by rw [Sat13Disc.canonFrames_eq I FI Fl hk]; rfl
    rw [e ℓ hℓ', e (ℓ + 1) hℓ1]
    exact h2
  · rw [mulVec_smul, eucl_smul, abs_of_pos (inv_pos.2 a1), hb, ← mulVec_mulVec,
      ← mulVec_mulVec, RelPrefix58.eucl_orth_mulVec (by
        rw [transpose_transpose]; exact orthB_mul_transpose FI _), mulVec_mulVec _ Q, q1,
      one_mulVec, bT, StratumInputs.qnPin, theta]
    show eucl W / _ * ((eucl W)⁻¹ * eucl (Abw FI j (τB FI Y) *ᵥ W)) = _
    field_simp
    rfl

/-- the vector of the lifted line: it lies in the lifted plane, is bounded, and is dual to `f_Y` -/
lemma eH_spec {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {ℓ r : ℕ}
    {hr1 : r + 1 ≤ I.G.V.N - 2} (hℓ : ℓ + 1 ≤ I.G.V.N - 2) {Y : unitAreaLocus A}
    (hY : Y ∈ I.G.good) (hw : TermRep I FI Fl ℓ Y (wN I FI Fl hr1 Y)) {a b C : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hFY : FrBd I.G a b (I.G.sec Y))
    (hsY : SlopeLe I FI Fl (ℓ + 1) C Y) :
    ∃ e, eH I FI Fl hr1 ℓ Y = I.ptLift FI Fl (ℓ + 1) (I.G.sec Y) *ᵥ e ∧
      I.canonFrames FI Fl (ℓ + 1) Y *ᵥ e = I.G.V.Jb *ᵥ wN I FI Fl hr1 Y ∧
      eucl (eH I FI Fl hr1 ℓ Y) ≤ a * (1 + C) ∧
      I.G.V.Ωf (eH I FI Fl hr1 ℓ Y) (fN I FI Fl hr1 Y) = 1 := by
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  have hzg : I.G.pr (I.G.sec Y) ∈ I.G.good := by rw [hprY]; exact hY
  have hsY' : SlopeLe I FI Fl (ℓ + 1) C (I.G.pr (I.G.sec Y)) := by rw [hprY]; exact hsY
  set e := hw.dual.choose with hed
  have he : I.canonFrames FI Fl (ℓ + 1) Y *ᵥ e = I.G.V.Jb *ᵥ wN I FI Fl hr1 Y :=
    hw.dual.choose_spec
  have hEe : eH I FI Fl hr1 ℓ Y = I.ptLift FI Fl (ℓ + 1) (I.G.sec Y) *ᵥ e := by
    unfold eH; rw [dite_eq_left hw.dual]
  have hR1 := isUnit_onR (FI := FI) (Fl := Fl) hℓ Y
  set e' := (onR I FI Fl (ℓ + 1) Y)⁻¹ *ᵥ e with he'
  have hee' : onR I FI Fl (ℓ + 1) Y *ᵥ e' = e := by
    rw [he', mulVec_mulVec, Matrix.mul_nonsing_inv _ hR1, one_mulVec]
  have hle' : liftFr I FI Fl (ℓ + 1) (I.G.sec Y) *ᵥ e' =
      I.ptLift FI Fl (ℓ + 1) (I.G.sec Y) *ᵥ e := by
    rw [liftFr, hprY, ← mulVec_mulVec, hee']
  refine ⟨e, hEe, he, ?_, ?_⟩
  · have hel := (eucl_liftFr hℓ hzg ha hb hC hFY hsY' e').2
    have hen : eucl e' = 1 := by
      rw [← eucl_onFrame (FI := FI) (Fl := Fl) hℓ Y e', onFrame, ← mulVec_mulVec, hee', he,
        RelPrefix58.eucl_orth_mulVec I.G.V.Jb_orth, hw.unit]
    rwa [hen, mul_one, hle', ← hEe] at hel
  · rw [hEe, ← hle', liftFr_eq _ hzg, frV_sec' hY, onFrame, ← mulVec_mulVec, hprY, hee', he, fN,
      pair_frS, ← eucl_sq, RelPrefix58.eucl_orth_mulVec I.G.V.Jb_orth, hw.unit, one_pow]

/-- **Lemma 8.3, second sentence** (tex 3097–3100, 3102–3117; `S ≠ K`): "the operator `b_j T`
modulo `T D` has image in the terminal lifted next line up to `o(1)`".

Order of the constants: compact sets `K` (marked earlier points), `L` (marked terminal points), the
bound `C_q` of `‖q_j‖`, the loss `ε`; then `C₉`, a rate `ε₁ > 0`, the first visit `j₀` and the
exceptional terminal points `Bad j`, of mass at most `ε` for `j ≥ j₀`.

At every visit `j`, for `Y ∉ Bad j`, `p ∈ K` the section point over `a_{-j} Y`, `T = ρ(trMat)⁻¹`,
and every `v`: there is `u` in `span(x, y, Ê_ℓ(p))` (a part of `D`, eq:WDP) with
`‖b_j T v - (b_j Ω(T v, f_Y)) ê_Y - T u‖ ≤ C₉ e^{-ε₁ j} ‖v‖`, where `ê_Y ∈ Ê_{ℓ+1,Y}`
(`Sat17Com.eH`), `Ω(ê_Y, f_Y) = 1`, `‖ê_Y‖ ≤ C₉`; the coefficient is at most `C₉ ‖v‖`.
Hypotheses: those of `Sat15Com.exists_pyt`; the projection `P_Y` is not needed. -/
theorem exists_line [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl)
    {ℓ r : ℕ} (hℓ : 2 * (ℓ + 1) ≤ I.G.V.N - 2) (hr : r + (ℓ + 1) = I.G.V.N - 2)
    (hr1 : r + 1 ≤ I.G.V.N - 2) {K L : Set I.G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    {Cq : ℝ} (hCq : 0 ≤ Cq) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C₉ ε₁ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ C₉ ∧ 0 < ε₁ ∧
      (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧
      ∀ (j : ℕ) (Y : unitAreaLocus A), Y ∉ Bad j → ∀ p ∈ K, I.G.pr p ∈ I.G.good →
        I.G.sec (I.G.pr p) = p → Y = SL2.aSL (j : ℝ) • I.G.pr p → I.G.sec Y ∈ L →
        I.qnPin FI Fl hr1 j Y ≤ Cq →
        TermRep I FI Fl ℓ Y (wN I FI Fl hr1 Y) ∧
        ‖eH I FI Fl hr1 ℓ Y‖ ≤ C₉ ∧ I.G.V.Ωf (eH I FI Fl hr1 ℓ Y) (fN I FI Fl hr1 Y) = 1 ∧
        ∀ v, |bT I FI Fl hr1 j Y * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ v)
              (fN I FI Fl hr1 Y)| ≤ C₉ * ‖v‖ ∧
          ∃ u ∈ coreD I FI Fl ℓ p,
            ‖bT I FI Fl hr1 j Y • I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ v -
              (bT I FI Fl hr1 j Y * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ v)
                (fN I FI Fl hr1 Y)) • eH I FI Fl hr1 ℓ Y -
              I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ u‖ ≤ C₉ * Real.exp (-(ε₁ * j)) * ‖v‖ := by
  have hℓ1 : ℓ + 1 ≤ I.G.V.N - 2 := by omega
  have hℓn : ℓ + 1 ≤ (I.G.V.N - 2) / 2 := by omega
  obtain ⟨a₁, b₁, ha₁, hb₁, hF₁⟩ := exists_frBd I.G (hK.union hL)
  obtain ⟨B, Cs, hB, hCs0, hΩ, hCs⟩ := exists_splitBd I.G hK
  -- slopes of the lifts
  have LT := Sat8Rel.liftTail_stratum hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys
      hheight
    hgood Fl hFl.2.1 (ℓ + 1) hℓn
  obtain ⟨η, hη0, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (pos_iff_ne_zero.2 (ENNReal.div_ne_zero.2 ⟨hε, (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)⟩))
  have hη : (η : ℝ≥0∞) ≠ 0 := hη0.ne'
  obtain ⟨C, hC, hLB⟩ := Sat11Com.exists_liftBd I.G (I.canonFrames FI Fl (ℓ + 1)) LT hη
  -- the ratio of rates
  obtain ⟨ε₁, hε₁, C₂, c₂, hc₂, hrt⟩ := ratio_tail hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν
    hU hsys hheight hgood hFl.1 hℓ hr hr1 hℓ1
  obtain ⟨j₀, hj₀⟩ := late_of_exp (C := C₂) hc₂ hη
  -- the null set
  have hnull := (ae_termRep_wN hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight hgood hFl.1 hℓ
    hr hr1).and ((ae_relPl hRd hgap hFl hgood).and (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI
      O ν hU hheight hgood hFl.1 hr1 one_pos).2)
  set N0 : Set (unitAreaLocus A) := {Y | ¬ ((TermRep I FI Fl ℓ Y (wN I FI Fl hr1 Y) ∧
    ∀ j : ℕ, bT I FI Fl hr1 j Y * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
      wN I FI Fl hr1 Y) = I.qnPin FI Fl hr1 j Y) ∧ (∀ j : ℕ, ∀ i ≤ (I.G.V.N - 2) / 2, ∀ p : I.G.Mt,
      I.G.sec (I.G.pr p) = p → Y = SL2.aSL (j : ℝ) • I.G.pr p →
        LinearMap.range (I.relPl FI Fl i p).mulVecLin =
          (LinearMap.range (I.relPl FI Fl i (I.G.sec Y)).mulVecLin).map
            (I.G.ρ (Sat13Rel.trMat I.G j p)).toLinearMap) ∧ ∀ j, 0 ≤ bT I FI Fl hr1 j Y)} with hN0
  have hN0m : ν N0 = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [hnull] with Y ⟨h1, h2, ⟨h3, _⟩, h4, _⟩
    exact ⟨h1, h2, fun j => div_nonneg h3.le (h4 j).le⟩
  set S₀ : ℝ := Real.sqrt (b₁ ^ (2 * (ℓ + 1)) / (a₁ * (1 + C)) ^ (2 * (ℓ + 1))) with hS₀
  have hS₀p : 0 < S₀ := Real.sqrt_pos.2 (by positivity)
  set d₁ : ℝ := (I.G.V.dV : ℝ) + 1 with hd₁
  have hd₁0 : 0 < d₁ := by positivity
  set C₇ : ℝ := d₁ * ((1 + a₁ * (1 + C) * (B * a₁)) * Cs * ((a₁ / b₁) ^ (ℓ + 2) / S₀)) with hC₇
  have hC₇0 : 0 ≤ C₇ := by positivity
  set C₉ : ℝ := C₇ + a₁ * (1 + C) + b₁⁻¹ * Cs * Cq * d₁ with hC₉
  have k7 : C₇ ≤ C₉ := by
    have : 0 ≤ a₁ * (1 + C) := by positivity
    have : 0 ≤ b₁⁻¹ * Cs * Cq * d₁ := by positivity
    rw [hC₉]; linarith
  have k8 : a₁ * (1 + C) ≤ C₉ := by
    have : 0 ≤ b₁⁻¹ * Cs * Cq * d₁ := by positivity
    rw [hC₉]; linarith
  have k9 : b₁⁻¹ * Cs * Cq * d₁ ≤ C₉ := by
    have : 0 ≤ a₁ * (1 + C) := by positivity
    rw [hC₉]; linarith
  refine ⟨C₉, ε₁, j₀, fun j => {x | Real.exp (-(ε₁ * j)) *
      Real.exp (-(c FI (ℓ + 1) (SL2.aSL (-(j : ℝ))) (Fl (ℓ + 1) hℓ1 (τB FI x)).1)) <
        bT I FI Fl hr1 j x * Real.sqrt (extNormSq (ℓ + 2)
          (I.G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x)))} ∪
      ((fun x : unitAreaLocus A => SL2.aSL (-((0 : ℕ) : ℝ)) • x) ⁻¹'
        (Sat11Com.LiftBd I.G (I.canonFrames FI Fl (ℓ + 1)) C)ᶜ ∪
       (fun x : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • x) ⁻¹'
        (Sat11Com.LiftBd I.G (I.canonFrames FI Fl (ℓ + 1)) C)ᶜ) ∪ N0, hC₇0.trans k7,
    hε₁, fun j hj => ?_, fun j Y hYB p hpK hpg hps hYp hYL hq => ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [hN0m, add_zero]
    refine (measure_union_le _ _).trans ((add_le_add ((hrt j).trans (hj₀ j hj))
      ((measure_union_le _ _).trans (add_le_add (hLB 0) (hLB j)))).trans ?_)
    calc (η : ℝ≥0∞) + (η + η) ≤ ε / 3 + (ε / 3 + ε / 3) := by gcongr
      _ = ε := by rw [← add_assoc, ENNReal.add_thirds]
  · simp only [mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage, mem_compl_iff,
      not_not] at hYB
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hYB
    rw [hN0, mem_ofPred_eq, not_not] at h4
    obtain ⟨⟨hw, hwq⟩, h5, h6⟩ := h4
    have hYb : SL2.aSL (-(j : ℝ)) • Y = I.G.pr p := by
      rw [hYp, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul] at h2
    rw [hYb] at h1 h3
    have hYg : Y ∈ I.G.good := by rw [hYp]; exact (I.G.smul_mem_good_iff _ _).2 hpg
    have hbj := h6 j
    have hFY := hF₁ _ (Or.inr hYL) (by rw [I.G.pr_sec _ hYg.2]; exact hYg)
    obtain ⟨e, he1, he2, he3, he4⟩ := eH_spec hℓ1 hYg hw ha₁.le hb₁.le hC hFY h2
    refine ⟨hw, ((norm_le_eucl _).trans he3).trans k8, he4, fun v => ⟨?_, ?_⟩⟩
    · set θ := eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ wN I FI Fl hr1 Y) with hθ
      have h7 := pair_term hpg j hb₁ (fun u => (hF₁ p (Or.inl hpK) hpg u).1) (hCs p hpK)
        (wN I FI Fl hr1 Y) v
      rw [← hYp] at h7
      rw [abs_mul, abs_of_nonneg hbj]
      calc _ ≤ bT I FI Fl hr1 j Y * (b₁⁻¹ * Cs * θ * eucl v) := mul_le_mul_of_nonneg_left h7 hbj
        _ = b₁⁻¹ * Cs * (bT I FI Fl hr1 j Y * θ) * eucl v := by ring
        _ ≤ b₁⁻¹ * Cs * Cq * (d₁ * ‖v‖) := by
            rw [hwq j]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity)) (eucl_le_norm v)
              (eucl_nonneg _) (by positivity)
        _ = b₁⁻¹ * Cs * Cq * d₁ * ‖v‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right k9 (norm_nonneg v)
    · obtain ⟨u, hu, key⟩ := line_visit (FI := FI) (Fl := Fl) hℓ1 hpg hps j hYp ha₁.le hb₁ hC hB
        hCs0 (hF₁ p (Or.inl hpK) hpg) hFY h3 h2 hΩ
        (hCs p hpK) hFl.1.2.1 (fun i hi => h5 j i (hi.trans hℓn) p hps hYp) hw he2 hbj v
      refine ⟨u, hu, ?_⟩
      rw [← he1] at key
      set E := Real.sqrt (extNormSq (ℓ + 2) (I.G.relCocycle.M (SL2.aSL (j : ℝ)) (I.G.pr p))) with hE
      set Jc := Real.exp (-(c FI (ℓ + 1) (SL2.aSL (-(j : ℝ))) (Fl (ℓ + 1) hℓ1 (τB FI Y)).1))
        with hJc
      have hJ0 : 0 < Jc := Real.exp_pos _
      set x₁ := Real.exp (-(ε₁ * j)) with hx₁
      have hx0 : 0 < x₁ := Real.exp_pos _
      have k2 : bT I FI Fl hr1 j Y * ((a₁ / b₁) ^ (ℓ + 2) * E) / (Jc * S₀) ≤
          (a₁ / b₁) ^ (ℓ + 2) / S₀ * x₁ := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hS₀p]
        calc bT I FI Fl hr1 j Y * ((a₁ / b₁) ^ (ℓ + 2) * E) * S₀ =
              (a₁ / b₁) ^ (ℓ + 2) * S₀ * (bT I FI Fl hr1 j Y * E) := by ring
          _ ≤ (a₁ / b₁) ^ (ℓ + 2) * S₀ * (x₁ * Jc) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
      calc _ ≤ _ := (norm_le_eucl _).trans key
        _ ≤ (1 + a₁ * (1 + C) * (B * a₁)) * Cs * ((a₁ / b₁) ^ (ℓ + 2) / S₀ * x₁) * eucl v :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k2 (by positivity))
              (eucl_nonneg v)
        _ ≤ (1 + a₁ * (1 + C) * (B * a₁)) * Cs * ((a₁ / b₁) ^ (ℓ + 2) / S₀ * x₁) * (d₁ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (eucl_le_norm v) (by positivity)
        _ = C₇ * x₁ * ‖v‖ := by rw [hC₇]; ring
        _ ≤ _ := by gcongr

/-- **the displacement before division, in the coordinates of eq:quotient** (tex 3143–3146,
3425–3436): `h = H + Δ`, `‖H v‖ ≤ c₁ e^{-j} b_j ‖v‖` (eq:h0), `Δ v ∈ K`; `P_Y` bounded, killing
`T D` and fixing `Δ v`.  Then `e^j P_Y T h v` is `(e^j Ω(T H v, f_Y)) P_Y ê_Y + e^j Δ v` up to
`C_P C₉ c₁ e^{-ε₁ j} ‖v‖`: the scalar coordinate is the pairing with `f_Y`, the relative one is
`d⁻¹ Δ v`, "for `Q ≠ 0` the contribution of `H` to the `Q` coordinate vanishes by the lifted-line
estimate, and `P_Y` fixes `Q`". `key` is the conclusion of `exists_line`; `P_Y ê_Y = ê_Y` modulo
the kernel `T D` of `P_Y` -/
theorem displ_of_line {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {ℓ r : ℕ}
    {hr1 : r + 1 ≤ I.G.V.N - 2} {j : ℕ} {Y : unitAreaLocus A} {p : I.G.Mt} {γ : I.G.Γ}
    {PY h H Δ : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)} {CP C₉ ε₁ c₁ : ℝ} (hCP : 0 ≤ CP)
    (hC₉ : 0 ≤ C₉) (hP : ∀ v, ‖PY v‖ ≤ CP * ‖v‖)
    (hPD : ∀ u ∈ coreD I FI Fl ℓ p, PY (I.G.ρ γ⁻¹ u) = 0) (hb : 0 < bT I FI Fl hr1 j Y)
    (hh : ∀ v, h v = H v + Δ v) (hΔK : ∀ v, Δ v ∈ I.G.V.K) (hΔ : ∀ v, PY (Δ v) = Δ v)
    (hH : ∀ v, ‖H v‖ ≤ c₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) * ‖v‖)
    (key : ∀ v, ∃ u ∈ coreD I FI Fl ℓ p, ‖bT I FI Fl hr1 j Y • I.G.ρ γ⁻¹ v -
      (bT I FI Fl hr1 j Y * I.G.V.Ωf (I.G.ρ γ⁻¹ v) (fN I FI Fl hr1 Y)) • eH I FI Fl hr1 ℓ Y -
        I.G.ρ γ⁻¹ u‖ ≤ C₉ * Real.exp (-(ε₁ * j)) * ‖v‖) (v : Fin I.G.V.dV → ℝ) :
    ‖Real.exp j • PY (I.G.ρ γ⁻¹ (h v)) -
      (Real.exp j * I.G.V.Ωf (I.G.ρ γ⁻¹ (H v)) (fN I FI Fl hr1 Y)) • PY (eH I FI Fl hr1 ℓ Y) -
        Real.exp j • Δ v‖ ≤ CP * C₉ * c₁ * Real.exp (-(ε₁ * j)) * ‖v‖ := by
  obtain ⟨u, hu, h1⟩ := key (H v)
  set b := bT I FI Fl hr1 j Y with hbd
  set s := I.G.V.Ωf (I.G.ρ γ⁻¹ (H v)) (fN I FI Fl hr1 Y) with hs
  set R := b • I.G.ρ γ⁻¹ (H v) - (b * s) • eH I FI Fl hr1 ℓ Y - I.G.ρ γ⁻¹ u with hR
  have h2 : Real.exp j • PY (I.G.ρ γ⁻¹ (h v)) - (Real.exp j * s) • PY (eH I FI Fl hr1 ℓ Y) -
      Real.exp j • Δ v = (Real.exp j * b⁻¹) • PY R := by
    rw [hR, map_sub, map_sub, map_smul, map_smul, hPD u hu, hh, map_add, map_add,
      I.G.ρ_K γ⁻¹ _ (hΔK v), hΔ]
    have h3 : (b⁻¹ * b) = 1 := inv_mul_cancel₀ hb.ne'
    have h4 : (Real.exp j * b⁻¹) • (b • PY (I.G.ρ γ⁻¹ (H v)) - (b * s) • PY (eH I FI Fl hr1 ℓ Y) -
        0)
        = (Real.exp j * (b⁻¹ * b)) • PY (I.G.ρ γ⁻¹ (H v)) -
          (Real.exp j * s * (b⁻¹ * b)) • PY (eH I FI Fl hr1 ℓ Y) := by module
    rw [h4, h3]; module
  have hE : Real.exp j * Real.exp (-(j : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ Real.exp j * b⁻¹ * (CP * (C₉ * Real.exp (-(ε₁ * j)) *
        (c₁ * (Real.exp (-(j : ℝ)) * b) * ‖v‖))) := by
        refine mul_le_mul_of_nonneg_left ((hP _).trans (mul_le_mul_of_nonneg_left (h1.trans ?_)
          hCP)) (by positivity)
        exact mul_le_mul_of_nonneg_left (hH v) (by positivity)
    _ = (Real.exp j * Real.exp (-(j : ℝ))) * (b⁻¹ * b) *
        (CP * C₉ * c₁ * Real.exp (-(ε₁ * j)) * ‖v‖) := by ring
    _ = _ := by rw [hE, inv_mul_cancel₀ hb.ne']; ring

end Sat17Com
end RationalBilliards
