/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.CorrectionAtVisit
import RationalBilliards.Sec08_Matching.CorrectionObjects
import RationalBilliards.Sec11_Relative.NearTests

/-!
# Lemma 8.3 at a visit of a positive discrete stage

Paper, tex 3063–3117, eq:PYT.

* `liftFr_eq`, `gram_liftFr`: the frames of the canonical lifts in the harmonic frames, their
  volumes between constants;
* `pair_term`: the pairing of a transported vector with the terminal representative `f_Y` is the
  pairing with its pull-back (tex 3113–3117, eq:FYGY);
* `pyt_visit`: **eq:PYT at one visit** from the bounds that hold on the retained sources.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase Cor59Alg Sat14Com RelPrefix58 Sat10Rel Sat13Rel
open Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageCodingV3 Sat10Inc
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}

/-- the canonical lift in the harmonic frame -/
lemma liftFr_eq (i : ℕ) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) (u : Fin i → ℝ) :
    liftFr I FI Fl i p *ᵥ u = frV I.G p (Fin.append (onFrame I FI Fl i (I.G.pr p) *ᵥ u)
      (I.G.relCocycle.lift (I.G.pr p) (I.canonFrames FI Fl i (I.G.pr p)) *ᵥ
        (onR I FI Fl i (I.G.pr p) *ᵥ u))) := by
  rw [liftFr, ← mulVec_mulVec, I.ptLift_mulVec, frV_apply, frS_append, onFrame, ← mulVec_mulVec,
    mk_unique hp (I.G.repElt_spec hp)]
  rfl

/-- `eucl` of a block vector -/
lemma eucl_append_sq {a c : ℕ} (x : Fin a → ℝ) (z : Fin c → ℝ) :
    eucl (Fin.append x z) ^ 2 = eucl x ^ 2 + eucl z ^ 2 := by
  rw [eucl_sq, eucl_sq, eucl_sq]
  simp [dotProduct, Fin.sum_univ_add]

/-- the slope of the canonical lift at a point is at most `C` -/
def SlopeLe (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (i : ℕ) (C : ℝ)
    (x : unitAreaLocus A) : Prop :=
  ∀ v : Fin i → ℝ, eucl (I.G.relCocycle.lift x (I.canonFrames FI Fl i x) *ᵥ v) ≤
    C * eucl (I.canonFrames FI Fl i x *ᵥ v)

/-- two-sided bounds of the harmonic frame at a marked point -/
def FrBd (G : Cover (g := g) (κ := κ) μ) (a b : ℝ) (p : G.Mt) : Prop :=
  ∀ u, b * eucl u ≤ eucl (frV G p u) ∧ eucl (frV G p u) ≤ a * eucl u

lemma eucl_onFrame {i : ℕ} (hi : i ≤ I.G.V.N - 2) (x : unitAreaLocus A) (u : Fin i → ℝ) :
    eucl (onFrame I FI Fl i x *ᵥ u) = eucl u := by
  have h : eucl (onFrame I FI Fl i x *ᵥ u) ^ 2 = eucl u ^ 2 := by
    rw [eucl_sq, eucl_sq, dot_mulVec_l, mulVec_mulVec, onFrame_orth hi, one_mulVec]
  exact (pow_left_inj₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 h

/-- the lengths of the canonical lift -/
lemma eucl_liftFr {i : ℕ} (hi : i ≤ I.G.V.N - 2) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good)
    {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hF : FrBd I.G a b p)
    (hs : SlopeLe I FI Fl i C (I.G.pr p)) (u : Fin i → ℝ) :
    b * eucl u ≤ eucl (liftFr I FI Fl i p *ᵥ u) ∧
      eucl (liftFr I FI Fl i p *ᵥ u) ≤ a * (1 + C) * eucl u := by
  rw [liftFr_eq i hp]
  set z := I.G.relCocycle.lift (I.G.pr p) (I.canonFrames FI Fl i (I.G.pr p)) *ᵥ
    (onR I FI Fl i (I.G.pr p) *ᵥ u) with hz
  have h1 : eucl z ≤ C * eucl u := by
    refine (hs _).trans_eq ?_
    rw [mulVec_mulVec]
    show C * eucl (onFrame I FI Fl i (I.G.pr p) *ᵥ u) = _
    rw [eucl_onFrame hi]
  have h2 := eucl_append_sq (onFrame I FI Fl i (I.G.pr p) *ᵥ u) z
  rw [eucl_onFrame hi] at h2
  have hu := eucl_nonneg u
  have hz0 := eucl_nonneg z
  have h3 : eucl u ≤ eucl (Fin.append (onFrame I FI Fl i (I.G.pr p) *ᵥ u) z) :=
    (pow_le_pow_iff_left₀ hu (eucl_nonneg _) two_ne_zero).1 (by rw [h2]; nlinarith)
  have h4 : eucl (Fin.append (onFrame I FI Fl i (I.G.pr p) *ᵥ u) z) ≤ (1 + C) * eucl u :=
    (pow_le_pow_iff_left₀ (eucl_nonneg _) (by positivity) two_ne_zero).1 (by
      rw [h2]; nlinarith [mul_nonneg hC hu, mul_le_mul h1 h1 hz0 (mul_nonneg hC hu)])
  exact ⟨(mul_le_mul_of_nonneg_left h3 hb).trans (hF _).1,
    (hF _).2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 ha)⟩

/-- the volume of the canonical lift -/
lemma gram_liftFr {i : ℕ} (hi : i ≤ I.G.V.N - 2) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good)
    {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hF : FrBd I.G a b p)
    (hs : SlopeLe I FI Fl i C (I.G.pr p)) :
    b ^ (2 * i) ≤ gramDet (liftFr I FI Fl i p) ∧
      gramDet (liftFr I FI Fl i p) ≤ (a * (1 + C)) ^ (2 * i) := by
  have h := eucl_liftFr hi hp ha hb hC hF hs
  have e : 2 * Fintype.card (Fin i) = 2 * i := by rw [Fintype.card_fin]
  constructor
  · rw [← gd_fin, ← e]
    refine le_gram _ hb fun v => ?_
    rw [← eucl_sq, ← eucl_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hb (eucl_nonneg _)) (h v).1 2
  · rw [← gd_fin, ← e]
    refine gram_le _ (by positivity) fun v => ?_
    rw [← eucl_sq, ← eucl_sq, ← mul_pow]
    exact pow_le_pow_left₀ (eucl_nonneg _) (h v).2 2

/-- **the terminal representative of `F_Y/G_Y`** (D; tex 1946–1956, 3112–3114), as a unit vector `w`
of `B` in the Hodge frame at `Y`: it kills `Ê_ℓ`, its symplectic dual lies in the plane `F_{ℓ+1}`,
and the planes and lifts of the flag are nested at `Y` -/
structure TermRep (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (ℓ : ℕ) (Y : unitAreaLocus A)
    (w : Fin (I.G.V.N - 2) → ℝ) : Prop where
  unit : eucl w = 1
  perp : ∀ u, (I.canonFrames FI Fl ℓ Y *ᵥ u) ⬝ᵥ (I.G.V.Jb *ᵥ w) = 0
  dual : ∃ e, I.canonFrames FI Fl (ℓ + 1) Y *ᵥ e = I.G.V.Jb *ᵥ w
  nest : ∃ c : Matrix (Fin (ℓ + 1)) (Fin ℓ) ℝ,
    I.canonFrames FI Fl ℓ Y = I.canonFrames FI Fl (ℓ + 1) Y * c ∧
    I.G.relCocycle.lift Y (I.canonFrames FI Fl ℓ Y) =
      I.G.relCocycle.lift Y (I.canonFrames FI Fl (ℓ + 1) Y) * c

/-- the pairing in the harmonic frames at a marked point -/
lemma pair_frV (p : I.G.Mt) (α β : Fin (I.G.V.N - 2) → ℝ) (z w : Fin I.G.V.r → ℝ) :
    I.G.V.Ωf (frV I.G p (Fin.append α z)) (frV I.G p (Fin.append β w)) =
      α ⬝ᵥ (I.G.V.Jb *ᵥ β) := by
  rw [frV_apply, frV_apply, I.G.ρ_symp, pair_frS]

/-- **pairing with the terminal representative** (tex 3113–3117): `Ω(T v, f_Y)` is at most the size
of `v` times the length of the pull-back of `f_Y` -/
theorem pair_term {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) (j : ℕ) {b Cs : ℝ} (hb : 0 < b)
    (hlo : ∀ u, b * eucl u ≤ eucl (frV I.G p u))
    (hCs : ∀ v, eucl (v - (I.G.V.Ωf v (I.G.dev p).2 • (I.G.dev p).1 +
      I.G.V.Ωf (I.G.dev p).1 v • (I.G.dev p).2)) ≤ Cs * eucl v)
    (w : Fin (I.G.V.N - 2) → ℝ) (v : Fin I.G.V.dV → ℝ) :
    |I.G.V.Ωf (I.G.ρ (trMat I.G j p)⁻¹ v)
        (frS I.G (SL2.aSL (j : ℝ) • I.G.pr p) (Fin.append w 0))| ≤
      b⁻¹ * Cs * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) (SL2.aSL (j : ℝ) • I.G.pr p) *ᵥ w) *
        eucl v := by
  set Y := SL2.aSL (j : ℝ) • I.G.pr p with hYd
  set γ := trMat I.G j p with hγ
  set β := I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ w with hβ
  have hY : I.G.pr (SL2.aSL (j : ℝ) • p) ∈ I.G.good := by
    rw [I.G.pr_smul]; exact (I.G.smul_mem_good_iff _ _).2 hp
  -- the pull-back of `f_Y`
  obtain ⟨z, hz⟩ : ∃ z, I.G.ρ γ (frS I.G Y (Fin.append w 0)) = frV I.G p (Fin.append β z) := by
    have h1 := frV_smul hY (SL2.aSL (-(j : ℝ))) (Fin.append w 0)
    rw [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul, I.G.pr_smul] at h1
    refine ⟨I.G.shearB (SL2.aSL (-(j : ℝ))) Y *ᵥ w + 0, ?_⟩
    have h2 : I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y *ᵥ Fin.append w 0 =
        Fin.append β (I.G.shearB (SL2.aSL (-(j : ℝ))) Y *ᵥ w + 0) := extMat_mulVec _ _ _ _
    rw [← h2]
    refine Eq.trans ?_ h1.symm
    rw [frV_apply, I.G.pr_smul]; rfl
  have h3 : I.G.V.Ωf (I.G.ρ γ⁻¹ v) (frS I.G Y (Fin.append w 0)) =
      I.G.V.Ωf v (frV I.G p (Fin.append β z)) := by
    rw [← hz, ← I.G.ρ_symp γ, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  obtain ⟨b', ⟨hb1, hb2⟩, hv⟩ := split_rows p v
  obtain ⟨u, hu⟩ := range_frV hp hb1 hb2
  have hub : u = Fin.append (fun i => u (Fin.castAdd I.G.V.r i))
      (fun i => u (Fin.natAdd (I.G.V.N - 2) i)) := (Fin.append_castAdd_natAdd (f := u)).symm
  set α := fun i => u (Fin.castAdd I.G.V.r i) with hα
  have h4 : I.G.V.Ωf v (frV I.G p (Fin.append β z)) = α ⬝ᵥ (I.G.V.Jb *ᵥ β) := by
    obtain ⟨h5, h6⟩ := frV_perp hp (Fin.append β z)
    conv_lhs => rw [hv, ← hu, hub]
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, h5, h6, pair_frV]
    simp
  have h7 : eucl b' ≤ Cs * eucl v := by
    have : b' = v - (I.G.V.Ωf v (I.G.dev p).2 • (I.G.dev p).1 +
      I.G.V.Ωf (I.G.dev p).1 v • (I.G.dev p).2) := by
      rw [eq_sub_iff_add_eq, add_comm]; exact hv.symm
    rw [this]; exact hCs v
  have h8 : eucl α ≤ eucl u := by
    have h9 := eucl_append_sq α (fun i => u (Fin.natAdd (I.G.V.N - 2) i))
    rw [← hub] at h9
    exact (pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1
      (by rw [h9]; nlinarith [sq_nonneg (eucl fun i => u (Fin.natAdd (I.G.V.N - 2) i))])
  have h9 : eucl u ≤ b⁻¹ * (Cs * eucl v) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hb, mul_comm]
    exact ((hlo u).trans_eq (by rw [hu])).trans h7
  rw [h3, h4]
  refine (Sat7Rel.abs_dot_le_eucl _ _).trans ?_
  rw [RelPrefix58.eucl_orth_mulVec I.G.V.Jb_orth]
  calc eucl α * eucl β ≤ b⁻¹ * (Cs * eucl v) * eucl β :=
        mul_le_mul_of_nonneg_right (h8.trans h9) (eucl_nonneg _)
    _ = _ := by ring

/-- the matrix of the symplectic form of `V` -/
noncomputable def omM (V : VModel) : Matrix (Fin V.dV) (Fin V.dV) ℝ :=
  Matrix.of fun r k => V.Ωf (Pi.single r 1) (Pi.single k 1)

lemma form_omM (V : VModel) (u v : Fin V.dV → ℝ) : form (omM V) u v = V.Ωf u v := by
  have h : ∀ w : Fin V.dV → ℝ, w = ∑ i, w i • (Pi.single i (1 : ℝ) : Fin V.dV → ℝ) := fun w => by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h u, h v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, form,
    dotProduct, mulVec, omM, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

lemma omM_deck (G : Cover (g := g) (κ := κ) μ) (γ : G.Γ) :
    (flatHom G γ).transpose * omM G.V * flatHom G γ = omM G.V := by
  have key : ∀ u v : Fin G.V.dV → ℝ,
      u ⬝ᵥ (((flatHom G γ).transpose * omM G.V * flatHom G γ) *ᵥ v) = u ⬝ᵥ (omM G.V *ᵥ v) :=
    fun u v => by
    have h1 : form (omM G.V) (flatHom G γ *ᵥ u) (flatHom G γ *ᵥ v) = form (omM G.V) u v := by
      rw [flatHom_mulVec, flatHom_mulVec, form_omM, form_omM, G.ρ_symp]
    simp only [form] at h1
    rw [← h1, dot_mulVec_l, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  ext r k
  have := key (Pi.single r 1) (Pi.single k 1)
  simpa using this

/-- **eq:PYT at one visit of a positive discrete stage** (tex 3093–3117).  `p` a marked point of the
visit `j`, `Y = a_j pr p`, `T = ρ(trMat)⁻¹`; `D ∋ x, y` a plane with `Ê_ℓ(p) ⊂ D`; `P_Y` with kernel
`T D`, bounded by `C_P`; `b_j` the size of the terminal quotient.
Conclusion: `b_j ‖P_Y T v‖ ≤ C (K₁ θ + K₂ b_j ‖∧^{ℓ+2} M_j‖ / Jac) ‖v‖`, `θ = b_j ‖A(a_{-j}) w‖` the
length of the representative `q_j` and `Jac = exp(-c)` the volume of `T` on `Ê_{ℓ+1}`. -/
theorem pyt_visit {ℓ : ℕ} (hℓ : ℓ + 1 ≤ I.G.V.N - 2) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good)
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
    {w : Fin (I.G.V.N - 2) → ℝ} (hw : TermRep I FI Fl ℓ Y w)
    {D : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hx : (I.G.dev p).1 ∈ D) (hy : (I.G.dev p).2 ∈ D)
    (hED : ∀ u, I.ptLift FI Fl ℓ p *ᵥ u ∈ D)
    {PY : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)} {CP : ℝ} (hCP : 0 ≤ CP)
    (hPY : ∀ v, eucl (PY v) ≤ CP * eucl v)
    (hker : ∀ v ∈ D, PY (I.G.ρ (trMat I.G j p)⁻¹ v) = 0) {bj : ℝ} (hbj : 0 ≤ bj)
    (v : Fin I.G.V.dV → ℝ) :
    bj * eucl (PY (I.G.ρ (trMat I.G j p)⁻¹ v)) ≤
      CP * Cs * (a * (1 + C) * (bj * (b⁻¹ * Cs *
          eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ w))) +
        (a * (1 + C) * (B * a) + 1) * (bj * ((a / b) ^ (ℓ + 2) *
          Real.sqrt (extNormSq (ℓ + 2) (I.G.relCocycle.M (SL2.aSL (j : ℝ)) (I.G.pr p)))) /
          (Real.exp (-(c FI (ℓ + 1) (SL2.aSL (-(j : ℝ))) (Fl (ℓ + 1) hℓ (τB FI Y)).1)) *
            Real.sqrt (b ^ (2 * (ℓ + 1)) / (a * (1 + C)) ^ (2 * (ℓ + 1)))))) * eucl v := by
  have hℓ' : ℓ ≤ I.G.V.N - 2 := by omega
  have hY : Y ∈ I.G.good := by rw [hYd]; exact (I.G.smul_mem_good_iff _ _).2 hp
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  have hzg : I.G.pr (I.G.sec Y) ∈ I.G.good := by rw [hprY]; exact hY
  have hsY' : SlopeLe I FI Fl (ℓ + 1) C (I.G.pr (I.G.sec Y)) := by rw [hprY]; exact hsY
  obtain ⟨cn, hn1, hn2⟩ := hw.nest
  obtain ⟨e, he⟩ := hw.dual
  -- the slope of the lower lift at the terminal point
  have hsY0 : SlopeLe I FI Fl ℓ C Y := fun u => by
    rw [hn2, hn1, ← mulVec_mulVec, ← mulVec_mulVec]; exact hsY _
  obtain ⟨C₀, t0, d0⟩ := flag_visit (FI := FI) (Fl := Fl) hℓ' hp hs j (hπ ℓ hℓ')
    (by rw [← hYd]; exact hrel ℓ (by omega))
  obtain ⟨C₁, t1, d1⟩ := flag_visit (FI := FI) (Fl := Fl) hℓ hp hs j (hπ (ℓ + 1) hℓ)
    (by rw [← hYd]; exact hrel (ℓ + 1) le_rfl)
  rw [← hYd] at t0 t1 d1 d0
  set PM := LinearMap.toMatrix' PY with hPM
  have hPv : ∀ u, PM *ᵥ u = PY u := fun u => LinearMap.toMatrix'_mulVec _ _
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
  -- the lifted planes at the terminal point in the harmonic frame
  have hE : ∀ i (u : Fin i → ℝ), ∃ z, liftFr I FI Fl i (I.G.sec Y) *ᵥ u =
      frS I.G Y (Fin.append (I.canonFrames FI Fl i Y *ᵥ (onR I FI Fl i Y *ᵥ u)) z) := fun i u => by
    refine ⟨I.G.relCocycle.lift Y (I.canonFrames FI Fl i Y) *ᵥ (onR I FI Fl i Y *ᵥ u), ?_⟩
    rw [liftFr_eq i hzg, frV_sec' hY, onFrame, ← mulVec_mulVec, hprY]
  have hR1 := isUnit_onR (FI := FI) (Fl := Fl) hℓ Y
  have hR0 := isUnit_onR (FI := FI) (Fl := Fl) hℓ' Y
  -- the dual vector
  set e' := (onR I FI Fl (ℓ + 1) Y)⁻¹ *ᵥ e with he'
  have hee' : onR I FI Fl (ℓ + 1) Y *ᵥ e' = e := by
    rw [he', mulVec_mulVec, Matrix.mul_nonsing_inv _ hR1, one_mulVec]
  have hel := (eucl_liftFr hℓ hzg ha hb.le hC hFY hsY' e').2
  have hen : eucl e' = 1 := by
    rw [← eucl_onFrame (FI := FI) (Fl := Fl) hℓ Y e', onFrame, ← mulVec_mulVec, hee', he,
      RelPrefix58.eucl_orth_mulVec I.G.V.Jb_orth, hw.unit]
  rw [hen, mul_one] at hel
  have g1 := gram_liftFr hℓ hzg ha hb.le hC hFY hsY'
  have g2 := gram_liftFr hℓ hp ha hb.le hC hFp hsp
  have g3 := gram_liftFr hℓ' hzg ha hb.le hC hFY (by rw [hprY]; exact hsY0)
  have hpos : ∀ n : ℕ, 0 < b ^ (2 * n) := fun n => pow_pos hb _
  have key := pyt_core (flatHom I.G (trMat I.G j p)⁻¹) (flatHom I.G (trMat I.G j p)) (omM I.G.V) PM
    (omM_deck I.G _) (by rw [← map_mul, mul_inv_cancel, map_one]) D W (I.G.dev p).1 (I.G.dev p).2
    hx hy (fun u hu => by rw [hPv, hTv]; exact hker u hu)
    (E₀ := liftFr I FI Fl ℓ p) (E₀' := liftFr I FI Fl ℓ (I.G.sec Y))
    (E₁ := liftFr I FI Fl (ℓ + 1) p) (E₁' := liftFr I FI Fl (ℓ + 1) (I.G.sec Y))
    (C₀ := C₀) (C₁ := C₁)
    (fun u => by rw [liftFr, ← mulVec_mulVec]; exact hED _)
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
    (fun u => by
      obtain ⟨z, hz⟩ := hE ℓ u
      rw [form_omM, hz, pair_frS]; exact hw.perp _)
    (e := e')
    (by
      obtain ⟨z, hz⟩ := hE (ℓ + 1) e'
      rw [form_omM, hz, pair_frS, hee', he, ← eucl_sq,
        RelPrefix58.eucl_orth_mulVec I.G.V.Jb_orth, hw.unit, one_pow])
    (CP := CP) (Cg := b⁻¹ * Cs * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ w)) (Cf := B * a)
    (Ce := a * (1 + C)) (Cs := Cs) (N := (a / b) ^ (ℓ + 2) *
      Real.sqrt (extNormSq (ℓ + 2) (I.G.relCocycle.M (SL2.aSL (j : ℝ)) (I.G.pr p))))
    (bj := bj) (g₀ := b ^ (2 * (ℓ + 1))) (g₁ := (a * (1 + C)) ^ (2 * (ℓ + 1)))
    (c := Real.exp (-(c FI (ℓ + 1) (SL2.aSL (-(j : ℝ))) (Fl (ℓ + 1) hℓ (τB FI Y)).1)))
    hCP (mul_nonneg (mul_nonneg (inv_nonneg.2 hb.le) hCs0) (eucl_nonneg _)) (mul_nonneg hB ha)
    (by positivity) (by positivity) hbj (hpos _) (Real.exp_pos _)
    (fun u => by rw [hPv]; exact hPY u) hel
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
    (by rw [d1, ← Real.exp_nat_mul]; exact le_of_eq (by congr 1; push_cast; ring)) v
  rwa [hPv, hTv] at key

end Sat15Com
end RationalBilliards
