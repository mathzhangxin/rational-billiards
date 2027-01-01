/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.FlagVolumeCocycle
import RationalBilliards.Sec11_Relative.TerminalChoice

/-!
# Lemma 8.3 at a visit of a positive discrete stage: the objects

Paper, tex 3063–3117, eq:PYT.  At a marked point `p` of the visit `j`, `Y = a_j pr p`,
`T = ρ(trMat)⁻¹` the flat transport from `p` to the marked lift of `Y`:

* `wedge_visit`: `gram(T M) ≤ (a/b)^{2i} ‖∧^i M_j‖² gram(M)` for frames `M` in `π⁻¹B`;
* `flag_visit`: `T Ê_i(p) = Ê_i(Y) C` with `det C²` the inverse square of the backward volume;
* `pair_frS`: the pairing in the harmonic frames;
* `split_rows`: "remove the tautological components".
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
  {G : Cover (g := g) (κ := κ) μ}

/-- the section point is marked by the unit -/
lemma mk_sec' {Y : unitAreaLocus A} (hY : Y ∈ G.good) : mk G (G.sec Y) = 1 :=
  mk_unique' (by rw [G.pr_sec _ hY.2, one_smul])

lemma frV_sec' {Y : unitAreaLocus A} (hY : Y ∈ G.good) : frV G (G.sec Y) = frS G Y := by
  refine LinearMap.ext fun u => ?_
  rw [frV_apply, mk_sec' hY, map_one, G.pr_sec _ hY.2]
  rfl

/-- **the transport in the harmonic frames is the relative cocycle** (tex 1645–1652) -/
theorem T_frV {p : G.Mt} (hp : G.pr p ∈ G.good) (j : ℕ)
    (u : Fin (G.V.N - 2 + G.V.r) → ℝ) :
    G.ρ (trMat G j p)⁻¹ (frV G p u) = frS G (SL2.aSL (j : ℝ) • G.pr p)
      (G.relCocycle.M (SL2.aSL (j : ℝ)) (G.pr p) *ᵥ u) := by
  rw [← frV_smul hp (SL2.aSL (j : ℝ)) u, frV_apply, ← mul_apply_eq_comp, ← map_mul]
  show G.ρ ((trMat G j p)⁻¹ * trMat G j p) _ = _
  rw [inv_mul_cancel, map_one, G.pr_smul]
  rfl

/-- **the pairing in the harmonic frames** (tex 801–806) -/
theorem pair_frS (Y : unitAreaLocus A) (α β : Fin (G.V.N - 2) → ℝ) (z w : Fin G.V.r → ℝ) :
    G.V.Ωf (frS G Y (Fin.append α z)) (frS G Y (Fin.append β w)) = α ⬝ᵥ (G.V.Jb *ᵥ β) := by
  rw [frS_append, frS_append, VModel.Ωf_apply, VModel.absP_vec, VModel.absP_vec,
    ← G.bframe_symp (G.sec Y), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _
    (Matrix.transpose _), vecMul_transpose]

/-- **the tautological plane and `π⁻¹B`** (tex 778–780, 3104: "Remove the tautological
components") -/
theorem split_rows (p : G.Mt) (w : Fin G.V.dV → ℝ) :
    ∃ b, (G.V.Ωf (G.dev p).1 b = 0 ∧ G.V.Ωf (G.dev p).2 b = 0) ∧
      w = G.V.Ωf w (G.dev p).2 • (G.dev p).1 + G.V.Ωf (G.dev p).1 w • (G.dev p).2 + b := by
  have h1 : G.V.Ωf (G.dev p).1 (G.dev p).2 = 1 := G.dev_area p
  have ha : ∀ u v, G.V.Ωf u v = - G.V.Ωf v u := fun u v => by
    have h := G.V.Ωf_self (u + v)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, G.V.Ωf_self, G.V.Ωf_self] at h
    linarith
  refine ⟨w - (G.V.Ωf w (G.dev p).2 • (G.dev p).1 + G.V.Ωf (G.dev p).1 w • (G.dev p).2), ⟨?_, ?_⟩,
    by abel⟩
  · rw [map_sub, map_add, map_smul, map_smul, G.V.Ωf_self, h1]; simp
  · rw [map_sub, map_add, map_smul, map_smul, G.V.Ωf_self, ha (G.dev p).2 (G.dev p).1, h1,
      ha (G.dev p).2 w]; simp

variable {I : StratumInputs 𝔐 μ}

/-- `π⁻¹B` at `p` is the range of the harmonic frame -/
theorem range_frV {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) {v : Fin I.G.V.dV → ℝ}
    (h1 : I.G.V.Ωf (I.G.dev p).1 v = 0) (h2 : I.G.V.Ωf (I.G.dev p).2 v = 0) :
    ∃ u, frV I.G p u = v := by
  have h3 : I.G.dev p = (I.G.ρ (mk I.G p) (I.G.dev (I.G.sec (I.G.pr p))).1,
      I.G.ρ (mk I.G p) (I.G.dev (I.G.sec (I.G.pr p))).2) := by rw [← I.G.dev_deck, mk_spec hp]
  have h4 : I.G.ρ (mk I.G p) (I.G.ρ (mk I.G p)⁻¹ v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  rw [h3, ← h4, I.G.ρ_symp] at h1 h2
  have h5 : I.G.ρ (mk I.G p)⁻¹ v ∈
      (LinearMap.range (frS I.G (I.G.pr p)) : Set (Fin I.G.V.dV → ℝ)) := by
    rw [Sat14Rel.range_frS hp]; exact ⟨h1, h2⟩
  obtain ⟨u, hu⟩ := h5
  exact ⟨u, by rw [frV_apply, hu, h4]⟩

/-- **the exterior bound of the transport on `π⁻¹B`** (tex 3107–3111): `N = (a/b)^i ‖∧^i M_j‖`,
`a, b` the comparison constants of the harmonic norms at the two ends -/
theorem wedge_visit {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) (j : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hup : ∀ u, eucl (frS I.G (SL2.aSL (j : ℝ) • I.G.pr p) u) ≤ a * eucl u)
    (hlo : ∀ u, b * eucl u ≤ eucl (frV I.G p u)) {i : ℕ}
    (M : Matrix (Fin I.G.V.dV) (Fin i) ℝ)
    (hM : ∀ c, I.G.V.Ωf (I.G.dev p).1 (M *ᵥ c) = 0 ∧ I.G.V.Ωf (I.G.dev p).2 (M *ᵥ c) = 0) :
    gramDet (flatHom I.G (trMat I.G j p)⁻¹ * M) ≤ ((a / b) ^ i *
      Real.sqrt (extNormSq i (I.G.relCocycle.M (SL2.aSL (j : ℝ)) (I.G.pr p)))) ^ 2 *
        gramDet M := by
  set Mj := I.G.relCocycle.M (SL2.aSL (j : ℝ)) (I.G.pr p) with hMj
  set F := LinearMap.toMatrix' (frV I.G p) with hF
  set F' := LinearMap.toMatrix' (frS I.G (SL2.aSL (j : ℝ) • I.G.pr p)) with hF'
  have hFv : ∀ u, F *ᵥ u = frV I.G p u := fun u => LinearMap.toMatrix'_mulVec _ _
  have hFv' : ∀ u, F' *ᵥ u = frS I.G (SL2.aSL (j : ℝ) • I.G.pr p) u :=
    fun u => LinearMap.toMatrix'_mulVec _ _
  choose w hw using fun k => range_frV hp (hM (Pi.single k 1)).1 (hM (Pi.single k 1)).2
  set U : Matrix (Fin (I.G.V.N - 2 + I.G.V.r)) (Fin i) ℝ := Matrix.of fun r k => w k r with hU
  have hMU : M = F * U := by
    ext r k
    have h1 := congrFun (hw k) r
    rw [← hFv, mulVec_single_one] at h1
    exact h1.symm
  have hTM : flatHom I.G (trMat I.G j p)⁻¹ * M = F' * (Mj * U) := by
    refine Matrix.mulVec_injective (funext fun c => ?_)
    show (flatHom I.G (trMat I.G j p)⁻¹ * M) *ᵥ c = (F' * (Mj * U)) *ᵥ c
    rw [← mulVec_mulVec, flatHom_mulVec, hMU, ← mulVec_mulVec, hFv, T_frV hp, ← mulVec_mulVec,
      ← mulVec_mulVec, hFv']
  have h1 := gramDet_mul_le_of_opNorm F' (Mj * U) ha fun v => by
    rw [hFv', ← eucl_sq, ← eucl_sq, ← mul_pow]
    exact pow_le_pow_left₀ (eucl_nonneg _) (hup v) 2
  have h2 := gramDet_mul_le_extNormSq Mj U
  have h3 := le_gramDet_mul_of_lower F U hb.le fun v => by
    rw [hFv, ← eucl_sq, ← eucl_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hb.le (eucl_nonneg _)) (hlo v) 2
  rw [← hMU] at h3
  have hE := extNormSq_nonneg (l := i) Mj
  have h4 : gramDet U ≤ (b ^ (2 * i))⁻¹ * gramDet M := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]; exact h3
  rw [hTM, mul_pow, Real.sq_sqrt hE]
  calc _ ≤ a ^ (2 * i) * gramDet (Mj * U) := h1
    _ ≤ a ^ (2 * i) * (extNormSq i Mj * ((b ^ (2 * i))⁻¹ * gramDet M)) := by
        gcongr; exact h2.trans (mul_le_mul_of_nonneg_left h4 hE)
    _ = _ := by
        rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm i 2]
        field_simp

variable {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}

/-- the deck matrix between the terminal point and the visit is that of the marked point -/
lemma γint_eq_trMat {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) (hs : I.G.sec (I.G.pr p) = p) (j : ℕ) :
    γint I.G 0 (0 + j) (SL2.aSL (j : ℝ) • I.G.pr p) = trMat I.G j p := by
  have hY : SL2.aSL (-((0 + j : ℕ) : ℝ)) • SL2.aSL (j : ℝ) • I.G.pr p = I.G.pr p := by
    rw [smul_smul, SL2.aSL_mul, zero_add, neg_add_cancel, SL2.aSL_zero, one_smul]
  have ht : ((0 + j : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = j := by push_cast; ring
  rw [γint, hY, ht]
  refine (mk_unique' ?_).symm
  rw [I.G.pr_smul, I.G.deckElt_spec _ hp, hs]

/-- **the lifted planes at the two ends** (tex 3638–3642; Lemma 5.7): `T Ê_i(p) = Ê_i(Y) C`, and
`det C²` is the inverse of the squared backward volume of `F_i(Y)` -/
theorem flag_visit {i : ℕ} (hi : i ≤ I.G.V.N - 2) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good)
    (hs : I.G.sec (I.G.pr p) = p) (j : ℕ) (hπ : ∀ ω, piB FI i (Fl i hi ω).1 = ω)
    (hrel : LinearMap.range (I.relPl FI Fl i p).mulVecLin =
      (LinearMap.range (I.relPl FI Fl i (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr p))).mulVecLin).map
        (I.G.ρ (trMat I.G j p)).toLinearMap) :
    ∃ C : Matrix (Fin i) (Fin i) ℝ,
      flatHom I.G (trMat I.G j p)⁻¹ * liftFr I FI Fl i p =
        liftFr I FI Fl i (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr p)) * C ∧
      C.det ^ 2 = Real.exp (-(2 * c FI i (SL2.aSL (-(j : ℝ)))
        (Fl i hi (τB FI (SL2.aSL (j : ℝ) • I.G.pr p))).1)) := by
  set Y := SL2.aSL (j : ℝ) • I.G.pr p with hYd
  have hY : Y ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hp
  have hq : secAtJ I.G (0 + j) Y = p := by
    rw [secAtJ, hYd, smul_smul, SL2.aSL_mul, zero_add, neg_add_cancel, SL2.aSL_zero, one_smul, hs]
  have hq0 : secAtJ I.G 0 Y = I.G.sec Y := by
    rw [secAtJ, Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
  have h0 : SL2.aSL (-((0 : ℕ) : ℝ)) • Y = Y := by
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
  obtain ⟨C, h1, -, h3⟩ := flag_transport (FI := FI) (Fl := Fl) hi (j := 0) (l := j) hY hπ
    (by rw [hq, hq0, γint_eq_trMat hp hs]; exact hrel)
  rw [hq, hq0, γint_eq_trMat hp hs] at h1
  rw [h0] at h3
  have hC : IsUnit C.det := isUnit_iff_ne_zero.2 fun h => by
    rw [h] at h3; exact (Real.exp_pos _).ne (by rw [← h3]; simp)
  refine ⟨C⁻¹, ?_, ?_⟩
  · have h5 : flatHom I.G (trMat I.G j p)⁻¹ * flatHom I.G (trMat I.G j p) = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    calc _ = flatHom I.G (trMat I.G j p)⁻¹ * (liftFr I FI Fl i p * C) * C⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hC, Matrix.mul_one]
      _ = _ := by rw [← h1, ← Matrix.mul_assoc, h5, Matrix.one_mul]
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_pow, h3, ← Real.exp_neg]

end Sat15Com
end RationalBilliards
