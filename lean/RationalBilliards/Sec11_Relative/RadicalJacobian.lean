/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec05_Flags.PrefixRelativeRow
import RationalBilliards.Sec09_Counting.GoodVisits

/-!
# The Jacobian on the radical and the Jacobian on the plane (Section 11.4)

Paper, tex 4921–4924 and 4944–4946: "For a good block the adapted frame on `R_i` gives
`Jac(A_i|_{R_i}) ≪ e^{(-Λ_n+ε)h}`"; "the two row scalings on `D` cancel, the kernel is fixed". The
good blocks of the skeleton bound the Jacobian of the block on the whole source plane `D`; the row
packing needs it on the radical `R` of the form on `D`. Here it is **proved** by algebra
(`jac_radical_le`): a block preserves the form `Ω`, so it carries the pair `x, y` of `D` with
`Ω(x, y) = 1` to a pair with the same pairing, and since `Ω` does not see the image of the radical,
the area of this pair modulo the image of the radical is at least `1/|J|`. Hence
`Jac(A|_R) ≤ |J| |x| |y| Jac(A|_D)`, for every matrix `A` that preserves `Ω`.

`nondeg_of_rank`: the form on `D` is nondegenerate modulo the radical, with constant `1/(2 C_x C_y)`
(tex 4844–4846).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat9Rel

open StageRelV6 MixedCase RelPrefix58 StageIncV3 DiscreteAssembly Cor59Alg ExperimentCore
  StratumDisc

variable {d : ℕ}

lemma form_le (J : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    |u ⬝ᵥ J *ᵥ v| ≤ entrySum J * eucl u * eucl v := by
  calc |u ⬝ᵥ J *ᵥ v| ≤ eucl u * eucl (J *ᵥ v) := abs_dot_le _ _
    _ ≤ eucl u * (entrySum J * eucl v) :=
        mul_le_mul_of_nonneg_left (eucl_mulVec_le _ _) (eucl_nonneg _)
    _ = _ := by ring

/-- **Base times height with a symplectic pair**: if `Ω` vanishes on the span of `M` against `M`,
`u`, `v`, and `Ω(u, v) = 1`, then `vol(M)² ≤ |J|² vol([M | u | v])²`, and the larger frame is
nondegenerate when `M` is -/
theorem gram_pair {m : ℕ} {J : Matrix (Fin d) (Fin d) ℝ} (hJ : ∀ w, w ⬝ᵥ J *ᵥ w = 0)
    {M : Matrix (Fin d) (Fin m) ℝ} (hM : 0 < gramDet M) {u v : Fin d → ℝ}
    (hMM : ∀ a b, (M *ᵥ a) ⬝ᵥ J *ᵥ (M *ᵥ b) = 0) (hMu : ∀ a, (M *ᵥ a) ⬝ᵥ J *ᵥ u = 0)
    (huM : ∀ a, u ⬝ᵥ J *ᵥ (M *ᵥ a) = 0) (hMv : ∀ a, (M *ᵥ a) ⬝ᵥ J *ᵥ v = 0)
    (huv : u ⬝ᵥ J *ᵥ v = 1) :
    0 < gramDet (snocCol M u) ∧ 0 < gramDet (snocCol (snocCol M u) v) ∧
      gramDet M ≤ entrySum J ^ 2 * gramDet (snocCol (snocCol M u) v) := by
  set u' := res M u with hu'
  have e1 : ∀ w, u' ⬝ᵥ J *ᵥ w = u ⬝ᵥ J *ᵥ w - (M *ᵥ coef M u) ⬝ᵥ J *ᵥ w := fun w => by
    rw [hu', res, sub_dotProduct]
  have h1 : u' ⬝ᵥ J *ᵥ v = 1 := by rw [e1, huv, hMv, sub_zero]
  have hpos1 : 0 < eucl u' := by
    refine lt_of_le_of_ne (eucl_nonneg _) fun h0 => ?_
    have h2 := form_le J u' v
    rw [h1, ← h0] at h2
    norm_num at h2
  have hP1 : 0 < gramDet (snocCol M u) := by
    rw [gramDet_snocCol_res hM]; positivity
  set v' := res (snocCol M u) v with hv'
  have h3 : u' ⬝ᵥ J *ᵥ v' = 1 := by
    have e2 : (snocCol M u) *ᵥ coef (snocCol M u) v =
        M *ᵥ (fun k => coef (snocCol M u) v k.castSucc) +
          coef (snocCol M u) v (Fin.last m) • u := Cor59Alg.snocCol_mulVec _ _ _
    rw [hv', res, e2, Matrix.mulVec_sub, dotProduct_sub, h1, Matrix.mulVec_add, dotProduct_add,
      Matrix.mulVec_smul, dotProduct_smul, e1, e1, huM, hMM, hJ, hMu]
    simp
  have hpos2 : 0 < eucl v' := by
    refine lt_of_le_of_ne (eucl_nonneg _) fun h0 => ?_
    have h2 := form_le J u' v'
    rw [h3, ← h0] at h2
    norm_num at h2
  have hg : gramDet (snocCol (snocCol M u) v) = gramDet M * (eucl u' * eucl v') ^ 2 := by
    rw [gramDet_snocCol_res hP1, gramDet_snocCol_res hM]; ring
  refine ⟨hP1, by rw [hg]; positivity, ?_⟩
  have h4 : 1 ≤ entrySum J * eucl u' * eucl v' := by
    have h2 := form_le J u' v'
    rwa [h3, abs_one] at h2
  rw [hg]
  calc gramDet M = gramDet M * 1 := (mul_one _).symm
    _ ≤ gramDet M * (entrySum J * eucl u' * eucl v') ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ h4) hM.le
    _ = _ := by ring

/-- **The Jacobian on the radical is at most `|J| |x| |y|` times the Jacobian on the plane** (tex
4921–4924, 4944–4946), for a matrix `A` that preserves the form; `R` an orthonormal frame of the
radical, `F` any frame of the plane `D`, `x, y ∈ D` with `Ω(x, y) = 1` -/
theorem jac_radical_le {m k : ℕ} {A J : Matrix (Fin d) (Fin d) ℝ} (hJ : ∀ w, w ⬝ᵥ J *ᵥ w = 0)
    (hA : A.transpose * J * A = J) {R : Matrix (Fin d) (Fin m) ℝ} (hR : R.transpose * R = 1)
    {F : Matrix (Fin d) (Fin k) ℝ} (hF : 0 < gramDet F) {D : Submodule ℝ (Fin d → ℝ)}
    (hD : ∀ v, v ∈ D ↔ ∃ c, v = F *ᵥ c)
    (hperp : ∀ v ∈ LinearMap.range R.mulVecLin, v ∈ D ∧ ∀ u ∈ D, v ⬝ᵥ J *ᵥ u = 0)
    {x y : Fin d → ℝ} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ⬝ᵥ J *ᵥ y = 1)
    (hrank : ∀ u ∈ D, u - (u ⬝ᵥ J *ᵥ y) • x + (u ⬝ᵥ J *ᵥ x) • y ∈
      LinearMap.range R.mulVecLin) {Cx Cy : ℝ} (hCx : eucl x ≤ Cx) (hCy : eucl y ≤ Cy) :
    Real.sqrt (gramDet (A * R)) ≤
      entrySum J * Cx * Cy * (Real.sqrt (gramDet (A * F)) / Real.sqrt (gramDet F)) := by
  have hJ0 : 0 ≤ entrySum J := entrySum_nonneg _
  have hCx0 : 0 ≤ Cx := (eucl_nonneg _).trans hCx
  have hCy0 : 0 ≤ Cy := (eucl_nonneg _).trans hCy
  -- the form is alternating
  have hsk : ∀ u v, u ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ u) := fun u v => by
    have h := hJ (u + v)
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hJ, hJ] at h
    linarith
  have hRr : ∀ a, R *ᵥ a ∈ LinearMap.range R.mulVecLin := fun a => ⟨a, rfl⟩
  have hR1 : gramDet R = 1 := by rw [gramDet, hR, Matrix.det_one]
  have hR0 : 0 < gramDet R := by rw [hR1]; exact one_pos
  set N := snocCol (snocCol R x) y with hN
  have hR2 : ∀ a, ∀ u ∈ D, (R *ᵥ a) ⬝ᵥ J *ᵥ u = 0 := fun a u hu => (hperp _ (hRr a)).2 u hu
  have hR3 : ∀ a, ∀ u ∈ D, u ⬝ᵥ J *ᵥ (R *ᵥ a) = 0 := fun a u hu => by
    rw [hsk, hR2 a u hu, neg_zero]
  obtain ⟨hP1, hN0, -⟩ := gram_pair hJ hR0 (fun a b => hR2 a _ (hperp _ (hRr b)).1)
    (fun a => hR2 a x hx) (fun a => hR3 a x hx) (fun a => hR2 a y hy) hxy
  have hNv : ∀ c, N *ᵥ c = R *ᵥ (fun i => c i.castSucc.castSucc) +
      c (Fin.last m).castSucc • x + c (Fin.last (m + 1)) • y := fun c => by
    rw [hN, Cor59Alg.snocCol_mulVec, Cor59Alg.snocCol_mulVec]
  -- the two frames span the plane
  have hrN : LinearMap.range N.mulVecLin = D := by
    ext u
    constructor
    · rintro ⟨c, rfl⟩
      rw [Matrix.mulVecLin_apply, hNv]
      exact D.add_mem (D.add_mem (hperp _ (hRr _)).1 (D.smul_mem _ hx)) (D.smul_mem _ hy)
    · intro hu
      obtain ⟨a, ha⟩ := hrank u hu
      refine ⟨Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) a (u ⬝ᵥ J *ᵥ y))
        (-(u ⬝ᵥ J *ᵥ x)), ?_⟩
      rw [Matrix.mulVecLin_apply, hNv]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [Matrix.mulVecLin_apply] at ha
      rw [ha, neg_smul]; abel
  have hrF : LinearMap.range F.mulVecLin = D := by
    ext u
    rw [hD]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have hk : k = m + 1 + 1 := by
    have h1 := LinearMap.finrank_range_of_inj (f := F.mulVecLin) ((gramDet_pos_iff F).1 hF)
    have h2 := LinearMap.finrank_range_of_inj (f := N.mulVecLin) ((gramDet_pos_iff N).1 hN0)
    rw [hrF, Module.finrank_fin_fun] at h1
    rw [hrN, Module.finrank_fin_fun] at h2
    omega
  subst hk
  -- the change of frame
  have hc : ∀ j, ∃ c, (fun r => N r j) = F *ᵥ c := fun j => (hD _).1 (by
    rw [← hrN]
    exact ⟨Pi.single j 1, by ext r; simp⟩)
  choose c hc using hc
  have hNF : N = F * Matrix.of (fun i j => c j i) := by
    ext r j
    exact congrFun (hc j) r
  set e := Matrix.of (fun i j => c j i) with he
  have h5 : gramDet N = e.det ^ 2 * gramDet F := by rw [hNF, gramDet_mul_right]
  have h6 : gramDet (A * N) = e.det ^ 2 * gramDet (A * F) := by
    rw [hNF, ← Matrix.mul_assoc, gramDet_mul_right]
  have hq : Real.sqrt (gramDet (A * F)) / Real.sqrt (gramDet F) =
      Real.sqrt (gramDet (A * N)) / Real.sqrt (gramDet N) := by
    have he0 : e.det ≠ 0 := fun h0 => by
      rw [h5, h0] at hN0; simp at hN0
    rw [h5, h6, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      mul_div_mul_left _ _ (Real.sqrt_pos.2 (by positivity)).ne']
  -- the volume of `[R | x | y]` is at most `|x| |y|`
  have h7 : Real.sqrt (gramDet N) ≤ Cx * Cy := by
    have h8 : ∀ {l : ℕ} {P : Matrix (Fin d) (Fin l) ℝ}, 0 < gramDet P → ∀ w,
        eucl (res P w) ≤ eucl w := fun hP w => by
      simpa using eucl_res_le hP w 0
    have h9 : gramDet N ≤ (Cx * Cy) ^ 2 := by
      rw [hN, gramDet_snocCol_res hP1, gramDet_snocCol_res hR0, hR1, one_mul, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (eucl_nonneg _) (eucl_nonneg _))
        (mul_le_mul ((h8 hR0 x).trans hCx) ((h8 hP1 y).trans hCy) (eucl_nonneg _) hCx0) 2
    exact Real.sqrt_le_iff.2 ⟨mul_nonneg hCx0 hCy0, h9⟩
  -- the image of the pair modulo the image of the radical
  have hAJ : ∀ u v, (A *ᵥ u) ⬝ᵥ J *ᵥ (A *ᵥ v) = u ⬝ᵥ J *ᵥ v := fun u v => by
    conv_rhs => rw [← hA]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u,
      Matrix.vecMul_transpose]
  have h10 : Real.sqrt (gramDet (A * R)) ≤ entrySum J * Real.sqrt (gramDet (A * N)) := by
    rcases (gramDet_nonneg (A * R)).eq_or_lt with h0 | h0
    · rw [← h0, Real.sqrt_zero]; positivity
    have h11 := (gram_pair (u := A *ᵥ x) (v := A *ᵥ y) hJ h0
      (fun a b => by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAJ]
        exact hR2 a _ (hperp _ (hRr b)).1)
      (fun a => by rw [← Matrix.mulVec_mulVec, hAJ]; exact hR2 a x hx)
      (fun a => by rw [← Matrix.mulVec_mulVec, hAJ]; exact hR3 a x hx)
      (fun a => by rw [← Matrix.mulVec_mulVec, hAJ]; exact hR2 a y hy)
      (by rw [hAJ, hxy])).2.2
    rw [← mul_snocCol, ← mul_snocCol] at h11
    refine (Real.sqrt_le_sqrt h11).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hJ0]
  rw [hq]
  have hNs : 0 < Real.sqrt (gramDet N) := Real.sqrt_pos.2 hN0
  calc Real.sqrt (gramDet (A * R)) ≤ entrySum J * Real.sqrt (gramDet (A * N)) := h10
    _ = entrySum J * Real.sqrt (gramDet N) *
        (Real.sqrt (gramDet (A * N)) / Real.sqrt (gramDet N)) := by field_simp
    _ ≤ entrySum J * (Cx * Cy) * (Real.sqrt (gramDet (A * N)) / Real.sqrt (gramDet N)) := by
        gcongr
    _ = _ := by ring

open Metric in
/-- **The form on the plane is nondegenerate modulo the radical, with an explicit constant** (tex
4844–4846): `D = span(x, y) + R` with `‖x‖ ≤ C_x`, `‖y‖ ≤ C_y`; if `2 κ C_x C_y ≤ 1`, every
`v ∈ D` has a test vector `z ∈ D`, `‖z‖ ≤ 1`, with `κ dist(v, R) ≤ |Ω(z, v)|` -/
theorem nondeg_of_rank {J : Matrix (Fin d) (Fin d) ℝ} (hJ : ∀ w, w ⬝ᵥ J *ᵥ w = 0)
    {D R : Submodule ℝ (En d)} {x y : En d} (hx : x ∈ D) (hy : y ∈ D) {Cx Cy κn : ℝ}
    (hCx : ‖x‖ ≤ Cx) (hCy : ‖y‖ ≤ Cy) (hκ0 : 0 ≤ κn) (hκ : κn * (2 * (Cx * Cy)) ≤ 1)
    (hrank : ∀ u ∈ D, u - (WithLp.ofLp u ⬝ᵥ J *ᵥ WithLp.ofLp y) • x +
      (WithLp.ofLp u ⬝ᵥ J *ᵥ WithLp.ofLp x) • y ∈ R) :
    ∀ v ∈ D, ∃ z ∈ D, ‖z‖ ≤ 1 ∧ κn * infDist v (R : Set (En d)) ≤
      |WithLp.ofLp z ⬝ᵥ J *ᵥ WithLp.ofLp v| := by
  intro v hv
  have hCx0 : 0 ≤ Cx := (norm_nonneg _).trans hCx
  have hCy0 : 0 ≤ Cy := (norm_nonneg _).trans hCy
  have hsk : ∀ u w : Fin d → ℝ, u ⬝ᵥ J *ᵥ w = -(w ⬝ᵥ J *ᵥ u) := fun u w => by
    have h := hJ (u + w)
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hJ, hJ] at h
    linarith
  -- the scaled test vector of a bounded vector
  have key : ∀ w ∈ D, ∀ C : ℝ, 0 ≤ C → ‖w‖ ≤ C → ‖C⁻¹ • w‖ ≤ 1 ∧
      |WithLp.ofLp v ⬝ᵥ J *ᵥ WithLp.ofLp w| =
        C * |WithLp.ofLp (C⁻¹ • w) ⬝ᵥ J *ᵥ WithLp.ofLp v| := by
    intro w _ C hC hw
    rcases hC.eq_or_lt with h0 | h0
    · have hw0 : w = 0 := norm_le_zero_iff.1 (hw.trans_eq h0.symm)
      subst hw0
      simp
    · refine ⟨?_, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0]
        exact (inv_mul_le_iff₀ h0).2 (by rwa [mul_one])
      · rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, abs_mul, abs_inv, abs_of_pos h0,
          ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul, hsk, abs_neg]
  set a := WithLp.ofLp v ⬝ᵥ J *ᵥ WithLp.ofLp y with ha
  set b := WithLp.ofLp v ⬝ᵥ J *ᵥ WithLp.ofLp x with hb
  have hd : infDist v (R : Set (En d)) ≤ |a| * Cx + |b| * Cy := by
    refine (infDist_le_dist_of_mem (hrank v hv)).trans ?_
    have e : v - (v - a • x + b • y) = a • x - b • y := by abel
    rw [dist_eq_norm, e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
  have hd0 : 0 ≤ infDist v (R : Set (En d)) := infDist_nonneg
  rcases le_total (|b| * Cy) (|a| * Cx) with h | h
  · obtain ⟨h1, h2⟩ := key y hy Cy hCy0 hCy
    refine ⟨Cy⁻¹ • y, D.smul_mem _ hy, h1, ?_⟩
    set q := |WithLp.ofLp (Cy⁻¹ • y) ⬝ᵥ J *ᵥ WithLp.ofLp v|
    calc κn * infDist v (R : Set (En d)) ≤ κn * (2 * (|a| * Cx)) :=
          mul_le_mul_of_nonneg_left (by linarith) hκ0
      _ = κn * (2 * (Cx * Cy)) * q := by rw [ha, h2]; ring
      _ ≤ 1 * q := mul_le_mul_of_nonneg_right hκ (abs_nonneg _)
      _ = q := one_mul _
  · obtain ⟨h1, h2⟩ := key x hx Cx hCx0 hCx
    refine ⟨Cx⁻¹ • x, D.smul_mem _ hx, h1, ?_⟩
    set q := |WithLp.ofLp (Cx⁻¹ • x) ⬝ᵥ J *ᵥ WithLp.ofLp v|
    calc κn * infDist v (R : Set (En d)) ≤ κn * (2 * (|b| * Cy)) :=
          mul_le_mul_of_nonneg_left (by linarith) hκ0
      _ = κn * (2 * (Cx * Cy)) * q := by rw [hb, h2]; ring
      _ ≤ 1 * q := mul_le_mul_of_nonneg_right hκ (abs_nonneg _)
      _ = q := one_mul _

open Dynamics Moduli Thm18 StratumCharts StageCodingV3 StageDiscV7 in
/-- the form `Ω` of the stratum in the coordinates `Fin K.d` is alternating -/
theorem omK_self {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
    [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} (G : Cover (g := g) (κ := κ) μ)
    {K : DiscreteConstants} (hd : K.d = G.V.dV) (w : Fin K.d → ℝ) :
    w ⬝ᵥ omK G hd *ᵥ w = 0 := by
  have h : w = rowCast G hd (w ∘ (finCongr hd).symm) := by
    ext i; simp [rowCast]
  rw [h, omK_apply, G.V.Ωf_self]

end Sat9Rel
end RationalBilliards
