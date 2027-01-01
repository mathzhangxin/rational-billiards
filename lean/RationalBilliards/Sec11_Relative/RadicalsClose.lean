/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.NearTests
import RationalBilliards.Sec11_Relative.RowFramesBounded
import RationalBilliards.Sec11_Relative.RadicalJacobian

/-!
# The radicals of the source planes of one message are close

"Let `R` be the radical of the form on one reference source plane `D₀` in the message. … For each
successful source `i`, its corresponding radical `R_i = Ê_{n,i} + S`" is close to it (tex
4911–4919; `radical_gap`), which gives the row frames of the relative stage (`RelRowFramesG`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal Topology

namespace RationalBilliards
namespace Sat9Rel

open StageRelV6 StageMixRelV9 MixedCase RelPrefix58 Sat7Rel StageIncV3 DiscreteAssembly
  Cor59Alg ExperimentCore StratumDisc

variable {d : ℕ}

/-- the distance to a subspace is attained -/
theorem exists_distTo (E : Submodule ℝ (Fin d → ℝ)) (v : Fin d → ℝ) :
    ∃ e ∈ E, eucl (v - e) ≤ distTo E v := by
  have h := norm_sub_starProjection_le_distTo E v
  set P := (E.map (toE d).toLinearMap).starProjection (WithLp.toLp 2 v)
  obtain ⟨e, he, hee⟩ : P ∈ E.map (toE d).toLinearMap := Submodule.coe_mem _
  refine ⟨e, he, ?_⟩
  rw [eucl_eq_norm]
  refine le_trans (le_of_eq ?_) h
  change ‖WithLp.toLp 2 v - WithLp.toLp 2 e‖ = _
  exact congrArg (fun z => ‖WithLp.toLp 2 v - z‖) hee

/-- **The radicals of two close planes are close** (tex 4913–4917): `R` is orthogonal to `D` for the
form; every `u ∈ D'` has `u - Ω(u, y') x' + Ω(u, x') y' ∈ R'` ("the rank of the restricted form is
two, with a nondegenerate pair"); the planes are within `g` of each other -/
theorem radical_gap (J : Matrix (Fin d) (Fin d) ℝ) {D D' R R' : Submodule ℝ (Fin d → ℝ)}
    {x' y' : Fin d → ℝ} (hRD : R ≤ D) (hperp : ∀ v ∈ R, ∀ u ∈ D, v ⬝ᵥ J *ᵥ u = 0)
    (hx' : x' ∈ D') (hy' : y' ∈ D')
    (hrank : ∀ u ∈ D', u - (u ⬝ᵥ J *ᵥ y') • x' + (u ⬝ᵥ J *ᵥ x') • y' ∈ R') {g Cx Cy : ℝ}
    (hg : 0 ≤ g) (h1 : ∀ v ∈ D, distTo D' v ≤ g * eucl v) (h2 : ∀ v ∈ D', distTo D v ≤ g * eucl v)
    (hCx : eucl x' ≤ Cx) (hCy : eucl y' ≤ Cy) {v : Fin d → ℝ} (hv : v ∈ R) :
    distTo R' v ≤ (1 + 4 * entrySum J * Cx * Cy) * g * eucl v := by
  have hJ0 : 0 ≤ entrySum J := entrySum_nonneg _
  have hCx0 : 0 ≤ Cx := (eucl_nonneg _).trans hCx
  have hCy0 : 0 ≤ Cy := (eucl_nonneg _).trans hCy
  have hv0 := eucl_nonneg v
  obtain ⟨v₁, hv₁, hd₁⟩ := exists_distTo D' v
  have hb : eucl (v - v₁) ≤ g * eucl v := hd₁.trans (h1 v (hRD hv))
  -- the pairing of `v₁` with a bounded vector of `D'` is small
  have hpair : ∀ z ∈ D', ∀ C : ℝ, eucl z ≤ C →
      |v₁ ⬝ᵥ J *ᵥ z| ≤ 2 * entrySum J * g * eucl v * C := by
    intro z hz C hC
    have hC0 : 0 ≤ C := (eucl_nonneg _).trans hC
    obtain ⟨u, hu, hdu⟩ := exists_distTo D z
    have hu2 : eucl (z - u) ≤ g * C :=
      hdu.trans ((h2 z hz).trans (mul_le_mul_of_nonneg_left hC hg))
    have e : v₁ ⬝ᵥ J *ᵥ z = -((v - v₁) ⬝ᵥ J *ᵥ z) + v ⬝ᵥ J *ᵥ (z - u) := by
      rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, hperp v hv u hu]; ring
    rw [e]
    calc |-((v - v₁) ⬝ᵥ J *ᵥ z) + v ⬝ᵥ J *ᵥ (z - u)|
        ≤ |(v - v₁) ⬝ᵥ J *ᵥ z| + |v ⬝ᵥ J *ᵥ (z - u)| := by
          rw [← abs_neg ((v - v₁) ⬝ᵥ J *ᵥ z)]; exact abs_add_le _ _
      _ ≤ entrySum J * (g * eucl v) * C + entrySum J * eucl v * (g * C) := by
          refine add_le_add ((form_le J _ _).trans ?_) ((form_le J _ _).trans ?_)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hb hJ0) hC (eucl_nonneg _)
              (by positivity)
          · exact mul_le_mul_of_nonneg_left hu2 (by positivity)
      _ = _ := by ring
  have hmem := hrank v₁ hv₁
  refine (distTo_le _ _ hmem).trans ?_
  have e : v - (v₁ - (v₁ ⬝ᵥ J *ᵥ y') • x' + (v₁ ⬝ᵥ J *ᵥ x') • y') =
      (v - v₁) + ((v₁ ⬝ᵥ J *ᵥ y') • x' + (-(v₁ ⬝ᵥ J *ᵥ x')) • y') := by
    rw [neg_smul]; abel
  rw [e]
  calc eucl ((v - v₁) + ((v₁ ⬝ᵥ J *ᵥ y') • x' + (-(v₁ ⬝ᵥ J *ᵥ x')) • y'))
      ≤ eucl (v - v₁) + (eucl ((v₁ ⬝ᵥ J *ᵥ y') • x') + eucl ((-(v₁ ⬝ᵥ J *ᵥ x')) • y')) :=
        (eucl_add_le _ _).trans (add_le_add le_rfl (eucl_add_le _ _))
    _ ≤ g * eucl v + (2 * entrySum J * g * eucl v * Cy * Cx +
          2 * entrySum J * g * eucl v * Cx * Cy) := by
        rw [StageDiscV7.eucl_smul7, StageDiscV7.eucl_smul7, abs_neg]
        refine add_le_add hb (add_le_add ?_ ?_)
        · exact mul_le_mul (hpair y' hy' Cy hCy) hCx (eucl_nonneg _) (by positivity)
        · exact mul_le_mul (hpair x' hx' Cx hCx) hCy (eucl_nonneg _) (by positivity)
    _ = _ := by ring

section Frames

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The row frames of the relative cost, with the closeness of the source planes instead of that
of their radicals**.  The fields of `Sat7Rel.RelRowFramesA` (same classes and quotes), except that
the gap `hgap` of the radicals, with its constants, is replaced by data of the planes:
* `Cx`, `hx` (G), `hyD` (D): the first row `x` of a good source is bounded, its second row `y` lies
  in its plane ("a uniformly nondegenerate pair `x_i, y_i`", tex 4915);
* `hperp`, `hrank` (D): the frame `Rf` spans the radical of the form on the source plane
  (tex 4911–4913): it lies in the plane, it is orthogonal to it, and `u - Ω(u, y) x + Ω(u, x) y` is
  in its span for every `u` of the plane ("the rank of the restricted form is two");
* `gD`, `hgapD` (G): the planes of two good sources with the same message are within `gD` of each
  other (the message contains the cell of `D` of side `cd`, tex 4783–4785, 4914);
* `hlateD` (C): `(1 + 4|J| C_x C_rad) gD ≤ c_l ρ_b e^{-4h}` at late visits (tex 4904–4905);
* `hCm` (C): the constant `C_m` of the good blocks is chosen after the compact bounds, with
  `|J| C_x C_rad ≤ e^{C_m}`.  It replaces the field `hcmp` of `RelRowFramesA` (the Jacobian on the
  radical against the Jacobian on the plane, tex 4921–4924), which is proved
  (`Sat9Rel.jac_radical_le`). -/
structure RelRowFramesG (S : Skeleton K p₀) (h : ℕ) (τ : ℝ) (yP : S.Pt → Fin K.d → ℝ)
    (Rf : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin K.m) ℝ) (Good : ℕ → ℕ → S.X → Prop) (Cm : ℝ)
    (J : Matrix (Fin K.d) (Fin K.d) ℝ) (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ))
    (xr : ℕ → ℕ → S.X → Fin K.d → ℝ) where
  Q₀ : Matrix (Fin K.d) (Fin K.m) ℝ
  hQ₀ : Q₀.transpose * Q₀ = 1
  hRf : ∀ N j ω, Good N j ω → (Rf N j ω).transpose * Rf N j ω = 1
  Crad : ℝ
  hrad : ∀ N j ω, Good N j ω → eucl (S.y N j ω) ≤ Crad
  hradA : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ ω,
    (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
    a ∈ S.Suc N j ω → eucl (yP a) ≤ Crad
  Cx : ℝ
  hx : ∀ N j ω, Good N j ω → eucl (xr N j ω) ≤ Cx
  hyD : ∀ N j ω, Good N j ω → S.y N j ω ∈ Epl N j ω
  hperp : ∀ N j ω, Good N j ω → ∀ v ∈ LinearMap.range (Rf N j ω).mulVecLin,
    v ∈ Epl N j ω ∧ ∀ u ∈ Epl N j ω, v ⬝ᵥ J *ᵥ u = 0
  hrank : ∀ N j ω, Good N j ω → ∀ u ∈ Epl N j ω,
    u - (u ⬝ᵥ J *ᵥ S.y N j ω) • xr N j ω + (u ⬝ᵥ J *ᵥ xr N j ω) • S.y N j ω ∈
      LinearMap.range (Rf N j ω).mulVecLin
  gD : ℕ → ℕ → S.Msg → ℝ
  hgD0 : ∀ N j m, 0 ≤ gD N j m
  hgapD : ∀ N j ω ω', Good N j ω → Good N j ω' → S.msg N j ω = S.msg N j ω' →
    ∀ v ∈ Epl N j ω, distTo (Epl N j ω') v ≤ gD N j (S.msg N j ω) * eucl v
  cl : ℝ
  hlateD : ∀ N j ω, Good N j ω →
    (1 + 4 * entrySum J * Cx * Crad) * gD N j (S.msg N j ω) ≤
      cl * K.ρb * Real.exp (-(4 * h))
  Cn : ℝ
  hCn : 0 ≤ Cn
  hA : ∀ N j ω, Good N j ω → ∀ v : Fin K.d → ℝ,
    nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ (Cn * Real.exp h) ^ 2 * nsq v
  hAi : ∀ N j ω, Good N j ω → ∀ v : Fin K.d → ℝ,
    nsq v ≤ (Cn * Real.exp h) ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v)
  hτ0 : 0 ≤ τ
  hrowC : 2 * τ + cl * K.ρb * Real.exp (-(4 * h)) * (2 * Crad + τ) <
    K.C₀ * K.ρb * Real.exp (-(4 * h))
  hh1 : cl * K.ρb * Real.exp (-(4 * h)) ≤ 1 / 2
  hh2 : 2 * Cn ^ 2 * cl * K.ρb * Real.exp (-(2 * h)) ≤ 1
  hCm : entrySum J * Cx * Crad ≤ Real.exp Cm

/-- **The row frames `RelRowFramesA`**: the gap of the radicals (`radical_gap`) and the comparison
of the Jacobians `hcmp` (`jac_radical_le`) are proved.  `hJ`, `hAJ`, `hxy`: the form is alternating,
the block preserves it, `Ω(x, y) = 1` (all three hold on the stratum); `Fr` is a frame of the source
plane and `b_j` the Jacobian of the block on this plane -/
def RelRowFramesG.toA {S : Skeleton K p₀} {h : ℕ} {τ : ℝ} {yP : S.Pt → Fin K.d → ℝ}
    {Rf : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin K.m) ℝ} {Good : ℕ → ℕ → S.X → Prop} {Cm : ℝ}
    {bj : ℕ → S.X → ℝ} {J : Matrix (Fin K.d) (Fin K.d) ℝ}
    {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} {xr : ℕ → ℕ → S.X → Fin K.d → ℝ}
    (F : RelRowFramesG S h τ yP Rf Good Cm J Epl xr) (hxD : ∀ N j ω, xr N j ω ∈ Epl N j ω)
    {k : ℕ} (Fr : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin k) ℝ)
    (hEF : ∀ N j ω v, v ∈ Epl N j ω ↔ ∃ c, v = Fr N j ω *ᵥ c)
    (hFr : ∀ N j ω, Good N j ω → 0 < gramDet (Fr N j ω)) (hJ : ∀ w, w ⬝ᵥ J *ᵥ w = 0)
    (hAJ : ∀ N j ω, Good N j ω →
      (S.A (S.out N j (j + h) ω)).transpose * J * S.A (S.out N j (j + h) ω) = J)
    (hxy : ∀ N j ω, Good N j ω → xr N j ω ⬝ᵥ J *ᵥ S.y N j ω = 1)
    (hbj : ∀ N j ω, Good N j ω → bj j ω =
      Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Fr N j ω)) /
        Real.sqrt (gramDet (Fr N j ω))) :
    RelRowFramesA S h τ yP Rf Good Cm bj where
  Q₀ := F.Q₀
  hQ₀ := F.hQ₀
  hRf := F.hRf
  Crad := F.Crad
  hrad := F.hrad
  hradA := F.hradA
  gm N j m := |1 + 4 * entrySum J * F.Cx * F.Crad| * F.gD N j m
  hgm0 N j m := mul_nonneg (abs_nonneg _) (F.hgD0 N j m)
  hgap N j ω ω' h1 h2 hm v hv := by
    refine (radical_gap J (R := LinearMap.range (Rf N j ω).mulVecLin) (D := Epl N j ω)
      (fun v hv => (F.hperp N j ω h1 v hv).1)
      (fun v hv => (F.hperp N j ω h1 v hv).2) (hxD N j ω') (F.hyD N j ω' h2)
      (F.hrank N j ω' h2) (F.hgD0 N j (S.msg N j ω)) (F.hgapD N j ω ω' h1 h2 hm)
      (fun v hv => by rw [hm]; exact F.hgapD N j ω' ω h2 h1 hm.symm v hv)
      (F.hx N j ω' h2) (F.hrad N j ω' h2) hv).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
      (F.hgD0 N j _)) (eucl_nonneg _)
  cl := F.cl
  hlate N j ω h1 := by
    have h2 : 0 ≤ F.Cx := (eucl_nonneg _).trans (F.hx N j ω h1)
    have h3 : 0 ≤ F.Crad := (eucl_nonneg _).trans (F.hrad N j ω h1)
    have h4 : 0 ≤ entrySum J := entrySum_nonneg _
    rw [abs_of_nonneg (by positivity)]
    exact F.hlateD N j ω h1
  Cn := F.Cn
  hCn := F.hCn
  hA := F.hA
  hAi := F.hAi
  hτ0 := F.hτ0
  hrowC := F.hrowC
  hh1 := F.hh1
  hh2 := F.hh2
  hcmp N j ω h1 := by
    rw [hbj N j ω h1]
    exact (jac_radical_le hJ (hAJ N j ω h1) (F.hRf N j ω h1) (hFr N j ω h1) (hEF N j ω)
      (F.hperp N j ω h1) (hxD N j ω) (F.hyD N j ω h1) (hxy N j ω h1) (F.hrank N j ω h1)
      (F.hx N j ω h1) (F.hrad N j ω h1)).trans (mul_le_mul_of_nonneg_right F.hCm (by positivity))

end Frames

end Sat9Rel
end RationalBilliards
