/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.GraphData
import RationalBilliards.Sec11_Relative.AdaptedCoordinates
import RationalBilliards.Sec11_Relative.AveragedCost

/-!
# The projection `Γ_j` of Section 11 and the subtraction of the splitting

The coefficients `θ = Ω(π w, ·)|_{E_n}` (tex 4770), the splitting `𝒫 S^{[j]}` at an earlier point
(`splitOp`), the flag at a centre `a_{-J} Y` (`FlagAt`, tex 4531–4533), and the domination of the
law of the centres by the earlier law (`centers_dom`, tex 4886–4888).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat9Rel

open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9 StageChartsV2
  RelCocyclePin CocyclePinS Pencils115 RelPrefix58 Sat6RelGraph Cor59Alg

section Alg

variable {d n : ℕ}

/-- the coefficients `θ` of a vector of `B`: its pairing with the frame `G` of a Lagrangian plane,
in orthonormal coordinates of the dual norm -/
noncomputable def thL (J : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin d) (Fin n) ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  ((onz (Gᵀ * G))ᵀ * (Gᵀ * Jᵀ)).mulVecLin

lemma thL_apply (J : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin d) (Fin n) ℝ) (u : Fin d → ℝ) :
    thL J G u = (onz (Gᵀ * G))ᵀ *ᵥ (Gᵀ *ᵥ (Jᵀ *ᵥ u)) := by
  rw [thL, Matrix.mulVecLin_apply]
  simp only [Matrix.mulVec_mulVec]

lemma gram_onz_mul {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) :
    (Gᵀ * G) * onz (Gᵀ * G) * (onz (Gᵀ * G))ᵀ = 1 := by
  have h := onz_spec hG
  have h1 : onz (Gᵀ * G) * ((onz (Gᵀ * G))ᵀ * (Gᵀ * G)) = 1 := mul_eq_one_comm.1 h
  have h2 := congrArg Matrix.transpose h1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, gram_symm,
    Matrix.transpose_one] at h2
  exact h2

/-- the pairing is recovered from the coefficients -/
lemma pair_eq {J : Matrix (Fin d) (Fin d) ℝ} {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G)
    (u : Fin d → ℝ) :
    (Gᵀ * G) *ᵥ (onz (Gᵀ * G) *ᵥ thL J G u) = Gᵀ *ᵥ (Jᵀ *ᵥ u) := by
  rw [thL_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, gram_onz_mul hG, Matrix.one_mulVec]

lemma thL_of_pair {J : Matrix (Fin d) (Fin d) ℝ} {G : Matrix (Fin d) (Fin n) ℝ}
    (hG : 0 < gramDet G) {u : Fin d → ℝ} {θ : Fin n → ℝ}
    (h : Gᵀ *ᵥ (Jᵀ *ᵥ u) = (Gᵀ * G) *ᵥ (onz (Gᵀ * G) *ᵥ θ)) : thL J G u = θ := by
  rw [thL_apply, h, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, onz_spec hG, Matrix.one_mulVec]

/-- `‖θ(u)‖ ≤ ‖u‖` (the dual norm of the pairing with a Lagrangian plane is the quotient norm) -/
lemma thL_le {J : Matrix (Fin d) (Fin d) ℝ} (hJo : Jᵀ * J = 1) {G : Matrix (Fin d) (Fin n) ℝ}
    (hG : 0 < gramDet G) (hiso : Gᵀ * J * G = 0) (hlag : IsLag J G) (u : Fin d → ℝ) :
    eucl (thL J G u) ≤ eucl u := by
  have h1 := eucl_res_eq hJo hG hiso hlag (x := u) rfl
  rw [← pair_eq hG u, qf_onz hG] at h1
  have h2 := eucl_res_le hG u 0
  rw [Matrix.mulVec_zero, sub_zero] at h2
  exact h1.symm.le.trans h2

lemma pair_yv {J : Matrix (Fin d) (Fin d) ℝ} (hJo : Jᵀ * J = 1) {G : Matrix (Fin d) (Fin n) ℝ}
    (hG : 0 < gramDet G) (b : Fin n → ℝ) : Gᵀ *ᵥ (Jᵀ *ᵥ yv J G b) = b := by
  refine dotProduct_eq _ _ fun v => ?_
  rw [← dot_mulVec_r, ← dot_mulVec_r, yv_dot hJo hG]

lemma pair_iso {J : Matrix (Fin d) (Fin d) ℝ} {G : Matrix (Fin d) (Fin n) ℝ}
    (hiso : Gᵀ * J * G = 0) (c : Fin n → ℝ) : Gᵀ *ᵥ (Jᵀ *ᵥ (G *ᵥ c)) = 0 := by
  have h := congrArg Matrix.transpose hiso
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_zero] at h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, h, Matrix.zero_mulVec]

end Alg

section Lift

/-- the `B`-part of a vector of `𝓑 = B ⊕ K` -/
def bP {nB r : ℕ} : (Fin (nB + r) → ℝ) →ₗ[ℝ] (Fin nB → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.castAdd r)

lemma bP_apply {nB r : ℕ} (u : Fin (nB + r) → ℝ) (i : Fin nB) : bP u i = u (Fin.castAdd r i) := rfl

lemma bP_append {nB r : ℕ} (w : Fin nB → ℝ) (k : Fin r → ℝ) : bP (Fin.append w k) = w := by
  funext i; simp [bP_apply]

lemma eucl_bP_le {nB r : ℕ} (u : Fin (nB + r) → ℝ) : eucl (bP u) ≤ eucl u := by
  rw [eucl, eucl]
  refine Real.sqrt_le_sqrt ?_
  simp only [dotProduct, bP_apply]
  rw [Fin.sum_univ_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {nB r n : ℕ}

lemma bP_hat (R : RelCocycle Ω nB r) (x : Ω) (P : Matrix (Fin nB) (Fin n) ℝ) (c : Fin n → ℝ) :
    bP (hatFrame R x P *ᵥ c) = P *ᵥ c := by
  funext i
  simp [bP_apply, hatFrame, Matrix.mulVec, dotProduct]

/-- `Ê_n + K` is the preimage of `E_n` in `𝓑` -/
theorem mem_hat_sup_iff (R : RelCocycle Ω nB r) (x : Ω) (P : Matrix (Fin nB) (Fin n) ℝ)
    (u : Fin (nB + r) → ℝ) :
    u ∈ colSpan (hatFrame R x P) ⊔ Kspace nB r ↔ bP u ∈ colSpan P := by
  rw [colSpan_eq_range, colSpan_eq_range]
  constructor
  · intro h
    obtain ⟨a, ⟨c, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.1 h
    refine ⟨c, ?_⟩
    have hk' : bP k = 0 := hk
    rw [map_add, hk', add_zero, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, bP_hat]
  · rintro ⟨c, hc⟩
    refine Submodule.mem_sup.2 ⟨hatFrame R x P *ᵥ c, ⟨c, rfl⟩, u - hatFrame R x P *ᵥ c, ?_, by abel⟩
    change bP (u - hatFrame R x P *ᵥ c) = 0
    rw [map_sub, bP_hat, ← hc, Matrix.mulVecLin_apply, sub_self]

end Lift

section Center

open Dynamics Moduli Thm18 RelFlat

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **The flag at a center** `x = a_{-J} Y` of index `J` (tex 4531–4533; Proposition 5.3): the frame
of `E_n` at the terminal point `Y = a_J x` is nondegenerate, isotropic and Lagrangian, and the frame
at `x` spans the transport of the terminal plane ("`T E_n(Z) = E_n(Y)`", tex 4533).  True almost
surely for the canonical frames (`frame_props`, equivariance of the canonical flag) -/
def FlagAt (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (J : ℕ) (x : unitAreaLocus A) :
    Prop :=
  0 < gramDet (PS (SL2.aSL (J : ℝ) • x)) ∧
  (PS (SL2.aSL (J : ℝ) • x))ᵀ * G.V.Jb * PS (SL2.aSL (J : ℝ) • x) = 0 ∧
  IsLag G.V.Jb (PS (SL2.aSL (J : ℝ) • x)) ∧
  colSpan (PS x) = colSpan (GY G PS J (SL2.aSL (J : ℝ) • x))

lemma GY_eq' (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (k : ℕ) (Y : unitAreaLocus A) :
    GY G P k Y = G.balCocycle (SL2.aSL (-(k : ℝ))) Y * P Y := by
  rw [GY, RelCocycle.segProd_stepA', Cover.relCocycle_A]

variable {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
  {Λ Dl η' : ℝ} {L m d i : ℕ} {E : Exc115InS RW BL Λ Dl η' L m d i} {n : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {Mt : ℝ}

/-- the terminal point of a center -/
noncomputable abbrev termY (E : Exc115InS RW BL Λ Dl η' L m d i) (z : E.C.B.Z) : unitAreaLocus A :=
  SL2.aSL (E.Jv : ℝ) • E.pz z

/-- **`θ = Ω(π u, ·)|_{E_n}`** (tex 4770) at the center `z`, for `u ∈ 𝓑`, in the coordinates of the
splitting -/
noncomputable def thetaZ (Pn : PinS E PS Mt) (z : E.C.B.Z) :
    (Fin (G.V.N - 2 + G.V.r) → ℝ) →ₗ[ℝ] (Fin E.C.qS → ℝ) :=
  LinearMap.funLeft ℝ ℝ Pn.eθ ∘ₗ thL G.V.Jb (GY G PS E.Jv (termY E z)) ∘ₗ bP

/-- the splitting at the center, in `𝓑` -/
noncomputable def sigZ (Pn : PinS E PS Mt) (z : E.C.B.Z) (θ : Fin E.C.qS → ℝ) :
    Fin (G.V.N - 2 + G.V.r) → ℝ :=
  G.relCocycle.M (SL2.aSL (-(E.Jv : ℝ))) (termY E z) *ᵥ
    termV G PS (Pn.Hc (termY E z)) (Pn.Kc (termY E z)) (termY E z)
      (bθ G PS E.Jv (termY E z) fun k => θ (Pn.eθ.symm k))

lemma Sc_eq (Pn : PinS E PS Mt) (z : E.C.B.Z) (θ : Fin E.C.qS → ℝ) :
    E.C.Sc z *ᵥ θ = aug E.eV (sigZ Pn z θ) 0 := by
  rw [Pn.hScpin, embV_eq_aug]; rfl

lemma eucl_reindex {a b : ℕ} (e : Fin a ≃ Fin b) (v : Fin b → ℝ) :
    eucl (fun k => v (e k)) = eucl v := by
  rw [eucl, eucl]
  congr 1
  exact Equiv.sum_comp e fun k => v k * v k

section Flag

variable (Pn : PinS E PS Mt) {z : E.C.B.Z} (hF : FlagAt G PS E.Jv (E.pz z))
include hF

lemma GYpos : 0 < gramDet (GY G PS E.Jv (termY E z)) := GY_pos' G PS hF.1 _

lemma GYiso : (GY G PS E.Jv (termY E z))ᵀ * G.V.Jb * GY G PS E.Jv (termY E z) = 0 := by
  rw [GY_eq']; exact iso_transport (G.balCocycle_symp _ _) hF.2.1

lemma GYlag : IsLag G.V.Jb (GY G PS E.Jv (termY E z)) := by
  rw [GY_eq']
  exact lag_transport (G.balCocycle_symp _ _)
    (isUnit_det_of_symp G.V.Jb_orth (G.balCocycle_symp _ _)) hF.2.2.1

/-- **`‖θ(u)‖ ≤ ‖u‖`** ("`‖θ‖ ≪ 1`" on bounded inputs, tex 4768) -/
theorem thetaZ_le (u : Fin (G.V.N - 2 + G.V.r) → ℝ) : eucl (thetaZ Pn z u) ≤ eucl u := by
  have h : eucl (thetaZ Pn z u) = eucl (thL G.V.Jb (GY G PS E.Jv (termY E z)) (bP u)) := by
    have e : thetaZ Pn z u = fun k => thL G.V.Jb (GY G PS E.Jv (termY E z)) (bP u) (Pn.eθ k) :=
      rfl
    rw [e]
    exact eucl_reindex Pn.eθ _
  rw [h]
  exact (thL_le G.V.Jb_orth (GYpos hF) (GYiso hF) (GYlag hF) _).trans (eucl_bP_le u)

/-- the pairing of the splitting with the frame of the center is its class -/
lemma pair_sigZ (θ : Fin E.C.qS → ℝ) :
    (GY G PS E.Jv (termY E z))ᵀ *ᵥ (G.V.Jbᵀ *ᵥ bP (sigZ Pn z θ)) =
      bθ G PS E.Jv (termY E z) fun k => θ (Pn.eθ.symm k) := by
  set b := bθ G PS E.Jv (termY E z) fun k => θ (Pn.eθ.symm k)
  have h1 : bP (sigZ Pn z θ) = G.balCocycle (SL2.aSL (-(E.Jv : ℝ))) (termY E z) *ᵥ
      (yv G.V.Jb (PS (termY E z)) b + PS (termY E z) *ᵥ (Pn.Hc (termY E z) *ᵥ b)) := by
    have e : sigZ Pn z θ = Fin.append (G.balCocycle (SL2.aSL (-(E.Jv : ℝ))) (termY E z) *ᵥ
        (yv G.V.Jb (PS (termY E z)) b + PS (termY E z) *ᵥ (Pn.Hc (termY E z) *ᵥ b))) _ :=
      extMat_mulVec _ _ _ _
    rw [e, bP_append]
  rw [h1, GY_eq', pair_transport (G.balCocycle_symp _ _), Matrix.mulVec_add, Matrix.mulVec_add,
    pair_yv G.V.Jb_orth hF.1, pair_iso hF.2.1, add_zero]

/-- **`θ` is a left inverse of the splitting** ("is a left inverse on the chosen representatives",
tex 4749–4750) -/
theorem thetaZ_left (θ : Fin E.C.qS → ℝ) : thetaZ Pn z (sigZ Pn z θ) = θ := by
  have h : thL G.V.Jb (GY G PS E.Jv (termY E z)) (bP (sigZ Pn z θ)) =
      fun k => θ (Pn.eθ.symm k) := thL_of_pair (GYpos hF) (pair_sigZ Pn hF θ)
  funext q
  change thL G.V.Jb (GY G PS E.Jv (termY E z)) (bP (sigZ Pn z θ)) (Pn.eθ q) = θ q
  rw [h]
  exact congrArg θ (Equiv.symm_apply_apply _ _)

/-- `θ` vanishes on `Ê_n + K` -/
theorem thetaZ_zero {u : Fin (G.V.N - 2 + G.V.r) → ℝ}
    (hu : u ∈ colSpan (hatFrame G.relCocycle (E.pz z) (PS (E.pz z))) ⊔
      Kspace (G.V.N - 2) G.V.r) : thetaZ Pn z u = 0 := by
  rw [mem_hat_sup_iff, hF.2.2.2, colSpan_eq_range] at hu
  obtain ⟨c, hc⟩ := hu
  have h : thL G.V.Jb (GY G PS E.Jv (termY E z)) (bP u) = 0 := by
    rw [thL_apply, ← hc, Matrix.mulVecLin_apply]
    change _ *ᵥ ((GY G PS E.Jv (termY E z))ᵀ *ᵥ (G.V.Jbᵀ *ᵥ (GY G PS E.Jv (termY E z) *ᵥ c))) = 0
    rw [pair_iso (GYiso hF), Matrix.mulVec_zero]
  funext q
  exact congrFun h (Pn.eθ q)

/-- **"subtracting the splitting leaves a vector in `P₊ + K`"** (tex 4770–4773), in `𝓑` -/
theorem sub_split_mem (u : Fin (G.V.N - 2 + G.V.r) → ℝ) :
    u - sigZ Pn z (thetaZ Pn z u) ∈
      colSpan (hatFrame G.relCocycle (E.pz z) (PS (E.pz z))) ⊔ Kspace (G.V.N - 2) G.V.r := by
  rw [mem_hat_sup_iff, hF.2.2.2, colSpan_eq_range]
  have hb : (bθ G PS E.Jv (termY E z) fun k => thetaZ Pn z u (Pn.eθ.symm k)) =
      (GY G PS E.Jv (termY E z))ᵀ *ᵥ (G.V.Jbᵀ *ᵥ bP u) := by
    have e : (fun k => thetaZ Pn z u (Pn.eθ.symm k)) =
        thL G.V.Jb (GY G PS E.Jv (termY E z)) (bP u) := by
      funext k
      change thL G.V.Jb (GY G PS E.Jv (termY E z)) (bP u) (Pn.eθ (Pn.eθ.symm k)) = _
      rw [Equiv.apply_symm_apply]
    rw [e, bθ, pair_eq (GYpos hF)]
  obtain ⟨c, hc⟩ := GYlag hF (bP (u - sigZ Pn z (thetaZ Pn z u))) fun c => by
    rw [dot_mulVec_r, dot_mulVec_r, map_sub, Matrix.mulVec_sub, Matrix.mulVec_sub,
      pair_sigZ Pn hF, hb, sub_self, zero_dotProduct]
  exact ⟨c, hc.symm⟩

end Flag

/-! ### The projection `Γ_j` -/

/-- the `𝓑`-coordinates of a vector in the adapted coordinates `e` -/
def unB {dd k : ℕ} (e : Fin dd ≃ Fin (k + 2)) : (Fin dd → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.funLeft ℝ ℝ fun a => e.symm (Fin.castAdd 2 a)

lemma unB_aug {dd k : ℕ} (e : Fin dd ≃ Fin (k + 2)) (u : Fin k → ℝ) (s : Fin 2 → ℝ) :
    unB e (aug e u s) = u := by
  funext a
  simp [unB, LinearMap.funLeft_apply, aug]

lemma eucl_unB_le {dd k : ℕ} (e : Fin dd ≃ Fin (k + 2)) (v : Fin dd → ℝ) :
    eucl (unB e v) ≤ eucl v := by
  obtain ⟨u, s, h1, h2⟩ := exists_aug e v
  have e1 : unB e v = u := by rw [h1, unB_aug]
  have e2 : eucl (aug e u 0) = eucl u := by rw [← embV_eq_aug, eucl_embV]
  rw [e1, ← e2]; exact h2

variable {D : ℕ}

/-- the part `S^{[j]} θ(v)` of a vector `v` of `V`, in the chart `Xc` of the center -/
noncomputable def splitPart (Pn : PinS E PS Mt) (z : E.C.B.Z) (Xc : (Fin d → ℝ) ≃ₗ[ℝ] En D) :
    En D →ₗ[ℝ] En D :=
  Xc.toLinearMap ∘ₗ (E.C.Sc z).mulVecLin ∘ₗ thetaZ Pn z ∘ₗ unB E.eV ∘ₗ Xc.symm.toLinearMap

lemma splitPart_apply (Pn : PinS E PS Mt) (z : E.C.B.Z) (Xc : (Fin d → ℝ) ≃ₗ[ℝ] En D) (v : En D) :
    splitPart Pn z Xc v = Xc (E.C.Sc z *ᵥ thetaZ Pn z (unB E.eV (Xc.symm v))) := rfl

/-- **`Γ_j : V → Q`, "the identity on `Q` and zero on `D + C_j`"** (tex 4795–4798): subtract the
splitting, then project to `Q` along `D` -/
noncomputable def gammaR (Pn : PinS E PS Mt) (z : E.C.B.Z) (Xc : (Fin d → ℝ) ≃ₗ[ℝ] En D)
    (PrQ : En D →L[ℝ] En D) : En D →L[ℝ] En D :=
  PrQ ∘L (ContinuousLinearMap.id ℝ (En D) - LinearMap.toContinuousLinearMap (splitPart Pn z Xc))

lemma gammaR_apply (Pn : PinS E PS Mt) (z : E.C.B.Z) (Xc : (Fin d → ℝ) ≃ₗ[ℝ] En D)
    (PrQ : En D →L[ℝ] En D) (v : En D) :
    gammaR Pn z Xc PrQ v = PrQ (v - splitPart Pn z Xc v) := rfl

section Gamma

variable (Pn : PinS E PS Mt) {z : E.C.B.Z} (hF : FlagAt G PS E.Jv (E.pz z))
  {Xc : (Fin d → ℝ) ≃ₗ[ℝ] En D} {Kv Pd : Submodule ℝ (En D)}
  (hXK : (Kspace (G.V.N - 2) G.V.r).map (Xc.toLinearMap ∘ₗ augL E.eV) = Kv)
  (hXP : ∀ u ∈ colSpan (hatFrame G.relCocycle (E.pz z) (PS (E.pz z))), ∀ s,
    Xc (aug E.eV u s) ∈ Pd)
  (hXP' : ∀ v ∈ Pd, ∃ u ∈ colSpan (hatFrame G.relCocycle (E.pz z) (PS (E.pz z))), ∃ s,
    v = Xc (aug E.eV u s))

include hF hXK hXP' in
/-- the splitting part vanishes on `P₊ + K` -/
theorem splitPart_zero {v : En D} (hv : v ∈ Pd ⊔ Kv) : splitPart Pn z Xc v = 0 := by
  obtain ⟨a, ha, k, hk, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨u, hu, s, rfl⟩ := hXP' a ha
  rw [← hXK] at hk
  obtain ⟨k', hk', rfl⟩ := hk
  have e : Xc (aug E.eV u s) + (Xc.toLinearMap ∘ₗ augL E.eV) k' = Xc (aug E.eV (u + k') s) := by
    change _ + Xc (aug E.eV k' 0) = _
    rw [← map_add, ← aug_add, add_zero]
  rw [splitPart_apply, e, LinearEquiv.symm_apply_apply, unB_aug,
    thetaZ_zero Pn hF (Submodule.add_mem_sup hu hk'), Matrix.mulVec_zero, map_zero]

include hF hXK hXP in
/-- **(11.4), the splitting step** (tex 4769–4773): `v - S^{[j]} θ(v) ∈ P₊ + K` -/
theorem sub_splitPart_mem (v : En D) : v - splitPart Pn z Xc v ∈ Pd ⊔ Kv := by
  obtain ⟨u, s, h1, -⟩ := exists_aug E.eV (Xc.symm v)
  have h6 : v = Xc (aug E.eV u s) := by rw [← h1, LinearEquiv.apply_symm_apply]
  obtain ⟨u₁, hu₁, k, hk, h5⟩ := Submodule.mem_sup.1 (sub_split_mem Pn hF u)
  have h7 : aug E.eV u s = aug E.eV u₁ s + aug E.eV k 0 +
      aug E.eV (sigZ Pn z (thetaZ Pn z u)) 0 := by
    rw [← aug_add, ← aug_add, h5]; simp
  have h8 : v - splitPart Pn z Xc v = Xc (aug E.eV u₁ s) + Xc (aug E.eV k 0) := by
    rw [splitPart_apply, h1, unB_aug, Sc_eq Pn]
    conv_lhs => rw [h6, h7]
    rw [map_add, map_add, add_sub_cancel_right]
  rw [h8]
  refine Submodule.add_mem_sup (hXP u₁ hu₁ s) ?_
  rw [← hXK]
  exact ⟨k, hk, rfl⟩

include Pn hF hXK hXP in
/-- the hypothesis `hsplit` of `Sat6RelGraph.graphDataUPS_of_stage` -/
theorem split_exists {CX CB Cθ : ℝ} (hCX : 0 ≤ CX) (hXi : ∀ v, eucl (Xc.symm v) ≤ CX * ‖v‖)
    (hCθ : CX * CB ≤ Cθ) (v : En D) (hv : ‖v‖ ≤ CB) :
    ∃ θ, eucl θ ≤ Cθ ∧ v - Xc (E.C.Sc z *ᵥ θ) ∈ Pd ⊔ Kv :=
  ⟨thetaZ Pn z (unB E.eV (Xc.symm v)), ((thetaZ_le Pn hF _).trans ((eucl_unB_le _ _).trans
    ((hXi v).trans (mul_le_mul_of_nonneg_left hv hCX)))).trans hCθ,
    sub_splitPart_mem Pn hF hXK hXP v⟩

include hF hXK hXP' in
/-- `Γ_j` is `Pr_Q` on `P₊ + K` -/
theorem gammaR_of_mem (PrQ : En D →L[ℝ] En D) {v : En D} (hv : v ∈ Pd ⊔ Kv) :
    gammaR Pn z Xc PrQ v = PrQ v := by
  rw [gammaR_apply, splitPart_zero Pn hF hXK hXP' hv, sub_zero]

include Pn hF in
/-- **`Γ_j` kills `C_j`** -/
theorem gammaR_split (PrQ : En D →L[ℝ] En D) (θ : Fin E.C.qS → ℝ) :
    gammaR Pn z Xc PrQ (Xc (E.C.Sc z *ᵥ θ)) = 0 := by
  rw [gammaR_apply, splitPart_apply, LinearEquiv.symm_apply_apply, Sc_eq Pn z θ, unB_aug,
    thetaZ_left Pn hF, Sc_eq Pn z θ, sub_self, map_zero]

include Pn hF in
/-- **the norm of `Γ_j`** from the norm of `S^{[j]}` at the center (tex 4747–4749) -/
theorem gammaR_le {CX CS Cπ : ℝ} (hCX : 0 ≤ CX) (hCS : 0 ≤ CS)
    (hXn : ∀ v, ‖Xc v‖ ≤ CX * eucl v) (hXi : ∀ v, eucl (Xc.symm v) ≤ CX * ‖v‖)
    (hSc : ∀ θ, eucl (E.C.Sc z *ᵥ θ) ≤ CS * eucl θ) {PrQ : En D →L[ℝ] En D} (hPr : ‖PrQ‖ ≤ Cπ) :
    ‖gammaR Pn z Xc PrQ‖ ≤ Cπ * (1 + CX * (CS * CX)) := by
  have hCπ : 0 ≤ Cπ := (norm_nonneg _).trans hPr
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [gammaR_apply]
  have h1 : ‖splitPart Pn z Xc v‖ ≤ CX * (CS * (CX * ‖v‖)) := by
    rw [splitPart_apply]
    refine (hXn _).trans (mul_le_mul_of_nonneg_left ((hSc _).trans
      (mul_le_mul_of_nonneg_left ?_ hCS)) hCX)
    exact (thetaZ_le Pn hF _).trans ((eucl_unB_le _ _).trans (hXi v))
  calc ‖PrQ (v - splitPart Pn z Xc v)‖ ≤ Cπ * ‖v - splitPart Pn z Xc v‖ :=
        PrQ.le_of_opNorm_le hPr _
    _ ≤ Cπ * (‖v‖ + CX * (CS * (CX * ‖v‖))) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_right h1 _)) hCπ
    _ = Cπ * (1 + CX * (CS * CX)) * ‖v‖ := by ring

end Gamma

/-- the centers without the flag property form a null set of the visit -/
theorem exists_flagSet (E : Exc115InS RW BL Λ Dl η' L m d i)
    (h : ∀ᵐ Y ∂BL.ρ, FlagAt G PS E.Jv (SL2.aSL (-(E.Jv : ℝ)) • Y)) :
    ∃ B : Set E.C.B.Z, MeasurableSet B ∧ E.C.B.ν B = 0 ∧
      ∀ z, z ∉ B → FlagAt G PS E.Jv (E.pz z) := by
  set N := toMeasurable BL.ρ {Y | ¬ FlagAt G PS E.Jv (SL2.aSL (-(E.Jv : ℝ)) • Y)}
  have hN0 : BL.ρ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  set S : Set (unitAreaLocus A) := (fun x => SL2.aSL (E.Jv : ℝ) • x) ⁻¹' N
  have hSm : MeasurableSet S := measurable_smul_unitArea _ hNm
  refine ⟨E.pz ⁻¹' S, E.hpz hSm, ?_, fun z hz => ?_⟩
  · rw [← Measure.map_apply E.hpz hSm, E.hνpin,
      Measure.map_apply (measurable_smul_unitArea _) hSm]
    refine measure_mono_null (fun Y hY => ?_) hN0
    have hY' : SL2.aSL (E.Jv : ℝ) • SL2.aSL (-(E.Jv : ℝ)) • Y ∈ N := hY
    rwa [smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul] at hY'
  · have h1 : SL2.aSL (E.Jv : ℝ) • E.pz z ∉ N := hz
    have h2 := not_not.1 fun h3 => h1 (subset_toMeasurable _ _ h3)
    rwa [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul] at h2

/-! ### The splitting operator of a center, defined -/

/-- the terminal splitting `σ_*` as a linear map of the class -/
noncomputable def termL (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (Hc : Matrix (Fin n) (Fin n) ℝ)
    (Kc : Matrix (Fin G.V.r) (Fin n) ℝ) (Y : unitAreaLocus A) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (G.V.N - 2 + G.V.r) → ℝ) where
  toFun := termV G P Hc Kc Y
  map_add' b b' := by
    funext i
    simp only [termV, yv, Matrix.mulVec_add, Pi.add_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp only [Fin.append_left, Pi.add_apply]; ring
    · simp only [Fin.append_right, Pi.add_apply]
  map_smul' t b := by
    funext i
    simp only [termV, yv, Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp only [Fin.append_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [Fin.append_right, Pi.smul_apply]

/-- **the splitting operator `𝒫 S^{[j]}` of the paper at an earlier point `x = a_{-J} Y`**
(tex 4745–4749, 1984–1993), as a matrix: `T_J⁻¹ σ_* T̄_J` on the class with orthonormal
coordinates `θ`, for the terminal correction `Hc, Kc`; the formula of `PinS.hScpin` -/
noncomputable def splitOp (G : Cover (g := g) (κ := κ) μ) {d n : ℕ}
    (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (J : ℕ)
    (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)) (x : unitAreaLocus A) :
    Matrix (Fin d) (Fin n) ℝ :=
  LinearMap.toMatrix' (augL eV ∘ₗ
    (G.relCocycle.M (SL2.aSL (-(J : ℝ))) (SL2.aSL (J : ℝ) • x)).mulVecLin ∘ₗ
    termL G P (Hc (SL2.aSL (J : ℝ) • x)) (Kc (SL2.aSL (J : ℝ) • x)) (SL2.aSL (J : ℝ) • x) ∘ₗ
    ((GY G P J (SL2.aSL (J : ℝ) • x))ᵀ * GY G P J (SL2.aSL (J : ℝ) • x)).mulVecLin ∘ₗ
    (onz ((GY G P J (SL2.aSL (J : ℝ) • x))ᵀ * GY G P J (SL2.aSL (J : ℝ) • x))).mulVecLin)

lemma splitOp_mulVec (G : Cover (g := g) (κ := κ) μ) {d n : ℕ}
    (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (J : ℕ)
    (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)) (x : unitAreaLocus A) (θ : Fin n → ℝ) :
    splitOp G P Hc Kc J eV x *ᵥ θ = embV eV
      (G.relCocycle.M (SL2.aSL (-(J : ℝ))) (SL2.aSL (J : ℝ) • x) *ᵥ
        termV G P (Hc (SL2.aSL (J : ℝ) • x)) (Kc (SL2.aSL (J : ℝ) • x)) (SL2.aSL (J : ℝ) • x)
          (bθ G P J (SL2.aSL (J : ℝ) • x) θ)) := by
  rw [splitOp, LinearMap.toMatrix'_mulVec]; rfl

/-! ### The law of the centers -/

/-- **The law of the centers is dominated by the earlier law** (tex 4886–4889: "The tests themselves
cost `O(e^{-c₃m})` in the unrestricted experiment"): when the center of a hit is the earlier point
`T ω` of its source (`hctr`), the experiment law of the centers is at most `C_d` times the law `νZ`
of the centers of the visit, whose image in the space is the earlier law (`hν`), if `ρ ≤ C_d ρ₀`.
The partner is integrated out: its kernel is Markov -/
theorem centers_dom {Ω Z 𝓛 Pt T' : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace 𝓛] [MeasurableSpace Pt] [MeasurableSpace T'] {ρ ρ₀ : Measure Ω}
    [IsFiniteMeasure ρ] {νZ : Measure Z} {Cd : ℝ≥0∞} (hρ : ρ ≤ Cd • ρ₀) {pz : Z → Ω}
    (hpz : MeasurableEmbedding pz) {T : Ω → Ω} (hT : Measurable T) (hν : νZ.map pz = ρ₀.map T)
    (H : Set Ω) {v : Ω → 𝓛} (hv : Measurable v) (κ : Kernel 𝓛 Pt) [IsMarkovKernel κ]
    {cube : Ω → T'} (hcube : Measurable cube) {ctr : (𝓛 × Pt) × T' → Z} (hctrm : Measurable ctr)
    (hctr : ∀ᵐ ω ∂(ρ.restrict H), ∀ a, pz (ctr ((v ω, a), cube ω)) = T ω) :
    ((ρ.restrict H) ⊗ₘ κ.comap v hv).map (fun q => ctr ((v q.1, q.2), cube q.1)) ≤ Cd • νZ := by
  refine Measure.le_iff.2 fun s hs => ?_
  have hf : Measurable fun q : Ω × Pt => ctr ((v q.1, q.2), cube q.1) :=
    hctrm.comp (((hv.comp measurable_fst).prodMk measurable_snd).prodMk
      (hcube.comp measurable_fst))
  rw [Measure.map_apply hf hs]
  set N : Set Ω := {ω | ¬ ∀ a, pz (ctr ((v ω, a), cube ω)) = T ω}
  have hN : ρ.restrict H N = 0 := ae_iff.1 hctr
  have hsub : (fun q : Ω × Pt => ctr ((v q.1, q.2), cube q.1)) ⁻¹' s ⊆
      Prod.fst ⁻¹' (T ⁻¹' (pz '' s) ∪ N) := by
    intro q hq
    by_cases h : q.1 ∈ N
    · exact Or.inr h
    · have h1 : ∀ a, pz (ctr ((v q.1, a), cube q.1)) = T q.1 := not_not.1 h
      exact Or.inl ⟨_, hq, h1 q.2⟩
  have hps : MeasurableSet (pz '' s) := hpz.measurableSet_image' hs
  calc _ ≤ ((ρ.restrict H) ⊗ₘ κ.comap v hv) (Prod.fst ⁻¹' (T ⁻¹' (pz '' s) ∪ N)) :=
        measure_mono hsub
    _ ≤ ρ.restrict H (T ⁻¹' (pz '' s) ∪ N) := Sat7Rel.compProd_fst_le _ _ _
    _ ≤ ρ.restrict H (T ⁻¹' (pz '' s)) + ρ.restrict H N := measure_union_le _ _
    _ ≤ ρ (T ⁻¹' (pz '' s)) := by rw [hN, add_zero]; exact Measure.restrict_apply_le _ _
    _ ≤ (Cd • ρ₀) (T ⁻¹' (pz '' s)) := hρ _
    _ = Cd * νZ s := by
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← Measure.map_apply hT hps, ← hν,
          Measure.map_apply hpz.measurable hps, preimage_image_eq _ hpz.injective]
    _ = (Cd • νZ) s := by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

end Center

end Sat9Rel
end RationalBilliards
