/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.IncrementMeasurable

/-!
# The row frames of Section 9 at `k = 2n`

An orthonormal frame of the relative stabilizer `S = D ∩ K` (`exists_frame_of_finrank`), the lower
bound of `Ω(x_i, y')` in the common patch (tex 3815–3816), and the lower bounds of the frames that
the packing step uses: `RowLow` at `k = 2n` (tex 3795–3822), `PlaneLow` at `k < 2n` (tex
3778–3800).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat11Row

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StageIncV3 StageTestsV4 StageGoodBlocks StageDiscV7 DiscreteAssembly StratumDisc RelPrefix58

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- the bound `C_x` of the pairing with a row of size at most `R` -/
noncomputable def CxR (R : ℝ) : ℝ := max R 0 * entrySum (omK G hd)

/-- the distance `d₀` of the rows to `S` that follows from the pairing -/
noncomputable def d0R (R κ₀ : ℝ) : ℝ := min 1 κ₀ / (CxR G hd R + 1)

/-- **Data for the row frames at `k = 2n`** (tex 3795–3822), at the candidates `Good` of one
ergodic label and their partners `Sc` in the matching cell -/
structure RowLow (h : ℕ) (γ : ℝ) (Rb : ℝ) (Good : ℕ → ℕ → unitAreaLocus A → Prop)
    (Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)) where
  /-- (D) a frame of the relative stabilizer `S(η)` of the label, `dim S = s`, `m = s + 1`
  (tex 3798–3800) -/
  Sf : Matrix (Fin G.V.dV) (Fin (K.m - 1)) ℝ
  κ₀ : ℝ
  /-- (D) the frame is orthonormal -/
  hSf : Sf.transpose * Sf = 1
  /-- (D) `S ⊂ K` -/
  hSfK : ∀ c, G.V.absP (Sf *ᵥ c) = 0
  /-- (D) `D ∩ K = S` ("`D = span(x, y, S)` has radical `S`", tex 3484) -/
  hSD : ∀ N j ω, Good N j ω → ∀ c, G.V.absP (labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) = 0 →
    ∃ c', labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c = Sf *ᵥ c'
  /-- (D) -/
  hκ₀ : 0 < κ₀
  /-- (G) "the coefficient of `y_i` in an approximation of `y'` by `ℝy_i + S` is bounded away from
  zero, by pairing with `x_i` in the common patch" (tex 3814–3816) -/
  hκ : ∀ N j ω a, Good N j ω → a ∈ Sc N j ω →
    κ₀ ≤ G.V.Ωf (labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone G P j ω) (labRow G P a)
  /-- (C) `h` large (tex 3816–3822) -/
  hrowC : 4 * Real.exp (-(6 * h)) / κ₀ ≤ K.C₀ * K.ρb * Real.exp (-(4 * h))
  /-- (C) `h` large -/
  hg : 2 * (max 1 (K.C * Real.exp h)) ^ 2 * (Real.exp (-(6 * h)) / d0R G hd Rb κ₀) ≤ 1
  /-- (C) `h` large -/
  hJ : Rb / d0R G hd Rb κ₀ ≤ K.KJ * Real.exp (γ * h)

/-- the pairing `Ω(x, ·)` in the coordinates `Fin K.d` -/
noncomputable def phiR (x : Fin G.V.dV → ℝ) : (Fin K.d → ℝ) →ₗ[ℝ] ℝ where
  toFun u := rowCast G hd x ⬝ᵥ omK G hd *ᵥ u
  map_add' u v := by rw [mulVec_add, dotProduct_add]
  map_smul' t u := by rw [mulVec_smul, dotProduct_smul]; rfl

lemma phiR_rowCast (x u : Fin G.V.dV → ℝ) : phiR G hd x (rowCast G hd u) = G.V.Ωf x u :=
  omK_apply G hd x u

lemma entrySum_nonneg' {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ entrySum M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_phiR_le {x : Fin G.V.dV → ℝ} {R : ℝ} (hx : eucl x ≤ R) (u : Fin K.d → ℝ) :
    |phiR G hd x u| ≤ CxR G hd R * eucl u := by
  have h1 := Sat10Len.dot_le_eucl₀ (rowCast G hd x) (omK G hd *ᵥ u)
  rw [eucl_rowCast7] at h1
  have h2 := eucl_mulVec_le (omK G hd) u
  have h0 := entrySum_nonneg' (omK G hd)
  calc _ ≤ eucl x * eucl (omK G hd *ᵥ u) := h1
    _ ≤ max R 0 * (entrySum (omK G hd) * eucl u) :=
        mul_le_mul (hx.trans (le_max_left _ _)) h2 (eucl_nonneg _) (le_max_right _ _)
    _ = _ := by rw [CxR]; ring

/-- the frame of `S` in the coordinates `Fin K.d` -/
def SfK {s : ℕ} (Sf : Matrix (Fin G.V.dV) (Fin s) ℝ) : Matrix (Fin K.d) (Fin s) ℝ :=
  Sf.submatrix (finCongr hd) id

lemma SfK_mulVec {s : ℕ} (Sf : Matrix (Fin G.V.dV) (Fin s) ℝ) (c : Fin s → ℝ) :
    SfK G hd Sf *ᵥ c = rowCast G hd (Sf *ᵥ c) := submatrix_id_mulVec7 G hd _ c

lemma SfK_orth {s : ℕ} {Sf : Matrix (Fin G.V.dV) (Fin s) ℝ} (h : Sf.transpose * Sf = 1) :
    (SfK G hd Sf).transpose * SfK G hd Sf = 1 := by
  rw [← h]
  ext i j
  simp only [SfK, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
  exact Equiv.sum_comp (finCongr hd) fun r => Sf r i * Sf r j

/-- a pairing that kills `S` and is bounded bounds the distance to `S` from below -/
lemma dist_of_pairing {s : ℕ} {φ : (Fin K.d → ℝ) →ₗ[ℝ] ℝ} {Sf : Matrix (Fin K.d) (Fin s) ℝ}
    {C c : ℝ} (hC : 0 ≤ C) (hS : ∀ c, φ (Sf *ᵥ c) = 0) (hb : ∀ u, |φ u| ≤ C * eucl u)
    {y : Fin K.d → ℝ} (hy : c ≤ φ y) :
    c / (C + 1) ≤ eucl (y - Sf *ᵥ (Sf.transpose *ᵥ y)) := by
  have h1 := (le_abs_self _).trans (hb (y - Sf *ᵥ (Sf.transpose *ᵥ y)))
  rw [map_sub, hS, sub_zero] at h1
  rw [div_le_iff₀ (by linarith)]
  nlinarith [eucl_nonneg (y - Sf *ᵥ (Sf.transpose *ᵥ y))]

/-- the block matrix is the transport of the flat coordinates -/
lemma blockMat_rowCast (h j : ℕ) (ω : unitAreaLocus A) (v : Fin G.V.dV → ℝ) :
    blockMat G hd h j ω *ᵥ rowCast G hd v = rowCast G hd (G.ρ (γint G j (j + h) ω) v) := by
  rw [blockMat, flatCast, flatOf_inv_mat_inv, rowCast_eq_comp, rowCast_eq_comp]
  have h1 := Matrix.submatrix_mulVec_equiv (flatHom G (γint G j (j + h) ω))
    (v ∘ (finCongr hd)) (finCongr hd) (finCongr hd)
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, flatHom_mulVec] at h1
  exact h1

/-- orthonormal frames of every size `≤ d` -/
lemma exists_orth_frame {d k : ℕ} (hk : k ≤ d) :
    ∃ Q : Matrix (Fin d) (Fin k) ℝ, Q.transpose * Q = 1 := by
  refine ⟨(1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (Fin.castLE hk), ?_⟩
  rw [transpose_submatrix, transpose_one,
    ← submatrix_mul (1 : Matrix (Fin d) (Fin d) ℝ) 1 _ id _ Function.bijective_id, Matrix.one_mul,
    submatrix_one _ (Fin.castLE_injective hk)]

section Frames

variable {G P} {hd}
variable {h : ℕ} {γ Rb : ℝ} {Good : ℕ → ℕ → unitAreaLocus A → Prop}
  {Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)} (F : RowLow G P hd h γ Rb Good Sc)

include F

omit F in
lemma CxR_nonneg (Rb : ℝ) : 0 ≤ CxR G hd Rb := mul_nonneg (le_max_right _ _) (entrySum_nonneg' _)

lemma RowLow.d0_pos : 0 < d0R G hd Rb F.κ₀ := by
  have h1 := (CxR_nonneg (G := G) (hd := hd) Rb)
  exact div_pos (lt_min one_pos F.hκ₀) (by linarith)

/-- `e^{-6h}/d₀ ≤ 1/2` and `2 C² e^{2h} e^{-6h}/d₀ ≤ 1` from one inequality -/
lemma RowLow.num : Real.exp (-(6 * h)) / d0R G hd Rb F.κ₀ ≤ 1 / 2 ∧
    2 * (K.C * Real.exp h) ^ 2 * (Real.exp (-(6 * h)) / d0R G hd Rb F.κ₀) ≤ 1 := by
  have hd0 := F.d0_pos
  have h1 : 0 ≤ Real.exp (-(6 * (h : ℝ))) / d0R G hd Rb F.κ₀ := by positivity
  have h2 := F.hg
  have h3 : (1 : ℝ) ≤ (max 1 (K.C * Real.exp h)) ^ 2 := one_le_pow₀ (le_max_left _ _)
  have h4 : (K.C * Real.exp h) ^ 2 ≤ (max 1 (K.C * Real.exp h)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg K.hC (Real.exp_pos _).le) (le_max_right _ _) 2
  constructor
  · nlinarith
  · calc _ ≤ 2 * (max 1 (K.C * Real.exp h)) ^ 2 *
          (Real.exp (-(6 * h)) / d0R G hd Rb F.κ₀) := by gcongr
      _ ≤ 1 := h2

/-- the pairing kills `S` -/
lemma RowLow.phi_S (x : Fin G.V.dV → ℝ) (c : Fin (K.m - 1) → ℝ) :
    phiR G hd x (SfK G hd F.Sf *ᵥ c) = 0 := by
  rw [SfK_mulVec, phiR_rowCast, VModel.Ωf_apply, F.hSfK, mulVec_zero, dotProduct_zero]

/-- `s + 1 ≤ dim V`: `S ⊂ K ≠ V` -/
lemma RowLow.m_le (hm : 1 ≤ K.m) (q : G.Mt) : K.m ≤ K.d := by
  have hinj : Function.Injective F.Sf.mulVecLin := fun c c' h => by
    have h1 := congrArg (fun v => F.Sf.transpose *ᵥ v) h
    simpa only [mulVecLin_apply, mulVec_mulVec, F.hSf, one_mulVec] using h1
  have h1 : LinearMap.range F.Sf.mulVecLin ≤ G.V.K := by
    rintro _ ⟨c, rfl⟩
    exact LinearMap.mem_ker.2 (F.hSfK c)
  have h2 : G.V.K < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    have h3 : (G.dev q).1 ∈ G.V.K := by rw [h]; trivial
    have h4 := G.dev_area q
    rw [(G.V.mem_K_iff _).1 h3] at h4
    exact zero_ne_one h4
  have h5 := Submodule.finrank_lt_finrank_of_lt h2
  have h6 := Submodule.finrank_mono h1
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun] at h6
  rw [finrank_top, Module.finrank_fin_fun] at h5
  omega

/-- the distances of the rows to `S`, from the pairing with the first row -/
lemma RowLow.d0_le {φ : (Fin K.d → ℝ) →ₗ[ℝ] ℝ} (hS : ∀ c, φ (SfK G hd F.Sf *ᵥ c) = 0)
    (hb : ∀ u, |φ u| ≤ CxR G hd Rb * eucl u) {y : Fin K.d → ℝ} (hy : min 1 F.κ₀ ≤ φ y) :
    d0R G hd Rb F.κ₀ ≤
      eucl (y - SfK G hd F.Sf *ᵥ ((SfK G hd F.Sf).transpose *ᵥ y)) :=
  dist_of_pairing (CxR_nonneg (G := G) (hd := hd) Rb) hS hb hy

/-- `C_x e^{-6h} ≤ κ₀/2` -/
lemma RowLow.num' : CxR G hd Rb * Real.exp (-(6 * h)) ≤ F.κ₀ / 2 := by
  have h1 := F.num.1
  have h2 := (CxR_nonneg (G := G) (hd := hd) Rb)
  have h3 : 0 < min 1 F.κ₀ := lt_min one_pos F.hκ₀
  have h4 := (Real.exp_pos (-(6 * (h : ℝ)))).le
  rw [d0R, div_div_eq_mul_div, div_le_iff₀ h3] at h1
  have h5 := min_le_right 1 F.κ₀
  nlinarith

/-- **The row frames of a skeleton with the rows and the transport of the stage**.  The hypotheses
are identities of the skeleton (`hy'`, `hA`; `rfl` for `skel24`) and properties of its retained
sources (`hc`: a hit on a complete component; `hg`: a single-branch source; `hrow`: the row of the
plaque is the actual row) -/
theorem RowLow.exists_frames (hmd : K.m ≤ K.d)
    (yS : ℕ → ℕ → unitAreaLocus A → Fin K.d → ℝ)
    (AS : ℕ → ℕ → unitAreaLocus A → Matrix (Fin K.d) (Fin K.d) ℝ)
    (hy' : ∀ N j ω, Good N j ω → yS N j ω = rowCast G hd (rows G j ω).2)
    (hA : ∀ N j ω, AS N j ω = blockMat G hd h j ω)
    (hc : ∀ N j ω, Good N j ω → P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC)
    (hgs : ∀ N j ω, Good N j ω → ω ∈ goodAt G j)
    (hgd : ∀ N j ω, Good N j ω → ω ∈ G.good)
    (hx : ∀ N j ω, Good N j ω → eucl (rows G j ω).1 ≤ Rb)
    (hy : ∀ N j ω, Good N j ω → eucl (rows G (j + h) ω).2 ≤ Rb) :
    ∃ (Q₀ : Matrix (Fin K.d) (Fin K.m) ℝ) (φ : ℕ → ℕ → unitAreaLocus A → (Fin K.d → ℝ) →ₗ[ℝ] ℝ),
      Q₀.transpose * Q₀ = 1 ∧
      (∀ N j ω, Good N j ω → φ N j ω (yS N j ω) = 1) ∧
      (∀ N j ω c, φ N j ω (SfK G hd F.Sf *ᵥ c) = 0) ∧
      (∀ N j ω, Good N j ω → ∀ u, |φ N j ω u| ≤ CxR G hd Rb * eucl u) ∧
      (∀ N j ω a, Good N j ω → a ∈ Sc N j ω → F.κ₀ ≤ φ N j ω (rowCast G hd (labRow G P a))) ∧
      (∀ N j ω, AS N j ω * SfK G hd F.Sf = SfK G hd F.Sf) ∧
      ∀ N j ω, Good N j ω → eucl (AS N j ω *ᵥ yS N j ω) ≤ Rb * Real.exp (-(h : ℝ)) := by
  obtain ⟨Q₀, hQ⟩ := exists_orth_frame hmd
  refine ⟨Q₀, fun _ j ω => phiR G hd (labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ
    srcCone G P j ω), hQ, fun N j ω hG => ?_, fun N j ω c => F.phi_S _ c,
    fun N j ω hG u => abs_phiR_le G hd
      (by rw [(stratum_rows G P (hgs N j ω hG) (hc N j ω hG)).1]; exact hx N j ω hG) u, fun N j ω a
          hG ha => ?_,
    fun N j ω => ?_, fun N j ω hG => ?_⟩
  · rw [hy' N j ω hG, ← (stratum_rows G P (hgs N j ω hG) (hc N j ω hG)).2, phiR_rowCast, srcCone,
      labFrame_cons G P (hc N j ω hG), ← labRow_eq G P (hc N j ω hG) (PlaqueAtlasT.earlyPt P j ω).2]
    exact G.dev_area _
  · rw [phiR_rowCast]; exact F.hκ N j ω a hG ha
  · refine Matrix.mulVec_injective (funext fun c => ?_)
    rw [hA, ← mulVec_mulVec, SfK_mulVec, blockMat_rowCast, G.ρ_K _ _ (LinearMap.mem_ker.2 (F.hSfK c))]
  · rw [hA, hy' N j ω hG, blockMat_rowCast]
    have h1 := (rows_transport G j (j + h) (hgd N j ω hG)).1
    have h2 : G.ρ (γint G j (j + h) ω) (rows G j ω).2 =
        Real.exp (-(h : ℝ)) • (rows G (j + h) ω).2 := by
      rw [h1, smul_smul, ← Real.exp_add]
      simp
    rw [h2, eucl_rowCast7, MixedCase.eucl_smul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hy N j ω hG) (Real.exp_pos _).le

end Frames

/-! ## The plane frames at `k < 2n` -/

section Planes

/-- **An orthonormal frame of a subspace of dimension `k`** -/
lemma exists_frame_of_finrank {d k : ℕ} {U : Submodule ℝ (Fin d → ℝ)}
    (hU : Module.finrank ℝ U = k) : ∃ E : Matrix (Fin d) (Fin k) ℝ, E.transpose * E = 1 ∧
      LinearMap.range E.mulVecLin = U := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let U' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := U.map e.symm.toLinearMap
  have hU' : Module.finrank ℝ U' = k := by rw [LinearEquiv.finrank_map_eq]; exact hU
  let b := (stdOrthonormalBasis ℝ U').reindex (finCongr hU')
  let E : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun i j => e (b j : EuclideanSpace ℝ (Fin d)) i
  have hE : E.transpose * E = 1 := by
    ext i j
    have h1 := orthonormal_iff_ite.1 b.orthonormal j i
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [star_trivial, dotProduct] at h1
    simp only [Matrix.transpose_apply, E, Matrix.of_apply]
    rw [if_congr (eq_comm (a := i) (b := j)) rfl rfl, ← h1]
    rfl
  have hle : LinearMap.range E.mulVecLin ≤ U := by
    rintro _ ⟨c, rfl⟩
    have h2 : E.mulVecLin c = ∑ j, c j • e (b j : EuclideanSpace ℝ (Fin d)) := by
      ext i
      simp [Matrix.mulVec, dotProduct, E, mul_comm]
    rw [h2]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    obtain ⟨u, hu, hue⟩ := (b j).2
    rw [← hue]
    simpa using hu
  refine ⟨E, hE, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
  have hinj : Function.Injective E.mulVecLin := fun c c' h => by
    have h1 := congrArg (fun v => E.transpose *ᵥ v) h
    simpa only [mulVecLin_apply, mulVec_mulVec, hE, one_mulVec] using h1
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun, hU]

/-- **Data for the plane frames at `k < 2n`** (tex 3778–3800: "All `D_i` are within the mesh of the
cell"), at the candidates `Good`; `msg` the message of a candidate.  The frames of `D_i` are
constructed (`RowLow`'s companion) -/
structure PlaneLow (h : ℕ) (Good : ℕ → ℕ → unitAreaLocus A → Prop) {Mg : Type}
    (msg : ℕ → ℕ → unitAreaLocus A → Mg) where
  cl : ℝ
  Rb : ℝ
  /-- (C) -/
  hcl0 : 0 ≤ cl
  /-- (D) `y ∈ W ⊂ D` (eq:WDP, tex 2465) -/
  hyD : ∀ N j ω, Good N j ω → ∃ c, labRow G P (PlaqueAtlasT.earlyPt P j ω).1 =
    labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c
  /-- (G) the second rows of the retained sources are bounded (compact restriction) -/
  hy : ∀ N j ω, Good N j ω → eucl (labRow G P (PlaqueAtlasT.earlyPt P j ω).1) ≤ Rb
  /-- (G) candidates with one message have their planes in one cell, whose side is small at late
  visits -/
  hgap : ∀ N j ω ω', Good N j ω → Good N j ω' → msg N j ω = msg N j ω' →
    ∀ v ∈ EplS G P hd N j ω, distTo (EplS G P hd N j ω') v ≤
      cl * K.ρb * Real.exp (-(4 * h)) * eucl v
  /-- (C) order of the constants -/
  hcl : cl * Rb < K.C₀
  /-- (C) `h` large -/
  hh : 2 * (max 1 K.C) ^ 2 * cl * K.ρb * Real.exp (-(2 * h)) ≤ 1

include P hd in
/-- `dim D = p + 1 ≤ dim V`, from one point on a complete component -/
lemma succ_le_dim {q : G.Mt} (hq : G.comp q ∈ G.completeC) : p + 1 ≤ K.d := by
  have h1 := finrank_planeOf G P hd (a := (0, (P.rd q).1))
    (by rw [(P.hrd_ev q hq).1]; exact hq)
  have h2 := Submodule.finrank_le (planeOf G P hd (0, (P.rd q).1))
  rwa [h1, Module.finrank_fin_fun] at h2

variable {G P hd}
variable {h : ℕ} {Good : ℕ → ℕ → unitAreaLocus A → Prop} {Mg : Type}
  {msg : ℕ → ℕ → unitAreaLocus A → Mg} (F : PlaneLow G P hd h Good msg)

include F

/-- the two smallness conditions of the packing step -/
lemma PlaneLow.num : F.cl * K.ρb * Real.exp (-(4 * h)) ≤ 1 / 2 ∧
    2 * K.C ^ 2 * F.cl * K.ρb * Real.exp (-(2 * h)) ≤ 1 := by
  have h0 : 0 ≤ F.cl * K.ρb := mul_nonneg F.hcl0 K.hρb.le
  have h1 : (1 : ℝ) ≤ (max 1 K.C) ^ 2 := one_le_pow₀ (le_max_left _ _)
  have h2 : K.C ^ 2 ≤ (max 1 K.C) ^ 2 := pow_le_pow_left₀ K.hC (le_max_right _ _) 2
  have h3 : Real.exp (-(4 * (h : ℝ))) ≤ Real.exp (-(2 * h)) := Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    linarith)
  have h4 : 0 ≤ F.cl * K.ρb * Real.exp (-(2 * (h : ℝ))) := mul_nonneg h0 (Real.exp_pos _).le
  have h5 : 2 * (max 1 K.C) ^ 2 * (F.cl * K.ρb * Real.exp (-(2 * (h : ℝ)))) ≤ 1 := by
    have := F.hh; linarith
  constructor
  · have h6 := mul_le_mul_of_nonneg_left h3 h0
    nlinarith
  · nlinarith

/-- **The frames of the planes `D_i`** -/
theorem PlaneLow.exists_frames (hm : K.m = p + 1)
    (hc : ∀ N j ω, Good N j ω → P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC) :
    ∃ Pf : ℕ → ℕ → unitAreaLocus A → Matrix (Fin K.d) (Fin K.m) ℝ, ∀ N j ω, Good N j ω →
      (Pf N j ω).transpose * Pf N j ω = 1 ∧
      LinearMap.range (Pf N j ω).mulVecLin = EplS G P hd N j ω ∧
      rowCast G hd (labRow G P (PlaqueAtlasT.earlyPt P j ω).1) ∈
        LinearMap.range (Pf N j ω).mulVecLin := by
  classical
  have h1 : ∀ N j ω, Good N j ω → ∃ E : Matrix (Fin K.d) (Fin K.m) ℝ, E.transpose * E = 1 ∧
      LinearMap.range E.mulVecLin = EplS G P hd N j ω := fun N j ω hG =>
    exists_frame_of_finrank ((finrank_planeOf G P hd (hc N j ω hG)).trans hm.symm)
  refine ⟨fun N j ω => if hG : Good N j ω then (h1 N j ω hG).choose else 0, fun N j ω hG => ?_⟩
  simp only [hG, ↓reduceDIte]
  obtain ⟨h2, h3⟩ := (h1 N j ω hG).choose_spec
  refine ⟨h2, h3, ?_⟩
  rw [h3]
  obtain ⟨c, hc'⟩ := F.hyD N j ω hG
  refine (mem_planeOf_iff G P hd _ _).2 ⟨c, ?_⟩
  rw [coneMatK_eq_labFrame G P hd (hc N j ω hG), ← hc']

/-- the second rows of the retained sources are bounded (from the bound of the rows of the
plaques) -/
lemma PlaneLow.eucl_row {N j : ℕ} {ω : unitAreaLocus A} (hG : Good N j ω)
    (hgs : ω ∈ goodAt G j) (hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC) :
    eucl (rowCast G hd (rows G j ω).2) ≤ F.Rb := by
  rw [← (stratum_rows G P hgs hc).2, eucl_rowCast7]
  exact F.hy N j ω hG

end Planes

end Sat11Row
end RationalBilliards
