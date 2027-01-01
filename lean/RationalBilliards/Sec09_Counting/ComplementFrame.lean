/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.AbsoluteGraphTest

/-!
# A frame of an orthogonal complement

`Sat6Abs.exists_compl_frame`: the orthogonal complement of the kernel of a matrix has an
orthonormal frame, depending only on the matrix and the dimension. Paper: tex 3067–3082, 3871–3883,
2835–2843, 3080–3082, 2465.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat6Abs

/-- **A frame of the orthogonal complement of the kernel of a matrix** -/
theorem exists_compl_frame {n q k₂ : ℕ} (M : Matrix (Fin n) (Fin q) ℝ)
    (hk : Module.finrank ℝ (LinearMap.ker M.mulVecLin) + k₂ = q) :
    ∃ L : Matrix (Fin q) (Fin k₂) ℝ, (∀ c, M *ᵥ (c - L *ᵥ (L.transpose *ᵥ c)) = 0) ∧
      (∀ c₂, L.transpose *ᵥ (L *ᵥ c₂) = c₂) ∧
      ∀ c₂ z, M *ᵥ z = 0 → (L *ᵥ c₂) ⬝ᵥ z = 0 := by
  let e : EuclideanSpace ℝ (Fin q) ≃ₗ[ℝ] (Fin q → ℝ) := WithLp.linearEquiv 2 ℝ (Fin q → ℝ)
  set Nk : Submodule ℝ (EuclideanSpace ℝ (Fin q)) :=
    LinearMap.ker (M.mulVecLin ∘ₗ e.toLinearMap) with hN
  have hmem : ∀ v : EuclideanSpace ℝ (Fin q), v ∈ Nk ↔ M *ᵥ v.ofLp = 0 := fun v => Iff.rfl
  have hdim : Module.finrank ℝ Nk = Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
    have : Nk = (LinearMap.ker M.mulVecLin).comap e.toLinearMap := rfl
    have h2 : Nk.map e.toLinearMap = LinearMap.ker M.mulVecLin := by
      rw [this]
      exact Submodule.map_comap_eq_of_surjective e.surjective _
    rw [← h2]
    exact (LinearEquiv.finrank_map_eq e Nk).symm
  have hdim2 : Module.finrank ℝ Nkᗮ = k₂ :=
    Submodule.finrank_add_finrank_orthogonal' (by rw [hdim, hk, finrank_euclideanSpace_fin])
  let b : OrthonormalBasis (Fin k₂) ℝ Nkᗮ :=
    (stdOrthonormalBasis ℝ Nkᗮ).reindex (finCongr hdim2)
  set L : Matrix (Fin q) (Fin k₂) ℝ := fun i j => (b j : EuclideanSpace ℝ (Fin q)).ofLp i with hL
  have hLv : ∀ c₂ : Fin k₂ → ℝ, WithLp.toLp 2 (L *ᵥ c₂) =
      ((∑ j, c₂ j • b j : Nkᗮ) : EuclideanSpace ℝ (Fin q)) := fun c₂ => by
    ext i
    simp [hL, Matrix.mulVec, dotProduct, mul_comm]
  have hLt : ∀ (c : Fin q → ℝ) j, (L.transpose *ᵥ c) j =
      inner ℝ (b j : EuclideanSpace ℝ (Fin q)) (WithLp.toLp 2 c) := fun c j => by
    simp only [Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  refine ⟨L, fun c => ?_, fun c₂ => ?_, fun c₂ z hz => ?_⟩
  · have h1 : WithLp.toLp 2 (L *ᵥ (L.transpose *ᵥ c)) =
        ((Nkᗮ).orthogonalProjectionOnto (WithLp.toLp 2 c) : EuclideanSpace ℝ (Fin q)) := by
      rw [hLv, b.orthogonalProjectionOnto_apply_eq_sum]
      simp only [hLt]
    have h2 : WithLp.toLp 2 c - WithLp.toLp 2 (L *ᵥ (L.transpose *ᵥ c)) ∈ Nkᗮᗮ := by
      rw [h1]
      exact (Nkᗮ).sub_starProjection_mem_orthogonal _
    rw [Submodule.orthogonal_orthogonal] at h2
    exact (hmem _).1 h2
  · funext j
    rw [hLt, hLv, ← Submodule.coe_inner, inner_sum]
    simp [inner_smul_right, OrthonormalBasis.inner_eq_ite]
  · have h1 : WithLp.toLp 2 (L *ᵥ c₂) ∈ Nkᗮ := by rw [hLv]; exact Submodule.coe_mem _
    have h2 := (Submodule.mem_orthogonal _ _).1 h1 (WithLp.toLp 2 z) ((hmem _).2 hz)
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using h2

section Stage

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StratumDisc StratumDisc2 StageTestsV4
  StageDiscV7 NearTwoMesh Disc38AbsTest DiscreteAssembly StageIncV3 Sat10Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV)

open Classical in
/-- the complement frame of a plaque label (an arbitrary matrix where the kernel has another
dimension) -/
noncomputable def cplL (k₂ : ℕ) (a : ℕ × P.𝒜) : Matrix (Fin (p + 1)) (Fin k₂) ℝ :=
  if hk : Module.finrank ℝ (LinearMap.ker (absProj G * labFrame G P a).mulVecLin) + k₂ = p + 1
  then (exists_compl_frame (absProj G * labFrame G P a) hk).choose else 0

lemma cplL_spec {k₂ : ℕ} {a : ℕ × P.𝒜}
    (hk : Module.finrank ℝ (LinearMap.ker (absProj G * labFrame G P a).mulVecLin) + k₂ = p + 1) :
    (∀ c, (absProj G * labFrame G P a) *ᵥ
        (c - cplL G P k₂ a *ᵥ ((cplL G P k₂ a).transpose *ᵥ c)) = 0) ∧
      (∀ c₂, (cplL G P k₂ a).transpose *ᵥ (cplL G P k₂ a *ᵥ c₂) = c₂) ∧
      ∀ c₂ z, (absProj G * labFrame G P a) *ᵥ z = 0 → (cplL G P k₂ a *ᵥ c₂) ⬝ᵥ z = 0 := by
  classical
  have e : cplL G P k₂ a = (exists_compl_frame (absProj G * labFrame G P a) hk).choose := by
    rw [cplL]; exact dite_eq_left hk
  rw [e]
  exact (exists_compl_frame (absProj G * labFrame G P a) hk).choose_spec

/-- the absolute projector kills exactly the kernel `K` -/
lemma mem_K_of_absProj {v : Fin G.V.dV → ℝ} (h : absProj G *ᵥ v = 0) : v ∈ G.V.K := by
  have h1 := absP_absProj_mulVec G v
  rw [h, map_zero] at h1
  exact LinearMap.mem_ker.2 h1.symm

/-- **The data of the absolute plane from the stage** (hypotheses in the module docstring) -/
noncomputable def AbsData.ofStage (W : ℕ → unitAreaLocus A → ℝ)
    (Ret : ℕ → ℕ → Set (unitAreaLocus A)) (h : ℕ)
    (Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜))
    (hcmp : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) →
      P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC)
    (k₂ : ℕ) (hrk : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) →
      Module.finrank ℝ (LinearMap.ker (absProj G *
        labFrame G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin) + k₂ = p + 1)
    (κ₂ : ℝ) (hκ₂ : 0 ≤ κ₂)
    (hlow : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) → ∀ c : Fin (p + 1) → ℝ,
      (∀ z, (absProj G * labFrame G P (PlaqueAtlasT.earlyPt P j ω).1) *ᵥ z = 0 → c ⬝ᵥ z = 0) →
      eucl (labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) ≤
        κ₂ * eucl ((absProj G * labFrame G P (PlaqueAtlasT.earlyPt P j ω).1) *ᵥ c))
    (htr : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) → ∀ a ∈ Sc N j ω,
      IsUnit (annL G.V (labFrame G P (PlaqueAtlasT.earlyPt P j ω).1) (labFrame G P a)).det)
    (hSD : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) → ∀ a ∈ Sc N j ω, ∀ z,
      (absProj G * labFrame G P (PlaqueAtlasT.earlyPt P j ω).1) *ᵥ z = 0 →
        ∃ z', labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ z = labFrame G P a *ᵥ z') :
    AbsData G P hd W Ret h Sc where
  k₂ := k₂
  L := cplL G P k₂
  Lr := fun a => (cplL G P k₂ a).transpose
  κ₂ := κ₂
  hκ₂ := hκ₂
  hκ := fun N j ω h1 h2 c₂ => by
    have := hlow N j ω h1 h2 (cplL G P k₂ (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c₂)
      ((cplL_spec G P (hrk N j ω h1 h2)).2.2 c₂)
    rwa [Matrix.mulVec_mulVec c₂ (absProj G * _)] at this
  hLF := fun N j ω h1 h2 c => mem_K_of_absProj G (by
    rw [Matrix.mulVec_mulVec]
    exact (cplL_spec G P (hrk N j ω h1 h2)).1 c)
  hPg := fun N j ω h1 h2 a ha =>
    pplAbs_graph G P hd (cplL G P k₂) _ (hcmp N j ω h1 h2)
      (planeOf_graphN G P hd (hcmp N j ω h1 h2) (htr N j ω h1 h2 a ha))
      (fun c => mem_K_of_absProj G (by
        rw [Matrix.mulVec_mulVec]
        exact (cplL_spec G P (hrk N j ω h1 h2)).1 c))
      (fun c => by
        obtain ⟨z', hz'⟩ := hSD N j ω h1 h2 a ha _ ((cplL_spec G P (hrk N j ω h1 h2)).1 c)
        rw [← Matrix.mulVec_mulVec, gIncL, gIncN_kill G.V (htr N j ω h1 h2 a ha) hz',
          Matrix.mulVec_zero])
  hFi := fun N j ω h1 h2 => by
    have hsp := cplL_spec G P (hrk N j ω h1 h2)
    refine isUnit_iff_ne_zero.2 (ne_of_gt ((gramDet_pos_iff _).2 fun v w hvw => ?_))
    have h3 : (absProj G * labFrame G P (PlaqueAtlasT.earlyPt P j ω).1) *ᵥ
        (cplL G P k₂ (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ (v - w)) = 0 := by
      have h4 : frAbs G P hd (cplL G P k₂) (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ (v - w) = 0 := by
        rw [Matrix.mulVec_sub]
        exact sub_eq_zero.2 hvw
      rw [frAbs_mulVec, rowCast_eq_comp] at h4
      rw [Matrix.mulVec_mulVec]
      funext i
      have := congrFun h4 ((finCongr hd).symm i)
      simpa using this
    have h5 := hsp.2.2 (v - w) _ h3
    have h6 : cplL G P k₂ (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ (v - w) = 0 :=
      dotProduct_self_eq_zero.1 h5
    have h7 := hsp.2.1 (v - w)
    rw [h6, Matrix.mulVec_zero] at h7
    exact sub_eq_zero.1 h7.symm

end Stage

end Sat6Abs
end RationalBilliards
