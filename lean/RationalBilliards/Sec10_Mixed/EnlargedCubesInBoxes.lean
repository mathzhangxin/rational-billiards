/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.EnlargedDisintegration

/-!
# The enlarged cubes in the box charts

For the plaques enlarged by the mixed line (tex 2936–2955, 4117–4126, 4279) in the marked boxes:
the first row is affine in the cube coordinate (`EnlIn.row_ev`), and the cube of an enlarged label
spans the enlarged plane `D̃ = span(D, v̂ + z₀)` (`EnlIn.span_cube`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas Dynamics Moduli Thm18 StratumCharts StratumDisc2
open PlaqueLabel StageIncV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-! ## Bounded section coordinates over the boxes -/

/-- vectors of an orthonormal family have sup norm at most one -/
lemma norm_le_one_of_orth {n q : ℕ} {F : Fin q → Fin n → ℝ}
    (horth : ∀ k l, F k ⬝ᵥ F l = if k = l then 1 else 0) (k : Fin q) : ‖F k‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have h2 := horth k k
  rw [ite_eq_left rfl] at h2
  have h3 : F k i * F k i ≤ F k ⬝ᵥ F k :=
    Finset.single_le_sum (f := fun j => F k j * F k j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  exact abs_le_one_iff_mul_self_le_one.2 (h3.trans h2.le)

/-! ## The cubes and the patch of a box -/

namespace EnlIn

variable {D : AtlasData I.G lab Wst p} (E : EnlIn D)

lemma norm_sh_le {n q : ℕ} {F : Fin q → Fin n → ℝ} (hF : ∀ k, ‖F k‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    {t : Fin q → ℝ} (ht : ∀ k, |t k| ≤ 1) : ‖sh F L t‖ ≤ L * q := by
  rw [sh, norm_smul, Real.norm_of_nonneg hL]
  refine mul_le_mul_of_nonneg_left ?_ hL
  calc ‖∑ k, t k • F k‖ ≤ ∑ k, ‖t k • F k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin q, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (ht k) (hF k) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = q := by simp

lemma norm_frPlus_le {n : ℕ} {f : Fin p → Fin n → ℝ}
    (horth : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0) (e : Fin n → ℝ) (k : Fin (p + 1)) :
    ‖frPlus f e k‖ ≤ 1 := by
  by_cases h : resid f e = 0
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [frPlus_last, h, smul_zero, norm_zero]; exact zero_le_one
    · rw [frPlus_castSucc]; exact norm_le_one_of_orth horth k
  · exact norm_le_one_of_orth (frPlus_orth horth h) k

/-- the junk label, of the incomplete component `b₀` -/
noncomputable def outE (D : AtlasData I.G lab Wst p) : ELab I p × (Fin (p + 1) → ℝ) :=
  ((cmpCode I.G D.hstd D.b₀, 0, 0, 0, 0), 0)

/-! ### The rows -/

/-- the origin of the cube of a label: the first row at its base point (tex 2939–2945) -/
noncomputable def X₀ (_E : EnlIn D) (v : ELab I p) : Fin I.G.V.dV → ℝ :=
  I.G.secX (cmpL (D := D) v) + I.G.secι (cmpL (D := D) v) v.2.1

/-- the directions of the cube of a label -/
noncomputable def Wr (v : ELab I p) (k : Fin (p + 1)) : Fin I.G.V.dV → ℝ :=
  E.L • I.G.secι (cmpL (D := D) v) (v.2.2.1 k)

/-- **the first row is affine in the cube coordinate** (tex 2939–2945, 4131–4132) -/
theorem row_ev {v : ELab I p} (hv : cmpL (D := D) v ∈ I.G.completeC) (z : Fin (p + 1) → ℝ) :
    (I.G.dev (E.ev (v, z))).1 = E.X₀ v + ∑ k, z k • E.Wr v k := by
  show (I.G.dev (I.G.Φ (cmpL (D := D) v) (v.2.1 + sh v.2.2.1 E.L z))).1 = _
  rw [(I.G.sec_spec hv).2.2.2]
  simp only [X₀, Wr, sh, map_add, map_smul, map_sum, Finset.smul_sum, add_assoc]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
  rw [smul_comm]

/-! ### The plane of the cube -/

section Plane

variable (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  {vec : ℕ × (atl D Wf).𝒜 → Fin I.G.V.dV → ℝ}

/-- **the cube of an enlarged label spans the enlarged plane** `D̃ = span(D, v̂ + z₀)` (tex
4111–4126; first half of the field `hspan`): the origin and the directions of the cube span the
range of the chart of the plaque enlarged by the vector `vec` -/
theorem span_cube (j : ℕ) {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC)
    (hP : lab (I.G.pr q) univ = 1) (hres : resid (D.frq q) (E.e q) ≠ 0)
    (hvec : vec (j, alC (D := D) (E.rd q).1) = I.G.secι (I.G.comp q) (E.e q)) :
    Submodule.span ℝ (insert (E.X₀ (E.rd q).1) (range (E.Wr (E.rd q).1))) =
      LinearMap.range (vecCone (atl D Wf) vec (j, alC (D := D) (E.rd q).1)) := by
  have hc : (atl D Wf).cmp (alC (D := D) (E.rd q).1) = I.G.comp q := E.cmp_alC Wf q
  have hcL : cmpL (D := D) (E.rd q).1 = I.G.comp q := cmpDec_cmpCode I.G D.hstd D.b₀ _
  have hF : (E.rd q).1.2.2.1 = frPlus (frL (E.rd q).1) (E.rd q).1.2.2.2.2 := by
    rw [E.frL_rd]; rfl
  have hw : (atl D Wf).w₀ (alC (D := D) (E.rd q).1) = w0f (D.frq q) D.L (E.rd q).1.2.1 := by
    rw [← E.frL_rd q]; rfl
  have hval : ∀ z : Fin (p + 1) → ℝ, E.X₀ (E.rd q).1 + ∑ k, z k • E.Wr (E.rd q).1 k ∈
      LinearMap.range (vecCone (atl D Wf) vec (j, alC (D := D) (E.rd q).1)) := by
    intro z
    refine ⟨cone1 (E.zcC ((E.rd q).1, z)), ?_⟩
    rw [vecCone_cone1 (atl D Wf) vec (j, alC (D := D) (E.rd q).1) (by rw [hc]; exact hq)
      (e := E.e q) (by rw [hc]; exact hvec), hc, ← E.row_ev (by rw [hcL]; exact hq)]
    have h1 := E.section_eq (E.rd q).1 hF z
    rw [E.frL_rd] at h1
    dsimp only
    rw [E.Lsec_alC Wf hP, hw]
    show (I.G.dev (I.G.Φ (I.G.comp q) _)).1 =
      (I.G.dev (I.G.Φ (cmpL (D := D) (E.rd q).1) ((E.rd q).1.2.1 + sh (E.rd q).1.2.2.1 E.L z))).1
    rw [hcL, h1]; rfl
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · have h0 : E.X₀ (E.rd q).1 ∈
        LinearMap.range (vecCone (atl D Wf) vec (j, alC (D := D) (E.rd q).1)) := by
      simpa using hval 0
    rintro _ (rfl | ⟨k, rfl⟩)
    · exact h0
    · have h1 := Submodule.sub_mem _ (hval (Pi.single k 1)) h0
      simpa [Pi.single_apply] using h1
  · set S := Submodule.span ℝ (insert (E.X₀ (E.rd q).1) (range (E.Wr (E.rd q).1))) with hS
    set M := S.comap (I.G.secι (I.G.comp q)) with hM
    have hWr : ∀ k, frPlus (D.frq q) (E.e q) k ∈ M := by
      intro k
      have h1 : E.Wr (E.rd q).1 k ∈ S := Submodule.subset_span (Or.inr ⟨k, rfl⟩)
      have h2 : E.Wr (E.rd q).1 k = E.L • I.G.secι (I.G.comp q) (frPlus (D.frq q) (E.e q) k) := by
        rw [Wr, hcL]; rfl
      rw [h2] at h1
      rw [← map_smul] at h1
      exact (Submodule.smul_mem_iff M E.hL.ne').1 h1
    have hf : ∀ k, D.frq q k ∈ M := fun k => by
      have := hWr k.castSucc; rwa [frPlus_castSucc] at this
    have he : E.e q ∈ M := by
      have h1 := hWr (Fin.last p)
      rw [frPlus_last] at h1
      have h2 := (Submodule.smul_mem_iff _ (inv_ne_zero (sqrt_resid_pos hres).ne')).1 h1
      have h3 : E.e q = resid (D.frq q) (E.e q) + ∑ k, (D.frq q k ⬝ᵥ E.e q) • D.frq q k := by
        rw [resid, sub_add_cancel]
      rw [h3]
      exact M.add_mem h2 (M.sum_mem fun k _ => M.smul_mem _ (hf k))
    have hsh : ∀ t : Fin p → ℝ, sh (D.frq q) D.L t ∈ M := fun t =>
      M.smul_mem _ (M.sum_mem fun k _ => M.smul_mem _ (hf k))
    have hX : I.G.secX (I.G.comp q) + I.G.secι (I.G.comp q)
        (w0f (D.frq q) D.L (E.rd q).1.2.1) ∈ S := by
      have h1 : E.X₀ (E.rd q).1 ∈ S := Submodule.subset_span (Or.inl rfl)
      have h2 : E.X₀ (E.rd q).1 = I.G.secX (I.G.comp q) +
          I.G.secι (I.G.comp q) (E.rd q).1.2.1 := by rw [X₀, hcL]
      have h3 := S.sub_mem h1 (hsh (zf (D.frq q) D.L (E.rd q).1.2.1))
      rw [h2, add_sub_assoc, ← map_sub] at h3
      exact h3
    rintro _ ⟨u, rfl⟩
    have hq' : (atl D Wf).cmp (alC (D := D) (E.rd q).1) ∈ I.G.completeC := by rw [hc]; exact hq
    obtain ⟨h4, h5⟩ := cmpData_eq hq'
    rw [vecCone_apply]
    dsimp only
    rw [h4, h5, hvec, hc, E.Lsec_alC Wf hP, hw]
    exact S.add_mem (S.add_mem (S.smul_mem _ hX) (hsh _)) (S.smul_mem _ he)

end Plane

end EnlIn

end Sat10Inc
end RationalBilliards
