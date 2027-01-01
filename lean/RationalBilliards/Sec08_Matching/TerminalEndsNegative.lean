/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.NegativeVisitDisplacement

/-!
# The two terminal ends of a pair at the negative stages

Paper, tex 2492–2499, 3063–3150, 3398–3436, at a stage with `S = K`, `Q = 0`, plane
`W = (ℝy + Ê_k)^⊥`, `k = r + 1`.

* `VisNeg`, `PY_pair_neg`: one visit; `P_Y v` and `v` have the same pairings with `F_Y`;
* `near_neg_visit`: the developed rows of the two marked terminal ends;
* `exists_near_neg`: the constants, at late visits off small mass.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat10Rel Sat14Com Sat15Com Sat10Geom
open Thm18.Cover Thm18.Cover.FlatBundle Thm18.GeomCoords

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Visit

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2}
  {D : I.CoordData (I.dwn (r + 1)) 0}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {pd : ℕ} {P : PlaqueAtlas I.G Wf pd}
  {a a' : ℕ × P.𝒜} {j : ℕ} {x : Fin pd → ℝ} {Y : unitAreaLocus A}

/-- **one visit of a negative stage** (tex 2492–2499, 3101–3104): the plane of the label is
`D = ℝx + (ℝy + Ê_k)^⊥` and `ℝy + Ê_k` moves with the visits.  All are conditions at the objects of
the paper, as in `Sat15Com.exists_partner_neg_B` -/
structure VisNeg (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)
    (k : ℕ) (P : PlaqueAtlas I.G Wf pd) (a : ℕ × P.𝒜) (x : Fin pd → ℝ) (j : ℕ)
    (Y : unitAreaLocus A) : Prop where
  cmpl : P.cmp a.2 ∈ I.G.completeC
  good : I.G.pr (P.plaqueEv (a.2, x)) ∈ I.G.good
  term : Y = SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))
  plane : LinearMap.range (labFrame I.G P a).mulVecLin =
    Submodule.span ℝ {(I.G.dev (P.plaqueEv (a.2, x))).1} ⊔
      I.omegaPerp (LinearMap.range (I.relPl FI Fl k (P.plaqueEv (a.2, x))).mulVecLin)
  move : LinearMap.range (I.relPl FI Fl k (P.plaqueEv (a.2, x))).mulVecLin =
    (LinearMap.range (I.relPl FI Fl k (I.G.sec Y)).mulVecLin).map
      (I.G.ρ (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))).toLinearMap

lemma VisNeg.goodY {k : ℕ} (V : VisNeg FI Fl k P a x j Y) : Y ∈ I.G.good := by
  rw [V.term]; exact (I.G.smul_mem_good_iff _ _).2 V.good

/-- **`P_Y v` and `v` have the same pairings with `F_Y`** (tex 3101–3104: `T D = π⁻¹F_Y^⊥`
modulo the tautological plane), and `P_Y v ∈ y_Y^⊥` -/
theorem PY_pair_neg {k : ℕ} (hk : k ≤ I.G.V.N - 2) (V : VisNeg FI Fl k P a x j Y)
    {N Q : Submodule ℝ (Fin I.G.V.dV → ℝ)} {PY h : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)}
    (C : CorrOps P a.2 a'.2 N Q (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x))) PY h)
    (v : Fin I.G.V.dV → ℝ) :
    I.G.V.Ωf (PY v) (I.G.dev (I.G.sec Y)).2 = 0 ∧ ∀ u,
      I.G.V.Ωf (PY v) (Sat10Rel.frS I.G Y (Fin.append (I.canonFrames FI Fl k Y *ᵥ u) 0)) =
        I.G.V.Ωf v (Sat10Rel.frS I.G Y (Fin.append (I.canonFrames FI Fl k Y *ᵥ u) 0)) := by
  have hY := V.goodY
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  have hzg : I.G.pr (I.G.sec Y) ∈ I.G.good := by rw [hprY]; exact hY
  constructor
  · have h4 := C.im v
    rw [show (I.G.dev (P.plaqueEv (a.2, 0))).2 = (I.G.dev (P.plaqueEv (a.2, x))).2 from
      snd_const V.cmpl 0 x, (rows_term V.good j).2, ← V.term, map_smul, smul_eq_mul] at h4
    exact (mul_eq_zero.1 h4).resolve_left (Real.exp_pos _).ne'
  · intro u
    set γ := Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)) with hγ
    have h1 : PY (PY v - v) = 0 := by rw [map_sub, C.proj, sub_self]
    have h2 := (C.ker _).1 h1
    rw [planeX_eq_labFrame P V.cmpl, V.plane] at h2
    obtain ⟨_, hs, w, hw, h3⟩ := Submodule.mem_sup.1 h2
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hs
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, ← pair_ptLift hk hY,
      ← I.G.ρ_symp γ, ← h3, map_add, LinearMap.add_apply]
    have h5 : I.G.V.Ωf w (I.G.ρ γ (I.ptLift FI Fl k (I.G.sec Y) *ᵥ u)) = 0 := by
      refine hw _ ?_
      rw [V.move]
      refine ⟨_, ?_, rfl⟩
      rw [StratumInputs.relPl, CD2.range_snocCol]
      exact Submodule.mem_sup_left ⟨u, rfl⟩
    have h6 : I.G.V.Ωf (I.G.dev (P.plaqueEv (a.2, x))).1
        (I.G.ρ γ (I.ptLift FI Fl k (I.G.sec Y) *ᵥ u)) = 0 := by
      have h7 : (I.G.dev (P.plaqueEv (a.2, x))).1 =
          I.G.ρ γ (I.G.ρ γ⁻¹ (I.G.dev (P.plaqueEv (a.2, x))).1) := (rho_cancel _ _).symm
      rw [h7, I.G.ρ_symp, (rows_term V.good j).1, ← V.term, pair_ptLift hk hY, ← frV_sec' hY,
        map_smul, LinearMap.smul_apply, (frV_perp hzg _).1, smul_zero]
    rw [h5, map_smul, LinearMap.smul_apply, h6, smul_zero, add_zero]

/-- the pairing of `T H v` with a vector of `F_Y` whose pull-back is short (tex 3113–3117) -/
lemma pair_size {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) (hYd : Y = SL2.aSL (j : ℝ) • I.G.pr p)
    {a₁ b₁ Cs c₁ τ : ℝ}
    (hb₁ : 0 < b₁) (hFp : FrBd I.G a₁ b₁ p) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ v, eucl (v - (I.G.V.Ωf v (I.G.dev p).2 • (I.G.dev p).1 +
      I.G.V.Ωf (I.G.dev p).1 v • (I.G.dev p).2)) ≤ Cs * eucl v)
    {Hm : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)} (hc₁ : 0 ≤ c₁)
    (hH : ∀ v, ‖Hm v‖ ≤ c₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) * ‖v‖)
    {β : Fin (I.G.V.N - 2) → ℝ}
    (hβ : bT I FI Fl hr1 j Y * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ β) ≤ τ * eucl β)
    (v : Fin I.G.V.dV → ℝ) :
    |Real.exp j * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ (Hm v))
      (Sat10Rel.frS I.G Y (Fin.append β 0))| ≤
        b₁⁻¹ * Cs * (((I.G.V.dV : ℝ) + 1) * c₁) * τ * ‖v‖ * eucl β := by
  have hEj : Real.exp j * Real.exp (-(j : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h9 := pair_term hp j hb₁ (fun u => (hFp u).1) hCs β (Hm v)
  rw [← hYd] at h9
  set E := eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ β) with hE
  have hE0 : 0 ≤ E := eucl_nonneg _
  have hbi : 0 ≤ b₁⁻¹ * Cs := mul_nonneg (inv_nonneg.2 hb₁.le) hCs0
  have hv : 0 ≤ ‖v‖ := norm_nonneg _
  have h1 : eucl (Hm v) ≤ ((I.G.V.dV : ℝ) + 1) *
      (c₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) * ‖v‖) :=
    (eucl_le_norm _).trans (mul_le_mul_of_nonneg_left (hH v) (by positivity))
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp j * (b₁⁻¹ * Cs * E * (((I.G.V.dV : ℝ) + 1) *
        (c₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) * ‖v‖))) :=
        mul_le_mul_of_nonneg_left (h9.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
          (Real.exp_pos _).le
    _ = b₁⁻¹ * Cs * (((I.G.V.dV : ℝ) + 1) * c₁) * ‖v‖ * (bT I FI Fl hr1 j Y * E) *
        (Real.exp j * Real.exp (-(j : ℝ))) := by ring
    _ ≤ b₁⁻¹ * Cs * (((I.G.V.dV : ℝ) + 1) * c₁) * ‖v‖ * (τ * eucl β) := by
        rw [hEj, mul_one]
        exact mul_le_mul_of_nonneg_left hβ (by positivity)
    _ = _ := by ring

/-- **the displacement of a negative stage is near the vector of `W⁺` with the scalar coordinate
read
at the source** (tex 3101–3104, 3143–3146, 3425–3436) -/
theorem coords_neg (hrn : r + 1 ≤ (I.G.V.N - 2) / 2) (V : VisNeg FI Fl (r + 1) P a x j Y)
    (R : RepN I FI Fl hr1 Y) (H : FrNeg FI Fl (r + 1) D (I.G.sec Y))
    {N Q : Submodule ℝ (Fin I.G.V.dV → ℝ)} {PY h : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)}
    (C : CorrOps P a.2 a'.2 N Q (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x))) PY h)
    {a₁ b₁ Cs c₁ θ Cθ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁)
    (hFp : FrBd I.G a₁ b₁ (P.plaqueEv (a.2, x))) (hFY : FrBd I.G a₁ b₁ (I.G.sec Y)) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ v, eucl (v - (I.G.V.Ωf v (I.G.dev (P.plaqueEv (a.2, x))).2 •
        (I.G.dev (P.plaqueEv (a.2, x))).1 + I.G.V.Ωf (I.G.dev (P.plaqueEv (a.2, x))).1 v •
          (I.G.dev (P.plaqueEv (a.2, x))).2)) ≤ Cs * eucl v)
    {Hm : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)} (hc₁ : 0 ≤ c₁) (hh : ∀ v, h v = Hm v)
    (hH : ∀ v, ‖Hm v‖ ≤ c₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) * ‖v‖)
    (hθ0 : 0 ≤ θ) (hθ : ∀ u, bT I FI Fl hr1 j Y * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
      (I.canonFrames FI Fl r Y *ᵥ u)) ≤ θ * eucl (I.canonFrames FI Fl r Y *ᵥ u))
    (hCθ0 : 0 ≤ Cθ)
    (hCθ : ∀ u, bT I FI Fl hr1 j Y * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
      (I.canonFrames FI Fl (r + 1) Y *ᵥ u)) ≤ Cθ * eucl (I.canonFrames FI Fl (r + 1) Y *ᵥ u))
    (v v₀ : Fin I.G.V.dV → ℝ) :
    I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y) ≠ 0 ∧ ∃ u, ∀ z : Fin 0 → ℝ,
      ‖Real.exp j • PY (I.G.ρ (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))⁻¹ (h (v + v₀))) -
        D.Z (I.G.sec Y) *ᵥ cz (Real.exp j * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
          (P.plaqueEv (a.2, x)))⁻¹ (Hm v)) (fN I FI Fl hr1 Y) /
            I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y)) z u‖ ≤
      a₁ * (2 * (b₁⁻¹ * Cs * (((I.G.V.dV : ℝ) + 1) * c₁) * θ * ‖v + v₀‖ +
        b₁⁻¹ * Cs * (((I.G.V.dV : ℝ) + 1) * c₁) * Cθ * ‖v₀‖)) := by
  have hY := V.goodY
  set γ := Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)) with hγ
  set f := fN I FI Fl hr1 Y with hf
  set B₀ := b₁⁻¹ * Cs * (((I.G.V.dV : ℝ) + 1) * c₁) with hB₀
  have hB₀0 : 0 ≤ B₀ := by have := hb₁.le; positivity
  have hpair := PY_pair_neg hr1 V C (I.G.ρ γ⁻¹ (h (v + v₀)))
  obtain ⟨uw, huw⟩ := R.memw
  have t2 : 0 ≤ B₀ * Cθ * ‖v₀‖ := by positivity
  have t1 : 0 ≤ B₀ * θ * ‖v + v₀‖ := by positivity
  have hA : ∀ u, |I.G.V.Ωf (Real.exp j • PY (I.G.ρ γ⁻¹ (h (v + v₀)))) (Sat10Rel.frS I.G Y
      (Fin.append (I.canonFrames FI Fl r Y *ᵥ u) 0))| ≤
        (B₀ * θ * ‖v + v₀‖ + B₀ * Cθ * ‖v₀‖) * eucl (I.canonFrames FI Fl r Y *ᵥ u) := fun u => by
    obtain ⟨u', hu'⟩ := R.memG u
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hu', hpair.2, hu', hh]
    refine (pair_size (hr1 := hr1) V.good V.term hb₁ hFp hCs0 hCs hc₁ hH (hθ u) _).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (eucl_nonneg _)
  have hB : |I.G.V.Ωf (Real.exp j • PY (I.G.ρ γ⁻¹ (h (v + v₀)))) f -
      Real.exp j * I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm v)) f| ≤ B₀ * θ * ‖v + v₀‖ + B₀ * Cθ * ‖v₀‖ := by
    have h3 : I.G.V.Ωf (Real.exp j • PY (I.G.ρ γ⁻¹ (h (v + v₀)))) f -
        Real.exp j * I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm v)) f =
          Real.exp j * I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm v₀)) f := by
      have h4 := hpair.2 uw
      rw [huw] at h4
      have h5 : I.G.V.Ωf (PY (I.G.ρ γ⁻¹ (h (v + v₀)))) f = I.G.V.Ωf (I.G.ρ γ⁻¹ (h (v + v₀))) f := h4
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, h5, hh, map_add, map_add, map_add,
        LinearMap.add_apply]
      ring
    rw [h3]
    have h6 := hCθ uw
    rw [huw] at h6
    have h7 := pair_size (hr1 := hr1) V.good V.term hb₁ hFp hCs0 hCs hc₁ hH h6 v₀
    rw [R.unit, mul_one] at h7
    exact h7.trans (by linarith)
  obtain ⟨hne, u, hu⟩ := near_line_neg hrn hY R H ha₁ hFY
    (by rw [map_smul, LinearMap.smul_apply, hpair.1, smul_zero]) (by positivity) hA hB
  exact ⟨hne, u, fun z => (Sat14Com.norm_le_eucl _).trans (hu z)⟩

end Visit

end Sat17Com
end RationalBilliards
