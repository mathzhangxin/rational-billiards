/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PartnerBorelFunction

/-!
# The two forms of the projection `P_Y` of the mixed case are one

Paper, tex 4189–4197.  `PairGeo.PY` (the tests of Section 10) is the projection with kernel
`T D̃` and image `Q ⊕ ((Q + T D̃ ∩ Y₂^⊥)^⊥ ∩ Y₂^⊥)`; `Sat15Com.PYB` (the explicit corrected partner,
Lemma 8.5) is the matrix of the least squares form.  With one plane `D̃` and one complement `Q` they
are the same operator.

* `PY_toEn_eq`: the identity, for a label `b` of any plaque atlas with the plane `D̃`.
-/

open Set Matrix
open scoped MatrixGroups RealInnerProductSpace

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 Sat14Com Sat10Len Sat10Mix Thm18.Cover
open Sat13Rel Sat15Com Sat9Mix StageMixRelV9 MixedForecast StratumMixed StageMixedV6 StageGraphObjs
open StageMixedV7 StageMixedV8 StageDiscV7 StageTestsV4 GeomAtlas StageChartsV2 StratumCharts
open Sat11Com
open StageCodingV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : MeasureTheory.Measure (unitAreaLocus A)}

/-- the inner product in the Euclidean model -/
lemma inner_toEn' {G : Cover (g := g) (κ := κ) μ} {K : DiscreteAssembly.DiscreteConstants}
    (hd : K.d = G.V.dV) (u v : Fin G.V.dV → ℝ) : ⟪toEn G hd u, toEn G hd v⟫ = u ⬝ᵥ v := by
  rw [toEn_apply, toEn_apply, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, star_trivial, dotProduct_comm]
  exact Equiv.sum_comp (finCongr hd) fun i => u i * v i

/-- **`PairGeo.PY` is `PYB`** (tex 4189–4197): `b` a label of an atlas with first rows in the plane
`D̃`, `Q` the complement of `S = D̃ ∩ K` in `K`, `γ` the matrix of the visit -/
theorem PY_toEn_eq {G : Cover (g := g) (κ := κ) μ} {r : ℕ}
    {K : DiscreteAssembly.DiscreteConstants} (hd : K.d = G.V.dV)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p}
    {b : ℕ × P.𝒜} (hb : P.cmp b.2 ∈ G.completeC) (Pg : PairGeo K.d r)
    (hΩ : Pg.Ω = omCLM (omK G hd))
    (hDp : Pg.Dp = (LinearMap.range (labFrame G P b).mulVecLin).map (toEn G hd).toLinearMap)
    (hy : Pg.y = toEn G hd (labRow G P b))
    (hQ : ∀ q, q ∈ Pg.Qf ↔ ∃ w ∈ relQ G.V (labFrame G P b), q = toEn G hd w) (γ : G.Γ)
    {T : En K.d ≃L[ℝ] En K.d} (hT : ∀ v, T (toEn G hd v) = toEn G hd (G.ρ γ⁻¹ v))
    (v : Fin G.V.dV → ℝ) :
    Pg.PY T (toEn G hd v) =
      toEn G hd (PYB G.V (flatHom G γ⁻¹) (labFrame G P b) (labRow G P b) *ᵥ v) := by
  have H := pyOK_lab (P := P) hb γ
  set F := labFrame G P b with hF
  set y := labRow G P b with hyd
  set B := relFr G.V F with hB
  set M := flatHom G γ⁻¹ * tailM G.V F with hM
  set x₁ := flatHom G γ⁻¹ *ᵥ F.col 0 with hx₁
  set φ := omR G.V (flatHom G γ⁻¹ *ᵥ y) with hφ
  set u := PYB G.V (flatHom G γ⁻¹) F y *ᵥ v with hu
  have hu' : u = pyM B M x₁ φ *ᵥ v := rfl
  set w := T Pg.y with hw
  set TD := Pg.Dp.map (T : En K.d →ₗ[ℝ] En K.d) with hTD
  -- the pairing with `T y`
  have hpair : ∀ z, Pg.Ω (toEn G hd z) w = φ ⬝ᵥ z := fun z => by
    rw [hw, hy, hT, hΩ, form_toEn, hφ, omR_dot, flatHom_mulVec]
  -- the vectors of `T D̃`
  have hmem : ∀ t c, toEn G hd (t • x₁ + M *ᵥ c) ∈ TD := fun t c => by
    refine ⟨toEn G hd (F *ᵥ Fin.cons t c), ?_, ?_⟩
    · rw [hDp]; exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · show T (toEn G hd _) = _
      rw [hT, frame_split, map_add, map_smul, hx₁, hM, ← mulVec_mulVec, flatHom_mulVec,
        flatHom_mulVec]
      simp
  have hmem' : ∀ z ∈ TD, ∃ (t : ℝ) (c : Fin p → ℝ), z = toEn G hd (t • x₁ + M *ᵥ c) := by
    rintro _ ⟨e, he, rfl⟩
    rw [hDp] at he
    obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := he
    refine ⟨c 0, fun i => c i.succ, ?_⟩
    show T (toEn G hd (F *ᵥ c)) = _
    rw [hT, frame_split, map_add, map_smul, hx₁, hM, ← mulVec_mulVec, flatHom_mulVec,
      flatHom_mulVec]
  have hφv : ∀ t c, φ ⬝ᵥ (t • x₁ + M *ᵥ c) = t := fun t c => by
    rw [dotProduct_add, dotProduct_smul, H.one, H.hM, smul_eq_mul]; ring
  have hQw : ∀ q ∈ Pg.Qf, Pg.Ω q w = 0 := fun q hq => by
    obtain ⟨z, hz, rfl⟩ := (hQ q).1 hq
    obtain ⟨c, rfl⟩ := (range_relFr _ _).1 hz
    rw [hpair]; exact H.hB c
  have hQM : ∀ q ∈ Pg.Qf, q ∈ TD → q = 0 := fun q hq hqM => by
    obtain ⟨z, hz, rfl⟩ := (hQ q).1 hq
    obtain ⟨c, rfl⟩ := (range_relFr _ _).1 hz
    obtain ⟨t, c', e⟩ := hmem' _ hqM
    have e' := (toEn G hd).injective e
    have ht : t = 0 := by rw [← hφv t c', ← e']; exact H.hB c
    rw [ht, zero_smul, zero_add] at e'
    have hc' := H.inj c' c e'.symm
    rw [e', hc', mulVec_zero, map_zero]
  have hcp : IsCompl (imPY Pg.Ω Pg.Qf TD w) TD := by
    refine isCompl_imPY hQw ⟨toEn G hd ((1 : ℝ) • x₁ + M *ᵥ 0), hmem 1 0, ?_⟩ hQM
    rw [hpair, hφv]
  -- the kernel part
  have h1 : toEn G hd (v - u) ∈ TD := by
    have h2 : pyM B M x₁ φ *ᵥ (v - u) = 0 := by
      rw [mulVec_sub, hu', H.proj, sub_self]
    obtain ⟨t, c, e⟩ := (H.ker _).1 h2
    rw [e]; exact hmem t c
  -- the image part
  obtain ⟨⟨e, he⟩, hperp⟩ := prR_split B u
  have h3 : toEn G hd u ∈ imPY Pg.Ω Pg.Qf TD w := by
    have e1 : toEn G hd u = toEn G hd (prR B u) + toEn G hd (u - prR B u) := by
      rw [← map_add]; congr 1; abel
    have hΩb : φ ⬝ᵥ (u - prR B u) = 0 := by
      rw [dotProduct_sub, hu', H.im, ← hu', he, H.hB, sub_zero]
    rw [e1]
    refine Submodule.add_mem_sup ((hQ _).2 ⟨_, (range_relFr _ _).2 ⟨e, he.symm⟩, rfl⟩) ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, mem_perpF, hpair]; exact hΩb
    · refine (Submodule.mem_orthogonal _ _).2 fun z hz => ?_
      obtain ⟨q, hq, n, hn, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨z, hz', rfl⟩ := (hQ q).1 hq
      obtain ⟨c, rfl⟩ := (range_relFr _ _).1 hz'
      obtain ⟨t, c', e2⟩ := hmem' _ hn.1
      have ht : t = 0 := by
        have h4 : Pg.Ω n w = 0 := hn.2
        rwa [e2, hpair, hφv] at h4
      rw [ht, zero_smul, zero_add] at e2
      rw [e2, inner_add_left, inner_toEn', inner_toEn']
      have h5 : (B *ᵥ c) ⬝ᵥ (u - prR B u) = 0 := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hperp, zero_dotProduct]
      have h6 : (M *ᵥ c') ⬝ᵥ (u - prR B u) = 0 := by
        rw [← nyM_dot, hu', H.nt, dotProduct_zero]
      rw [h5, h6, add_zero]
  have e3 : toEn G hd v = toEn G hd u + toEn G hd (v - u) := by
    rw [← map_add]; congr 1; abel
  rw [e3]
  exact projAlong_add hcp h3 h1

end Sat17Com
end RationalBilliards
