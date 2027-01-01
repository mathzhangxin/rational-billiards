/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.CorrectionLateVisits

/-!
# The projection `P_Y` is uniformly bounded

Paper, tex 3084–3091: "use `Q` plus the orthogonal complement of `Q + (T D ∩ Y₂^⊥)` inside
`Y₂^⊥` … The projection is uniformly bounded, by transversality on the retained patches."

* `angle_pos`: the angle at a positive stage, `T D ⊂ span(x, S, y, Ê_ℓ)` with bounded slope of the
  lift and `Q ⟂ S` in `K` (for `S = K`, `Q = 0` there is nothing to prove).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase

section Lin

variable {d : ℕ}

/-- the Euclidean orthogonal complement in coordinates -/
theorem exists_orth_compl (U : Submodule ℝ (Fin d → ℝ)) :
    ∃ F : Submodule ℝ (Fin d → ℝ), IsCompl U F ∧ ∀ u ∈ U, ∀ f ∈ F, u ⬝ᵥ f = 0 := by
  set e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ) with he
  set U' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := U.map e.symm.toLinearMap with hU'
  have h1 : IsCompl U' U'ᗮ := ⟨Submodule.orthogonal_disjoint U',
    codisjoint_iff.2 Submodule.sup_orthogonal_of_hasOrthogonalProjection⟩
  have hU : U = U'.map e.toLinearMap := by
    rw [hU', ← Submodule.map_comp]
    have : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := by ext; simp
    rw [this, Submodule.map_id]
  refine ⟨U'ᗮ.map e.toLinearMap, ?_, ?_⟩
  · rw [hU]
    exact (Submodule.orderIsoMapComap e).isCompl_iff.1 h1
  · intro u hu f hf
    obtain ⟨f', hf', rfl⟩ := hf
    have h2 := (Submodule.mem_orthogonal U' f').1 hf' (e.symm u) ⟨u, hu, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa [dotProduct_comm, he] using h2

end Lin

open Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat10Rel Sat14Com
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the rows at the two ends of a transport: `T x = e^{-j} X₂`, `T y = e^{j} Y₂` in the marking of
the terminal point -/
lemma rows_term {G : Cover (g := g) (κ := κ) μ} {p : G.Mt} (hp : G.pr p ∈ G.good) (j : ℕ) :
    G.ρ (Sat13Rel.trMat G j p)⁻¹ (G.dev p).1 =
      Real.exp (-(j : ℝ)) • (G.dev (G.sec (SL2.aSL (j : ℝ) • G.pr p))).1 ∧
    G.ρ (Sat13Rel.trMat G j p)⁻¹ (G.dev p).2 =
      Real.exp (j : ℝ) • (G.dev (G.sec (SL2.aSL (j : ℝ) • G.pr p))).2 := by
  rw [← trMat_inv_smul hp, G.dev_deck, G.dev_aSL]
  constructor
  · rw [show G.ρ (Sat13Rel.trMat G j p)⁻¹ (Real.exp (j : ℝ) • (G.dev p).1) = _ from
      map_smul _ _ _, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  · rw [show G.ρ (Sat13Rel.trMat G j p)⁻¹ (Real.exp (-(j : ℝ)) • (G.dev p).2) = _ from
      map_smul _ _ _, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- **the angle at a positive stage** (tex 3084–3091 "by transversality on the retained patches"):
at
a terminal point `Y` over a compact set, with slope of the canonical lift at most `C`, and
`Q ⟂ S` inside `K` (constant `c₁`) -/
theorem angle_pos {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {ℓ : ℕ} (hℓ : ℓ ≤ I.G.V.N - 2)
    {Y : unitAreaLocus A} (hY : Y ∈ I.G.good) {a b C Cs c₁ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hC : 0 ≤ C) (hc₁ : 0 ≤ c₁) (hF : FrBd I.G a b (I.G.sec Y)) (hs : SlopeLe I FI Fl ℓ C Y)
    (hCs : ∀ v, eucl (v - (I.G.V.Ωf v (I.G.dev (I.G.sec Y)).2 • (I.G.dev (I.G.sec Y)).1 +
      I.G.V.Ωf (I.G.dev (I.G.sec Y)).1 v • (I.G.dev (I.G.sec Y)).2)) ≤ Cs * eucl v)
    {S Q : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hSK : S ≤ I.G.V.K) (hQK : Q ≤ I.G.V.K)
    (hSQ : ∀ s ∈ S, ∀ q ∈ Q, eucl q ≤ c₁ * eucl (s + q)) {u : Fin I.G.V.dV → ℝ}
    (hu : u ∈ Submodule.span ℝ {(I.G.dev (I.G.sec Y)).1} ⊔
      (S ⊔ LinearMap.range (I.relPl FI Fl ℓ (I.G.sec Y)).mulVecLin))
    (hu0 : I.G.V.Ωf u (I.G.dev (I.G.sec Y)).2 = 0) {q : Fin I.G.V.dV → ℝ} (hq : q ∈ Q) :
    eucl q ≤ c₁ * (a * ((1 + C) * (b⁻¹ * Cs))) * eucl (u + q) := by
  set z := I.G.sec Y with hz
  have hzg : I.G.pr z ∈ I.G.good := by rw [I.G.pr_sec _ hY.2]; exact hY
  have hprY : I.G.pr z = Y := I.G.pr_sec _ hY.2
  have hKl : ∀ w ∈ I.G.V.K, ∀ v, I.G.V.Ωf w v = 0 := fun w hw => (I.G.V.mem_K_iff w).1 hw
  have hanti : ∀ v w, I.G.V.Ωf v w = - I.G.V.Ωf w v := fun v w => by
    have h := I.G.V.Ωf_self (v + w)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, I.G.V.Ωf_self,
      I.G.V.Ωf_self] at h
    linarith
  have hxy : I.G.V.Ωf (I.G.dev z).1 (I.G.dev z).2 = 1 := I.G.dev_area z
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨t₀, rfl⟩ := Submodule.mem_span_singleton.1 hu₁
  obtain ⟨s, hs', u₃, ⟨c', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu₂
  have hR := isUnit_onR (FI := FI) (Fl := Fl) hℓ (I.G.pr z)
  set c := (onR I FI Fl ℓ (I.G.pr z))⁻¹ *ᵥ (fun k : Fin ℓ => c' k.castSucc) with hc
  set t := c' (Fin.last ℓ) with ht
  have h1 : (I.relPl FI Fl ℓ z).mulVecLin c' = liftFr I FI Fl ℓ z *ᵥ c + t • (I.G.dev z).2 := by
    rw [mulVecLin_apply, StratumInputs.relPl, CD2.snocCol_mulVec, liftFr, ← mulVec_mulVec, hc,
      mulVec_mulVec _ (onR I FI Fl ℓ (I.G.pr z)), Matrix.mul_nonsing_inv _ hR, one_mulVec]
  have hw := frV_perp hzg (Fin.append (onFrame I FI Fl ℓ (I.G.pr z) *ᵥ c)
      (I.G.relCocycle.lift (I.G.pr z) (I.canonFrames FI Fl ℓ (I.G.pr z)) *ᵥ
        (onR I FI Fl ℓ (I.G.pr z) *ᵥ c)))
  rw [← liftFr_eq ℓ hzg] at hw
  have ht0 : t₀ = 0 := by
    rw [h1, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hxy,
      hKl s (hSK hs'), hanti _ (I.G.dev z).2, hw.2, I.G.V.Ωf_self] at hu0
    simpa using hu0
  subst ht0
  rw [h1, zero_smul, zero_add]
  set k₀ := s + q with hk₀
  have hkK : k₀ ∈ I.G.V.K := I.G.V.K.add_mem (hSK hs') (hQK hq)
  set v := s + (liftFr I FI Fl ℓ z *ᵥ c + t • (I.G.dev z).2) + q with hv
  -- remove the second row
  have h2 : v - (I.G.V.Ωf v (I.G.dev z).2 • (I.G.dev z).1 + I.G.V.Ωf (I.G.dev z).1 v •
      (I.G.dev z).2) = liftFr I FI Fl ℓ z *ᵥ c + k₀ := by
    have e0 : v = (liftFr I FI Fl ℓ z *ᵥ c + k₀) + t • (I.G.dev z).2 := by rw [hv, hk₀]; abel
    have e1 : I.G.V.Ωf v (I.G.dev z).2 = 0 := by
      rw [e0, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, hKl _ hkK, I.G.V.Ωf_self, hanti _ (I.G.dev z).2, hw.2]
      simp
    have e2 : I.G.V.Ωf (I.G.dev z).1 v = t := by
      rw [e0, map_add, map_add, map_smul, hxy, hw.1, hanti _ k₀, hKl _ hkK]
      simp
    rw [e1, e2, zero_smul, zero_add]; conv_lhs => rw [e0]
    abel
  have h3 := hCs v
  rw [h2] at h3
  -- the harmonic coordinates
  set k₁ := (I.G.V.adapt k₀).2 with hk₁
  have hkv : ∀ α : Fin (I.G.V.N - 2) → ℝ, ∀ l, frS I.G Y (Fin.append α l) + k₀ =
      frS I.G Y (Fin.append α (l + k₁)) := fun α l => by
    have e0 : k₀ = I.G.V.vec 0 k₁ := by
      apply I.G.V.adapt.injective
      have : I.G.V.absP k₀ = 0 := hkK
      rw [Cover.adapt_vec]
      exact Prod.ext this rfl
    conv_lhs => rw [e0]
    rw [frS_append, frS_append, Cover.vec_add_vec, add_zero, add_assoc]
  have hE : liftFr I FI Fl ℓ z *ᵥ c + k₀ = frV I.G z (Fin.append (onFrame I FI Fl ℓ Y *ᵥ c)
      (I.G.relCocycle.lift Y (I.canonFrames FI Fl ℓ Y) *ᵥ (onR I FI Fl ℓ Y *ᵥ c) + k₁)) := by
    rw [liftFr_eq ℓ hzg, hz, frV_sec' hY, ← hz, hprY, hkv]
  set l := I.G.relCocycle.lift Y (I.canonFrames FI Fl ℓ Y) *ᵥ (onR I FI Fl ℓ Y *ᵥ c) with hl
  have h4 : b * eucl (Fin.append (onFrame I FI Fl ℓ Y *ᵥ c) (l + k₁)) ≤ Cs * eucl v :=
    (hF _).1.trans (by rw [← hE]; exact h3)
  set T := eucl (Fin.append (onFrame I FI Fl ℓ Y *ᵥ c) (l + k₁)) with hT
  have h5 := eucl_append_sq (onFrame I FI Fl ℓ Y *ᵥ c) (l + k₁)
  rw [← hT, eucl_onFrame hℓ] at h5
  have hT0 : 0 ≤ T := eucl_nonneg _
  have h6 : eucl c ≤ T := (pow_le_pow_iff_left₀ (eucl_nonneg _) hT0 two_ne_zero).1
    (by rw [h5]; nlinarith [sq_nonneg (eucl (l + k₁))])
  have h7 : eucl (l + k₁) ≤ T := (pow_le_pow_iff_left₀ (eucl_nonneg _) hT0 two_ne_zero).1
    (by rw [h5]; nlinarith [sq_nonneg (eucl c)])
  have h8 : eucl l ≤ C * eucl c := by
    refine (hs _).trans_eq ?_
    rw [mulVec_mulVec]
    show C * eucl (onFrame I FI Fl ℓ Y *ᵥ c) = _
    rw [eucl_onFrame hℓ]
  have h9 : eucl k₁ ≤ (1 + C) * T := by
    have : k₁ = (l + k₁) - l := by abel
    rw [this]
    calc _ ≤ eucl (l + k₁) + eucl l := eucl_sub_le _ _
      _ ≤ T + C * T := add_le_add h7 (h8.trans (mul_le_mul_of_nonneg_left h6 hC))
      _ = _ := by ring
  have h10 : eucl k₀ ≤ a * eucl k₁ := by
    have e0 := hkv 0 0
    have e1 : frS I.G Y (Fin.append 0 0) = 0 := by rw [frS_append]; simp [VModel.vec]
    rw [e1, zero_add, zero_add] at e0
    have e2 := (hF (Fin.append 0 k₁)).2
    rw [hz, frV_sec' hY, ← e0] at e2
    have e3 := eucl_append_sq (0 : Fin (I.G.V.N - 2) → ℝ) k₁
    have e4 : eucl (Fin.append (0 : Fin (I.G.V.N - 2) → ℝ) k₁) = eucl k₁ :=
      (pow_left_inj₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1
        (by rw [e3, eucl_sq (0 : Fin (I.G.V.N - 2) → ℝ)]; simp)
    rwa [e4] at e2
  have h11 : T ≤ b⁻¹ * (Cs * eucl v) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hb, mul_comm]; exact h4
  calc eucl q ≤ c₁ * eucl k₀ := hSQ s hs' q hq
    _ ≤ c₁ * (a * ((1 + C) * (b⁻¹ * (Cs * eucl v)))) := by
        refine mul_le_mul_of_nonneg_left (h10.trans (mul_le_mul_of_nonneg_left (h9.trans
          (mul_le_mul_of_nonneg_left h11 (by linarith))) ha)) hc₁
    _ = _ := by ring

end Sat15Com
end RationalBilliards
