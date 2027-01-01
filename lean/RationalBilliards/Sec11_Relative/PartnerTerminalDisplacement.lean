/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.ExpansionLemma

/-!
# The terminal displacement of the relative partner

"the quotient map on `C_j` is bounded, and the two endpoint norm comparisons are uniform on compact
sets", "`d⁻¹ T v_C = o(1)` and `T v_Q = v_Q`" (tex 4531 and 4785–4815): the two parts of the
correction of a retained source are `O(cd)` (`disp_rel`), and the matrix at the partner is that of
the source (`exists_hcont_rel`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat15Com

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open Sat7Rel Sat10Rel Sat11Rel Sat13Rel Sat9Box Sat11Com GeomAtlas

section LinAlg

variable {d n : ℕ}

/-- the quotient norm of a class is at most the norm of a representative -/
lemma sqrt_qf_le_eucl {J : Matrix (Fin d) (Fin d) ℝ} (hJo : Jᵀ * J = 1)
    {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) {x : Fin d → ℝ} {b : Fin n → ℝ}
    (hx : Gᵀ *ᵥ (Jᵀ *ᵥ x) = b) : Real.sqrt (qf (Gᵀ * G) b) ≤ eucl x := by
  set v₀ := (Gᵀ * G)⁻¹ *ᵥ b
  have h1 : b ⬝ᵥ v₀ = qf (Gᵀ * G) b := rfl
  have h2 : eucl (G *ᵥ v₀) = Real.sqrt (qf (Gᵀ * G) b) := by
    rw [eucl, dot_mulVec_mulVec]
    change √(v₀ ⬝ᵥ ((Gᵀ * G) *ᵥ ((Gᵀ * G)⁻¹ *ᵥ b))) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_gram hG), Matrix.one_mulVec,
      dotProduct_comm]
    rfl
  have h3 : x ⬝ᵥ (J *ᵥ (G *ᵥ v₀)) = b ⬝ᵥ v₀ := by rw [dot_mulVec_r, dot_mulVec_r, hx]
  have h4 := (le_abs_self _).trans (abs_dot_le x (J *ᵥ (G *ᵥ v₀)))
  rw [h3, h1, eucl_orth_mulVec hJo, h2] at h4
  have hq := qf_nonneg hJo hG b
  rcases (Real.sqrt_nonneg (qf (Gᵀ * G) b)).eq_or_lt with h0 | h0
  · rw [← h0]; exact eucl_nonneg _
  · nth_rw 1 [← Real.mul_self_sqrt hq] at h4
    exact le_of_mul_le_mul_right h4 h0

lemma eucl_le_append {a c : ℕ} (x : Fin a → ℝ) (z : Fin c → ℝ) : eucl x ≤ eucl (Fin.append x z) :=
    by
  refine Real.sqrt_le_sqrt ?_
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

end LinAlg

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ}
  {Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ}
  {Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ}

/-- **"the quotient map on `C_j` is bounded"** (tex 4531): in Hodge norms, with constant one -/
theorem qY_le_NY {Y : unitAreaLocus A} (hP : 0 < gramDet (PS Y))
    (hiso : (PS Y)ᵀ * G.V.Jb * PS Y = 0) (hlag : IsLag G.V.Jb (PS Y)) (j : ℕ) (b : Fin n → ℝ) :
    qY G PS j Y b ≤ NY G PS Hc Kc j Y b := by
  set S := segY G PS Y hP hiso hlag with hSd
  have e1 : NY G PS Hc Kc j Y b =
      eucl (extMat (S.Am j) (S.Cm j) *ᵥ Fin.append (S.x0 b + S.P *ᵥ (Hc Y *ᵥ b)) (Kc Y *ᵥ b)) := by
    rw [NY, M_aSL_neg_eq]; rfl
  rw [e1, extMat_mulVec]
  refine le_trans ?_ (eucl_le_append _ _)
  refine sqrt_qf_le_eucl (J := S.J) S.hJo (G := S.G j) (S.G_pos j) ?_
  rw [SegData.G, pair_transport (S.Am_symp j), Matrix.mulVec_add, Matrix.mulVec_add, S.pair_x0]
  have h0 : S.Pᵀ * S.Jᵀ * S.P = 0 := by
    have h := congrArg Matrix.transpose S.hiso
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero, ← Matrix.mul_assoc] at h
    exact h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec, add_zero]

/-- **the matrix is small on `C_j`** (tex 4530–4533, 4749–4751): at a terminal point with the prefix
bound `e^{a j}` -/
theorem split_small {j : ℕ} {p : G.Mt} (hp : G.pr p ∈ G.good)
    (hP : 0 < gramDet (PS (SL2.aSL (j : ℝ) • G.pr p)))
    (hiso : (PS (SL2.aSL (j : ℝ) • G.pr p))ᵀ * G.V.Jb * PS (SL2.aSL (j : ℝ) • G.pr p) = 0)
    (hlag : IsLag G.V.Jb (PS (SL2.aSL (j : ℝ) • G.pr p))) {a Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hfr : ∀ u, eucl (frS G (SL2.aSL (j : ℝ) • G.pr p) u) ≤ Cσ * eucl u)
    (hY : SL2.aSL (j : ℝ) • G.pr p ∈ Sat9Rel.PrefixGood G PS Hc Kc a j) {c : Fin G.V.dV → ℝ}
    (hc : c ∈ LinearMap.range (splitV G PS Hc Kc j p)) :
    eucl (G.ρ (trMat G j p)⁻¹ c) ≤ Cσ * (Real.exp (a * j) * Real.sqrt (G.harmQ p c)) := by
  obtain ⟨θ, rfl⟩ := hc
  set Y := SL2.aSL (j : ℝ) • G.pr p with hYd
  set b := bθ G PS j Y θ with hb
  have hpY : G.pr (SL2.aSL (j : ℝ) • p) = Y := G.pr_smul _ _
  have hYg : G.pr (SL2.aSL (j : ℝ) • p) ∈ G.good := by
    rw [hpY]; exact (G.smul_mem_good_iff _ _).2 hp
  have key : splitV G PS Hc Kc j p θ =
      frV G p (G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y *ᵥ termV G PS (Hc Y) (Kc Y) Y b) := rfl
  have h1 : G.ρ (trMat G j p)⁻¹ (splitV G PS Hc Kc j p θ) =
      frS G Y (termV G PS (Hc Y) (Kc Y) Y b) := by
    have h2 := frV_smul hYg (SL2.aSL (-(j : ℝ))) (termV G PS (Hc Y) (Kc Y) Y b)
    rw [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul, hpY] at h2
    rw [key, h2, frV_apply, hpY]
    exact rho_cancel' _ _
  have h4 : NY G PS Hc Kc 0 Y b = eucl (termV G PS (Hc Y) (Kc Y) Y b) := by
    rw [NY, Nat.cast_zero, neg_zero, SL2.aSL_zero, RelCocycle.M_one, Matrix.one_mulVec]
  have h5 : Real.sqrt (G.harmQ p (splitV G PS Hc Kc j p θ)) = NY G PS Hc Kc j Y b := by
    rw [key, harmQ_frV hp]; rfl
  rw [h1, h5]
  refine (hfr _).trans (mul_le_mul_of_nonneg_left ?_ hCσ)
  rw [← h4]
  exact (hY b).trans (mul_le_mul_of_nonneg_left (qY_le_NY hP hiso hlag j b) (Real.exp_pos _).le)

section Partner

variable {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} (P : PlaqueAtlas G Wf p₁)
  {K : DiscreteConstants} (hd : K.d = G.V.dV)

lemma norm_cst (v : Fin G.V.dV → ℝ) : ‖cst G hd v‖ = eucl v := by
  have h : ∀ (d : ℕ) (hd : d = G.V.dV) (v : Fin G.V.dV → ℝ), eucl (fun i => v (Fin.cast hd i)) =
      eucl v := by
    intro d hd v; subst hd; rfl
  rw [← h K.d hd v, eucl_eq_norm]
  rfl

/-- **the correction of a retained source is `O(c d)` in both of its parts** (tex 4788–4790), and
the matrix makes it `O(c)` after division by `d` (tex 4799–4802) -/
theorem disp_rel {ω₀ : ℝ} (B : Bd85 ω₀) {s : ℕ} {Tm : Set (unitAreaLocus A)} {j : ℕ}
    {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (hL : LabBd P hd B a a')
    (hH : ∀ v ∈ colSp (coneMatK G P hd a),
      ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v‖ ≤ B.β * ‖v‖)
    {β₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hH₁ : ∀ v ∈ colSp (coneMatK G P hd a),
      ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v‖ ≤
        β₁ * Real.exp (-(j : ℝ)) * ‖v‖)
    (hω : ω₀ = ‖Sat6RelRankOne.formCLM (omK G hd)‖) {x Φ : Fin p₁ → ℝ}
    (hx : SrcBd P hd B s PS Hc Kc Tm j a x)
    (hE : MatchEq P s PS Hc Kc j (a, x) a' (a', Φ)) {b Cσ CK : ℝ} (hb : b ≤ 0) (hCσ : 0 ≤ Cσ)
    (hP : 0 < gramDet (PS (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x)))))
    (hiso : (PS (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))))ᵀ * G.V.Jb *
      PS (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))) = 0)
    (hlag : IsLag G.V.Jb (PS (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x)))))
    (hfr : ∀ u, eucl (frS G (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))) u) ≤ Cσ * eucl u)
    (hY : SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x)) ∈ Sat9Rel.PrefixGood G PS Hc Kc b j)
    (hCK : 0 ≤ CK) (hK : ∀ v, G.harmQ (P.plaqueEv (a.2, x)) v ≤ CK * ‖v‖ ^ 2) :
    ∃ (w : Fin G.V.dV → ℝ) (ω : ℝ), (G.dev (P.plaqueEv (a'.2, Φ))).1 =
        ω⁻¹ • ((G.dev (P.plaqueEv (a.2, x))).1 + w) ∧ |ω - 1| ≤ ω₀ * (3 * B.Cx) * B.ηp ∧
      Real.exp j * ‖G.ρ (trMat G j (P.plaqueEv (a.2, x)))⁻¹ w‖ ≤
        2 * B.M * B.Cx * (1 + Cσ * Real.sqrt CK) * β₁ := by
  obtain ⟨hM, hβ, hCx, hCy, hc₁, hC₂⟩ := B.pos
  obtain ⟨w, hw, ⟨u, hu, hue⟩, -, -, -, ω, hω1, -, -, hrow⟩ := matched ha hL hH hω hx hE
  refine ⟨(cst G hd).symm w, ω, ?_, hω1, ?_⟩
  · have h1 := congrArg (cst G hd).symm hrow
    rw [map_smul, map_add] at h1
    simp only [rowE, LinearEquiv.symm_apply_apply] at h1
    exact h1
  have hxD := rowE_mem (hd := hd) ha x
  have hun := hx.tr.base_le (H := (Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a')).toLinearMap)
    hH hM B.small.1 hxD hw hu hue
  obtain ⟨c, hc, q, hq, rfl⟩ := Submodule.mem_sup.1 hw
  have h2 := hx.tr.bd _ ((colSp (coneMatK G P hd a)).sub_mem hxD hu) c hc q hq
  have h3 : rowE P hd a x - u + c + q =
      (Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a')).toLinearMap u := by
    have : rowE P hd a x - u + c + q = rowE P hd a x + (c + q) - u := by abel
    rw [this, hue]; abel
  rw [h3] at h2
  have h4 : B.M * ‖(Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a')).toLinearMap u‖ ≤
      Real.exp (-(j : ℝ)) * (2 * B.M * B.Cx * β₁) := by
    have h5 : ‖u‖ ≤ 2 * B.Cx := hun.trans (by linarith [hx.xn])
    calc _ ≤ B.M * (β₁ * Real.exp (-(j : ℝ)) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (hH₁ u hu) hM
      _ ≤ B.M * (β₁ * Real.exp (-(j : ℝ)) * (2 * B.Cx)) := by gcongr
      _ = _ := by ring
  have hcn := h2.1.trans h4
  have hqn := h2.2.trans h4
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  obtain ⟨k, hk, rfl⟩ := (mem_Kc_iff hd _).1 (relQ_le G P hd s a hq)
  rw [LinearEquiv.coe_toLinearMap, norm_cst] at hcn
  rw [norm_cst] at hqn
  have e1 : (cst G hd).symm ((cst G hd).toLinearMap c₀ + cst G hd k) = c₀ + k := by
    rw [LinearEquiv.coe_toLinearMap, ← map_add, LinearEquiv.symm_apply_apply]
  have hsup : ∀ v : Fin G.V.dV → ℝ, ‖v‖ ≤ eucl v := fun v => by
    refine (pi_norm_le_iff_of_nonneg (eucl_nonneg v)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have h6 := split_small hx.good hP hiso hlag hCσ hfr hY hc₀
  have h7 : Real.sqrt (G.harmQ (P.plaqueEv (a.2, x)) c₀) ≤ Real.sqrt CK * eucl c₀ := by
    refine (Real.sqrt_le_sqrt (hK c₀)).trans ?_
    rw [Real.sqrt_mul hCK, Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hsup _) (Real.sqrt_nonneg _)
  have h8 : Real.exp (b * j) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hb (Nat.cast_nonneg j))
  have hS := Real.sqrt_nonneg CK
  have h9 : ‖G.ρ (trMat G j (P.plaqueEv (a.2, x)))⁻¹ c₀‖ ≤ Cσ * (Real.sqrt CK * eucl c₀) := by
    refine (hsup _).trans (h6.trans (mul_le_mul_of_nonneg_left ?_ hCσ))
    calc _ ≤ 1 * (Real.sqrt CK * eucl c₀) :=
          mul_le_mul h8 h7 (Real.sqrt_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [e1, map_add, G.ρ_K _ k hk]
  have e2 : Real.exp (j : ℝ) * Real.exp (-(j : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc _ ≤ Real.exp j * (Cσ * (Real.sqrt CK * eucl c₀) + eucl k) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add h9 (hsup k))
    _ ≤ Real.exp j * (Cσ * (Real.sqrt CK * (Real.exp (-(j : ℝ)) * (2 * B.M * B.Cx * β₁))) +
        Real.exp (-(j : ℝ)) * (2 * B.M * B.Cx * β₁)) := by gcongr
    _ = (Real.exp (j : ℝ) * Real.exp (-(j : ℝ))) *
        (2 * B.M * B.Cx * (1 + Cσ * Real.sqrt CK) * β₁) := by ring
    _ = _ := by rw [e2, one_mul]

/-- **the matrix at the relative partner is the matrix of its source** (tex 3235–3243, 4799–4802):
the field `hcont` of `Rel24.PatchIn` at one pair of labels and one source.  `K₁`: marked lifts of
the
earlier points; `L`: of the terminal points, regular points of the section; `M₁, C₁, Cσ`: the
compact
transverse bounds (tex 4784–4785).  Then `η₁` bounds the size of the patches and `β₁ d` the slope of
the partner's plane (the cells have side `c d`). -/
theorem exists_hcont_rel {𝔐 : SurfaceModel g κ A} (hlb : SysLB 𝔐 μ) (hsh : ShearBound 𝔐 G)
    {K₁ L Vt : Set G.Mt} (hK : IsCompact K₁) (hL : IsCompact L) (hLf : L ⊆ interior (fdom G))
    (hVt : IsOpen Vt) (hLV : L ⊆ Vt) {ρ : ℝ} (hρ : 0 < ρ) {M₁ C₁ Cσ : ℝ} (hM₁ : 0 ≤ M₁)
    (hC₁ : 0 ≤ C₁) (hCσ : 0 ≤ Cσ) :
    ∃ η₁ > 0, ∃ β₁ > 0, ∀ {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ n s : ℕ}
      (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) {ω₀ : ℝ}
      (B : Bd85 ω₀) (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
      (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
      (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (Tm : Set (unitAreaLocus A)) (j : ℕ)
      (a a' : ℕ × P.𝒜) (x Φ : Fin p₁ → ℝ) (b r : ℝ), P.cmp a.2 ∈ G.completeC →
      LabBd P hd B a a' → ω₀ = ‖Sat6RelRankOne.formCLM (omK G hd)‖ → B.M ≤ M₁ → B.Cx ≤ C₁ →
      ω₀ * (3 * B.Cx) * B.ηp ≤ η₁ →
      (∀ v ∈ colSp (coneMatK G P hd a),
        ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v‖ ≤ B.β * ‖v‖) →
      (∀ v ∈ colSp (coneMatK G P hd a),
        ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v‖ ≤
          β₁ * Real.exp (-(j : ℝ)) * ‖v‖) →
      SrcBd P hd B s PS Hc Kc Tm j a x → MatchEq P s PS Hc Kc j (a, x) a' (a', Φ) →
      P.plaqueEv (a.2, x) ∈ K₁ → G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))) ∈ L →
      SameSheet G ρ r (P.plaqueEv (a.2, x)) (P.plaqueEv (a'.2, Φ)) →
      ‖(G.dev (P.plaqueEv (a'.2, Φ))).2 - (G.dev (P.plaqueEv (a.2, x))).2‖ ≤ η₁ → b ≤ 0 →
      0 < gramDet (PS (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x)))) →
      (PS (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))))ᵀ * G.V.Jb *
        PS (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))) = 0 →
      IsLag G.V.Jb (PS (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x)))) →
      (∀ u, eucl (frS G (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))) u) ≤ Cσ * eucl u) →
      SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x)) ∈ Sat9Rel.PrefixGood G PS Hc Kc b j →
      trMat G j (P.plaqueEv (a'.2, Φ)) = trMat G j (P.plaqueEv (a.2, x)) ∧
        G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a'.2, Φ))) ∈ Vt := by
  obtain ⟨θ, hθ, -, h⟩ := exists_trMat_eq hlb hsh hK hL hLf hVt hLV hρ
  obtain ⟨CK, hCK, hcmp⟩ := G.harmQ_comparable_on_compact K₁ hK
  have hD : 0 < 2 * M₁ * C₁ * (1 + Cσ * Real.sqrt CK) + 1 := by positivity
  refine ⟨θ, hθ, θ / (2 * M₁ * C₁ * (1 + Cσ * Real.sqrt CK) + 1), div_pos hθ hD, ?_⟩
  intro Wf p₁ n s P K hd ω₀ B PS Hc Kc Tm j a a' x Φ b r ha hL hω hBM hBC hη hH hH₁ hx hE hpK hpL hs
    hy hb hP hiso hlag hfr hY
  set β₁ := θ / (2 * M₁ * C₁ * (1 + Cσ * Real.sqrt CK) + 1) with hβ
  have hβ0 : 0 < β₁ := div_pos hθ hD
  have hβθ : (2 * M₁ * C₁ * (1 + Cσ * Real.sqrt CK) + 1) * β₁ = θ := by
    rw [hβ]; field_simp
  obtain ⟨hM, -, hCx, -⟩ := B.pos
  obtain ⟨w, ω, h1, h2, h3⟩ := disp_rel P hd B ha hL hH hβ0.le hH₁ hω hx hE hb hCσ hP hiso hlag hfr
    hY hCK.le fun v => (hcmp _ hpK v).2
  refine h j _ _ w ω r hpK hx.good hpL hs h1 (h2.trans hη) hy (h3.trans ?_)
  have h4 : 2 * B.M * B.Cx * (1 + Cσ * Real.sqrt CK) * β₁ ≤
      2 * M₁ * C₁ * (1 + Cσ * Real.sqrt CK) * β₁ := by gcongr
  linarith

end Partner

end Sat15Com
end RationalBilliards
