/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.FramesOverCompacts
import RationalBilliards.Sec11_Relative.PlaneOfPlaqueLabelAlgebra

/-!
# The bound of the decomposition `V = D + C_j + Q` from the tails

Paper, tex 812, 4745–4751, 4783–4787, 4861.

The bound is `‖c‖, ‖q‖ ≤ M ‖v + c + q‖` for `v ∈ D`, `c ∈ C_j`, `q ∈ Q`, at the retained sources.

* `exists_chartC`: over a compact set of marked points the period charts `mChart` are bounded with
  their inverses by one constant ("On compact sets all comparisons between flat and Hodge norms are
  uniform", tex 812); `cptC` is this constant;
* `trb_of_srcBd`: at an earlier point `q` over which the splitting `S^{[j]}` is bounded by `C_S` and
  the lift `Ê_n` has slope at most `C_l` (`Sat11Com.SrcBd`, a set whose loss is small **uniformly in
  `j`**, `Sat11Com.exists_srcBd`), the bound holds with `M = trM C_X C_S C_l`.  "In fact, the
  quotient map kills `D + Q` and is a left inverse on the chosen representatives" (tex 4749–4751).
-/

open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open Sat7Rel Sat10Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {G : Cover (g := g) (κ := κ) μ}

/-- the norm of the model is the Euclidean length -/
lemma norm_cst {K : DiscreteConstants} (hd : K.d = G.V.dV) (v : Fin G.V.dV → ℝ) :
    ‖cst G hd v‖ = eucl v := by
  rw [cst_apply, ← eucl_eq_norm]; exact eucl_rowCast7 G hd v

lemma anti_Ωf (u v : Fin G.V.dV → ℝ) : G.V.Ωf u v = -G.V.Ωf v u := by
  have h := G.V.Ωf_self (u + v)
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, G.V.Ωf_self, G.V.Ωf_self] at h
  linarith

/-- **The period charts over a compact set are uniformly bounded with their inverses** (tex 812),
for all axes `x_*` that are first rows of points of the set -/
theorem exists_chartC {Lc : Set G.Mt} (hLc : IsCompact Lc) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ q ∈ Lc, eucl (G.dev q).1 ≤ C ∧ eucl (G.dev q).2 ≤ C) ∧
      ∀ (K : DiscreteConstants) (hd : K.d = G.V.dV) (e : Fin K.d ≃ Fin (G.V.N - 2 + G.V.r + 2)),
        ∀ p ∈ Lc, G.pr p ∈ G.good → ∀ p' ∈ Lc, G.V.Ωf (G.dev p').1 (G.dev p).2 = 1 →
          (∀ v, ‖mChart G hd e p (G.dev p').1 v‖ ≤ C * eucl v) ∧
          ∀ v, eucl ((mChart G hd e p (G.dev p').1).symm v) ≤ C * ‖v‖ := by
  obtain ⟨B, hB⟩ := Sat14Com.exists_cptB G hLc
  obtain ⟨C₀, hC₀, hcmp⟩ := G.harmQ_comparable_on_compact Lc hLc
  have hB1 := hB.one
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  set a₁ : ℝ := B * B with ha₁
  set a₂ : ℝ := B * B + a₁ * (B * B * B) with ha₂
  set b : ℝ := 1 + a₁ * B + a₂ * B with hb
  have p1 : 0 ≤ a₁ := by positivity
  have p2 : 0 ≤ a₂ := by positivity
  have p3 : 0 ≤ b := by positivity
  set C : ℝ := 3 * B + (Real.sqrt C₀ * b + a₁ + a₂) with hC
  have p4 : 0 ≤ Real.sqrt C₀ * b := by positivity
  refine ⟨C, by linarith, fun q hq => ⟨(hB.x q hq).trans (by linarith),
    (hB.y q hq).trans (by linarith)⟩, fun K hd e p hp hpg p' hp' hxy => ?_⟩
  set xs := (G.dev p').1 with hxs
  have hxs0 : G.V.Ωf (G.dev p).2 xs ≠ 0 := by
    rw [anti_Ωf, hxy]; norm_num
  have hfr : ∀ u, eucl (frV G p u) ≤ B * eucl u := fun u => by
    refine le_of_sq_le_sq ?_ (mul_nonneg hB0 (eucl_nonneg _))
    rw [mul_pow, MixedCase.eucl_sq u, ← harmQ_frV hpg]
    exact hB.Q p hp _
  have hau : ∀ (u : Fin (G.V.N - 2 + G.V.r) → ℝ) (s : Fin 2 → ℝ),
      eucl (aug e u s) ^ 2 = eucl u ^ 2 + (s 0 ^ 2 + s 1 ^ 2) := fun u s => by
    rw [MixedCase.eucl_sq, MixedCase.eucl_sq, aug_dot]
    simp [dotProduct, Fin.sum_univ_two, sq]
  have hval : ∀ u s, ‖mChart G hd e p xs (aug e u s)‖ =
      eucl (frV G p u + (s 0 • xs + s 1 • (G.dev p).2)) := fun u s => by
    rw [mChart_aug hd e hpg hxs0, ← eucl_eq_norm]; exact eucl_rowCast7 G hd _
  have hsm : ∀ (t : ℝ) (v : Fin G.V.dV → ℝ), eucl (t • v) = |t| * eucl v := fun t v => by
    rw [← norm_cst hd, map_smul, norm_smul, Real.norm_eq_abs, norm_cst]
  have hxB : eucl xs ≤ B := hB.x p' hp'
  have hyB : eucl (G.dev p).2 ≤ B := hB.y p hp
  have hxB' : eucl (G.dev p).1 ≤ B := hB.x p hp
  constructor
  · intro v
    obtain ⟨u, s, rfl⟩ := Sat10Rel.exists_aug e v
    rw [hval]
    have h0 := eucl_nonneg (aug e u s)
    have h1 : eucl u ≤ eucl (aug e u s) := le_of_sq_le_sq (by
      rw [hau]; nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]) h0
    have h2 : |s 0| ≤ eucl (aug e u s) := le_of_sq_le_sq (by
      rw [hau, sq_abs]; nlinarith [sq_nonneg (eucl u), sq_nonneg (s 1)]) h0
    have h3 : |s 1| ≤ eucl (aug e u s) := le_of_sq_le_sq (by
      rw [hau, sq_abs]; nlinarith [sq_nonneg (eucl u), sq_nonneg (s 0)]) h0
    calc _ ≤ eucl (frV G p u) + (eucl (s 0 • xs) + eucl (s 1 • (G.dev p).2)) :=
          (eucl_add_le _ _).trans (add_le_add le_rfl (eucl_add_le _ _))
      _ ≤ B * eucl (aug e u s) + (eucl (aug e u s) * B + eucl (aug e u s) * B) := by
          rw [hsm, hsm]
          refine add_le_add ((hfr u).trans (mul_le_mul_of_nonneg_left h1 hB0)) (add_le_add ?_ ?_)
          · exact mul_le_mul h2 hxB (eucl_nonneg _) h0
          · exact mul_le_mul h3 hyB (eucl_nonneg _) h0
      _ = 3 * B * eucl (aug e u s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h0
  · intro v
    obtain ⟨u, s, hus⟩ := Sat10Rel.exists_aug e ((mChart G hd e p xs).symm v)
    have hv : v = mChart G hd e p xs (aug e u s) := by
      rw [← hus, LinearEquiv.apply_symm_apply]
    rw [hus]
    have hn := hval u s
    rw [← hv] at hn
    set w := frV G p u + (s 0 • xs + s 1 • (G.dev p).2) with hw
    have hp1 := frV_perp hpg u
    have h1 : s 0 = G.V.Ωf w (G.dev p).2 := by
      rw [hw, map_add, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, G.V.Ωf_self, hxy, anti_Ωf, hp1.2]
      simp
    have h2 : s 1 = G.V.Ωf (G.dev p).1 w - s 0 * G.V.Ωf (G.dev p).1 xs := by
      rw [hw, map_add, map_add, map_smul, map_smul, hp1.1, G.dev_area]
      simp
    have hw0 := eucl_nonneg w
    have h3 : |s 0| ≤ a₁ * eucl w := by
      rw [h1]
      calc _ ≤ B * eucl w * eucl (G.dev p).2 := hB.Ω _ _
        _ ≤ B * eucl w * B := mul_le_mul_of_nonneg_left hyB (by positivity)
        _ = _ := by rw [ha₁]; ring
    have h4 : |s 1| ≤ a₂ * eucl w := by
      rw [h2]
      have h5 : |G.V.Ωf (G.dev p).1 w| ≤ B * B * eucl w :=
        (hB.Ω _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxB' hB0) hw0)
      have h6 : |G.V.Ωf (G.dev p).1 xs| ≤ B * B * B := (hB.Ω _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hxB' hB0) hxB (eucl_nonneg _) (by positivity))
      calc _ ≤ |G.V.Ωf (G.dev p).1 w| + |s 0 * G.V.Ωf (G.dev p).1 xs| := abs_sub _ _
        _ ≤ B * B * eucl w + a₁ * eucl w * (B * B * B) := by
            rw [abs_mul]
            exact add_le_add h5 (mul_le_mul h3 h6 (abs_nonneg _) (by positivity))
        _ = _ := by rw [ha₂]; ring
    have h5 : eucl (frV G p u) ≤ b * eucl w := by
      have e1 : frV G p u = w + (-(s 0 • xs) + -(s 1 • (G.dev p).2)) := by rw [hw]; abel
      have e2 : ∀ (t : ℝ) (z : Fin G.V.dV → ℝ), eucl (-(t • z)) = |t| * eucl z := fun t z => by
        rw [← neg_smul, hsm, abs_neg]
      rw [e1]
      refine (eucl_add_le _ _).trans ((add_le_add le_rfl (eucl_add_le _ _)).trans ?_)
      rw [e2, e2]
      calc _ ≤ eucl w + (a₁ * eucl w * B + a₂ * eucl w * B) :=
            add_le_add le_rfl (add_le_add (mul_le_mul h3 hxB (eucl_nonneg _) (by positivity))
              (mul_le_mul h4 hyB (eucl_nonneg _) (by positivity)))
        _ = _ := by rw [hb]; ring
    have h6 : eucl u ≤ Real.sqrt C₀ * b * eucl w := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hC₀.le, MixedCase.eucl_sq u, ← harmQ_frV hpg]
      refine (hcmp p hp _).2.trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((Sat14Com.norm_le_eucl _).trans h5) 2) hC₀.le
    have h7 : eucl (aug e u s) ≤ eucl u + (|s 0| + |s 1|) := by
      refine le_of_sq_le_sq ?_ (by have := eucl_nonneg u; positivity)
      rw [hau, ← sq_abs (s 0), ← sq_abs (s 1)]
      have := eucl_nonneg u
      nlinarith [abs_nonneg (s 0), abs_nonneg (s 1), mul_nonneg this (abs_nonneg (s 0)),
        mul_nonneg this (abs_nonneg (s 1)), mul_nonneg (abs_nonneg (s 0)) (abs_nonneg (s 1))]
    rw [hn]
    calc _ ≤ Real.sqrt C₀ * b * eucl w + (a₁ * eucl w + a₂ * eucl w) :=
          h7.trans (add_le_add h6 (add_le_add h3 h4))
      _ = (Real.sqrt C₀ * b + a₁ + a₂) * eucl w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hw0

variable (G) in
/-- **the constant of a compact set of marked points** (tex 812): it bounds the two rows and the
period charts with their inverses (`cptC_spec`) -/
noncomputable def cptC {Lc : Set G.Mt} (hLc : IsCompact Lc) : ℝ := (exists_chartC hLc).choose

lemma cptC_spec {Lc : Set G.Mt} (hLc : IsCompact Lc) : 1 ≤ cptC G hLc ∧
    (∀ q ∈ Lc, eucl (G.dev q).1 ≤ cptC G hLc ∧ eucl (G.dev q).2 ≤ cptC G hLc) ∧
    ∀ (K : DiscreteConstants) (hd : K.d = G.V.dV) (e : Fin K.d ≃ Fin (G.V.N - 2 + G.V.r + 2)),
      ∀ p ∈ Lc, G.pr p ∈ G.good → ∀ p' ∈ Lc, G.V.Ωf (G.dev p').1 (G.dev p).2 = 1 →
        (∀ v, ‖mChart G hd e p (G.dev p').1 v‖ ≤ cptC G hLc * eucl v) ∧
        ∀ v, eucl ((mChart G hd e p (G.dev p').1).symm v) ≤ cptC G hLc * ‖v‖ :=
  (exists_chartC (G := G) hLc).choose_spec

/-- **the constant `M` of the transverse bounds** (tex 4784–4785: "compact transverse bounds"), from
the chart constant `C_X`, the bound `C_S` of `S^{[j]}` and the slope `C_l` of the lift -/
noncomputable def trM (CX CS Cl : ℝ) : ℝ :=
  CX * (CS * CX) + CX * ((1 + Cl) * CX) * (1 + CX * (CS * CX))

section Trb

variable {n : ℕ} {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ}
  {Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ}
  {Kc' : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ}

/-- the splitting at the earlier point, in `𝓑` -/
noncomputable def sigP (G : Cover (g := g) (κ := κ) μ)
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc' : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (j : ℕ) (Y : unitAreaLocus A)
    (θ : Fin n → ℝ) : Fin (G.V.N - 2 + G.V.r) → ℝ :=
  G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y *ᵥ termV G PS (Hc Y) (Kc' Y) Y (bθ G PS j Y θ)

lemma splitV_eq (j : ℕ) (q : G.Mt) (θ : Fin n → ℝ) : Sat11Rel.splitV G PS Hc Kc' j q θ =
    frV G q (sigP G PS Hc Kc' j (SL2.aSL (j : ℝ) • G.pr q) θ) := rfl

/-- the pairing of the splitting with the transported frame is its class (tex 4749–4751) -/
lemma pair_sigP {j : ℕ} {x : unitAreaLocus A} (hF : Sat9Rel.FlagAt G PS j x) (θ : Fin n → ℝ) :
    (GY G PS j (SL2.aSL (j : ℝ) • x))ᵀ *ᵥ (G.V.Jbᵀ *ᵥ Sat9Rel.bP
      (sigP G PS Hc Kc' j (SL2.aSL (j : ℝ) • x) θ)) = bθ G PS j (SL2.aSL (j : ℝ) • x) θ := by
  set Y := SL2.aSL (j : ℝ) • x with hY
  set b := bθ G PS j Y θ
  have h1 : Sat9Rel.bP (sigP G PS Hc Kc' j Y θ) = G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
      (yv G.V.Jb (PS Y) b + PS Y *ᵥ (Hc Y *ᵥ b)) := by
    have e : sigP G PS Hc Kc' j Y θ = Fin.append (G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
        (yv G.V.Jb (PS Y) b + PS Y *ᵥ (Hc Y *ᵥ b))) _ := extMat_mulVec _ _ _ _
    rw [e, Sat9Rel.bP_append]
  rw [h1, Sat9Rel.GY_eq', pair_transport (G.balCocycle_symp _ _), Matrix.mulVec_add,
    Matrix.mulVec_add, Sat9Rel.pair_yv G.V.Jb_orth hF.1, Sat9Rel.pair_iso hF.2.1, add_zero]

open Sat6RelGraph in
/-- **`V = D + C_j + Q` with a bound, from the bounds of `S^{[j]}` and of the lift slope** (tex
4747–4751, 4783–4787, 4861), see the module docstring: `q` the marked source, `a` its plaque label,
`p'` a point of the plaque that gives the axis `x_*` -/
theorem trb_of_srcBd {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s : ℕ}
    (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) {a : ℕ × P.𝒜}
    {R : Set (unitAreaLocus A)} {q p' : G.Mt} (hPl : Sat14Rel.PlnAt G PS R s P a q)
    (hPSi : Function.Injective (PS (G.pr q)).mulVec)
    (e : Fin K.d ≃ Fin (G.V.N - 2 + G.V.r + 2))
    (hx' : (G.dev p').1 ∈ LinearMap.range (coneV G P a.2))
    (hxy : G.V.Ωf (G.dev p').1 (G.dev q).2 = 1) {j : ℕ}
    (hF : Sat9Rel.FlagAt G PS j (G.pr q)) {CX CS Cl : ℝ} (hCX : 0 ≤ CX) (hCS : 0 ≤ CS)
    (hCl : 0 ≤ Cl) (hω : SL2.aSL (j : ℝ) • G.pr q ∈ Sat11Com.SrcBd G PS Hc Kc' CS Cl j)
    (hXn : ∀ v, ‖mChart G hd e q (G.dev p').1 v‖ ≤ CX * eucl v)
    (hXi : ∀ v, eucl ((mChart G hd e q (G.dev p').1).symm v) ≤ CX * ‖v‖) :
    ∀ v ∈ colSp (coneMatK G P hd a),
      ∀ c ∈ (LinearMap.range (Sat11Rel.splitV G PS Hc Kc' j q)).map (cst G hd).toLinearMap,
        ∀ w ∈ relQ G P hd s a,
          ‖c‖ ≤ trM CX CS Cl * ‖v + c + w‖ ∧ ‖w‖ ≤ trM CX CS Cl * ‖v + c + w‖ := by
  have hg := hPl.2.1
  have hrow := hPl.row
  set xs := (G.dev p').1 with hxsd
  have hxs : G.V.Ωf (G.dev q).2 xs ≠ 0 := by rw [anti_Ωf, hxy]; norm_num
  set Xc := mChart G hd e q xs with hXc
  set Pd : Submodule ℝ (En K.d) := ((colSpan (hatFrame G.relCocycle (G.pr q) (PS (G.pr q)))).map
    (frV G q) ⊔ Submodule.span ℝ {xs, (G.dev q).2}).map
      ((toE K.d).toLinearMap ∘ₗ (rowCastL G hd).toLinearMap) with hPd
  have hPe : (colSpan (hatFrame G.relCocycle (G.pr q) (PS (G.pr q)))).map (frV G q) ⊔
      Submodule.span ℝ {xs, (G.dev q).2} = Sat11Rel.cenPl G PS q ⊔ Submodule.span ℝ {xs} := by
    rw [Sat11Rel.cenPl, Submodule.span_insert, sup_comm (Submodule.span ℝ {xs}), sup_assoc]
  have hKc : Kc G hd = G.V.K.map (cst G hd).toLinearMap := by
    rw [Kc, ← Submodule.map_comp]; rfl
  have hPD : Pd ≤ colSp (coneMatK G P hd a) := by
    rw [hPd, hPe, Sat14Rel.colSp_eq_map]; exact Submodule.map_mono (hPl.plane_le hx')
  have hDP : colSp (coneMatK G P hd a) ≤ Pd ⊔ Kc G hd := by
    rw [hPd, hPe, Sat14Rel.colSp_eq_map, hKc]
    exact (Submodule.map_mono (hPl.le_plane hx' (by rw [hxy]; exact one_ne_zero))).trans
      (le_of_eq (Submodule.map_sup _ _ _))
  have hang := Sat11Com.hang_of_lift P hd (s := s) (P := PS) (by
      have h1 := finrank_relQnat G P hd a
      have h2 := hPl.finrank_inf hPSi hd
      omega) hPD hDP e hg hrow (by rw [← hrow]; exact hxs) (by rw [← hrow]) hCX hCl hXn hXi (by
        have h := hω.2.2
        rwa [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul] at h)
  -- the coefficients of the splitting
  set Y := SL2.aSL (j : ℝ) • G.pr q with hY
  have hGp : 0 < gramDet (GY G PS j Y) := GY_pos' G PS hF.1 _
  have hGi : (GY G PS j Y)ᵀ * G.V.Jb * GY G PS j Y = 0 := by
    rw [Sat9Rel.GY_eq']; exact iso_transport (G.balCocycle_symp _ _) hF.2.1
  have hGl : IsLag G.V.Jb (GY G PS j Y) := by
    rw [Sat9Rel.GY_eq']
    exact lag_transport (G.balCocycle_symp _ _)
      (isUnit_det_of_symp G.V.Jb_orth (G.balCocycle_symp _ _)) hF.2.2.1
  set T : En K.d →ₗ[ℝ] (Fin n → ℝ) := Sat9Rel.thL G.V.Jb (GY G PS j Y) ∘ₗ Sat9Rel.bP ∘ₗ
    Sat9Rel.unB e ∘ₗ Xc.symm.toLinearMap with hT
  have hTn : ∀ u, eucl (T u) ≤ CX * ‖u‖ := fun u =>
    ((Sat9Rel.thL_le G.V.Jb_orth hGp hGi hGl _).trans ((Sat9Rel.eucl_bP_le _).trans
      (Sat9Rel.eucl_unB_le _ _))).trans (hXi u)
  have hT0 : ∀ u ∈ Pd ⊔ Kc G hd, T u = 0 := fun u hu => by
    obtain ⟨b, hb, k, hk, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨u₁, hu₁, s₁, rfl⟩ := (mem_mChart_plane hd e hg hxs _ b).1 hb
    rw [← mChart_K hd e hg hxs] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    have e1 : mChart G hd e q xs (aug e u₁ s₁) + ((mChart G hd e q xs).toLinearMap ∘ₗ augL e) k' =
        mChart G hd e q xs (aug e (u₁ + k') s₁) := by
      change _ + mChart G hd e q xs (aug e k' 0) = _
      rw [← map_add, ← aug_add, add_zero]
    have h1 := Submodule.add_mem_sup hu₁ hk'
    rw [Sat9Rel.mem_hat_sup_iff, hF.2.2.2, colSpan_eq_range] at h1
    obtain ⟨c, hc⟩ := h1
    rw [e1]
    change Sat9Rel.thL G.V.Jb (GY G PS j Y) (Sat9Rel.bP (Sat9Rel.unB e (Xc.symm (Xc _)))) = 0
    rw [LinearEquiv.symm_apply_apply, Sat9Rel.unB_aug, Sat9Rel.thL_apply, ← hc,
      Matrix.mulVecLin_apply]
    change _ *ᵥ ((GY G PS j Y)ᵀ *ᵥ (G.V.Jbᵀ *ᵥ (GY G PS j Y *ᵥ c))) = 0
    rw [Sat9Rel.pair_iso hGi, Matrix.mulVec_zero]
  have hcX : ∀ θ, cst G hd (Sat11Rel.splitV G PS Hc Kc' j q θ) =
      Xc (aug e (sigP G PS Hc Kc' j Y θ) 0) := fun θ => by
    rw [splitV_eq, hXc, mChart_aug hd e hg hxs, Pi.zero_apply, Pi.zero_apply, zero_smul, zero_smul,
      add_zero, add_zero]
    rfl
  have hTc : ∀ θ, T (cst G hd (Sat11Rel.splitV G PS Hc Kc' j q θ)) = θ := fun θ => by
    rw [hcX]
    change Sat9Rel.thL G.V.Jb (GY G PS j Y) (Sat9Rel.bP (Sat9Rel.unB e (Xc.symm (Xc _)))) = θ
    rw [LinearEquiv.symm_apply_apply, Sat9Rel.unB_aug]
    exact Sat9Rel.thL_of_pair hGp (pair_sigP hF θ)
  have hcn : ∀ θ, ‖cst G hd (Sat11Rel.splitV G PS Hc Kc' j q θ)‖ ≤ CX * (CS * eucl θ) := fun θ => by
    rw [hcX]
    refine (hXn _).trans (mul_le_mul_of_nonneg_left ?_ hCX)
    rw [← embV_eq_aug, eucl_embV]
    have h1 := hω.2.1 (bθ G PS j Y θ)
    have h2 : qY G PS j Y (bθ G PS j Y θ) = eucl θ := by rw [qY, bθ, qf_onz hGp]; rfl
    rw [h2] at h1
    exact h1
  intro v hv c hc w hw
  obtain ⟨_, ⟨θ, rfl⟩, rfl⟩ := hc
  change ‖cst G hd (Sat11Rel.splitV G PS Hc Kc' j q θ)‖ ≤ _ * ‖v + cst G hd _ + w‖ ∧
    _ ≤ _ * ‖v + cst G hd _ + w‖
  set c := cst G hd (Sat11Rel.splitV G PS Hc Kc' j q θ) with hcd
  set t := v + c + w with ht
  have hθ : T t = θ := by
    rw [ht, map_add, map_add, hTc, hT0 v (hDP hv), hT0 w (Submodule.mem_sup_right
      (relQ_le G P hd s a hw)), zero_add, add_zero]
  have hn := norm_nonneg t
  have h1 : ‖c‖ ≤ CX * (CS * CX) * ‖t‖ := by
    refine (hcn θ).trans ?_
    rw [← hθ]
    calc _ ≤ CX * (CS * (CX * ‖t‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hTn t) hCS) hCX
      _ = _ := by ring
  have h2 : ‖w‖ ≤ CX * ((1 + Cl) * CX) * (1 + CX * (CS * CX)) * ‖t‖ := by
    refine (hang v hv w hw).trans ?_
    have h3 : ‖w + v‖ ≤ (1 + CX * (CS * CX)) * ‖t‖ := by
      have e1 : w + v = t - c := by rw [ht]; abel
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      linarith
    calc _ ≤ CX * ((1 + Cl) * CX) * ((1 + CX * (CS * CX)) * ‖t‖) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have h4 : 0 ≤ CX * (CS * CX) * ‖t‖ := by positivity
  have h5 : 0 ≤ CX * ((1 + Cl) * CX) * (1 + CX * (CS * CX)) * ‖t‖ := by positivity
  rw [trM, add_mul]
  exact ⟨by linarith, by linarith⟩

end Trb

end Sat15Rel
end RationalBilliards
