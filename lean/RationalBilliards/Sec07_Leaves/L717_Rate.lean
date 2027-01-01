/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_Dichotomy

/-!
# (5.4) with one rate for almost every point

"Uniformly in `j` there are constants `C, c, δ > 0` … Summation gives the simultaneous assertion
for all sufficiently large `l` almost surely" (Lemma 5.6, tex 1855–1864): `ae_yperpRate_of_inputs`,
at every lift of almost every point, and the form for almost every label (`ae_yperpUnif_label`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Manifold Matrix

namespace RationalBilliards
namespace Thm18
namespace Sat6L717

open Dynamics Moduli StratumInputs Cover

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

private lemma dot_self_nonneg'' {n : ℕ} (a : Fin n → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

private lemma sq_dot_le {n : ℕ} (a b : Fin n → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simpa only [dotProduct, sq] using h

section Point

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- `Cover.YperpEventually` with a prescribed rate -/
def YperpRate (κr : ℝ) (p : G.Mt) : Prop :=
  ∃ C : ℝ, ∀ᶠ l : ℕ in atTop, ∀ w : Fin G.V.dV → ℝ, G.V.Ωf w (G.dev p).2 = 0 →
    Real.exp (-(2 * (l : ℝ))) * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w ≤
      (C * Real.exp (-(κr * l))) ^ 2 * G.harmQ p w

/-- `Cover.yperpEventually_of_contraction` with the rate kept -/
theorem yperpRate_of_contraction
    (hrow : ∀ q : G.Mt, G.harmQ q (G.dev q).2 ≤ 1) {x : unitAreaLocus A} (hx : x ∈ G.good)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hev : ∀ᶠ l : ℕ in atTop, Real.sqrt (extNormSq 1 (G.relCocycle.M (SL2.aSL (-(l : ℝ))) x)) ≤
      Real.exp ((1 - δ) * l)) :
    YperpRate G δ (G.sec x) := by
  set p := G.sec x
  set x' := (G.dev p).1
  set y := (G.dev p).2
  set F := G.hframe p
  set a : Fin G.V.N → ℝ := G.V.absP x' ᵥ* (G.V.J * F)
  set c := a ⬝ᵥ a
  have hc : 0 ≤ c := dot_self_nonneg'' a
  refine ⟨Real.sqrt (6 * c + 4), ?_⟩
  filter_upwards [hev] with l hl w hw
  set t := G.V.Ωf x' w
  set w' := w - t • y
  -- the decomposition
  have hΩanti : ∀ u v, G.V.Ωf u v = -G.V.Ωf v u := by
    intro u v
    have h := G.V.Ωf_self (u + v)
    simp only [map_add, LinearMap.add_apply, G.V.Ωf_self, zero_add, add_zero] at h
    linarith
  have hxy : G.V.Ωf x' y = 1 := G.dev_area p
  have hB : G.inB p (G.V.absP w') := by
    refine ⟨?_, ?_⟩
    · have : G.V.Ωf x' w' = 0 := by
        simp only [w', map_sub, map_smul, smul_eq_mul, hxy, t]
        ring
      exact this
    · have : G.V.Ωf y w' = 0 := by
        simp only [w', map_sub, map_smul, smul_eq_mul, G.V.Ωf_self, mul_zero, sub_zero]
        rw [hΩanti]
        have : G.V.Ωf w y = 0 := hw
        simp [this]
      exact this
  have hwdec : w = t • y + w' := by simp only [w']; abel
  -- `t² ≤ c Q_p(w)` (Cauchy–Schwarz)
  have hF : F * G.hL p = 1 := Matrix.mul_nonsing_inv _ (G.isUnit_det_hframe p)
  have ht : t ^ 2 ≤ c * G.harmQ p w := by
    have e : t = a ⬝ᵥ (G.hL p *ᵥ G.V.absP w) := by
      simp only [t, a, VModel.Ωf_apply, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hF, Matrix.mul_one]
    rw [e]
    refine (sq_dot_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [harmQ_eq]
    linarith [dot_self_nonneg'' ((G.V.adapt w).2 - G.hs p *ᵥ G.V.absP w)]
  have hQ0 := G.harmQ_nonneg p w
  have hyp : G.harmQ p y ≤ 1 := hrow p
  -- the transported second row
  have hdev : (G.dev (SL2.aSL (-(l : ℝ)) • p)).2 = Real.exp l • y := by
    rw [G.dev_aSL]; simp [y]
  have hyl : G.harmQ (SL2.aSL (-(l : ℝ)) • p) y ≤ Real.exp (-(2 * (l : ℝ))) := by
    have h1 : y = Real.exp (-(l : ℝ)) • (G.dev (SL2.aSL (-(l : ℝ)) • p)).2 := by
      rw [hdev, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    rw [h1, harmQ_smul]
    have h2 := hrow (SL2.aSL (-(l : ℝ)) • p)
    have h3 : Real.exp (-(l : ℝ)) ^ 2 = Real.exp (-(2 * (l : ℝ))) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h3]
    have := Real.exp_pos (-(2 * (l : ℝ)))
    nlinarith
  -- the transported `π⁻¹ B` part
  set E := extNormSq 1 (G.relCocycle.M (SL2.aSL (-(l : ℝ))) x)
  have hE0 : 0 ≤ E := extNormSq_nonneg _
  have hE : E ≤ Real.exp (2 * ((1 - δ) * l)) := by
    have h1 := Real.sqrt_le_sqrt (le_refl E)
    have h2 : E = Real.sqrt E ^ 2 := (Real.sq_sqrt hE0).symm
    rw [h2, show 2 * ((1 - δ) * (l : ℝ)) = (1 - δ) * l + (1 - δ) * l by ring, Real.exp_add, sq]
    exact mul_le_mul hl hl (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hw'l : G.harmQ (SL2.aSL (-(l : ℝ)) • p) w' ≤ E * G.harmQ p w' :=
    G.harmQ_smul_le _ hx hB
  have hw'p : G.harmQ p w' ≤ 2 * G.harmQ p w + 2 * t ^ 2 := by
    have h := G.harmQ_add_le p w (-t • y)
    rw [harmQ_smul, neg_sq] at h
    have e : w + -t • y = w' := by simp only [w', neg_smul, sub_eq_add_neg]
    rw [e] at h
    nlinarith
  -- assembly
  have hsplit := G.harmQ_add_le (SL2.aSL (-(l : ℝ)) • p) (t • y) w'
  rw [← hwdec, harmQ_smul] at hsplit
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hexp1 : Real.exp (-(2 * (l : ℝ))) * Real.exp (-(2 * (l : ℝ))) ≤
      Real.exp (-(2 * δ * l)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hexp2 : Real.exp (-(2 * (l : ℝ))) * Real.exp (2 * ((1 - δ) * l)) =
      Real.exp (-(2 * δ * l)) := by
    rw [← Real.exp_add]; ring_nf
  have hC : (Real.sqrt (6 * c + 4) * Real.exp (-(δ * l))) ^ 2 =
      (6 * c + 4) * Real.exp (-(2 * δ * l)) := by
    rw [mul_pow, Real.sq_sqrt (by linarith), sq, ← Real.exp_add]; ring_nf
  rw [hC]
  have hW'0 := G.harmQ_nonneg p w'
  have hEpos := Real.exp_pos (-(2 * (l : ℝ)))
  have hdpos := Real.exp_pos (-(2 * δ * l))
  have ht0 := sq_nonneg t
  -- bound each piece
  have hA : Real.exp (-(2 * (l : ℝ))) * (2 * (t ^ 2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) y)) ≤
      2 * c * Real.exp (-(2 * δ * l)) * G.harmQ p w := by
    have h1 : t ^ 2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) y ≤
        c * G.harmQ p w * Real.exp (-(2 * (l : ℝ))) :=
      mul_le_mul ht hyl (G.harmQ_nonneg _ _) (by positivity)
    calc Real.exp (-(2 * (l : ℝ))) * (2 * (t ^ 2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) y))
        ≤ Real.exp (-(2 * (l : ℝ))) * (2 * (c * G.harmQ p w * Real.exp (-(2 * (l : ℝ))))) := by
          gcongr
      _ = 2 * c * G.harmQ p w * (Real.exp (-(2 * (l : ℝ))) * Real.exp (-(2 * (l : ℝ)))) := by
          ring
      _ ≤ 2 * c * G.harmQ p w * Real.exp (-(2 * δ * l)) := by gcongr
      _ = _ := by ring
  have hB' : Real.exp (-(2 * (l : ℝ))) * (2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w') ≤
      (4 * c + 4) * Real.exp (-(2 * δ * l)) * G.harmQ p w := by
    have h1 : G.harmQ (SL2.aSL (-(l : ℝ)) • p) w' ≤
        Real.exp (2 * ((1 - δ) * l)) * (2 * G.harmQ p w + 2 * t ^ 2) :=
      hw'l.trans (mul_le_mul hE hw'p hW'0 (Real.exp_pos _).le)
    calc Real.exp (-(2 * (l : ℝ))) * (2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w')
        ≤ Real.exp (-(2 * (l : ℝ))) *
            (2 * (Real.exp (2 * ((1 - δ) * l)) * (2 * G.harmQ p w + 2 * t ^ 2))) := by
          gcongr
      _ = 2 * (Real.exp (-(2 * (l : ℝ))) * Real.exp (2 * ((1 - δ) * l))) *
            (2 * G.harmQ p w + 2 * t ^ 2) := by ring
      _ = 2 * Real.exp (-(2 * δ * l)) * (2 * G.harmQ p w + 2 * t ^ 2) := by rw [hexp2]
      _ ≤ 2 * Real.exp (-(2 * δ * l)) * (2 * G.harmQ p w + 2 * (c * G.harmQ p w)) := by
          gcongr
      _ = _ := by ring
  calc Real.exp (-(2 * (l : ℝ))) * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w
      ≤ Real.exp (-(2 * (l : ℝ))) * (2 * (t ^ 2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) y) +
          2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w') := mul_le_mul_of_nonneg_left hsplit hEpos.le
    _ ≤ _ := by nlinarith

/-- `Cover.yperpEventually_deck` with the rate kept -/
theorem yperpRate_deck {κr : ℝ} (γ : G.Γ) {p : G.Mt} (h : YperpRate G κr p) :
    YperpRate G κr (γ • p) := by
  obtain ⟨C, hev⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hev] with l hl w hw
  have e : G.ρ γ (G.ρ γ⁻¹ w) = w := by simp
  have hw0 : G.V.Ωf (G.ρ γ⁻¹ w) (G.dev p).2 = 0 := by
    rw [← G.ρ_symp γ, e, ← hw, G.dev_deck]
  have h1 := hl _ hw0
  rw [← G.harmQ_deck γ, ← G.harmQ_deck γ p, e, G.deck_comm] at h1
  exact h1

end Point

section Inputs

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **Lemma 5.6, almost sure form, with one rate** (`StratumInputs.ae_yperpEventually` with the
rate kept; same hypotheses). -/
theorem ae_yperpRate (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (Good : Measure (unitAreaLocus A) → Prop)
    (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → ∀ s : ℕ, Good (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x))
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hmom : ∀ ρ, Good ρ → ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂ρ ≤ M)
    (Λ : ℕ → ℝ) (hΛ : ∀ b, 0 ≤ Λ b) (hnorm : SI.G.relCocycle.NormRates Good Λ)
    (hΛ0 : Λ 0 < 1) (hΛ1 : Λ 1 < 1) (hdr : 1 ≤ SI.G.V.N - 2 + SI.G.V.r)
    (hrow : ∀ q : SI.G.Mt, SI.G.harmQ q (SI.G.dev q).2 ≤ 1)
    (ρ : Measure (unitAreaLocus A)) (hρ : Good ρ) (hgood : ∀ᵐ x ∂ρ, x ∈ SI.G.good) :
    ∃ κr : ℝ, 0 < κr ∧ ∀ᵐ x ∂ρ, ∀ p : SI.G.Mt, SI.G.pr p = x → YperpRate SI.G κr p := by
  obtain ⟨δ, -, -, hδ, -, -, hae⟩ := SI.ae_eventually_contraction hg hκ Good hGood_prob hGood_map
    hM hmom Λ hΛ hnorm hΛ0 hΛ1 hdr
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  filter_upwards [hae ρ hρ, hgood] with x hx hxg p hp
  have hsec : YperpRate SI.G (min δ 1) (SI.G.sec x) := by
    refine yperpRate_of_contraction SI.G hrow hxg (δ := min δ 1) (lt_min hδ one_pos)
      (min_le_right _ _) ?_
    filter_upwards [hx] with l hl
    refine hl.trans (Real.exp_le_exp.2 ?_)
    have := min_le_left δ 1
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  obtain ⟨γ, hγ⟩ := SI.G.fiber (SI.G.sec x) p (by rw [SI.G.pr_sec x hxg.2, hp])
    (by rw [SI.G.pr_sec x hxg.2]; exact hxg.1)
  rw [← hγ]
  exact yperpRate_deck SI.G γ hsec

open LabelMeas SectionToBox AssemblyLambda in
variable {𝔐 : SurfaceModel g κ A} in
/-- **(5.4) at every lift of `ν`-almost every point, with one rate** (`ae_yperp_of_inputs` with the
rate kept; same hypotheses). -/
theorem ae_yperpRate_of_inputs (I : StratumInputs 𝔐 μ) [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    ∃ κr : ℝ, 0 < κr ∧ ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → YperpRate I.G κr p := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  by_cases hdr : 1 ≤ I.G.V.N - 2 + I.G.V.r
  swap
  · -- `dim B + dim K = 0`: the contraction hypothesis holds trivially (as in
    -- `ae_complete_of_dim_zero`)
    have : IsEmpty (Fin (I.G.V.N - 2 + I.G.V.r)) := ⟨fun i => by have := i.2; omega⟩
    have hext : ∀ (h : SL(2, ℝ)) (x : unitAreaLocus A),
        extNormSq 1 (I.G.relCocycle.M h x) = 0 := by
      intro h x
      have hempty : {r : ℝ | ∃ P : Matrix (Fin (I.G.V.N - 2 + I.G.V.r)) (Fin 1) ℝ,
          gramDet P = 1 ∧ r = gramDet (I.G.relCocycle.M h x * P)} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun r ⟨P, hP, _⟩ => ?_
        have h0 : gramDet P = 0 := by
          rw [gramDet, Matrix.det_unique]
          simp [Matrix.mul_apply]
        rw [h0] at hP
        exact zero_ne_one hP
      unfold extNormSq
      rw [hempty, Real.sSup_empty]
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hgoodν] with x hx p hp
    have hsec : YperpRate I.G 1 (I.G.sec x) :=
      yperpRate_of_contraction I.G hrow hx one_pos le_rfl
        (Eventually.of_forall fun l => by rw [hext, Real.sqrt_zero]; positivity)
    obtain ⟨γ, hγ⟩ := I.G.fiber (I.G.sec x) p (by rw [I.G.pr_sec x hx.2, hp])
      (by rw [I.G.pr_sec x hx.2]; exact hx.1)
    rw [← hγ]
    exact yperpRate_deck I.G γ hsec
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  obtain ⟨C, hC, hCs⟩ := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  let Λ' : ℕ → ℝ := fun b => if b ≤ I.G.V.N - 2 then I.Λ b else 0
  have hΛ' : ∀ b, 0 ≤ Λ' b := fun b => by
    by_cases hb : b ≤ I.G.V.N - 2
    · simp only [Λ', hb, ↓reduceIte]; exact I.Λ_nonneg hb
    · simp only [Λ', hb, ↓reduceIte, le_refl]
  have hΛ0 : Λ' 0 < 1 := by
    simp only [Λ', Nat.zero_le, ↓reduceIte, I.Λ_zero, zero_lt_one]
  have hΛ1 : Λ' 1 < 1 := by
    by_cases h1 : 1 ≤ I.G.V.N - 2
    · simp only [Λ', h1, ↓reduceIte]; exact I.Λ_one_lt
    · simp only [Λ', h1, ↓reduceIte, zero_lt_one]
  have hnorm := RelCocycle.normRates_congr (Λ := I.Λ) (Λ' := Λ') _ _
    (fun b hb => by simp only [Λ', hb, ↓reduceIte])
    (Cover.normRates_backwardClass_of_oseledets I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F
      hF ⟨∅, Or.inl rfl⟩ O ν hU hgoodν Cb hCb (fun j a => hH a j))
  have h0 : SL2.aSL 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SL2.aSL, SL2.a]
  have hνν : backwardClass ν ν := ⟨0, le_rfl, by
    have e : (fun x : unitAreaLocus A => SL2.aSL (-0) • x) = id :=
      funext fun x => by rw [neg_zero, h0, one_smul]; rfl
    rw [e, Measure.map_id]⟩
  exact ae_yperpRate hg hκ I (backwardClass ν)
    (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) hC
    (by rintro ρ ⟨s, hs, rfl⟩; exact hCs s hs) Λ' hΛ' hnorm hΛ0 hΛ1 hdr hrow ν hνν hgoodν

open SectionToBox in
/-- **One rate in (5.4) for almost every label**: the hypothesis `YperpUnif` of the step `r = 1`,
`α ≥ 0` for the labels, from the statement for `ν` (`ae_yperpRate_of_inputs`) and `ν = ∫ lab z
dν(z)`
(Definition 2.4).  The rate does not depend on the label. -/
theorem ae_yperpUnif_label {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlabm : Measurable lab) (hbind : ν = ν.bind lab) {κr : ℝ}
    (h : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → YperpRate I.G κr p) :
    ∀ᵐ z ∂ν, YperpUnif I (lab z) κr := by
  filter_upwards [ae_ae_of_bind ν lab hlabm hbind h] with z hz
  exact (StratumCharts.ae_lift_of_ae I.G (lab z) hz).mono fun q hq => hq q rfl

end Inputs

end Sat6L717
end Thm18
end RationalBilliards
