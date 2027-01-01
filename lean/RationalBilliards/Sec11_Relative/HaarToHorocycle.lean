/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.FlatBundle

/-!
# Remark 11.3: from Haar measure to the horocycle

`hhoro_of_cell`: the essential span over the group equals the one over the horocycle (Remark 11.3,
tex 4537–4632), because the lower space `N` is carried along every lower triangular element at
points whose forward integrals are sublinear (`ae_sublinear_of_moment`), and the open cell has full
Haar measure. Used for Lemma 11.4 (tex 4661–4691).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Top17

open Dynamics Moduli Thm18 StratumRel RelDirections StageRelV6 StageRelV7

open Dynamics Moduli Thm18 StratumRel RelDirections StageRelV6 StageRelV7

/-! ### The open cell `± a_t ū_r u_s` -/

/-- the central sign `±1` -/
def sgnSL (ε : Bool) : SL(2, ℝ) := if ε then -1 else 1

/-- the lower triangular element `± a_t ū_r` -/
noncomputable def lowSL (ε : Bool) (t r : ℝ) : SL(2, ℝ) := sgnSL ε * SL2.aSL t * SL2.ubarSL r

/-- the Bruhat-type coordinates of the open cell: `(t, r, s) ↦ ± a_t ū_r u_s` -/
noncomputable def cellSL (ε : Bool) (p : ℝ × ℝ × ℝ) : SL(2, ℝ) :=
  lowSL ε p.1 p.2.1 * SL2.uSL p.2.2

lemma sgnSL_comm (ε : Bool) (g : SL(2, ℝ)) : sgnSL ε * g = g * sgnSL ε := by
  cases ε
  · simp [sgnSL]
  · simp only [sgnSL, ite_true]; exact SL2.neg_one_mul_comm g

/-- conjugation by the forward diagonal flow contracts the lower unipotent part -/
lemma aSL_mul_lowSL (k : ℝ) (ε : Bool) (t r : ℝ) :
    SL2.aSL k * lowSL ε t r = lowSL ε t (Real.exp (-(2 * k)) * r) * SL2.aSL k := by
  have h := SL2.aSL_neg_mul_ubarSL_comm (-k) r
  rw [neg_neg, show 2 * -k = -(2 * k) by ring] at h
  simp only [lowSL]
  rw [← mul_assoc, ← mul_assoc, ← sgnSL_comm, mul_assoc (sgnSL ε), SL2.aSL_mul, add_comm,
    ← SL2.aSL_mul, mul_assoc, mul_assoc, h, ← mul_assoc, ← mul_assoc]

lemma continuous_ubarSL : Continuous SL2.ubarSL := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [SL2.ubar] <;> fun_prop

lemma continuous_cellSL (ε : Bool) : Continuous (cellSL ε) := by
  unfold cellSL lowSL
  exact ((continuous_const.mul (SL2.continuous_aSL.comp continuous_fst)).mul
    (continuous_ubarSL.comp (continuous_fst.comp continuous_snd))).mul
    (SL2.continuous_uSL.comp (continuous_snd.comp continuous_snd))

lemma sz_sgnSL (ε : Bool) : RelFlat.sz (sgnSL ε) = 1 := by
  cases ε
  · exact RelFlat.sz_one
  · simp [sgnSL, RelFlat.sz, RelFlat.szM]

lemma sz_ubarSL (r : ℝ) : RelFlat.sz (SL2.ubarSL r) = 1 + |r| := by
  simp only [RelFlat.sz, RelFlat.szM, SL2.ubarSL, SL2.ubar, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    abs_one, abs_zero]
  have h := abs_nonneg r
  rw [add_zero, zero_add, max_eq_right (by linarith : (1 : ℝ) ≤ |r| + 1),
    max_eq_left (by linarith : (1 : ℝ) ≤ 1 + |r|), add_comm |r| 1, max_self]

lemma sz_lowSL_le (ε : Bool) (t r : ℝ) :
    RelFlat.sz (lowSL ε t r) ≤ Real.exp |t| * (1 + |r|) := by
  have ha : RelFlat.sz (SL2.aSL t) ≤ Real.exp |t| := by
    rw [RelFlat.sz_aSL]
    exact max_le (Real.exp_le_exp.2 (le_abs_self t)) (Real.exp_le_exp.2 (neg_le_abs t))
  calc RelFlat.sz (lowSL ε t r)
      ≤ RelFlat.sz (sgnSL ε * SL2.aSL t) * RelFlat.sz (SL2.ubarSL r) := RelFlat.sz_mul _ _
    _ ≤ (RelFlat.sz (sgnSL ε) * RelFlat.sz (SL2.aSL t)) * RelFlat.sz (SL2.ubarSL r) :=
        mul_le_mul_of_nonneg_right (RelFlat.sz_mul _ _) (by rw [sz_ubarSL]; positivity)
    _ ≤ _ := by
        rw [sz_sgnSL, one_mul, sz_ubarSL]
        exact mul_le_mul_of_nonneg_right ha (by positivity)

/-! ### Alternating forms on frames of one subspace -/

lemma alt_eq_zero_of_mem_span {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (a : V [⋀^Fin n]→ₗ[ℝ] ℝ) {v w : Fin n → V} (hv : LinearIndependent ℝ v)
    (hw : ∀ i, w i ∈ Submodule.span ℝ (Set.range v)) (h0 : a v = 0) : a w = 0 := by
  set W := Submodule.span ℝ (Set.range v)
  let e := Module.Basis.span hv
  let a' := a.compLinearMap W.subtype
  have hae := AlternatingMap.eq_smul_basis_det e a'
  have h1 : a' e = 0 := by
    have : (fun i => W.subtype (e i)) = v := by
      funext i; simp [e, Module.Basis.span_apply]
    rw [AlternatingMap.compLinearMap_apply]
    exact (congrArg a this).trans h0
  have h2 : a w = a' (fun i => ⟨w i, hw i⟩) := by
    simp only [a', AlternatingMap.compLinearMap_apply]; rfl
  rw [h2, hae, h1, zero_smul, zero_apply]

/-! ### Sublinear growth of the logarithmic systole along integer times (Markov, Borel–Cantelli) -/

/-- **Sublinearity from the uniform exponential moment** ("the affine systole moment and
summability at integer times", tex 4612–4613): if `∫ e^{p f_k} dμ ≤ M` for all `k`, then for
`μ`-almost every `x` and every `j` there is `C` with `f_k(x) ≤ C + k/(j+1)` for all `k`. -/
theorem ae_sublinear_of_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (hf : ∀ k, Measurable (f k)) {pm : ℝ} (hpm : 0 < pm) {Mm : ℝ≥0∞}
    (hMm : Mm ≠ ⊤) (hmom : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (pm * f k x)) ∂μ ≤ Mm) :
    ∀ᵐ x ∂μ, ∀ j : ℕ, ∃ C : ℝ, ∀ k : ℕ, f k x ≤ C + ((j : ℝ) + 1)⁻¹ * k := by
  rw [ae_all_iff]
  intro j
  set δ : ℝ := ((j : ℝ) + 1)⁻¹ with hδdef
  have hδ : 0 < δ := inv_pos.2 (by positivity)
  set s : ℕ → Set Ω := fun k => {x | δ * k < f k x}
  have hs : ∀ k : ℕ, μ (s k) ≤ Mm * ENNReal.ofReal (Real.exp ((k : ℝ) * (-(pm * δ)))) := by
    intro k
    set e := ENNReal.ofReal (Real.exp (pm * (δ * k)))
    have he0 : e ≠ 0 := by simp [e, Real.exp_pos]
    have hetop : e ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsub : s k ⊆ {x | e ≤ ENNReal.ofReal (Real.exp (pm * f k x))} := by
      intro x hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (le_of_lt hx) hpm.le))
    have hm := mul_meas_ge_le_lintegral₀ (μ := μ)
      (f := fun x => ENNReal.ofReal (Real.exp (pm * f k x)))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hf k)))).aemeasurable e
    have h0 : e * μ (s k) ≤ e * μ {x | e ≤ ENNReal.ofReal (Real.exp (pm * f k x))} := by
      gcongr
    have h1 : e * μ (s k) ≤ Mm := (h0.trans hm).trans (hmom k)
    have h2 : μ (s k) ≤ Mm / e := (ENNReal.le_div_iff_mul_le (Or.inl he0) (Or.inl hetop)).2
      (by rw [mul_comm]; exact h1)
    refine h2.trans (le_of_eq ?_)
    rw [div_eq_mul_inv]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
    congr 2
    ring
  have hsum : ∑' k, μ (s k) ≠ ⊤ := by
    have hsm : Summable fun k : ℕ => Real.exp ((k : ℝ) * (-(pm * δ))) :=
      Real.summable_exp_nat_mul_iff.2 (by nlinarith)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hs)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
      hsm]
    exact ENNReal.mul_ne_top hMm ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with x hx
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hx
  refine ⟨∑ k ∈ Finset.range N₀, |f k x|, fun k => ?_⟩
  have hC : 0 ≤ ∑ k ∈ Finset.range N₀, |f k x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hk0 : 0 ≤ δ * k := mul_nonneg hδ.le (Nat.cast_nonneg k)
  by_cases hk : N₀ ≤ k
  · have := hN₀ k hk
    simp only [s, mem_ofPred_eq, not_lt] at this
    linarith
  · have h1 : |f k x| ≤ ∑ k ∈ Finset.range N₀, |f k x| :=
      Finset.single_le_sum (f := fun k => |f k x|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (lt_of_not_ge hk))
    linarith [le_abs_self (f k x)]

/-! ### The forward contracting space is carried along the lower triangular group -/

section Fwd

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

lemma linearIndependent_relNfr (G : Cover (g := g) (κ := κ) μ) (n : ℕ) {x : unitAreaLocus A}
    (hx : x ∈ relGood G n) : LinearIndependent ℝ (relNfr G n x) := by
  have hx' : Module.finrank ℝ (fwdSub G x) = n := hx
  refine linearIndependent_iff_card_eq_finrank_span.2 ?_
  rw [Set.finrank, span_relNfr G n hx, hx', Fintype.card_fin]

lemma relNfr_mem (G : Cover (g := g) (κ := κ) μ) (n : ℕ) {x : unitAreaLocus A}
    (hx : x ∈ relGood G n) (i : Fin n) : relNfr G n x i ∈ fwdSub G x := by
  rw [← span_relNfr G n hx]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- **The forward characterization carries `N` along `±a_t ū_r`** (Remark 11.3, tex 4609–4614:
"For a fixed lower triangular element `h`, `a_t h a_{-t}` stays bounded for `t ≥ 0`.  Distortion
in the relative bundle along this comparison is subexponential for almost every affine base
point, by the polynomial systole bound of Lemma 5.2, the affine systole moment and summability
at integer times.  Thus forward exponential decay characterizes the same transported subspace at
both points").  At a good point `y` along whose forward integer orbit the logarithmic systole
`ℓr` grows sublinearly, `M(b, y) N_y ⊆ N_{b y}` for every `b = ±a_t ū_r`; the distortion
`M(a_k b a_{-k}, a_k y)` is bounded by the (G) bound `hMg` (Lemma 5.2 / tex 4645–4646). -/
theorem map_fwdSub_le (G : Cover (g := g) (κ := κ) μ) (ℓr : unitAreaLocus A → ℝ) {C₁ q₁ : ℝ}
    (hq₁ : 0 ≤ q₁)
    (hMg : ∀ (h : SL(2, ℝ)), ∀ z ∈ G.good, ∀ w : Vrel G,
      ‖relArel G h z w‖ ≤ C₁ * Real.exp (q₁ * ℓr z) * RelFlat.sz h ^ 3 * ‖w‖)
    {y : unitAreaLocus A} (hy : y ∈ G.good)
    (hD : ∀ j : ℕ, ∃ C : ℝ, ∀ k : ℕ, ℓr (SL2.aSL (k : ℝ) • y) ≤ C + ((j : ℝ) + 1)⁻¹ * k)
    (ε : Bool) (t r : ℝ) :
    (fwdSub G y).map (relArel G (lowSL ε t r) y : Vrel G →ₗ[ℝ] Vrel G) ≤
      fwdSub G (lowSL ε t r • y) := by
  rintro _ ⟨v, ⟨δ, hδ, C, hv⟩, rfl⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < δ / (2 * (q₁ + 1)) by positivity)
  obtain ⟨Cℓ, hCℓ⟩ := hD j
  set S : ℝ := Real.exp |t| * (1 + |r|) with hS
  have hS0 : 0 ≤ S := by positivity
  have hjq : q₁ * ((j : ℝ) + 1)⁻¹ ≤ δ / 2 := by
    have hj' : ((j : ℝ) + 1)⁻¹ < δ / (2 * (q₁ + 1)) := by rw [inv_eq_one_div]; exact hj
    have hinv0 : 0 ≤ ((j : ℝ) + 1)⁻¹ := by positivity
    have : (q₁ + 1) * ((j : ℝ) + 1)⁻¹ ≤ δ / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hj'
      nlinarith
    nlinarith
  refine ⟨δ / 2, half_pos hδ, |C₁| * Real.exp (q₁ * Cℓ) * S ^ 3 * |C|, fun k => ?_⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [LinearEquiv.coe_toLinearMap]
  rw [← relArel_mul, aSL_mul_lowSL, relArel_mul]
  set c := lowSL ε t (Real.exp (-(2 * (k : ℝ))) * r)
  have hgood : SL2.aSL (k : ℝ) • y ∈ G.good := (G.smul_mem_good_iff _ _).2 hy
  have h1 := hMg c _ hgood (relArel G (SL2.aSL (k : ℝ)) y v)
  have hsz : RelFlat.sz c ^ 3 ≤ S ^ 3 := by
    refine pow_le_pow_left₀ (le_trans zero_le_one (RelFlat.one_le_sz c)) ?_ 3
    refine (sz_lowSL_le ε t _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have he : Real.exp (-(2 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have := mul_le_mul_of_nonneg_right he (abs_nonneg r)
    linarith
  have hℓ : Real.exp (q₁ * ℓr (SL2.aSL (k : ℝ) • y)) ≤
      Real.exp (q₁ * Cℓ) * Real.exp (δ / 2 * k) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hCℓ k) hq₁
    nlinarith
  have hv' : ‖relArel G (SL2.aSL (k : ℝ)) y v‖ ≤ |C| * Real.exp (-(δ * k)) :=
    (hv k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have hsz0 : 0 ≤ RelFlat.sz c ^ 3 := by
    have := RelFlat.one_le_sz c; positivity
  calc _ ≤ C₁ * Real.exp (q₁ * ℓr (SL2.aSL (k : ℝ) • y)) * RelFlat.sz c ^ 3 *
        ‖relArel G (SL2.aSL (k : ℝ)) y v‖ := h1
    _ ≤ |C₁| * (Real.exp (q₁ * Cℓ) * Real.exp (δ / 2 * k)) * S ^ 3 *
        (|C| * Real.exp (-(δ * k))) := by
        have e1 : C₁ * Real.exp (q₁ * ℓr (SL2.aSL (k : ℝ) • y)) * RelFlat.sz c ^ 3 *
            ‖relArel G (SL2.aSL (k : ℝ)) y v‖ ≤
            |C₁| * Real.exp (q₁ * ℓr (SL2.aSL (k : ℝ) • y)) * RelFlat.sz c ^ 3 *
            ‖relArel G (SL2.aSL (k : ℝ)) y v‖ := by
          gcongr
          · exact le_abs_self C₁
        refine e1.trans ?_
        gcongr
    _ = |C₁| * Real.exp (q₁ * Cℓ) * S ^ 3 * |C| * Real.exp (-(δ / 2 * k)) := by
        rw [show Real.exp (-(δ / 2 * k)) = Real.exp (δ / 2 * k) * Real.exp (-(δ * k)) by
          rw [← Real.exp_add]; congr 1; ring]
        ring

/-- the frames `Φ_x(b u)` and `Φ_x(u)` span the same subspace when `N` is carried by `b` -/
theorem alt_PhiH_iff (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (x : unitAreaLocus A)
    (b u : SL(2, ℝ)) (hy : u • x ∈ relGood G n) (hby : b • u • x ∈ relGood G n)
    (heq : fwdSub G (b • u • x) =
      (fwdSub G (u • x)).map (relArel G b (u • x) : Vrel G →ₗ[ℝ] Vrel G))
    (a : Vrel G [⋀^Fin n]→ₗ[ℝ] ℝ) :
    a (PhiH G n x (b * u)) = 0 ↔ a (PhiH G n x u) = 0 := by
  set y := u • x
  set a' := a.compLinearMap ((relArel G u x).symm : Vrel G →ₗ[ℝ] Vrel G)
  set F₁ : Fin n → Vrel G := fun k => (relArel G b y).symm (relNfr G n (b • y) k)
  have h1 : PhiH G n x (b * u) = fun k => (relArel G u x).symm (F₁ k) := by
    funext k
    simp only [PhiH, F₁, y]
    apply (relArel G (b * u) x).injective
    rw [LinearEquiv.apply_symm_apply, relArel_mul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, mul_smul]
  have e1 : a (PhiH G n x (b * u)) = a' F₁ := by
    rw [h1, AlternatingMap.compLinearMap_apply]; rfl
  have e2 : a (PhiH G n x u) = a' (relNfr G n y) := by
    rw [AlternatingMap.compLinearMap_apply]; rfl
  have hF₁ : LinearIndependent ℝ F₁ :=
    (linearIndependent_relNfr G n hby).map' ((relArel G b y).symm : Vrel G →ₗ[ℝ] Vrel G)
      (LinearEquiv.ker _)
  have hF₁mem : ∀ k, F₁ k ∈ fwdSub G y := by
    intro k
    have hm := relNfr_mem G n hby k
    rw [heq] at hm
    obtain ⟨v, hv, hve⟩ := hm
    simp only [F₁, ← hve, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact hv
  have hspan1 : Submodule.span ℝ (Set.range F₁) = fwdSub G y := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hF₁mem k)
    · rw [finrank_span_eq_card hF₁, Fintype.card_fin]
      exact hy.symm
  have hspan2 := span_relNfr G n hy
  rw [e1, e2]
  constructor
  · intro h0
    refine alt_eq_zero_of_mem_span a' hF₁ (fun i => ?_) h0
    rw [hspan1]; exact relNfr_mem G n hy i
  · intro h0
    refine alt_eq_zero_of_mem_span a' (linearIndependent_relNfr G n hy) (fun i => ?_) h0
    rw [hspan2]; exact hF₁mem i

end Fwd

/-! ### Haar measure in the cell coordinates and the essential span -/

lemma ae_snd_snd_iff (P : ℝ → Prop) :
    (∀ᵐ p : ℝ × ℝ × ℝ ∂volume, P p.2.2) ↔ ∀ᵐ s : ℝ ∂volume, P s := by
  rw [ae_iff, ae_iff]
  have e : {p : ℝ × ℝ × ℝ | ¬ P p.2.2} = univ ×ˢ (univ ×ˢ {s | ¬ P s}) := by
    ext p; simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_univ]
  simp [ENNReal.top_ne_zero]

/-- **The essential span over the group equals the one over the horocycle** (Remark 11.3, tex
4566–4569: "multiplication of a lower triangular element by `u_s` gives the open Haar-conull
cell, with the central sign included.  Fubini's theorem gives this assertion"), for a frame
family `Φ` on `SL(2, ℝ)` whose generating lines at `± a_t ū_r u_s` and at `u_s` agree for almost
every `(t, r, s)`, and a measure `ηH` whose null sets are those of Lebesgue measure in the cell
coordinates (`hcell`, D: `ηH` is in the Haar class). -/
theorem essAnn_eq_of_cell {n d : ℕ} (Φ : SL(2, ℝ) → Fin n → (Fin d → ℝ)) (hΦ : Measurable Φ)
    (ηH : Measure SL(2, ℝ))
    (hcell : ∀ S : Set SL(2, ℝ), MeasurableSet S →
      (ηH S = 0 ↔ ∀ ε : Bool, (volume : Measure (ℝ × ℝ × ℝ)) (cellSL ε ⁻¹' S) = 0))
    (hfr : ∀ ε : Bool, ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, ∀ a : (Fin d → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ,
      a (Φ (cellSL ε p)) = 0 ↔ a (Φ (SL2.uSL p.2.2)) = 0) :
    essAnn ηH Φ = essAnn volume (fun s : ℝ => Φ (SL2.uSL s)) := by
  ext a
  show (∀ᵐ g ∂ηH, a (Φ g) = 0) ↔ (∀ᵐ s ∂volume, a (Φ (SL2.uSL s)) = 0)
  have hc : Continuous fun v : Fin n → (Fin d → ℝ) => a v :=
    a.toMultilinearMap.continuous_of_finiteDimensional
  have hm : Measurable fun g => a (Φ g) := hc.measurable.comp hΦ
  have hE : MeasurableSet {g | ¬ a (Φ g) = 0} :=
    (hm (measurableSet_singleton (0 : ℝ))).compl
  rw [ae_iff, hcell _ hE]
  have key : ∀ ε : Bool, (volume : Measure (ℝ × ℝ × ℝ)) (cellSL ε ⁻¹' {g | ¬ a (Φ g) = 0}) = 0
      ↔ ∀ᵐ s ∂volume, a (Φ (SL2.uSL s)) = 0 := by
    intro ε
    rw [← ae_snd_snd_iff (fun s => a (Φ (SL2.uSL s)) = 0)]
    change (∀ᵐ p ∂volume, a (Φ (cellSL ε p)) = 0) ↔ _
    exact Filter.eventually_congr ((hfr ε).mono fun p hp => hp a)
  simp only [key, forall_const]

/-! ### Remark 11.3: the horocycle reduction (`hhoro`) -/

section Horo

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the good points of Remark 11.3: `N` of dimension `n`, single-branch, and sublinear growth of
the logarithmic systole along the forward integer orbit -/
def GoodPt (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (ℓr : unitAreaLocus A → ℝ)
    (y : unitAreaLocus A) : Prop :=
  y ∈ relGood G n ∧ y ∈ G.good ∧
    ∀ j : ℕ, ∃ C : ℝ, ∀ k : ℕ, ℓr (SL2.aSL (k : ℝ) • y) ≤ C + ((j : ℝ) + 1)⁻¹ * k

/-- Fubini over the cell: for an invariant measure and a measurable conull set `G₁`, almost every
`x` has `u_s x ∈ G₁` and `± a_t ū_r u_s x ∈ G₁` for almost every `(t, r, s)` -/
theorem ae_ae_cell_mem [IsProbabilityMeasure μ]
    (hinv : ∀ h : SL(2, ℝ), μ.map (fun x => h • x) = μ) {G₁ : Set (unitAreaLocus A)}
    (hG₁m : MeasurableSet G₁) (hG₁ : μ G₁ᶜ = 0) :
    ∀ᵐ x ∂μ, ∀ ε : Bool, ∀ᵐ p : ℝ × ℝ × ℝ ∂volume,
      SL2.uSL p.2.2 • x ∈ G₁ ∧ cellSL ε p • x ∈ G₁ := by
  have hnull : ∀ h : SL(2, ℝ), μ ((fun x => h • x) ⁻¹' G₁ᶜ) = 0 := by
    intro h
    rw [← Measure.map_apply (continuous_const_smul h).measurable hG₁m.compl, hinv h]
    exact hG₁
  refine ae_all_iff.2 fun ε => ?_
  have c1 : Continuous fun q : unitAreaLocus A × (ℝ × ℝ × ℝ) => SL2.uSL q.2.2.2 • q.1 :=
    (SL2.continuous_uSL.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).smul
      continuous_fst
  have c2 : Continuous fun q : unitAreaLocus A × (ℝ × ℝ × ℝ) => cellSL ε q.2 • q.1 :=
    ((continuous_cellSL ε).comp continuous_snd).smul continuous_fst
  have hmeas : MeasurableSet {q : unitAreaLocus A × (ℝ × ℝ × ℝ) |
      SL2.uSL q.2.2.2 • q.1 ∈ G₁ ∧ cellSL ε q.2 • q.1 ∈ G₁} :=
    (c1.measurable hG₁m).inter (c2.measurable hG₁m)
  rw [Measure.ae_ae_comm (p := fun x p => SL2.uSL p.2.2 • x ∈ G₁ ∧ cellSL ε p • x ∈ G₁)
    hmeas]
  refine Eventually.of_forall fun p => ?_
  rw [ae_iff]
  refine measure_mono_null (t := (fun x => SL2.uSL p.2.2 • x) ⁻¹' G₁ᶜ ∪
    (fun x => cellSL ε p • x) ⁻¹' G₁ᶜ) ?_
    (measure_union_null (hnull _) (hnull _))
  intro x hx
  simp only [mem_ofPred_eq, not_and_or] at hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr hx

/-- the pointwise step: at good points `u_s x` and `± a_t ū_r u_s x`, the generating lines at
`± a_t ū_r u_s` and `u_s` vanish together under every alternating form -/
theorem alt_PhiH_cell_iff (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (ℓr : unitAreaLocus A → ℝ)
    {C₁ q₁ : ℝ} (hq₁ : 0 ≤ q₁)
    (hMg : ∀ (h : SL(2, ℝ)), ∀ z ∈ G.good, ∀ w : Vrel G,
      ‖relArel G h z w‖ ≤ C₁ * Real.exp (q₁ * ℓr z) * RelFlat.sz h ^ 3 * ‖w‖)
    (x : unitAreaLocus A) (ε : Bool) (t r s : ℝ) (hy : GoodPt G n ℓr (SL2.uSL s • x))
    (hby : GoodPt G n ℓr (lowSL ε t r • SL2.uSL s • x)) (a : Vrel G [⋀^Fin n]→ₗ[ℝ] ℝ) :
    a (PhiH G n x (lowSL ε t r * SL2.uSL s)) = 0 ↔ a (PhiH G n x (SL2.uSL s)) = 0 := by
  obtain ⟨hyN, hyg, hyD⟩ := hy
  have hle := map_fwdSub_le G ℓr hq₁ hMg hyg hyD ε t r
  have heq : (fwdSub G (SL2.uSL s • x)).map
      (relArel G (lowSL ε t r) (SL2.uSL s • x) : Vrel G →ₗ[ℝ] Vrel G) =
      fwdSub G (lowSL ε t r • SL2.uSL s • x) := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearEquiv.finrank_map_eq]
    exact hyN.trans hby.1.symm
  exact alt_PhiH_iff G n x (lowSL ε t r) (SL2.uSL s) hyN hby.1 heq.symm a

/-- **Remark 11.3 (the reduction of the essential span from Haar measure to the horocycle),
derived.**  For the affine measure `μ` (`hinv`, D) and the generating frames `Φ_x(g) =
A(g, x)⁻¹ N_{g x}` of the essential span (`PhiH`, with `N = fwdSub` the forward contracting
space of the relative cocycle):
`∀ᵐ x ∂μ, essAnn ηH (Φ_x) = essAnn volume (s ↦ Φ_x(u_s))`.

Proof (the paper's): `N` has dimension `n` almost everywhere (`O.hdim`, Oseledets); the
logarithmic systole `ℓr` grows sublinearly along almost every forward integer orbit
(`ae_sublinear_of_moment`, from the systole moment `hmom`: Markov and Borel–Cantelli); at such
points `N` is carried along every `± a_t ū_r` (`map_fwdSub_le`, the forward characterization with
the distortion bound `hMg`), and equality follows from the dimensions; by invariance of `μ` and
Fubini (`ae_ae_cell_mem`), for almost every `x` and almost every `(t, r, s)` both `u_s x` and
`± a_t ū_r u_s x` are such points, so the generating lines at `± a_t ū_r u_s` and at `u_s` agree
(`alt_PhiH_cell_iff`); the open cell is Haar-conull with Lebesgue null sets (`hcell`), which
gives the claim (`essAnn_eq_of_cell`). -/
theorem hhoro_of_cell (G : Cover (g := g) (κ := κ) μ) [IsProbabilityMeasure μ] (n d₀ : ℕ)
    (Λ : ℝ) (O : OseledetsRelX G μ n d₀ Λ)
    (hinv : ∀ h : SL(2, ℝ), μ.map (fun x => h • x) = μ)
    (ℓr : unitAreaLocus A → ℝ) (hℓr : ∀ k : ℕ, Measurable fun x => ℓr (SL2.aSL k • x))
    {pm : ℝ} (hpm : 0 < pm) {Mm : ℝ≥0∞} (hMm : Mm ≠ ⊤)
    (hmom : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (pm * ℓr (SL2.aSL k • x))) ∂μ ≤ Mm)
    {C₁ q₁ : ℝ} (hq₁ : 0 ≤ q₁)
    (hMg : ∀ (h : SL(2, ℝ)), ∀ z ∈ G.good, ∀ w : Vrel G,
      ‖relArel G h z w‖ ≤ C₁ * Real.exp (q₁ * ℓr z) * RelFlat.sz h ^ 3 * ‖w‖)
    (ηH : Measure SL(2, ℝ))
    (hcell : ∀ S : Set SL(2, ℝ), MeasurableSet S →
      (ηH S = 0 ↔ ∀ ε : Bool, (volume : Measure (ℝ × ℝ × ℝ)) (cellSL ε ⁻¹' S) = 0))
    (hΦm : Measurable fun p : unitAreaLocus A × SL(2, ℝ) => PhiH G n p.1 p.2) :
    ∀ᵐ x ∂μ, essAnn ηH (PhiH G n x) =
      essAnn volume (fun s : ℝ => PhiH G n x (SL2.uSL s)) := by
  have hP : ∀ᵐ y ∂μ, GoodPt G n ℓr y := by
    filter_upwards [O.hdim, RelFlat.ae_good G,
      ae_sublinear_of_moment μ (fun k x => ℓr (SL2.aSL (k : ℝ) • x)) hℓr hpm hMm hmom]
      with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨T, hTsup, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have hG₁P : ∀ y ∈ Tᶜ, GoodPt G n ℓr y := fun y hy => by
    by_contra hc; exact hy (hTsup hc)
  have hT0' : μ Tᶜᶜ = 0 := by rw [compl_compl]; exact hT0
  have hΦx : ∀ x, Measurable fun h : SL(2, ℝ) => PhiH G n x h := fun x => by
    have h1 : Measurable fun h : SL(2, ℝ) => ((x, h) : unitAreaLocus A × SL(2, ℝ)) :=
      measurable_const.prodMk measurable_id
    have h2 := hΦm.comp h1
    simp only [Function.comp_def] at h2
    exact h2
  filter_upwards [ae_ae_cell_mem hinv hTm.compl hT0'] with x hx
  refine essAnn_eq_of_cell (PhiH G n x) (hΦx x) ηH hcell fun ε => (hx ε).mono fun p hp a => ?_
  have hby : lowSL ε p.1 p.2.1 • SL2.uSL p.2.2 • x ∈ Tᶜ := by
    rw [← mul_smul]; exact hp.2
  exact alt_PhiH_cell_iff G n ℓr hq₁ hMg x ε p.1 p.2.1 p.2.2 (hG₁P _ hp.1) (hG₁P _ hby) a

end Horo

end Top17

end RationalBilliards
