/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DepthChange
import RationalBilliards.Sec09_Counting.ReturnMatrixContinuation
import RationalBilliards.Sec09_Counting.DiscreteIncidence
import RationalBilliards.Sec08_Matching.DepthConfiguration
import RationalBilliards.Sec08_Matching.QuotientLateVisits

/-!
# The terminal ends over a compact set

Paper, tex 1948–1952, 3154–3165, 3188, 2943–2955.  At the retained sources of a discrete stage
the
terminal point lies in a compact set of the base.  Proved there, with one constant, in the flat
frame
of the marked lift (`EndC`):

* (a) Hodge norm `≤ C` flat norm (tex 1950–1951);
* (b) the terminal representative is `≤ C e^{t_F}` (the bound of `p = T q_j/b_j`, tex 3162–3163);
* (c) the terminal second row is bounded below: `Ω(x, y) = 1` (tex 777);
* (d) "its angle with `𝖫` is bounded away from zero" (tex 3163–3165): `G_Y ⊂ span(πx, πy)^⊥`, so
  the coefficient of `πy` is `Ω(πx, u + t πy)`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StageTestsV4 StratumDisc2 Sat8Depth FlatGr Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
open Sat10Inc GeomAtlas MixedCase Sat13Disc Sat11Com Sat9Box

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
  {r : ℕ} {hr : r + 1 ≤ I.G.V.N - 2} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

lemma eucl_le_sup {n : ℕ} (v : Fin n → ℝ) : eucl v ≤ (n + 1) * ‖v‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : v ⬝ᵥ v ≤ n * ‖v‖ ^ 2 := by
    calc v ⬝ᵥ v ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have h := norm_le_pi_norm v i
          have h2 : v i * v i = ‖v i‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs, sq]
          rw [h2]
          exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by simp
  refine h1.trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (sq_nonneg _)

/-- (e) **the flat transport from a visit to the present, both over a compact set** (tex 3188) -/
theorem exists_tr_bound (GD : GeomData I) (hlb : SysLB 𝔐 μ) (C₀ : Set (unitAreaLocus A))
    (hC₀ : IsCompact C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (ω : unitAreaLocus A), ω ∈ I.G.good →
      ω ∈ C₀ → SL2.aSL (-(j : ℝ)) • ω ∈ C₀ → ∀ u, eucl (flatTr I.G j 0 ω *ᵥ u) ≤
        C * Real.exp j * eucl u := by
  obtain ⟨L, hL, hsec⟩ := GD.sec_bdd C₀ hC₀
  obtain ⟨C, hC, hT⟩ := exists_transport hlb I.G I.shear hL
  have hTB : TransBd I.G L C := ⟨hC, fun t ht z hz γ hγ v => hT t ht z hz γ (Or.inl hγ) v⟩
  obtain ⟨Pa, hPa, hPb⟩ := exists_ρabs_bound I.G
  refine ⟨(I.G.V.N + 1) * (Pa * (C + 1)), by positivity, fun j ω hg h0 h1 u => ?_⟩
  have e0 : SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := by
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
  have hz0 : I.G.sec (SL2.aSL (-((0 : ℕ) : ℝ)) • ω) ∈ L := by rw [e0]; exact hsec _ h0 hg.2
  have hz1 : I.G.sec (SL2.aSL (-((0 + j : ℕ) : ℝ)) • ω) ∈ L := by
    rw [Nat.zero_add]; exact hsec _ h1 ((I.G.smul_mem_support_iff _ _).2 hg.2)
  have hbd := gint_bound hTB hg hz0 hz1
  rw [Nat.zero_add] at hbd
  set γ := γint I.G 0 j ω with hγ
  have hγ2 : ∀ v, ‖I.G.ρ γ⁻¹ v‖ ≤ (C + 1) * Real.exp j * ‖v‖ := fun v => by
    have h5 := (hbd (I.G.ρ γ⁻¹ v)).2
    have h6 : I.G.ρ γ (I.G.ρ γ⁻¹ v) = v := by
      show (I.G.ρ γ * I.G.ρ γ⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [h6] at h5
    exact h5.trans (le_of_eq (by ring))
  have h7 : ‖flatTr I.G j 0 ω *ᵥ u‖ ≤ Pa * ((C + 1) * Real.exp j) * ‖u‖ :=
    hPb γ⁻¹ _ (by positivity) hγ2 u
  refine (eucl_le_sup _).trans ?_
  calc ((I.G.V.N : ℝ) + 1) * ‖flatTr I.G j 0 ω *ᵥ u‖ ≤
        (I.G.V.N + 1) * (Pa * ((C + 1) * Real.exp j) * eucl u) := by
        refine mul_le_mul_of_nonneg_left (h7.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (Sat9Len.norm_le_eucl u) (by positivity)
    _ = _ := by ring

/-- **the terminal ends over `C₀`**, with one constant (head of the file, (a)–(e)) -/
def EndC (T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) P Kr)
    (C₀ : Set (unitAreaLocus A)) (C : ℝ≥0) : Prop :=
  (∀ ω ∈ T.H 0, ω ∈ C₀ → (∀ u : Fin I.G.V.N → ℝ, nHod I.G 0 ω u ≤ C * eucl u) ∧
    eucl (flatRep I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) 0 ω) ≤
      C * Real.exp (T.tF ω) ∧
    1 ≤ C * eucl (I.G.V.absP (rows I.G 0 ω).2) ∧
    ∀ u ∈ T.Gp (PlaqueAtlasT.earlyPt P 0 ω).1, ∀ t : ℝ,
      eucl u + eucl (t • I.G.V.absP (rows I.G 0 ω).2) ≤
        C * eucl (u + t • I.G.V.absP (rows I.G 0 ω).2)) ∧
  ∀ (j : ℕ), ∀ ω ∈ T.H j, ω ∈ C₀ → SL2.aSL (-(j : ℝ)) • ω ∈ C₀ → ∀ u,
    eucl (flatTr I.G j 0 ω *ᵥ u) ≤ C * Real.exp j * eucl u

theorem exists_endC (GD : GeomData I) (hlb : SysLB 𝔐 μ)
    (hπ : ∀ k hk ω, piB FI k (Fl k hk ω).1 = ω)
    (T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) P Kr)
    (C₀ : Set (unitAreaLocus A)) (hC₀ : IsCompact C₀) : ∃ C : ℝ≥0, EndC T C₀ C := by
  obtain ⟨L, hL, hLs⟩ := GD.sec_bdd C₀ hC₀
  obtain ⟨C, hC, hq⟩ := Sat10Mix.exists_quad_bounds_of hL (fun q => I.G.hodgeG q) I.G.hodgeG_cont
    fun q v hv => by
      rw [← Sat10Mix.hL_quad]
      refine RelFlat.dot_self_pos fun h0 => hv ?_
      have h1 := congrArg ((I.G.hL q)⁻¹ *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (I.G.isUnit_hL q)] using h1
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn
    (f := fun q => max (eucl (I.G.V.J.transpose *ᵥ I.G.V.absP (I.G.dev q).1))
      (eucl (I.G.V.absP (I.G.dev q).2)))
    (Continuous.continuousOn (((continuous_eucl.comp ((continuous_const.matrix_mulVec
      ((LinearMap.continuous_of_finiteDimensional I.G.V.absP).comp
        (continuous_fst.comp I.G.dev_cont)))))).max
      (continuous_eucl.comp ((LinearMap.continuous_of_finiteDimensional I.G.V.absP).comp
        (continuous_snd.comp I.G.dev_cont)))))
  obtain ⟨D, hD0, hD⟩ := exists_tr_bound GD hlb C₀ hC₀
  set B' := max B 1 with hB'
  have hB1 : 1 ≤ B' := le_max_right _ _
  have hC0 : 0 < C := by linarith
  set E := C * Real.exp T.Ct + (1 + 2 * (B' * B')) + D with hE
  have hE1 : C * Real.exp T.Ct ≤ E := by
    have : 0 ≤ B' * B' := by positivity
    rw [hE]; linarith
  have hE2 : 1 + 2 * (B' * B') ≤ E := by
    have := mul_pos hC0 (Real.exp_pos T.Ct)
    rw [hE]; linarith
  have hE3 : D ≤ E := by
    have := mul_pos hC0 (Real.exp_pos T.Ct)
    have : 0 ≤ B' * B' := by positivity
    rw [hE]; linarith
  have hE0 : 0 ≤ E := hD0.trans hE3
  have hBB : B' ≤ B' * B' := by nlinarith
  have hCt : 0 ≤ T.Ct ∨ T.H 0 = ∅ := by
    rcases (T.H 0).eq_empty_or_nonempty with h | ⟨x, -⟩
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (T.hCt x))
  refine ⟨E.toNNReal, ?_⟩
  unfold EndC
  rw [Real.coe_toNNReal _ hE0]
  refine ⟨fun ω hω hK => ?_, fun j ω hω h0 h1 u => (hD j ω (T.hHg j hω) h0 h1 u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE3 (Real.exp_pos _).le)
      (eucl_nonneg _))⟩
  have hCt0 : 0 ≤ T.Ct := hCt.resolve_right (Set.nonempty_of_mem hω).ne_empty
  have hCE : C ≤ E := (le_mul_of_one_le_right hC0.le (Real.one_le_exp hCt0)).trans hE1
  have hg := T.hHg 0 hω
  have e0 : SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := by
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
  have hz : I.G.sec (SL2.aSL (-((0 : ℕ) : ℝ)) • ω) ∈ L := by rw [e0]; exact hLs _ hK hg.2
  set q := I.G.sec (SL2.aSL (-((0 : ℕ) : ℝ)) • ω) with hqd
  set x := I.G.V.absP (I.G.dev q).1 with hx
  set y := I.G.V.absP (I.G.dev q).2 with hy
  have hr2 : I.G.V.absP (rows I.G 0 ω).2 = y := rfl
  rw [hr2]
  have hb := (le_abs_self _).trans (hB q hz)
  have hbx : eucl (I.G.V.J.transpose *ᵥ x) ≤ B' := ((le_max_left _ _).trans hb).trans (le_max_left _
      _)
  have hby : eucl y ≤ B' := ((le_max_right _ _).trans hb).trans (le_max_left _ _)
  have hpair : ∀ w, x ⬝ᵥ (I.G.V.J *ᵥ w) = (I.G.V.J.transpose *ᵥ x) ⬝ᵥ w := fun w => by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hxy : x ⬝ᵥ (I.G.V.J *ᵥ y) = 1 := by
    have h := I.G.dev_area q
    rwa [VModel.Ωf_apply] at h
  have hle : ∀ w, |x ⬝ᵥ (I.G.V.J *ᵥ w)| ≤ B' * eucl w := fun w => by
    rw [hpair]
    exact (RelPrefix58.abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right hbx (eucl_nonneg _))
  refine ⟨fun u => ?_, ?_, ?_, fun u hu t => ?_⟩
  · refine Real.sqrt_le_iff.2 ⟨mul_nonneg hE0 (eucl_nonneg _), ?_⟩
    refine ((hq q hz u).1).trans ?_
    rw [mul_pow, eucl_sq]
    refine mul_le_mul_of_nonneg_right ?_ (by rw [← eucl_sq]; positivity)
    nlinarith
  · have hv : nHod I.G 0 ω (flatRep I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) 0 ω) =
        eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) (τB FI ω)) := by
      rw [VisitFlag.flatRep_eq hg 0 (T.hpos 0 ω hω).2, nHod_frM, Abw_zero, one_mulVec]
    set v := flatRep I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) 0 ω with hvd
    have h1 : eucl v ≤ C * nHod I.G 0 ω v := by
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg hC0.le (nHod_nonneg _ _ _ _), ?_⟩
      have h4 := (hq q hz v).2
      have h5 : 0 ≤ v ⬝ᵥ (I.G.hodgeG q *ᵥ v) := by
        have : 0 ≤ v ⬝ᵥ v := by rw [← eucl_sq]; positivity
        exact (mul_nonneg_iff_of_pos_left hC0).1 (this.trans h4)
      rw [mul_pow, nHod, Real.sq_sqrt h5]
      exact h4.trans (mul_le_mul_of_nonneg_right (by nlinarith) h5)
    have h2 := (abs_le.1 (T.hCt ω)).1
    have h3 : nHod I.G 0 ω v ≤ Real.exp T.Ct * Real.exp (T.tF ω) := by
      rw [hv, ← Real.exp_add, ← Real.log_le_iff_le_exp (T.hpos 0 ω hω).1]
      linarith
    calc eucl v ≤ C * (Real.exp T.Ct * Real.exp (T.tF ω)) :=
          h1.trans (mul_le_mul_of_nonneg_left h3 hC0.le)
      _ = C * Real.exp T.Ct * Real.exp (T.tF ω) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hE1 (Real.exp_pos _).le
  · have h := hle y
    rw [hxy, abs_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (eucl_nonneg _))
  · have hUg : T.Gp (PlaqueAtlasT.earlyPt P 0 ω).1 =
        UB I FI Fl r (SL2.aSL (-((0 : ℕ) : ℝ)) • ω) :=
      (T.hGp 0 ω hω).unique (flatPlaneAt_UB I FI Fl hπ _ _)
    rw [hUg, mem_UB] at hu
    obtain ⟨c, rfl⟩ := hu
    set u := I.G.bframe (I.G.sec (SL2.aSL (-((0 : ℕ) : ℝ)) • ω)) *ᵥ
      (I.canonFrames FI Fl r (SL2.aSL (-((0 : ℕ) : ℝ)) • ω) *ᵥ c) with hud
    have h1 : x ⬝ᵥ (I.G.V.J *ᵥ u) = 0 := (I.G.bframe_perp q _).1
    have h2 : x ⬝ᵥ (I.G.V.J *ᵥ (u + t • y)) = t := by
      rw [mulVec_add, dotProduct_add, h1, mulVec_smul, dotProduct_smul, hxy, zero_add, smul_eq_mul,
        mul_one]
    have h3 := hle (u + t • y)
    rw [h2] at h3
    have h4 : eucl (t • y) = |t| * eucl y := by
      rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
    have hs := eucl_nonneg (u + t • y)
    have h5 : eucl (t • y) ≤ B' * B' * eucl (u + t • y) := by
      rw [h4]
      calc |t| * eucl y ≤ (B' * eucl (u + t • y)) * B' :=
            mul_le_mul h3 hby (eucl_nonneg _) (by positivity)
        _ = _ := by ring
    have h6 : eucl u ≤ eucl (u + t • y) + eucl (t • y) := by
      have h7 := norm_sub_le (WithLp.toLp 2 (u + t • y) : Sat11Depth.EN I.G.V.N)
        (WithLp.toLp 2 (t • y))
      rw [← WithLp.toLp_sub, add_sub_cancel_right] at h7
      simpa only [eucl_eq_norm] using h7
    calc _ ≤ (1 + 2 * (B' * B')) * eucl (u + t • y) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hE2 hs

/-- a hit whose datum has its source in `C₀` (`Sat11Com.termSet`) starts in `C₀` -/
theorem mem_of_termSet {P : PlaqueAtlas I.G Wf p} {C₀ : Set (unitAreaLocus A)}
    {R : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (h : R ⊆ Sat11Com.termSet P C₀) (j : ℕ)
    (ω : unitAreaLocus A) (hh : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j)
    (hR : PlaqueAtlasT.earlyPt P j ω ∈ R) : ω ∈ C₀ := by
  have h1 : PlaqueAtlasT.toZero P (PlaqueAtlasT.earlyPt P j ω).1.1 (PlaqueAtlasT.earlyPt P j ω) ∈
      C₀ := h hR
  have h2 : (PlaqueAtlasT.earlyPt P j ω).1.1 = j := hh.1
  rw [h2, PlaqueAtlasT.toZero_earlyPt P j ω hh] at h1
  exact h1

/-- one constant for every compact set, as a function of the set -/
theorem exists_endFun (GD : GeomData I) (hlb : SysLB 𝔐 μ)
    (hπ : ∀ k hk ω, piB FI k (Fl k hk ω).1 = ω)
    (T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) P Kr) :
    ∃ Cen : Set (unitAreaLocus A) → ℝ≥0, ∀ C₀, IsCompact C₀ → EndC T C₀ (Cen C₀) := by
  classical
  refine ⟨fun C₀ => if h : IsCompact C₀ then (exists_endC GD hlb hπ T C₀ h).choose else 0,
    fun C₀ h => ?_⟩
  simp only [h, ↓reduceDIte]
  exact (exists_endC GD hlb hπ T C₀ h).choose_spec

end Sat14Disc
end RationalBilliards
