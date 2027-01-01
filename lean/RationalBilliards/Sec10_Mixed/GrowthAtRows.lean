/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.GrowthAtVisits
import RationalBilliards.Sec10_Mixed.RowsOfForecast

/-!
# The growth bounds of the rows of a mixed stage

Paper, tex 1802-1816, 4140-4149, 4236-4256.

* `flagJ`: the flag plane of a row: the absolute part of the plane `Ê_{ℓ+1}` of the row is the
  transport of the plane `F_{ℓ+1}` of the canonical flag, with bounded slope;
* `TermNum`, `LiftBd`: the truncations at the terminal point and the compact set of the lifts;
* `growN`: the constants of the growth bounds of a row, all explicit;
* `growRow`: **the growth bounds of a row** (`Sat14Mix.GrowRow`: wedge, flag, depth, backward) from
  the growth events of its source (`GrowGood`) and the compact restrictions (`LiftBd`);
* `growE`, `growE_mass`: the exceptional set of the visits, of vanishing averaged mass.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Mix

open Thm18 Thm18.Sat9Len Sat9Orth MixedForecast Thm18.StratumInputs Dynamics Moduli FlatGr
    Thm18.Cover Thm18.Cover.FlatBundle RelFlat
  MixedCase StageMixedV6 StageCodingV3 StageIncV3 StageDiscV7 Sat9Mix DiscreteAssembly
  StageMixRelV9 Sat8Depth Sat10Mix Cor59Alg StratumCharts StageChartsV2 StratumDisc2 StratumMixed
  Sat14Mix LabelMeas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

section Row

variable (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- **The flag plane of a row** (G, tex 4100, 4237-4241): `F` is a frame of a plane of dimension
`k = ℓ + 1` whose absolute part at the earlier lift is the transport of the plane `F_k` of the
canonical flag, with bounded slope: its absolute volume is at least `c_J² D^{6k}` -/
def flagJ (Da : ℝ) (j : ℕ) (ω : unitAreaLocus A) (k : ℕ) (F : Matrix (Fin K.d) (Fin k) ℝ)
    (cJ : ℝ) : Prop :=
  ∃ hk : k + (l + 1) = I.G.V.N - 2, 0 < cJ ∧
    FlatPlaneAt FI (SL2.aSL (-(j : ℝ)) • (Fl k (hk ▸ Nat.le_add_right _ _) (τB FI ω)).1)
      (earlierLift I j ω) (LinearMap.range (absM I.G hd * F).mulVecLin) ∧
    cJ ^ 2 * (Da ^ (2 * k)) ^ 3 ≤ gramDet (absM I.G hd * F)

/-- **The numbers of the truncations at the terminal points** (classes: `hCf` (C); tex 4140-4142): `Cf, Cv` as in
`Sat10Mix.TermCut` -/
structure TermNum where
  Cf : ℝ
  Cv : ℝ
  hCf : 0 ≤ Cf

/-- **The compact restrictions at a source `ω` and a visit `j`** (classes: `h0` (C), `hj` (C),
`cut` (C); tex 1810-1812, 4140-4142): both
end lifts are in the compact set `L`, and the truncations at the terminal point hold.  They hold off
arbitrarily small mass (`Sat10Mix.exists_lifts_compact`, `Sat13Mix.exists_termCut_mass`) -/
structure LiftBd {dw dq dq' : ℕ} (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (L : Set I.G.Mt)
    (Ct : TermNum) (j : ℕ) (ω : unitAreaLocus A) : Prop where
  h0 : I.G.sec ω ∈ L
  hj : earlierLift I j ω ∈ L
  cut : TermCut I FI Fl hl hd lab Dl Dq ω Ct.Cf Ct.Cv

/-- the bound of the inclusion of the absolute vectors -/
noncomputable def absInC : ℝ :=
  ‖(LinearMap.toContinuousLinearMap (absIn I.G hd ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin I.G.V.N → ℝ)).toLinearMap) : En I.G.V.N →L[ℝ] En K.d)‖

lemma absInC_nonneg : 0 ≤ absInC I hd := norm_nonneg _

lemma norm_absIn_le (v : Fin I.G.V.N → ℝ) : ‖absIn I.G hd v‖ ≤ absInC I hd * eucl v := by
  rw [eucl_eq_norm]
  exact (LinearMap.toContinuousLinearMap (absIn I.G hd ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin I.G.V.N → ℝ)).toLinearMap) : En I.G.V.N →L[ℝ] En K.d).le_opNorm
      (WithLp.toLp 2 v)

variable {I FI Fl hl}

/-- the factor `β_j` of the backward estimate (tex 4254-4256): `e^{-j} (C e^{(1-δ)j} + C' e^{-j})`
-/
noncomputable def backB (Cl a δ : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(j : ℝ)) * (Cl * (Real.exp ((1 - δ) * j) * (Cl * (1 + a * Cl * Cl))) +
    a * Cl * (Real.exp (-(j : ℝ)) * Cl))

/-- `β_j → 0`: the numbers that the rows ask of it can be met at late visits -/
theorem tendsto_backB (Cl a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (backB Cl a δ) atTop (𝓝 0) := by
  have ht : ∀ b : ℝ, 0 < b → Tendsto (fun j : ℕ => Real.exp (-(b * j))) atTop (𝓝 0) := fun b hb =>
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop hb tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun j : ℕ => Real.exp (-(δ * j)) * (Cl * (Cl * (1 + a * Cl * Cl))) +
      Real.exp (-(2 * j)) * (a * Cl * Cl)) atTop (𝓝 0) := by
    simpa using ((ht δ hδ).mul_const (Cl * (Cl * (1 + a * Cl * Cl)))).add
      ((ht 2 two_pos).mul_const (a * Cl * Cl))
  refine hlim.congr fun j => ?_
  have e1 : Real.exp (-(δ * j)) = Real.exp (-(j : ℝ)) * Real.exp ((1 - δ) * j) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(2 * (j : ℝ))) = Real.exp (-(j : ℝ)) * Real.exp (-(j : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, backB]; ring

variable {hd} {ν : Measure (unitAreaLocus A)} {Ch : LenChart I l}

/-- **The constants of the growth bounds of a row** -/
noncomputable def growN (Λ : LenConst I FI Fl hl hd ν Ch) (Gc : GrowC I FI Fl hl ν) (Ct : TermNum) :
    GrowNum where
  CN := Λ.Cl ^ (iM I.G.V.N l + 1) * Λ.Cl ^ (iM I.G.V.N l + 1)
  Cf := Ct.Cf
  Cv := Ct.Cv
  Cd := Ch.Cq * (‖omCLM (omK I.G hd)‖ * (absInC I hd * Λ.Da))
  lam := lamM I l
  Lam := I.Λ (iM I.G.V.N l)
  μr := muM I l
  εr := Gc.εr
  β := backB Λ.Cl ‖omCLM (omK I.G hd)‖ Gc.δ
  hCN := by
    have := zero_le_one.trans Λ.cmp.one_le
    positivity
  hCf := Ct.hCf
  hCd := mul_nonneg Ch.hCq.le (mul_nonneg (norm_nonneg (omCLM (omK I.G hd)))
    (mul_nonneg (absInC_nonneg I hd) (zero_le_one.trans Λ.acmp.one_le)))
  hβ := fun j => by
    have := zero_le_one.trans Λ.cmp.one_le
    unfold backB; positivity

/-- **The growth bounds of a row of the stage** (tex 4140-4149, 4236-4256), from the growth events
of its source and the compact restrictions -/
theorem growRow {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Dl : Lbl I → I.CoordData dw dq} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'}
    (Λ : LenConst I FI Fl hl hd ν Ch) (Gc : GrowC I FI Fl hl ν) (Ct : TermNum) (p u : ℕ) {j : ℕ}
    {ω : unitAreaLocus A} (hg : ω ∈ I.G.good) (H : GrowGood I FI Fl hl Gc.εr Gc.δ j ω)
    (L : LiftBd I FI Fl hl hd lab Dl Dq Ch.Lc Ct j ω) :
    GrowRow (mixSpec I FI Fl hl hd Λ lab Dl Dq p u) (flagJ I FI Fl (l := l) hd Λ.Da)
      (growN Λ Gc Ct) j ω (dj j) where
  cut := L.cut
  gr := by
    rintro k F cJ ⟨hk, h1, h2, h3⟩
    obtain rfl : k = iM I.G.V.N l := by unfold iM; omega
    exact ⟨⟨hg, L.h0, L.hj, H.ext, le_rfl⟩, hk, ⟨hg, L.h0, L.hj, h2, H.flag, h1, h3⟩⟩
  dep := by
    refine ⟨hg, ?_⟩
    have h0 : 0 ≤ depQ I FI Fl hl j ω := DqΩ_nonneg _ _
    have h1 := H.dep
    have hDa : 0 ≤ Λ.Da := zero_le_one.trans Λ.acmp.one_le
    -- the terminal representative is bounded by its Hodge length
    have h4 : eucl (termQ I FI Fl hl ω) ≤ Λ.Da * eucl (I.wCan FI
        (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω)) := by
      have h5 := Λ.acmp.dn _ L.h0 (termQ I FI Fl hl ω)
      rw [termQ_hodge, ← eucl_sq, ← mul_pow] at h5
      exact le_of_sq_le_sq h5 (mul_nonneg hDa (eucl_nonneg _))
    have hrep : ‖absIn I.G hd (termQ I FI Fl hl ω)‖ ≤ absInC I hd * Λ.Da * eucl (I.wCan FI
        (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω)) := by
      rw [mul_assoc]
      exact (norm_absIn_le I hd _).trans (mul_le_mul_of_nonneg_left h4 (absInC_nonneg I hd))
    show Ch.Cq * |depQ I FI Fl hl j ω|⁻¹ *
      (‖omCLM (omK I.G hd)‖ * ‖absIn I.G hd (termQ I FI Fl hl ω)‖) ≤
        Ch.Cq * (‖omCLM (omK I.G hd)‖ * (absInC I hd * Λ.Da)) * Real.exp ((-lamM I l + Gc.εr) * j)
    rw [abs_of_nonneg h0]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg Ch.hCq.le
      (mul_nonneg (norm_nonneg (omCLM (omK I.G hd))) (mul_nonneg (absInC_nonneg I hd) hDa)))
    refine le_trans ?_ h2
    have h3 := mul_le_mul_of_nonneg_left hrep (mul_nonneg (mul_nonneg Ch.hCq.le (inv_nonneg.2 h0))
      (norm_nonneg (omCLM (omK I.G hd))))
    refine le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq ?_))
    rw [div_eq_mul_inv]; ring
  back := ⟨hg, rfl, L.h0, L.hj, (1 - Gc.δ) * j, H.back, le_rfl⟩

end Row

/-! ## The exceptional sets of the visits -/

section Exc

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {ν : Measure (unitAreaLocus A)} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas I.G Wf p)

/-- **the exceptional earlier points of the growth events at the visit `j`** ("Charge … all
exceptional transport events to the original marginals", tex 4291-4293) -/
noncomputable def growE (Gc : GrowC I FI Fl hl ν) (j : ℕ) : Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
  PlaqueAtlasT.toZero P j ⁻¹' toMeasurable ν {ω | ¬ GrowGood I FI Fl hl Gc.εr Gc.δ j ω}

lemma measurableSet_growE (Gc : GrowC I FI Fl hl ν) (j : ℕ) : MeasurableSet (growE P Gc j) :=
  PlaqueAtlasT.measurable_toZero P j (measurableSet_toMeasurable _ _)

variable {P}

/-- off the exceptional set the growth events hold at a hit -/
lemma growGood_of_notMem {Gc : GrowC I FI Fl hl ν} {j : ℕ} {ω : unitAreaLocus A}
    (hh : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j)
    (h : PlaqueAtlasT.earlyPt P j ω ∉ growE P Gc j) :
    GrowGood I FI Fl hl Gc.εr Gc.δ j ω := by
  by_contra hn
  refine h ?_
  show PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω) ∈
    toMeasurable ν {ω | ¬ GrowGood I FI Fl hl Gc.εr Gc.δ j ω}
  rw [PlaqueAtlasT.toZero_earlyPt P j ω hh]
  exact subset_toMeasurable _ _ hn

/-- **the averaged mass of the exceptional sets vanishes**, for a measure at most `c₀ ν` -/
theorem growE_mass [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (Gc : GrowC I FI Fl hl ν) {ρ : Measure (unitAreaLocus A)} {c₀ : ℝ≥0∞} (hc₀ : c₀ ≠ ∞)
    (hρ : ρ ≤ c₀ • ν) (j₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ρ.map (PlaqueAtlasT.earlyPt P j) (growE P Gc j) ≤ N * ENNReal.ofReal δ := by
  set D := c₀.toReal * |Gc.C| with hD
  have hD0 : 0 ≤ D := mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  set q := Real.exp (-Gc.c) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith [Gc.hc])
  have h1 : ∀ j, ρ.map (PlaqueAtlasT.earlyPt P j) (growE P Gc j) ≤ ENNReal.ofReal (D * q ^ j) := by
    intro j
    rw [Measure.map_apply (PlaqueAtlasT.measurable_earlyPt P j) (measurableSet_growE P Gc j)]
    refine (hρ _).trans ?_
    rw [_root_.smul_apply, smul_eq_mul]
    have h2 : ν (PlaqueAtlasT.earlyPt P j ⁻¹' growE P Gc j) ≤
        ENNReal.ofReal (|Gc.C| * q ^ j) := by
      have hsub : PlaqueAtlasT.earlyPt P j ⁻¹' growE P Gc j ⊆
          toMeasurable ν {ω | ¬ GrowGood I FI Fl hl Gc.εr Gc.δ j ω} ∪
            {ω | PlaqueAtlasT.earlyPt P j ω ∉ PlaqueAtlasT.hitReg P j} := by
        intro ω hω
        by_cases h : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j
        · refine Or.inl ?_
          have h3 : PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω) ∈
            toMeasurable ν {ω | ¬ GrowGood I FI Fl hl Gc.εr Gc.δ j ω} := hω
          rwa [PlaqueAtlasT.toZero_earlyPt P j ω h] at h3
        · exact Or.inr h
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      have h0 : ν {ω | PlaqueAtlasT.earlyPt P j ω ∉ PlaqueAtlasT.hitReg P j} = 0 :=
        PlaqueAtlasT.earlyPt_mem_ae P ν hνM hνC j
      rw [h0, add_zero, measure_toMeasurable]
      refine (Gc.mass j).trans (ENNReal.ofReal_le_ofReal ?_)
      have e : Real.exp (-Gc.c * j) = q ^ j := by
        rw [hq, ← Real.exp_nat_mul]; congr 1; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hq0 _)
    calc c₀ * ν (PlaqueAtlasT.earlyPt P j ⁻¹' growE P Gc j)
        ≤ ENNReal.ofReal c₀.toReal * ENNReal.ofReal (|Gc.C| * q ^ j) := by
          rw [ENNReal.ofReal_toReal hc₀]; exact mul_le_mul_right h2 _
      _ = _ := by rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hD]; congr 1; ring
  have hsum : Summable fun j : ℕ => D * q ^ j := (summable_geometric_of_lt_one hq0 hq1).mul_left D
  set S₀ := ∑' j : ℕ, D * q ^ j with hS₀
  filter_upwards [eventually_ge_atTop ⌈S₀ / δ⌉₊] with N hN
  calc _ ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), ENNReal.ofReal (D * q ^ j) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = ENNReal.ofReal (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), D * q ^ j) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hD0 (pow_nonneg hq0 _)).symm
    _ ≤ ENNReal.ofReal (N * δ) := by
        refine ENNReal.ofReal_le_ofReal ((hsum.sum_le_tsum _ fun j _ =>
          mul_nonneg hD0 (pow_nonneg hq0 _)).trans ?_)
        exact (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hN))
    _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end Exc

/-! ## The length test: the event of the source -/

section Len

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {ν : Measure (unitAreaLocus A)} {Ch : LenChart I l}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)

/-- **The data of the length test on the rows of one alternative without the event of the source**
(classes as in `Sat10Mix.LenRows`: `hu, hhl, hw0, hmm, hδ` (D, order of choices), `hκ, hres0, hres`
(C), `hrow, hEf` (D, C), `hch` (G), `hcb` (C)). -/
structure LenRows0 (Λ : LenConst I FI Fl hl hd ν Ch) (u j : ℕ) (G : PairGeo K.d K.d)
    (x₀ : En K.d) (w : Fin (p + 1) → En K.d) (A₀ : Set (Fin (p + 1) → ℝ))
    (src : (Fin (p + 1) → ℝ) → unitAreaLocus A) (a κ₀ δ ζ' : ℝ) where
  hu : Λ.u₁ ≤ u
  Ef : (Fin (p + 1) → ℝ) → Fin I.G.V.N → Fin (l + 2) → ℝ
  row : (Fin (p + 1) → ℝ) → Ch.𝒴
  h : ℝ
  mm : ℕ
  hh : 0 < h
  hw0 : w 0 = h⁻¹ • G.y
  hmm : 1 ≤ mm * h
  hδ : mm * (h * (Λ.C * Real.exp (-Λ.c * u))) ≤ δ
  hκ : ‖G.Br‖ * Λ.Cs * Real.exp (-(u : ℝ)) ≤ κ₀
  hres0 : 0 ≤ ζ'
  hres : Ch.Cq * ζ' ≤ Real.exp (-((Λ.D₁ + 2) * u))
  hrow : ∀ t ∈ A₀, row t ∈ Ch.Kc ∧ Ch.Ψ (row t) = earlierLift I j (src t) ∧
    IsRowLift I FI (Fl (l + 1 + 1) hl) j (τB FI (src t)) (Ch.Ψ (row t)) (Matrix.of (Ef t))
  hEf : ∀ t ∈ A₀, Ef t ∈ Ch.KE
  hch : ∀ t ∈ A₀, ∀ s ∈ Icc (-h) h, t + s • Pi.single 0 1 ∈ A₀ →
    Ef (t + s • Pi.single 0 1) = Ef t ∧
      Ch.Ψ (row (t + s • Pi.single 0 1)) = SL2.uSL (s / h) • Ch.Ψ (row t)
  hcb : ∀ t ∈ A₀, eucl (covCoord (absCov (omCLM (omK I.G hd)) (absIn I.G hd)
    (G.H₀ (cubeRow x₀ w t) + a • G.pv)) (Matrix.of (Ef t))).ofLp ≤ Ch.Cc

open Classical in
/-- the sources that are not good rows at the visit `j` for the test length `u`; the visits
`j < R = L u` are given up, and a test length below the first one is not used -/
noncomputable def lenBad (Λ : LenConst I FI Fl hl hd ν Ch) (u j : ℕ) : Set (unitAreaLocus A) :=
  if h : Λ.u₁ ≤ u ∧ Λ.L * u ≤ j then (Λ.good u h.1 j h.2).choose else univ

/-- **"The source is a good row"** (tex 3503-3505, 4394-4404) off `lenBad` -/
def LenRows0.toRows {Λ : LenConst I FI Fl hl hd ν Ch} {u j : ℕ} {G : PairGeo K.d K.d}
    {Eh : Submodule ℝ (En K.d)} {x₀ : En K.d} {w : Fin (p + 1) → En K.d}
    {A₀ : Set (Fin (p + 1) → ℝ)} {src : (Fin (p + 1) → ℝ) → unitAreaLocus A} {a κ₀ δ ζ' : ℝ}
    (R : LenRows0 Λ u j G x₀ w A₀ src a κ₀ δ ζ') (h : ∀ t ∈ A₀, src t ∉ lenBad Λ u j) :
    LenRows I FI Fl hl hd Λ (p := p) u j G Eh x₀ w A₀ src a κ₀ δ ζ' :=
  { R with
    hgood := fun t ht => by
      have h1 := h t ht
      unfold lenBad at h1
      split_ifs at h1 with h2
      · exact (Λ.good u h2.1 j h2.2).choose_spec.2.2 _ h1
      · exact absurd (mem_univ _) h1 }

open Classical in
/-- the exceptional earlier points of the length test (none below the first test length) -/
noncomputable def lenE (Λ : LenConst I FI Fl hl hd ν Ch) (u j : ℕ) :
    Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
  if Λ.u₁ ≤ u then PlaqueAtlasT.toZero P j ⁻¹' lenBad Λ u j else ∅

lemma measurableSet_lenBad (Λ : LenConst I FI Fl hl hd ν Ch) (u j : ℕ) :
    MeasurableSet (lenBad Λ u j) := by
  unfold lenBad
  split_ifs with h
  · exact (Λ.good u h.1 j h.2).choose_spec.1
  · exact MeasurableSet.univ

lemma measurableSet_lenE (Λ : LenConst I FI Fl hl hd ν Ch) (u j : ℕ) :
    MeasurableSet (lenE P Λ u j) := by
  unfold lenE
  split_ifs
  · exact PlaqueAtlasT.measurable_toZero P j (measurableSet_lenBad Λ u j)
  · exact MeasurableSet.empty

variable {P}

/-- the data of the length test at sources off the exceptional set -/
theorem ln_of_notMem {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Dl : Lbl I → I.CoordData dw dq} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'}
    (Λ : LenConst I FI Fl hl hd ν Ch) {pc u j : ℕ} {G : PairGeo K.d K.d}
    {Eh : Submodule ℝ (En K.d)} {x₀ : En K.d} {w : Fin (pc + 1) → En K.d}
    {A₀ : Set (Fin (pc + 1) → ℝ)} {src : (Fin (pc + 1) → ℝ) → unitAreaLocus A} {a κ₀ δ ζ' : ℝ}
    (h : ∀ t ∈ A₀, PlaqueAtlasT.earlyPt P j (src t) ∈ PlaqueAtlasT.hitReg P j ∧
      PlaqueAtlasT.earlyPt P j (src t) ∉ lenE P Λ u j)
    (R : Nonempty (LenRows0 Λ u j G x₀ w A₀ src a κ₀ δ ζ')) :
    (mixSpec I FI Fl hl hd Λ lab Dl Dq pc u).Ln j G Eh x₀ w A₀ src a κ₀ δ ζ' := by
  obtain ⟨R⟩ := R
  refine ⟨R.toRows fun t ht hn => (h t ht).2 ?_⟩
  unfold lenE
  rw [ite_eq_left R.hu]
  show PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j (src t)) ∈ lenBad Λ u j
  rwa [PlaqueAtlasT.toZero_earlyPt P j _ (h t ht).1]

/-- **the averaged mass of the exceptional sets of the length test is `O(e^{-cu})`** (tex
3503-3505): the finitely many visits below `R = L u` do not count -/
theorem lenE_mass [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (Λ : LenConst I FI Fl hl hd ν Ch) {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ]
    {c₀ : ℝ≥0∞} (hc₀ : c₀ ≠ ∞) (hρ : ρ ≤ c₀ • ν) (j₀ u : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ρ.map (PlaqueAtlasT.earlyPt P j) (lenE P Λ u j) ≤
        N * ENNReal.ofReal (δ + c₀.toReal * |Λ.C| * Real.exp (-(Λ.c * u))) := by
  set x := c₀.toReal * |Λ.C| * Real.exp (-(Λ.c * u)) with hx
  have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    (Real.exp_pos _).le
  set M := (ρ univ).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have h1 : ∀ j, ρ.map (PlaqueAtlasT.earlyPt P j) (lenE P Λ u j) ≤
      (if j < Λ.L * u then ENNReal.ofReal M else 0) + ENNReal.ofReal x := by
    intro j
    rw [Measure.map_apply (PlaqueAtlasT.measurable_earlyPt P j) (measurableSet_lenE P Λ u j)]
    by_cases hj : j < Λ.L * u
    · rw [ite_eq_left hj, hM, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact (measure_mono (subset_univ _)).trans le_self_add
    rw [ite_eq_right hj, zero_add]
    by_cases hu : Λ.u₁ ≤ u
    swap
    · unfold lenE; rw [ite_eq_right hu]; simp
    have hjj : Λ.u₁ ≤ u ∧ Λ.L * u ≤ j := ⟨hu, not_lt.1 hj⟩
    refine (hρ _).trans ?_
    rw [_root_.smul_apply, smul_eq_mul]
    have h2 : ν (PlaqueAtlasT.earlyPt P j ⁻¹' lenE P Λ u j) ≤
        ENNReal.ofReal (|Λ.C| * Real.exp (-(Λ.c * u))) := by
      have hsub : PlaqueAtlasT.earlyPt P j ⁻¹' lenE P Λ u j ⊆ lenBad Λ u j ∪
            {ω | PlaqueAtlasT.earlyPt P j ω ∉ PlaqueAtlasT.hitReg P j} := by
        intro ω hω
        by_cases h : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j
        · refine Or.inl ?_
          have h3 : PlaqueAtlasT.earlyPt P j ω ∈ lenE P Λ u j := hω
          unfold lenE at h3
          rw [ite_eq_left hu] at h3
          have h4 : PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω) ∈ lenBad Λ u j := h3
          rwa [PlaqueAtlasT.toZero_earlyPt P j ω h] at h4
        · exact Or.inr h
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      have h0 : ν {ω | PlaqueAtlasT.earlyPt P j ω ∉ PlaqueAtlasT.hitReg P j} = 0 :=
        PlaqueAtlasT.earlyPt_mem_ae P ν hνM hνC j
      rw [h0, add_zero]
      have h5 : ν (lenBad Λ u j) ≤ ENNReal.ofReal (Λ.C * Real.exp (-Λ.c * u)) := by
        unfold lenBad
        rw [dite_eq_left hjj]
        exact (Λ.good u hjj.1 j hjj.2).choose_spec.2.1
      refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [neg_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    calc c₀ * ν (PlaqueAtlasT.earlyPt P j ⁻¹' lenE P Λ u j)
        ≤ ENNReal.ofReal c₀.toReal * ENNReal.ofReal (|Λ.C| * Real.exp (-(Λ.c * u))) := by
          rw [ENNReal.ofReal_toReal hc₀]; exact mul_le_mul_right h2 _
      _ = _ := by rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hx]; congr 1; ring
  filter_upwards [eventually_ge_atTop ⌈(Λ.L * u : ℕ) * M / δ⌉₊] with N hN
  set S := (Finset.Icc 1 N).filter (fun j => j₀ ≤ j) with hS
  have hcard : S.card ≤ N := (Finset.card_filter_le _ _).trans (by simp)
  calc _ ≤ ∑ j ∈ S, ((if j < Λ.L * u then ENNReal.ofReal M else 0) + ENNReal.ofReal x) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ ≤ (Λ.L * u : ℕ) * ENNReal.ofReal M + N * ENNReal.ofReal x := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
        refine add_le_add (mul_le_mul_left (Nat.cast_le.2 ?_) _)
          (mul_le_mul_left (Nat.cast_le.2 hcard) _)
        refine (Finset.card_le_card (t := Finset.range (Λ.L * u)) fun j hj => ?_).trans
          (Finset.card_range _).le
        exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    _ ≤ N * ENNReal.ofReal δ + N * ENNReal.ofReal x := by
        refine add_le_add ?_ le_rfl
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        exact (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hN))
    _ = _ := by rw [← mul_add, ENNReal.ofReal_add hδ.le hx0]

/-- **the exceptional points of the rows at the test length `u`**: growth and length test -/
noncomputable def rowE (P : PlaqueAtlas I.G Wf p) (Λ : LenConst I FI Fl hl hd ν Ch)
    (Gc : GrowC I FI Fl hl ν) (u j : ℕ) : Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
  growE P Gc j ∪ lenE P Λ u j

/-- the averaged mass of the exceptional points of the rows is `o(1) + O(e^{-cu})` -/
theorem rowE_mass [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (Λ : LenConst I FI Fl hl hd ν Ch) (Gc : GrowC I FI Fl hl ν)
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ]
    {c₀ : ℝ≥0∞} (hc₀ : c₀ ≠ ∞) (hρ : ρ ≤ c₀ • ν) (j₀ u : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ρ.map (PlaqueAtlasT.earlyPt P j) (rowE P Λ Gc u j) ≤
        N * ENNReal.ofReal (δ + c₀.toReal * |Λ.C| * Real.exp (-(Λ.c * u))) := by
  have hx0 : 0 ≤ c₀.toReal * |Λ.C| * Real.exp (-(Λ.c * u)) :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) (Real.exp_pos _).le
  filter_upwards [growE_mass (P := P) hνM hνC Gc hc₀ hρ j₀ (half_pos hδ),
    lenE_mass (P := P) hνM hνC Λ hc₀ hρ j₀ u (half_pos hδ)] with N h1 h2
  have hs := add_le_add h1 h2
  rw [← Finset.sum_add_distrib] at hs
  calc _ ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
        (ρ.map (PlaqueAtlasT.earlyPt P j) (growE P Gc j) +
          ρ.map (PlaqueAtlasT.earlyPt P j) (lenE P Λ u j)) :=
        Finset.sum_le_sum fun j _ => measure_union_le _ _
    _ ≤ _ := hs
    _ = _ := by
        rw [← mul_add, ← ENNReal.ofReal_add (half_pos hδ).le (add_nonneg (half_pos hδ).le hx0)]
        congr 2; ring

end Len

end Sat15Mix
end RationalBilliards
