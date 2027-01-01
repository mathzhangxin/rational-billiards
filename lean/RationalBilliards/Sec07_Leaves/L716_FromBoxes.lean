/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.GoodCenters

/-!
# Lemma 7.16, second half, from the boxes

The multiplier per unit of the line is read in each box (`CoordData.Mup`); a nonzero multiplier
contradicts (7.6) for returns to the boxes, whose length tends to zero
(`Box716.ae_eq_zero_of_box_bounds2`, tex 2634–2657). Hence the multiplier vanishes almost
everywhere (`BoxInputsM.ae_Mmes_eq_zero`), as the data of the larger cosets need
(`StratumInputs.cosetData_of_M`).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Box716

section Contradiction2

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

private lemma eventually_card_mul_exp_lt' {δ : ℝ} (hδ : 0 < δ) {c d : ℝ≥0∞} (hc : c ≠ ∞)
    (hd : 0 < d) : ∀ᶠ B : ℝ in atTop, c * ENNReal.ofReal (Real.exp (-δ * B)) < d := by
  have h1 : Tendsto (fun B : ℝ => -δ * B) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ)
  have h3 : Tendsto (fun B : ℝ => ENNReal.ofReal (Real.exp (-δ * B))) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp h1)
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using this
  have h4 : Tendsto (fun B : ℝ => c * ENNReal.ofReal (Real.exp (-δ * B))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul h3 (Or.inr hc)
    simpa only [mul_zero] using this
  exact h4.eventually (gt_mem_nhds hd)

/-- **Lemma 7.16, second half: the contradiction with box-local multipliers read at one lift**
(tex 2649–2657). The bounds on the boxes, in this form:
* `F ≥ 0` (D) is the multiplier at time `0` per unit of the fixed representative `v` at the chosen
  lift ("If `L_0 ≥ c > 0` on positive mass … pull back a shortest unit representative `v`"); no
  downstairs `L0` and no measurability of `F` is needed;
* `hsame` (D/G) only **almost surely** and only where the point is in the box: "The earlier class
  of `dT^{-1}v` has the same logarithmic multiplier": `Λ_{j,i}(T_j y) · ℓ_{j,i}(y) = F(y)`, where
  `Λ_{j,i}` is the box multiplier (per unit chart length) and `ℓ_{j,i}(y)` the chart length of the
  pulled-back class of `v`. Other hypotheses as there: `m, hm, T` (D); `φ, htight` (tightness along
  a subsequence); boxes relatively open in the closed support `M` covering it (G); `hbox` (7.6);
  `ℓ > 0` measurable (D); `hlen` ((5.4), per box). -/
theorem ae_eq_zero_of_box_bounds2 [T2Space Y] [OpensMeasurableSpace Y]
    (m : Measure Y) (hm : m univ ≤ 1) (T : ℕ → Y → Y) (hT : ∀ j, Measurable (T j))
    (F : Y → ℝ) (hF : ∀ y, 0 ≤ F y) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Y, IsCompact K ∧ ∀ k, m {y | T (φ k) y ∉ K} ≤ ε)
    (inner outer : ℕ → Set Y) (M : Set Y) (hMc : IsClosed M)
    (hinF : FinCover M inner) (hio : ∀ i, inner i ⊆ outer i)
    (hout : ∀ i, MeasurableSet (outer i))
    (hM : ∀ j, m {y | T j y ∉ M} = 0)
    (Λ : ℕ → ℕ → Y → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hbox : ∀ j i (B : ℝ), (m.map (T j)) (inner i ∩ {x | B ≤ Λ j i x}) ≤
      ENNReal.ofReal (Real.exp (-δ * B)) * (m.map (T j)) (outer i))
    (ℓ : ℕ → ℕ → Y → ℝ) (hℓm : ∀ j i, Measurable (ℓ j i)) (hℓpos : ∀ j i y, 0 < ℓ j i y)
    (hsame : ∀ j i, ∀ᵐ y ∂m, T j y ∈ inner i → Λ j i (T j y) * ℓ j i y = F y)
    (hlen : ∀ i, ∀ K : Set Y, IsCompact K → ∀ r : ℝ, 0 < r →
      ∀ᵐ y ∂m, ∀ᶠ j in atTop, T j y ∈ K → T j y ∈ outer i → ℓ j i y < r) :
    ∀ᵐ y ∂m, F y = 0 := by
  have hfin : IsFiniteMeasure m := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  -- the exceptional set of `hsame`
  set N : Set Y := ⋃ j, ⋃ i, {y | ¬ (T j y ∈ inner i → Λ j i (T j y) * ℓ j i y = F y)} with hN
  have hN0 : m N = 0 := measure_iUnion_null fun j => measure_iUnion_null fun i => ae_iff.1
    (hsame j i)
  by_contra hne
  have hpos : m {y | F y ≠ 0} ≠ 0 := by rwa [Ne, ← ae_iff]
  have hU : {y | F y ≠ 0} = ⋃ k : ℕ, {y | 1 / ((k : ℝ) + 1) ≤ F y} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (hF y) (Ne.symm hy))
      exact ⟨k, hk.le⟩
    · rintro ⟨k, hk⟩ h0
      rw [h0] at hk
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  rw [hU] at hpos
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m {y | 1 / ((k : ℝ) + 1) ≤ F y} ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hpos (measure_iUnion_null hall)
  set c : ℝ := 1 / ((k : ℝ) + 1) with hcdef
  have hc : 0 < c := by positivity
  set S : Set Y := {y | c ≤ F y} with hSdef
  set m₀ : ℝ≥0∞ := m S with hm₀
  have hm₀top : m₀ ≠ ∞ := (measure_lt_top m S).ne
  set ε : ℝ≥0∞ := m₀ / 2 with hεdef
  have hε0 : 0 < ε := ENNReal.half_pos hk
  have hεm : ε < m₀ := ENNReal.half_lt_self hk hm₀top
  set d : ℝ≥0∞ := m₀ - ε with hd
  have hdpos : 0 < d := tsub_pos_of_lt hεm
  have hd2 : 0 < d / 2 := ENNReal.half_pos hdpos.ne'
  have hsum : ε + d = m₀ := add_tsub_cancel_of_le hεm.le
  have hεtop : ε ≠ ∞ := hεm.ne_top
  obtain ⟨K₁, hK₁, hK₁m⟩ := htight ε hε0
  set K : Set Y := K₁ ∩ M with hKdef
  have hK : IsCompact K := hK₁.inter_right hMc
  have hKm : ∀ k, m {y | T (φ k) y ∉ K} ≤ ε := fun k => by
    calc m {y | T (φ k) y ∉ K} ≤ m ({y | T (φ k) y ∉ K₁} ∪ {y | T (φ k) y ∉ M}) := by
          refine measure_mono fun y hy => ?_
          by_cases h1 : T (φ k) y ∈ K₁
          · exact Or.inr fun h2 => hy ⟨h1, h2⟩
          · exact Or.inl h1
      _ ≤ m {y | T (φ k) y ∉ K₁} + m {y | T (φ k) y ∉ M} := measure_union_le _ _
      _ ≤ ε + 0 := add_le_add (hK₁m k) (hM _).le
      _ = ε := add_zero ε
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, K ⊆ ⋃ i ∈ s, inner i := hinF.fin K₁ hK₁
  obtain ⟨B, hB, hB1⟩ := ((eventually_card_mul_exp_lt' hδ
    (ENNReal.natCast_ne_top s.card) hd2).and (eventually_ge_atTop (1 : ℝ))).exists
  have hBpos : 0 < B := by linarith
  set r : ℝ := c / B with hr
  have hr0 : 0 < r := div_pos hc hBpos
  set f : ℕ → ℕ → Y → ℝ := fun i n y =>
    (T (φ n) ⁻¹' (K ∩ outer i)).indicator (fun y => ℓ (φ n) i y) y with hfdef
  have hfm : ∀ i n, Measurable (f i n) := fun i n =>
    (hℓm (φ n) i).indicator (hT (φ n) (hKmeas.inter (hout i)))
  have hflim : ∀ i, ∀ᵐ y ∂m, Tendsto (fun n => f i n y) atTop (𝓝 0) := by
    intro i
    have hall : ∀ᵐ y ∂m, ∀ q : ℕ, ∀ᶠ j in atTop,
        T j y ∈ K → T j y ∈ outer i → ℓ j i y < 1 / ((q : ℝ) + 1) :=
      ae_all_iff.2 fun q => hlen i K hK _ (by positivity)
    filter_upwards [hall] with y hy
    refine Metric.tendsto_atTop.2 fun r' hr' => ?_
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hr'
    obtain ⟨N', hN'⟩ := (hφ.tendsto_atTop.eventually (hy q)).exists_forall_of_atTop
    refine ⟨N', fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_cases hn' : T (φ n) y ∈ K ∩ outer i
    · have h1 : f i n y = ℓ (φ n) i y :=
        indicator_of_mem (s := T (φ n) ⁻¹' (K ∩ outer i)) hn' _
      rw [h1, abs_of_pos (hℓpos _ _ _)]
      exact (hN' n hn hn'.1 hn'.2).trans hq
    · have h1 : f i n y = 0 := indicator_of_notMem (s := T (φ n) ⁻¹' (K ∩ outer i)) hn' _
      rw [h1, abs_zero]
      exact hr'
  have hsmall : Tendsto (fun n => ∑ i ∈ s, m {y | r ≤ f i n y}) atTop (𝓝 0) := by
    have := tendsto_finsetSum s fun i _ => Thm18.tendsto_measure_le_len (hfm i) (hflim i) hr0
    simpa only [Finset.sum_const_zero] using this
  obtain ⟨n, hn⟩ := (hsmall.eventually (gt_mem_nhds hd2)).exists
  set j := φ n with hj
  have hsub : S ⊆ N ∪ ({y | T j y ∉ K} ∪ ((⋃ i ∈ s, {y | r ≤ f i n y}) ∪
      ⋃ i ∈ s, T j ⁻¹' (inner i ∩ {x | B ≤ Λ j i x}))) := by
    intro y hy
    by_cases hyN : y ∈ N
    · exact Or.inl hyN
    right
    by_cases hyK : T j y ∈ K
    · right
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hs hyK)
      rcases lt_or_ge (Λ j i (T j y)) B with hlt | hge
      · left
        refine mem_iUnion₂.2 ⟨i, hi, ?_⟩
        have hmem : T j y ∈ K ∩ outer i := ⟨hyK, hio i hyi⟩
        show r ≤ f i n y
        have h1 : f i n y = ℓ j i y := indicator_of_mem (s := T j ⁻¹' (K ∩ outer i)) hmem _
        rw [h1, hr]
        have hyS : c ≤ F y := hy
        have hl : Λ j i (T j y) * ℓ j i y = F y := by
          by_contra hcon
          exact hyN (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, fun h => hcon (h hyi)⟩⟩)
        have hℓ := hℓpos j i y
        have hΛpos : 0 < Λ j i (T j y) := by
          by_contra hneg
          push Not at hneg
          nlinarith
        rw [div_le_iff₀ hBpos]
        nlinarith
      · right
        exact mem_iUnion₂.2 ⟨i, hi, hyi, hge⟩
    · exact Or.inl hyK
  have hboxes : m (⋃ i ∈ s, T j ⁻¹' (inner i ∩ {x | B ≤ Λ j i x})) < d / 2 := by
    calc m (⋃ i ∈ s, T j ⁻¹' (inner i ∩ {x | B ≤ Λ j i x}))
        ≤ ∑ i ∈ s, m (T j ⁻¹' (inner i ∩ {x | B ≤ Λ j i x})) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ s, ENNReal.ofReal (Real.exp (-δ * B)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (Measure.le_map_apply (hT j).aemeasurable _).trans ((hbox j i B).trans ?_)
          calc ENNReal.ofReal (Real.exp (-δ * B)) * (m.map (T j)) (outer i)
              ≤ ENNReal.ofReal (Real.exp (-δ * B)) * 1 := by
                gcongr
                rw [Measure.map_apply (hT j) (hout i)]
                exact (measure_mono (subset_univ _)).trans hm
            _ = _ := mul_one _
      _ = (s.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-δ * B)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < d / 2 := hB
  have hlt : m S < m₀ := by
    calc m S ≤ m N + (m {y | T j y ∉ K} + (m (⋃ i ∈ s, {y | r ≤ f i n y}) +
          m (⋃ i ∈ s, T j ⁻¹' (inner i ∩ {x | B ≤ Λ j i x})))) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl
            ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))))
      _ ≤ 0 + (ε + (∑ i ∈ s, m {y | r ≤ f i n y} +
          m (⋃ i ∈ s, T j ⁻¹' (inner i ∩ {x | B ≤ Λ j i x})))) :=
          add_le_add hN0.le (add_le_add (hKm n) (add_le_add (measure_biUnion_finset_le _ _)
            le_rfl))
      _ < 0 + (ε + (d / 2 + d / 2)) := by
          rw [zero_add, zero_add]
          exact ENNReal.add_lt_add_left hεtop (ENNReal.add_lt_add hn hboxes)
      _ = m₀ := by rw [zero_add, ENNReal.add_halves, hsum]
  exact lt_irrefl _ hlt

end Contradiction2

end Box716
end RationalBilliards

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace StratumInputs

section LexpConst

variable {B V : Type*} [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [NormedSpace ℝ V] in
/-- `Lexp` of a measurable family along a constant class is measurable (measurability of the family
as a map into measures instead of a kernel condition). -/
lemma measurable_Lexp_const {θ : B → Measure V} (hθ : Measurable θ) (u : V) :
    Measurable (Lexp θ fun _ => u) := by
  have hB : ∀ n : ℕ, MeasurableSet (Metric.closedBall (0 : V) n) := fun n =>
    Metric.isClosed_closedBall.measurableSet
  have hθm : ∀ S : Set V, MeasurableSet S → Measurable fun b => θ b S := fun S hS =>
    (Measure.measurable_coe hS).comp hθ
  have hshift : ∀ n : ℕ, Measurable fun b => θ b ((· + u) ⁻¹' Metric.closedBall 0 n) :=
    fun n => hθm _ ((measurable_add_const u) (hB n))
  have hg : ∀ n : ℕ, MeasurableSet {b | GoodBall θ b n} := fun n =>
    (measurableSet_lt measurable_const (hθm _ (hB n))).inter
      (measurableSet_lt (hθm _ (hB n)) measurable_const)
  have hrad : Measurable (radB θ) := by
    classical
    refine measurable_find (exists_PB θ) fun k => ?_
    have e : {b | PB θ b k} = {b | GoodBall θ b k} ∪
        ({_b : B | k = 0} ∩ (⋃ j : ℕ, {b | GoodBall θ b j})ᶜ) := by
      ext b
      simp only [PB, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion,
        not_exists]
    rw [e]
    exact (hg k).union ((MeasurableSet.const _).inter (MeasurableSet.iUnion hg).compl)
  let f : B × ℕ → ℝ := fun q => |Real.log (θ q.1 ((· + u) ⁻¹'
    Metric.closedBall 0 q.2)).toReal - Real.log (θ q.1 (Metric.closedBall 0 q.2)).toReal|
  have hfn : ∀ n : ℕ, Measurable fun b => f (b, n) := fun n => by
    have h1 := (hshift n).ennreal_toReal.log
    have h2 := (hθm _ (hB n)).ennreal_toReal.log
    exact continuous_abs.measurable.comp (h1.sub h2)
  have hf : Measurable f := measurable_from_prod_countable_left hfn
  have e : Lexp θ (fun _ => u) = f ∘ fun b => (b, radB θ b) := rfl
  rw [e]
  exact hf.comp (measurable_id.prodMk hrad)

omit [MeasurableSpace B] [NormedSpace ℝ V] [BorelSpace V] in
lemma Lexp_nonneg (θ : B → Measure V) (u : B → V) (b : B) : 0 ≤ Lexp θ u b := abs_nonneg _

end LexpConst

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

namespace CoordData

variable {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))

/-- **The constructed multiplier per unit of `e_b` at an upstairs center**: `|csc p| · Λc p`
(by `abs_lam_eq`, at a good center the larger-coset leaf with multiplier `e^{λt}` along `e_b`
has `|λ| = Mup p`).  Tex 2636: "the absolute logarithmic multiplier"; it is read here per unit of
`e_b`, and per unit of Euclidean quotient length in a box chart after division by the chart
length of `e_b` (`BoxInputsM`). -/
noncomputable def Mup (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (p : I.G.Mt) : ℝ :=
  |D.csc e p| * D.Λc η p

lemma Mup_nonneg (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (p : I.G.Mt) : 0 ≤ D.Mup η e p :=
  mul_nonneg (abs_nonneg _) (Lexp_nonneg _ _ _)

lemma measurable_Λc : Measurable (D.Λc η) :=
  measurable_Lexp_const (D.measurable_θc η) _

/-- **A measurable version of `Mup`**, given the measurability (a.e.) of the scalar coordinate
`csc` of `e_b` (D). -/
noncomputable def Mmes (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (hcsc : AEMeasurable (D.csc e) (I.G.lift η)) (p : I.G.Mt) : ℝ :=
  |hcsc.mk _ p| * D.Λc η p

lemma measurable_Mmes (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (hcsc : AEMeasurable (D.csc e) (I.G.lift η)) : Measurable (D.Mmes η e hcsc) :=
  (continuous_abs.measurable.comp hcsc.measurable_mk).mul (D.measurable_Λc η)

lemma Mmes_nonneg (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (hcsc : AEMeasurable (D.csc e) (I.G.lift η)) (p : I.G.Mt) : 0 ≤ D.Mmes η e hcsc p :=
  mul_nonneg (abs_nonneg _) (Lexp_nonneg _ _ _)

lemma ae_Mmes_eq (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (hcsc : AEMeasurable (D.csc e) (I.G.lift η)) :
    ∀ᵐ p ∂(I.G.lift η), D.Mmes η e hcsc p = D.Mup η e p := by
  filter_upwards [hcsc.ae_eq_mk] with p hp
  simp only [Mmes, Mup, hp]

/-- **The link of an upstairs multiplier `M` with the larger-coset leaves** (no downstairs `L0`,
no `qlen`): a larger-coset leaf of the section leaf of `b` with multiplier `e^{λt}` along `e_b`
has `|λ| = M` at almost all of its points.  For `M = Mup` (or a version of it) this is
**proved** (`boxLinkM_of_good`). -/
def BoxLinkM (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (M : I.G.Mt → ℝ) : Prop :=
  ∀ (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt), SigmaFinite β →
    IsFiberDisintegration (I.G.lift η) I.G.comp β κ' →
      ∀ᵐ b ∂β, b ∈ I.G.completeC →
        ∀ (qp : (Fin (I.G.V.dV - 1) → ℝ) → (Fin (I.G.V.dV - 1) → ℝ))
          (ν : Measure (Fin (I.G.V.dV - 1) → ℝ))
          (θa : (Fin (I.G.V.dV - 1) → ℝ) → Measure (Fin (I.G.V.dV - 1) → ℝ)),
          IsFiberDisintegration (I.G.secLeaf κ' b) qp ν θa →
          (∀ a, ∃ (r' : ℝ≥0∞) (B : I.G.Cmp × (Fin I.G.V.dV → ℝ)),
            θa a = r' • ((D.dis η).2 B).comap (I.G.Φ b)) →
          ∀ᵐ a ∂ν, θa a ≠ 0 → ∀ lam : ℝ, (∀ t : ℝ, (θa a).map (· + t • e b) =
            ENNReal.ofReal (Real.exp (lam * t)) • θa a) →
              ∀ᵐ w ∂(θa a), |lam| = M (I.G.Φ b w)

/-- **`BoxLinkM` derived from `abs_lam_eq`, with no units hypothesis** (tex 2636–2637, "It is
constant on the larger coset, by recentering"; 2470–2477, 2648). the factorization `hunit` replaced
by the plain a.e. identity `M = Mup` (`hM`; for `M = Mm` this is a computation). Hypotheses: `I7`
(G); `η` finite (D); `hlinkE` (D: `LinkE`, "the positive lift has zero `Q` coordinate", tex 2477);
`hgood` (good centers a.e., Part 1 of `GoodCenters`). -/
theorem boxLinkM_of_good (I7 : Sec7Inputs I.G) [IsFiniteMeasure η]
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (hlinkE : I.LinkE D η e)
    (hgood : ∀ᵐ p ∂(I.G.lift η), D.Good η p) (M : I.G.Mt → ℝ)
    (hM : ∀ᵐ p ∂(I.G.lift η), M p = D.Mup η e p) :
    D.BoxLinkM η e M := by
  intro β κ' hβ hκ'
  have := I7.measurableEq
  have := measurableEq_index I7
  have hdis := D.dis_spec η I7
  have hall : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → D.Good η p ∧
      (∃ ce : IZ dw dq → ℝ, (∀ k, ce (Sum.inr (Sum.inr k)) = 0) ∧
        I.G.secι (I.G.comp p) (e (I.G.comp p)) = D.Z p *ᵥ ce) ∧
      M p = D.Mup η e p := by
    filter_upwards [hgood, hlinkE, hM] with p h1 h2 h3 hc
    exact ⟨h1, h2 hc, h3⟩
  obtain ⟨Nb, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have hb0 : ∀ᵐ b ∂β, κ' b Nb = 0 := by
    have h1 := hκ'.measure_eq Nb hNm
    rw [hN0] at h1
    exact (lintegral_eq_zero_iff (hκ'.measurable_leaf _ hNm)).1 h1.symm
  filter_upwards [hb0, Cover.ae_isLocallyFiniteMeasure_leaf I7 η hκ'] with b hbN hbloc hbc qp ν θa
    hd hθa
  have hΦ := Cover.measurableEmbedding_Φ I7 hbc
  have hcompΦ : ∀ w, I.G.comp (I.G.Φ b w) = b := I.G.comp_Φ b hbc
  have hsl : IsLocallyFiniteMeasure (I.G.secLeaf κ' b) :=
    Cover.secLeaf_isLocallyFiniteMeasure I7 hbc
  have hNb' : I.G.secLeaf κ' b (I.G.Φ b ⁻¹' Nb) = 0 := by
    rw [Cover.secLeaf, hΦ.comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) hbN
  have hNa : ∀ᵐ a ∂ν, θa a (I.G.Φ b ⁻¹' Nb) = 0 := by
    have h := hd.measure_eq _ (hΦ.measurable hNm)
    rw [hNb'] at h
    exact (lintegral_eq_zero_iff (hd.measurable_leaf _ (hΦ.measurable hNm))).1 h.symm
  filter_upwards [hNa, ae_isLocallyFiniteMeasure_of_disint hd] with a haN hal ha0 lam hlam
  obtain ⟨r', B, hr⟩ := hθa a
  set L := ((D.dis η).2 B).comap (I.G.Φ b) with hL
  have hr0 : r' ≠ 0 := by
    rintro rfl
    exact ha0 (by rw [hr, zero_smul])
  have hrt : r' ≠ ∞ := by
    rintro rfl
    obtain ⟨n, hn0, hnt⟩ := exists_ball_pos_fin ha0
    rw [hr, _root_.smul_apply, smul_eq_mul] at hn0 hnt
    exact hnt (ENNReal.top_mul (fun h => hn0 (by rw [h, mul_zero])))
  have hL0 : L ≠ 0 := by
    rintro h
    exact ha0 (by rw [hr, h, smul_zero])
  have hLlam : ∀ t : ℝ, L.map (· + t • e b) = ENNReal.ofReal (Real.exp (lam * t)) • L := by
    intro t
    have h := hlam t
    rw [hr, Measure.map_smul _ (measurable_add_const _).aemeasurable, smul_comm] at h
    have h2 := congrArg (fun ρ : Measure (Fin (I.G.V.dV - 1) → ℝ) => r'⁻¹ • ρ) h
    simp only [smul_smul, ENNReal.inv_mul_cancel hr0 hrt, one_smul] at h2
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hr0 hrt, one_mul] at h2
  have hcar : ∀ᵐ w ∂(θa a), D.qc (I.G.Φ b w) = B := by
    rw [hr]
    refine Measure.ae_smul_measure ?_ r'
    rw [ae_iff, hΦ.comap_apply]
    refine measure_mono_null ?_ (hdis.fiber B ({B}ᶜ) (measurableSet_singleton _).compl (by simp))
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 haN, hcar] with w hwN hwq
  have hw : I.G.comp (I.G.Φ b w) ∈ I.G.completeC → D.Good η (I.G.Φ b w) ∧
      (∃ ce : IZ dw dq → ℝ, (∀ k, ce (Sum.inr (Sum.inr k)) = 0) ∧
        I.G.secι (I.G.comp (I.G.Φ b w)) (e (I.G.comp (I.G.Φ b w))) = D.Z (I.G.Φ b w) *ᵥ ce) ∧
      M (I.G.Φ b w) = D.Mup η e (I.G.Φ b w) := by
    by_contra h
    exact hwN (hNsub h)
  obtain ⟨hG, ⟨ce, hce0, hce⟩, hu⟩ := hw (by rw [hcompΦ]; exact hbc)
  rw [hcompΦ] at hce
  rw [D.Z_eq_of_comp ((hcompΦ w).trans (hcompΦ 0).symm)] at hce
  rw [hu]
  refine D.abs_lam_eq η I7 hbc e ce hce0 hce hG (by rw [hwq]; exact hL0) lam ?_
  rw [hwq]
  exact hLlam

end CoordData

/-! ### (7.6) per box with the upstairs multiplier -/

/-- the lifts of almost every point avoid a lift-null set (over the good locus, the lifts are
the deck translates of the Borel section, countably many) -/
theorem ae_lifts_notMem (η : Measure (unitAreaLocus A)) (hgoodx : ∀ᵐ x ∂η, x ∈ I.G.good)
    {N : Set I.G.Mt} (hN : I.G.lift η N = 0) :
    ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → p ∉ N := by
  obtain ⟨Nm, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null hN
  have hγ : ∀ γ : I.G.Γ, ∀ᵐ x ∂η, x ∈ μ.support → γ • I.G.sec x ∉ Nm := by
    intro γ
    have hEm : MeasurableSet {x | γ • I.G.sec x ∈ Nm} :=
      ((I.G.deck_cont γ).measurable.comp I.G.sec_meas) hNm
    have hSm : MeasurableSet (μ.support) := (Measure.isClosed_support (μ := μ)).measurableSet
    have hle : η ({x | γ • I.G.sec x ∈ Nm} ∩ μ.support) ≤ I.G.lift η Nm := by
      rw [I.G.lift_apply η Nm hNm, ← lintegral_indicator_one (hEm.inter hSm)]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ {x | γ • I.G.sec x ∈ Nm} ∩ μ.support
      · rw [indicator_of_mem hx, Pi.one_apply]
        have hne : (I.G.pr ⁻¹' {x} ∩ Nm).Nonempty := ⟨γ • I.G.sec x, by
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
          exact ⟨by rw [I.G.pr_deck, I.G.pr_sec x hx.2], hx.1⟩⟩
        rw [← ENat.toENNReal_one]
        exact ENat.toENNReal_le.2 (Set.one_le_encard_iff_nonempty.2 hne)
      · rw [indicator_of_notMem hx]
        exact zero_le
    have h0 : η ({x | γ • I.G.sec x ∈ Nm} ∩ μ.support) = 0 :=
      le_antisymm (hle.trans hN0.le) zero_le
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxs hxN
    exact hx ⟨hxN, hxs⟩
  filter_upwards [ae_all_iff.2 hγ, hgoodx] with x hx hg p hp hpN
  have hpg : I.G.pr p ∈ I.G.good := hp ▸ hg
  have h := I.G.repElt_spec hpg
  rw [hp] at h
  exact hx (I.G.repElt p) hg.2 (by rw [h]; exact hNsub hpN)

variable (I) in
/-- **The coset data with the link to an upstairs multiplier `M`** (fields 1–2 of `CosetData`
and the link `|λ| = M` on the larger-coset leaves; no downstairs `L0`, no `qlen`). -/
def BoxCosM (η : Measure (unitAreaLocus A)) (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (ScalSet : Set I.G.Mt) (M : I.G.Mt → ℝ) : Prop :=
  ∀ (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt), SigmaFinite β →
    IsFiberDisintegration (I.G.lift η) I.G.comp β κ' →
    ∀ᵐ b ∂β, b ∈ I.G.completeC →
      ∃ (qp : (Fin (I.G.V.dV - 1) → ℝ) → (Fin (I.G.V.dV - 1) → ℝ))
        (ν : Measure (Fin (I.G.V.dV - 1) → ℝ))
        (θa : (Fin (I.G.V.dV - 1) → ℝ) → Measure (Fin (I.G.V.dV - 1) → ℝ)),
        IsFiberDisintegration (I.G.secLeaf κ' b) qp ν θa ∧
        (∀ a, θa a ≠ 0 → (∀ᵐ w ∂(θa a), I.G.Φ b w ∈ ScalSet) → ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧
          (θa a).map (· + t • e b) = ENNReal.ofReal c • θa a) ∧
        (∀ᵐ a ∂ν, θa a ≠ 0 → ∀ lam : ℝ, (∀ t : ℝ, (θa a).map (· + t • e b) =
          ENNReal.ofReal (Real.exp (lam * t)) • θa a) →
            ∀ᵐ w ∂(θa a), |lam| = M (I.G.Φ b w))

/-- `BoxCosM` for the coordinate data: fields 1–2 by `cosetFieldsU` (proved), the link by
`boxLinkM_of_good` (proved from `abs_lam_eq`). -/
theorem boxCosM_of_good {dw dq : ℕ} (D : I.CoordData dw dq) (I7 : Sec7Inputs I.G)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (hlinkE : I.LinkE D η e) (hgood : ∀ᵐ p ∂(I.G.lift η), D.Good η p) (M : I.G.Mt → ℝ)
    (hM : ∀ᵐ p ∂(I.G.lift η), M p = D.Mup η e p) :
    I.BoxCosM η e {p | I.ScalC (D.zetaU η) p} M := by
  intro β κ' hβ hκ'
  filter_upwards [D.cosetFieldsU η I7 e hlinkE β κ' hκ',
    D.boxLinkM_of_good η I7 e hlinkE hgood M hM β κ' hβ hκ'] with b hb hb3 hbc
  obtain ⟨qp, ν, θa, h1, h2, h4⟩ := hb hbc
  exact ⟨qp, ν, θa, h1, h2, hb3 hbc qp ν θa h1 h4⟩

/-- **(7.6) at time `0` on the cover with the upstairs multiplier** (tex 2638–2647): the multiplier
per unit chart length `M q / ℓe(comp q)` (`M` the multiplier per unit of `e_b`, `ℓe_b > 0` the
chart length of `e_b`, D) and the translation by `± δ / ℓe_b` times `e_b` (G: `hmarg`). -/
theorem lift_box_leM (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    {β : Measure I.G.Cmp} [SigmaFinite β] {κ' : I.G.Cmp → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) I.G.comp β κ')
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (ScalSet : Set I.G.Mt)
    (M : I.G.Mt → ℝ) (hMm : Measurable M) (hcos : I.BoxCosM η e ScalSet M)
    (hcase : I.CaseAt (· ∈ ScalSet) η)
    (hcompl : I.G.lift η (I.G.comp ⁻¹' I.G.completeCᶜ) = 0)
    (ℓe : I.G.Cmp → ℝ) (hℓm : Measurable ℓe) (hℓpos : ∀ b, 0 < ℓe b) {δ : ℝ} (hδ : 0 < δ)
    (P Q : Set I.G.Mt) (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (hmarg : ∀ b ∈ I.G.completeC, ∀ w, I.G.Φ b w ∈ P → ∀ sg : ℝ, (sg = 1 ∨ sg = -1) →
      I.G.Φ b (w + (sg * (δ / ℓe b)) • e b) ∈ Q) (B0 : ℝ) :
    I.G.lift η (P ∩ {q | B0 ≤ M q / ℓe (I.G.comp q)}) ≤
      ENNReal.ofReal (Real.exp (-δ * B0)) * I.G.lift η Q := by
  have hΛm : Measurable fun q => M q / ℓe (I.G.comp q) :=
    hMm.div (hℓm.comp I.G.measurable_comp)
  have hPΛ : MeasurableSet (P ∩ {q | B0 ≤ M q / ℓe (I.G.comp q)}) :=
    hP.inter (measurableSet_le measurable_const hΛm)
  rw [hdis.measure_eq _ hPΛ, hdis.measure_eq _ hQ, ← lintegral_const_mul _
    (hdis.measurable_leaf _ hQ)]
  have hCm : MeasurableSet I.G.completeC := I.G.measurableSet_completeC
  have hN0m : MeasurableSet (I.G.comp ⁻¹' I.G.completeCᶜ) := I.G.measurable_comp hCm.compl
  have hinc : ∀ᵐ b ∂β, κ' b (I.G.comp ⁻¹' I.G.completeCᶜ) = 0 := by
    have h := hdis.measure_eq _ hN0m
    rw [hcompl] at h
    exact (lintegral_eq_zero_iff (hdis.measurable_leaf _ hN0m)).1 h.symm
  obtain ⟨Nn, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hcase)
  have hscb : ∀ᵐ b ∂β, κ' b Nn = 0 := by
    have h := hdis.measure_eq _ hNm
    rw [hN0] at h
    exact (lintegral_eq_zero_iff (hdis.measurable_leaf _ hNm)).1 h.symm
  refine lintegral_mono_ae ?_
  filter_upwards [hcos β κ' inferInstance hdis, hinc, hscb,
    Cover.ae_isLocallyFiniteMeasure_leaf I7 η hdis] with b hb hbinc hbN hbloc
  by_cases hbc : b ∈ I.G.completeC
  swap
  · have h1 : κ' b (I.G.comp ⁻¹' I.G.completeC) = 0 := hdis.fiber b _ hCm hbc
    have h0 : κ' b (P ∩ {q | B0 ≤ M q / ℓe (I.G.comp q)}) = 0 := by
      refine measure_mono_null (fun q _ => ?_) (measure_union_null h1 hbinc)
      by_cases hq : I.G.comp q ∈ I.G.completeC
      · exact Or.inl hq
      · exact Or.inr hq
    rw [h0]
    exact zero_le
  obtain ⟨qp, ν, θa, hd, h2, hl⟩ := hb hbc
  have hΦ := Cover.measurableEmbedding_Φ I7 hbc
  have hmap := Cover.map_secLeaf I7 hdis hbc
  have hread : ∀ E, MeasurableSet E → κ' b E = I.G.secLeaf κ' b (I.G.Φ b ⁻¹' E) := fun E hE => by
    conv_lhs => rw [← hmap]
    rw [Measure.map_apply hΦ.measurable hE]
  rw [hread _ hPΛ, hread _ hQ, hd.measure_eq _ (hΦ.measurable hPΛ),
    hd.measure_eq _ (hΦ.measurable hQ), ← lintegral_const_mul _ (hd.measurable_leaf _ _)]
  swap; exact hΦ.measurable hQ
  have hθloc : IsLocallyFiniteMeasure (I.G.secLeaf κ' b) := by
    have := hbloc
    exact Cover.secLeaf_isLocallyFiniteMeasure I7 hbc
  have hlocA := ae_isLocallyFiniteMeasure_of_disint hd
  have hNa : ∀ᵐ a ∂ν, θa a (I.G.Φ b ⁻¹' Nn) = 0 := by
    have h := hd.measure_eq _ (hΦ.measurable hNm)
    rw [← hread _ hNm, hbN] at h
    exact (lintegral_eq_zero_iff (hd.measurable_leaf _ (hΦ.measurable hNm))).1 h.symm
  refine lintegral_mono_ae ?_
  filter_upwards [hlocA, hNa, hl] with a hal haN hla
  by_cases h0 : θa a = 0
  · simp [h0]
  have hsc : ∀ᵐ w ∂(θa a), I.G.Φ b w ∈ ScalSet := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 haN] with w hw
    by_contra hcon
    refine hw (hNsub ?_)
    intro h
    exact hcon (h (by rw [I.G.comp_Φ b hbc]; exact hbc))
  have ht0 : 0 < δ / ℓe b := div_pos hδ (hℓpos b)
  have hset : I.G.Φ b ⁻¹' (P ∩ {q | B0 ≤ M q / ℓe (I.G.comp q)}) =
      I.G.Φ b ⁻¹' P ∩ {w | B0 ≤ M (I.G.Φ b w) / ℓe b} := by
    ext w
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, I.G.comp_Φ b hbc]
  rw [hset]
  refine Box716.leaf_box_bound (θa a) (e b) (h2 a h0 hsc) hδ ht0 _ _ (hΦ.measurable hQ)
    (fun w hw sg hsg => hmarg b hbc w hw sg hsg) _ (fun lam hlam => ?_) B0
  filter_upwards [hla h0 lam hlam] with w hw
  rw [hw]
  field_simp [(hℓpos b).ne']

private lemma aSL_smul_inv2 (j : ℝ) {Z : Type*} [MulAction SL(2, ℝ) Z] (q : Z) :
    SL2.aSL j • SL2.aSL (-j) • q = q := by
  rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]

/-- **(7.6) on the restriction of the label to a box at time `-j`, with the box multiplier read in
the chart of the box** (tex 2636–2647): `L_{j,i}(x) = M(a_j s_i x) / ℓe_{j,i}(b)` is the multiplier
per unit of Euclidean quotient length in the chart of box `i` at time `-j` ("At time `-j` let `L_j`
be the absolute logarithmic multiplier per unit of Euclidean quotient length in a flat chart"), `M`
the multiplier per unit of `e_b` at the marked lift pulled back to time `0`, `ℓe_{j,i}(b)` the
chart length of `e_b` (D). -/
theorem measure_inner_ge_le_boxM (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] {β : Measure I.G.Cmp} [SigmaFinite β] {κ' : I.G.Cmp → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) I.G.comp β κ')
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (ScalSet : Set I.G.Mt)
    (M : I.G.Mt → ℝ) (hMm : Measurable M) (hcos : I.BoxCosM η e ScalSet M)
    (hcase : I.CaseAt (· ∈ ScalSet) η)
    (hcompl : I.G.lift η (I.G.comp ⁻¹' I.G.completeCᶜ) = 0)
    (inner outer : Set (unitAreaLocus A)) (hin : MeasurableSet inner)
    (hout : MeasurableSet outer) (hio : inner ⊆ outer)
    (s : unitAreaLocus A → I.G.Mt) (hsm : Measurable s) (hspr : ∀ x ∈ outer, I.G.pr (s x) = x)
    (hsimg : ∀ E, MeasurableSet E → E ⊆ outer → MeasurableSet (s '' E))
    (ℓe : I.G.Cmp → ℝ) (hℓm : Measurable ℓe) (hℓpos : ∀ b, 0 < ℓe b) {δ : ℝ} (hδ : 0 < δ)
    (j : ℕ)
    (hmargin : ∀ x ∈ inner, ∀ b ∈ I.G.completeC, ∀ w, I.G.Φ b w = SL2.aSL (j : ℝ) • s x →
      ∀ sg : ℝ, (sg = 1 ∨ sg = -1) →
        SL2.aSL (-(j : ℝ)) • I.G.Φ b (w + (sg * (δ / ℓe b)) • e b) ∈ s '' outer)
    (B0 : ℝ) :
    (η.map fun x => SL2.aSL (-(j : ℝ)) • x)
        (inner ∩ {x | B0 ≤ M (SL2.aSL (j : ℝ) • s x) / ℓe (I.G.comp (SL2.aSL (j : ℝ) • s x))}) ≤
      ENNReal.ofReal (Real.exp (-δ * B0)) * (η.map fun x => SL2.aSL (-(j : ℝ)) • x) outer := by
  set h : SL(2, ℝ) := SL2.aSL (-(j : ℝ)) with hh
  have hψ : Measurable fun q : I.G.Mt => h • q := (I.G.continuous_smul_const h).measurable
  have hsj : Measurable fun x => SL2.aSL (j : ℝ) • s x :=
    (I.G.continuous_smul_const _).measurable.comp hsm
  have hΛm : Measurable fun x => M (SL2.aSL (j : ℝ) • s x) /
      ℓe (I.G.comp (SL2.aSL (j : ℝ) • s x)) :=
    (hMm.comp hsj).div (hℓm.comp (I.G.measurable_comp.comp hsj))
  set E := inner ∩ {x | B0 ≤ M (SL2.aSL (j : ℝ) • s x) / ℓe (I.G.comp (SL2.aSL (j : ℝ) • s x))}
    with hEdef
  have hE : MeasurableSet E := hin.inter (measurableSet_le measurable_const hΛm)
  have hEo : E ⊆ outer := fun x hx => hio hx.1
  have hsE := hsimg E hE hEo
  have hsO := hsimg outer hout subset_rfl
  have hsI := hsimg inner hin hio
  set P : Set I.G.Mt := (fun q => h • q) ⁻¹' (s '' inner) with hP
  set Q : Set I.G.Mt := (fun q => h • q) ⁻¹' (s '' outer) with hQ
  have hle := lift_box_leM I7 η hdis e ScalSet M hMm hcos hcase hcompl ℓe hℓm hℓpos
    hδ P Q (hψ hsI) (hψ hsO) (fun b hb w hw sg hsg => by
      obtain ⟨x, hx, hxw⟩ := hw
      have hw' : I.G.Φ b w = SL2.aSL (j : ℝ) • s x := by
        rw [hxw, hh, aSL_smul_inv2]
      exact hmargin x hx b hb w hw' sg hsg) B0
  rw [← I.G.lift_image_sheet _ s hspr hE hEo hsE, ← I.G.lift_image_sheet _ s hspr hout subset_rfl
    hsO, I.G.lift_map_smul, Measure.map_apply hψ hsE, Measure.map_apply hψ hsO]
  refine le_trans (measure_mono ?_) hle
  rintro q ⟨x, ⟨hxi, hxB⟩, hxq⟩
  have hq : q = SL2.aSL (j : ℝ) • s x := by
    have := congrArg (fun z => SL2.aSL (j : ℝ) • z) hxq
    simp only [hh, aSL_smul_inv2] at this
    exact this.symm
  refine ⟨⟨x, hxi, hxq⟩, ?_⟩
  show B0 ≤ M q / ℓe (I.G.comp q)
  rw [hq]
  exact hxB

/-- **The last field of `CosetData` from the vanishing of an upstairs multiplier** (the link
`|λ| = M` of `BoxCosM` on the leaves). -/
theorem cosetData_of_M (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (ScalSet : Set I.G.Mt) (M : I.G.Mt → ℝ)
    (hcos : I.BoxCosM η e ScalSet M) (hM0 : ∀ᵐ p ∂(I.G.lift η), M p = 0) :
    I.CosetData η e ScalSet := by
  intro β κ' hβ hdis
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hM0)
  have hNb : ∀ᵐ b ∂β, κ' b N = 0 := by
    rw [hdis.measure_eq N hNm] at hN0
    exact (lintegral_eq_zero_iff (hdis.measurable_leaf N hNm)).1 hN0
  filter_upwards [hcos β κ' hβ hdis, hNb] with b hb hbN hbc
  obtain ⟨qp, ν, θa, hd, hq, hl⟩ := hb hbc
  refine ⟨qp, ν, θa, hd, hq, ?_⟩
  have hpre : MeasurableSet (I.G.Φ b ⁻¹' N) := (I.G.measurable_Φ b) hNm
  have hθN : I.G.secLeaf κ' b (I.G.Φ b ⁻¹' N) = 0 := by
    rw [Cover.secLeaf, (Cover.measurableEmbedding_Φ I7 hbc).comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) hbN
  have hνN : ∀ᵐ a ∂ν, θa a (I.G.Φ b ⁻¹' N) = 0 := by
    rw [hd.measure_eq _ hpre] at hθN
    exact (lintegral_eq_zero_iff (hd.measurable_leaf _ hpre)).1 hθN
  filter_upwards [hl, hνN] with a ha haN h0 lam hlam
  have hz : ∀ᵐ w ∂(θa a), M (I.G.Φ b w) = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 haN] with w hw
    by_contra hc
    exact hw (hNsub hc)
  have hne : (ae (θa a)).NeBot := ae_neBot.2 h0
  obtain ⟨w, hw1, hw2⟩ := ((ha h0 lam hlam).and hz).exists
  rw [hw2] at hw1
  exact abs_eq_zero.1 hw1

variable (I) in
/-- **Box-local inputs of Lemma 7.16 with box-local multipliers** (tex 2634–2657), for coordinate
data `D`, a label `η` and the stage direction `e`.  No downstairs `L0`, no normalization `qlen`,
no units factorization: the multiplier is the constructed `Mup = |csc|·Λc` (per unit of `e_b`),
read in each box chart after division by the chart length of `e_b`.  Fields (tex v14):
* `hcsc` (D): the scalar coordinate `csc` of `e_b` is measurable up to a lift-null set (the
  measurability of `b ↦ ι_b e_b`, not available from the chosen section data; `Λc` is measurable,
  `CoordData.measurable_Λc`);
* `inner, outer, hinF, hout, hio, hcov` (G): boxes, relatively open in `M = supp μ`, covering `M`
  ("Cover a compact set of sufficiently high earlier mass by finitely many inner boxes");
* `s, hsm, hspr, hsimg` (G): "Statements in a particular box use the unique marked lift of that
  box" (tex 2524);
* `ℓe, hℓem, hℓepos` (D): `ℓe j i b` is the Euclidean quotient length of `e_b` in the chart of box
  `i` at time `-j` ("per unit of Euclidean quotient length in a flat chart", tex 2636); with it the
  box multiplier is `L_{j,i}(x) = Mup(a_j s_i x) / ℓe_{j,i}(b)`;
* `δ, hδ, hmargin` (G): "translate by `δ` times the … representative of the unit class, with the
  sign that increases mass.  This stays in the outer chart" (tex 2645–2647): translation by
  `± δ / ℓe` times `e_b` (chart displacement `δ`), pulled back by `a_{-j}`;
* `ℓ, hℓm, hℓpos` (D): `ℓ j i p` is the Euclidean quotient length in the chart of box `i` at time
  `-j` of the pulled-back class of `e` at the lift `p` ("pull back a shortest unit representative
  `v` …  The earlier class of `dT^{-1}v`", tex 2650–2652; here `v = e_{comp p}`);
* `hsame` (D/G): "The earlier class of `dT^{-1}v` has the same logarithmic multiplier" (tex
  2651): at almost every point `y`, for every complete lift `p` of `y` and every box `i`
  containing `a_{-j} y`, the multiplier of the pulled-back class read in box `i`
  (`L_{j,i}(a_{-j} y) · ℓ_{j,i}(p)`) equals the multiplier of `e` at `p`; written without
  division: `Mup(q) · ℓ = Mup(p) · ℓe(comp q)`, `q = a_j s_i(a_{-j} y)` the marked lift of the box
  pulled back to time `0`.  When `q ≠ p` the two lifts differ by a deck transformation; the
  relation is then the deck equivariance of the multiplier per unit chart length (tex 2623,
  "equivariance of the coordinates and of the disintegrations"; the chart length of the class is
  read in the chart of the box);
* `hcmp` (G): on a compact set the chart length of the pulled-back class is bounded by its
  harmonic norm at time `-j` with the common first-row factor `e^{-j}` ("The first row receives
  the common factor `e^{j}`"; "On compact sets all comparisons between flat and Hodge norms are
  uniform", tex 812), at every lift (all lifts lie over `M`, `pr_mem`). -/
structure BoxInputsM {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) where
  hcsc : AEMeasurable (D.csc e) (I.G.lift η)
  inner : ℕ → Set (unitAreaLocus A)
  outer : ℕ → Set (unitAreaLocus A)
  hinF : Box716.FinCover μ.support inner
  hout : ∀ i, MeasurableSet (outer i)
  hio : ∀ i, inner i ⊆ outer i
  hcov : μ.support ⊆ ⋃ i, inner i
  s : ℕ → unitAreaLocus A → I.G.Mt
  hsm : ∀ i, Measurable (s i)
  hspr : ∀ i, ∀ x ∈ outer i, I.G.pr (s i x) = x
  hsimg : ∀ i E, MeasurableSet E → E ⊆ outer i → MeasurableSet (s i '' E)
  ℓe : ℕ → ℕ → I.G.Cmp → ℝ
  hℓem : ∀ j i, Measurable (ℓe j i)
  hℓepos : ∀ j i b, 0 < ℓe j i b
  δ : ℝ
  hδ : 0 < δ
  hmargin : ∀ (j : ℕ) i, ∀ x ∈ inner i, ∀ b ∈ I.G.completeC, ∀ w,
    I.G.Φ b w = SL2.aSL (j : ℝ) • s i x → ∀ sg : ℝ, (sg = 1 ∨ sg = -1) →
      SL2.aSL (-(j : ℝ)) • I.G.Φ b (w + (sg * (δ / ℓe j i b)) • e b) ∈ s i '' outer i
  ℓ : ℕ → ℕ → I.G.Mt → ℝ
  hℓm : ∀ j i, Measurable (ℓ j i)
  hℓpos : ∀ j i p, 0 < ℓ j i p
  hsame : ∀ (j : ℕ) i, ∀ᵐ y ∂η, ∀ p : I.G.Mt, I.G.pr p = y → I.G.comp p ∈ I.G.completeC →
    SL2.aSL (-(j : ℝ)) • y ∈ inner i →
      D.Mup η e (SL2.aSL (j : ℝ) • s i (SL2.aSL (-(j : ℝ)) • y)) * ℓ j i p =
        D.Mup η e p * ℓe j i (I.G.comp (SL2.aSL (j : ℝ) • s i (SL2.aSL (-(j : ℝ)) • y)))
  hcmp : ∀ i, ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ Kc : ℝ, 0 ≤ Kc ∧
    ∀ p : I.G.Mt, ∃ w : Fin I.G.V.dV → ℝ, I.G.V.Ωf w (I.G.dev p).2 = 0 ∧ ∀ j : ℕ,
      SL2.aSL (-(j : ℝ)) • I.G.pr p ∈ K → SL2.aSL (-(j : ℝ)) • I.G.pr p ∈ outer i →
        ℓ j i p ^ 2 ≤ Kc * (Real.exp (-(2 * (j : ℝ))) * I.G.harmQ (SL2.aSL (-(j : ℝ)) • p) w)

namespace BoxInputsM

variable {dw dq : ℕ} {D : I.CoordData dw dq} {η : Measure (unitAreaLocus A)}
  {e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ}

lemma measurableSet_inner (B : I.BoxInputsM D η e) (i : ℕ) : MeasurableSet (B.inner i) :=
  B.hinF.meas i

/-- **Lemma 7.16, second half, with box-local multipliers: the multiplier vanishes at almost
every center** (tex 2634–2657).  For each deck translate `γ · sec` of the Borel section
(countably many) the contradiction `Box716.ae_eq_zero_of_box_bounds2` is run with the terminal
multiplier `F(y) = Mup(γ · sec y)` (per unit of the representative `e` at that lift), the box
multipliers `L_{j,i}` read in the box charts, (7.6) per box (`measure_inner_ge_le_boxM`), the
relation `hsame` and "length → 0 at compact hits" from (5.4) at that lift
(`Cover.eventually_len_lt_of_yperp` with `hcmp`).  Since every lift over the good locus is such
a translate, `Mup` (in its measurable version `Mmes`) vanishes at almost every point of the
counting lift.

Inputs: `B` (G/D, `BoxInputsM`); `I7` (G); `η` a probability (D: a label); `hcase` (scalar case,
tex 2584–2586); `hcompl` (Lemma 7.2 a.s.); `φ, htight` (tightness along a subsequence,
`ae_label_subseq_tight`); `hy` ((5.4), `ae_yperpEventually`); `hgoodx` (the good locus,
`ae_good_of_heights`); `hlinkE` (D: `LinkE`), `hgood` (good centers a.e.,
`ae_good_pos`/`ae_good_neg`). -/
theorem ae_Mmes_eq_zero [IsProbabilityMeasure η] (B : I.BoxInputsM D η e) (I7 : Sec7Inputs I.G)
    (hcase : I.CaseAt (I.ScalC (D.zetaU η)) η)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (unitAreaLocus A), IsCompact K ∧
      ∀ k, η {x | SL2.aSL (-((φ k : ℕ) : ℝ)) • x ∉ K} ≤ ε)
    (hy : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p)
    (hgoodx : ∀ᵐ x ∂η, x ∈ I.G.good) (hlinkE : I.LinkE D η e)
    (hgood : ∀ᵐ p ∂(I.G.lift η), D.Good η p) :
    ∀ᵐ p ∂(I.G.lift η), D.Mmes η e B.hcsc p = 0 := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, κ', hβ, -, hdis, -⟩ := exists_isFiberDisintegration (I.G.lift η) I.G.measurable_comp
  set M := D.Mmes η e B.hcsc with hMdef
  have hMm : Measurable M := D.measurable_Mmes η e B.hcsc
  have hcos := I.boxCosM_of_good D I7 η e hlinkE hgood M (D.ae_Mmes_eq η e B.hcsc)
  have hcompl0 := lift_incomplete_null (I := I) η hcompl
  -- `M = Mup` at all lifts of almost every point
  have hNl : I.G.lift η {p | M p ≠ D.Mup η e p} = 0 := ae_iff.1 (D.ae_Mmes_eq η e B.hcsc)
  have hTr := ae_lifts_notMem η hgoodx hNl
  have hTr' : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → M p = D.Mup η e p := by
    filter_upwards [hTr] with x hx p hp
    by_contra h
    exact hx p hp h
  have hsupp : ∀ᵐ x ∂η, x ∈ μ.support := hgoodx.mono fun x hx => hx.2
  have hsj : ∀ (j : ℕ) i, Measurable fun x : unitAreaLocus A => SL2.aSL (j : ℝ) • B.s i x :=
    fun j i => (I.G.continuous_smul_const _).measurable.comp (B.hsm i)
  have hγ : ∀ γ : I.G.Γ, ∀ᵐ y ∂η, M (γ • I.G.sec y) = 0 := by
    intro γ
    have hγs : Measurable fun y : unitAreaLocus A => γ • I.G.sec y :=
      (I.G.deck_cont γ).measurable.comp I.G.sec_meas
    refine Box716.ae_eq_zero_of_box_bounds2 η (by rw [measure_univ])
      (fun j x => SL2.aSL (-(j : ℝ)) • x) (fun j => measurable_smul_unitArea _)
      (fun y => M (γ • I.G.sec y)) (fun y => D.Mmes_nonneg η e B.hcsc _) φ hφ htight
      B.inner B.outer μ.support (Measure.isClosed_support (μ := μ)) B.hinF B.hio B.hout
      (fun j => by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hsupp] with y hy hy'
        exact hy' ((I.G.smul_mem_support_iff _ y).2 hy))
      (fun j i x => M (SL2.aSL (j : ℝ) • B.s i x) /
        B.ℓe j i (I.G.comp (SL2.aSL (j : ℝ) • B.s i x))) B.hδ
      (fun j i Bv => measure_inner_ge_le_boxM I7 η hdis e _ M hMm hcos hcase hcompl0
        (B.inner i) (B.outer i) (B.measurableSet_inner i) (B.hout i) (B.hio i) (B.s i) (B.hsm i)
        (B.hspr i) (B.hsimg i) (B.ℓe j i) (B.hℓem j i) (B.hℓepos j i) B.hδ j (B.hmargin j i) Bv)
      (fun j i y => B.ℓ j i (γ • I.G.sec y)) (fun j i => (B.hℓm j i).comp hγs)
      (fun j i y => B.hℓpos j i _) (fun j i => ?_) (fun i K hK r hr => ?_)
    · -- the relation with the terminal multiplier
      filter_upwards [B.hsame j i, hTr', hcompl, hgoodx] with y hs hT hc hg hin
      have hp : I.G.pr (γ • I.G.sec y) = y := by rw [I.G.pr_deck, I.G.pr_sec y hg.2]
      have hq : I.G.pr (SL2.aSL (j : ℝ) • B.s i (SL2.aSL (-(j : ℝ)) • y)) = y := by
        rw [I.G.pr_smul, B.hspr i _ (B.hio i hin), aSL_smul_inv2]
      have h1 := hs _ hp (hc _ hp) hin
      have hℓe := B.hℓepos j i (I.G.comp (SL2.aSL (j : ℝ) • B.s i (SL2.aSL (-(j : ℝ)) • y)))
      show M (SL2.aSL (j : ℝ) • B.s i (SL2.aSL (-(j : ℝ)) • y)) /
          B.ℓe j i (I.G.comp (SL2.aSL (j : ℝ) • B.s i (SL2.aSL (-(j : ℝ)) • y))) *
          B.ℓ j i (γ • I.G.sec y) = M (γ • I.G.sec y)
      rw [hT _ hq, hT _ hp, div_mul_eq_mul_div, div_eq_iff hℓe.ne', h1]
    · -- length → 0 at compact hits, from (5.4) at the lift `γ · sec y`
      obtain ⟨Kc, hKc, hx⟩ := B.hcmp i K hK
      filter_upwards [hy, hgoodx] with y hyy hg
      have hp : I.G.pr (γ • I.G.sec y) = y := by rw [I.G.pr_deck, I.G.pr_sec y hg.2]
      obtain ⟨w, hw, hj⟩ := hx (γ • I.G.sec y)
      have h := I.G.eventually_len_lt_of_yperp (hyy _ hp) hw hKc
        (fun j => B.ℓ j i (γ • I.G.sec y))
        (fun j => SL2.aSL (-(j : ℝ)) • y ∈ K ∧ SL2.aSL (-(j : ℝ)) • y ∈ B.outer i)
        (fun j hj' => hj j (by rw [hp]; exact hj'.1) (by rw [hp]; exact hj'.2)) hr
      filter_upwards [h] with j hj hK' hO
      exact hj ⟨hK', hO⟩
  have hall := ae_all_iff.2 hγ
  refine I.ae_lift_of_ae η ?_
  filter_upwards [hall, hgoodx] with x hx hg p hp
  have hpg : I.G.pr p ∈ I.G.good := hp ▸ hg
  have h := I.G.repElt_spec hpg
  rw [hp] at h
  rw [← h]
  exact hx _

end BoxInputsM

end StratumInputs
end Thm18
end RationalBilliards
