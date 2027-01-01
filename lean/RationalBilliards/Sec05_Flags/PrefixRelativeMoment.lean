/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec05_Flags.PrefixRelativeRow

/-!
# The increments and the moment bound of Lemma 5.8, relative row, on the stratum

The inputs of the probabilistic part of Lemma 5.8 (`PrefixIn`) hold for the canonical flag of the
measures of Theorem 1.10 (`prefixIn_stratum`): `Bd m l` bounds the backward transport of `E_n` from
the `m`-th earlier point over `l` more steps, `sc t` is the size of the `t`-th one-step shear.
Consequences are the moment bound (5.5) (`PrefixIn.moment`) and the tails (5.7) of the increments
(`PrefixIn.delta_tail`).

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace RelPrefix58

open Thm18 Dynamics Moduli Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  [𝔐.CoverFacts]

/-- **The inputs of the relative row of Lemma 5.8 hold on the stratum** (tex 2030-2050), with
`E_n = F_n`, `n = dim B / 2 > 0`, `χ = -λ_n = Λ_{n-1} - Λ_n`: the Hodge bound for the unit steps,
the backward contraction of `E_n` (Proposition 5.3 (ii)) and the one-step shears (Lemma 5.2).
Hypotheses: the setting of Theorem 1.10, as in `relPrefixTail_stratum`. -/
theorem prefixIn_stratum (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hFl : I.IsCanonFlag FI ν Fl)
    (hn0 : 0 < (I.G.V.N - 2) / 2) :
    PrefixIn ν (BdY I.G (I.canonFrames FI Fl ((I.G.V.N - 2) / 2))) (scY I.G)
      (I.Λ ((I.G.V.N - 2) / 2 - 1) - I.Λ ((I.G.V.N - 2) / 2)) (KS I.G) (DS I.G) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set n := (I.G.V.N - 2) / 2 with hndef
  have hn : n ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  set P := I.canonFrames FI Fl n with hPdef
  set χ := I.Λ (n - 1) - I.Λ n with hχdef
  have hbase := I.ae_baseGood hg hκ x₀ FI ν hgood Fl hFl
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  obtain ⟨hFm, hπ, hFU, -, -, -⟩ := hFl
  obtain ⟨hρp, hρU, hρH⟩ := tauLift_props FI F (fun a => (hF a).lsc.measurable) Cb ν hU hgood
    (fun s a => hH a s)
  obtain ⟨Cs, hCs, hCss⟩ := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  obtain ⟨C₁, c₁, hc₁, hSt⟩ := I.stepTails_backwardClass hg hκ ν ⟨Cs, hCs, hCss⟩
  have hPm : Measurable P := by
    have e : P = relFrame FI n (Fl n hn) := by
      funext x; simp only [hPdef, StratumInputs.canonFrames, hn, ↓reduceDIte]
    rw [e]; exact measurable_relFrame FI (hFm n hn)
  have hGm : ∀ k, Measurable (GY I.G P k) := fun k => by
    have e : GY I.G P k = fun Y => I.G.balCocycle (SL2.aSL (-(k : ℝ))) Y * P Y :=
      funext fun Y => GY_eq I P k Y
    rw [e]; exact measurable_matrix_mul (I.G.measurable_balCocycle _) hPm
  have hd2 : ((I.G.V.N - 2 : ℕ) : ℝ) ^ 2 ≤ DS I.G := by unfold DS; linarith
  have hgoodP : ∀ᵐ Y ∂ν, 0 < gramDet (P Y) := hbase.mono fun x hx => (frame_props I FI Fl hx).1
  exact {
    hχ := by
      have h := L57R.Λ_lt_succ I (l := n - 1) (by omega)
      rw [Nat.sub_add_cancel hn0] at h
      rw [hχdef]; linarith
    hK := KS_one_le I.G
    hD := DS_one_le I.G
    hBdm := fun k l => measurable_entrySum' (measurable_matrix_mul (measurable_matrix_mul
      (hGm _) (measurable_matrix_inv (measurable_matrix_mul (measurable_matrix_transpose (hGm _))
        (hGm _)))) (measurable_matrix_transpose (hGm _)))
    hscm := fun t => measurable_entrySum' ((I.G.relCocycle.C_meas _).comp
      (measurable_smul_unitArea _))
    hBd0 := fun _ _ _ => entrySum_nonneg _
    hsc0 := fun _ _ => entrySum_nonneg _
    hH := by
      filter_upwards [hgoodP] with Y hY
      intro k l
      refine (entrySum_majX_le (GY_pos I P hY k) (pow_nonneg (by linarith [KS_one_le I.G]) l)
        (eucl_GY_le I P Y k l)).trans ?_
      exact mul_le_mul_of_nonneg_right hd2 (pow_nonneg (by linarith [KS_one_le I.G]) l)
    hT := fun η hη => by
      obtain ⟨C₂, c₂, hc₂, hT⟩ := tail_G I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
        ⟨∅, Or.inl rfl⟩ O Cb hCb (ν.map (τB FI)) hρU hρH hn0 hn (hFm n hn) (hπ n hn) (hFU n hn)
        (ε := η) hη
      refine ⟨C₂, c₂, hc₂, fun k l => ?_⟩
      set CtS := {ω : Cover.FlatBundle FI 0 | ∃ v : Fin n → ℝ,
        Real.exp (2 * l * (I.Λ (n - 1) - I.Λ n + η)) *
          (((Abw FI k ω * frS FI n (Fl n hn ω).1) *ᵥ v) ⬝ᵥ
            ((Abw FI k ω * frS FI n (Fl n hn ω).1) *ᵥ v)) <
        ((Abw FI (k + l) ω * frS FI n (Fl n hn ω).1) *ᵥ v) ⬝ᵥ
          ((Abw FI (k + l) ω * frS FI n (Fl n hn ω).1) *ᵥ v)}
      have hsub : {Y | DS I.G * Real.exp ((χ + η) * l) < BdY I.G P k l Y} ⊆
          {Y | ¬ (Y ∈ I.G.good ∧ 0 < gramDet (P Y))} ∪ τB FI ⁻¹' CtS := by
        intro Y hY
        by_contra hno
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Set.mem_preimage] at hno
        obtain ⟨⟨hYg, hYP⟩, hct⟩ := hno
        have hct' : ∀ v : Fin n → ℝ, eucl (GY I.G P (k + l) Y *ᵥ v) ≤
            Real.exp ((χ + η) * l) * eucl (GY I.G P k Y *ᵥ v) := by
          intro v
          have h1 := not_lt.1 fun h => hct ⟨v, h⟩
          have e1 : ∀ k', (GY I.G P k' Y *ᵥ v) ⬝ᵥ (GY I.G P k' Y *ᵥ v) =
              ((Abw FI k' (τB FI Y) * frS FI n (Fl n hn (τB FI Y)).1) *ᵥ v) ⬝ᵥ
                ((Abw FI k' (τB FI Y) * frS FI n (Fl n hn (τB FI Y)).1) *ᵥ v) := fun k' => by
            rw [GY_eq, ← Matrix.mulVec_mulVec]
            exact L57R.dot_balCocycle_canon I FI Fl hn hYg k' v
          rw [← e1, ← e1] at h1
          have e2 : Real.exp (2 * l * (I.Λ (n - 1) - I.Λ n + η)) =
              Real.exp ((χ + η) * l) ^ 2 := by
            rw [← Real.exp_natCast_mul]; congr 1; rw [hχdef]; push_cast; ring
          rw [e2] at h1
          rw [eucl, eucl, ← Real.sqrt_sq (Real.exp_pos ((χ + η) * l)).le, ← Real.sqrt_mul
            (sq_nonneg _)]
          exact Real.sqrt_le_sqrt h1
        have hb := entrySum_majX_le (GY_pos I P hYP k) (Real.exp_pos _).le hct'
        have hY' : DS I.G * Real.exp ((χ + η) * l) < BdY I.G P k l Y := hY
        have : BdY I.G P k l Y ≤ DS I.G * Real.exp ((χ + η) * l) :=
          hb.trans (mul_le_mul_of_nonneg_right hd2 (Real.exp_pos _).le)
        linarith
      have hnull : ν {Y | ¬ (Y ∈ I.G.good ∧ 0 < gramDet (P Y))} = 0 := by
        rw [← ae_iff]; filter_upwards [hgood, hgoodP] with Y h1 h2 using ⟨h1, h2⟩
      calc ν {Y | DS I.G * Real.exp ((χ + η) * l) < BdY I.G P k l Y}
          ≤ ν {Y | ¬ (Y ∈ I.G.good ∧ 0 < gramDet (P Y))} + ν (τB FI ⁻¹' CtS) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ 0 + (ν.map (τB FI)) CtS := add_le_add (le_of_eq hnull)
            (Measure.le_map_apply (measurable_τB FI).aemeasurable _)
        _ ≤ ENNReal.ofReal (C₂ * Real.exp (-c₂ * l)) := by rw [zero_add]; exact hT k l
    hS := by
      refine ⟨max C₁ 0, c₁, hc₁, fun t s hs => ?_⟩
      set f : unitAreaLocus A → unitAreaLocus A := fun x => SL2.aSL (-(t : ℝ)) • x
      set T := {y : unitAreaLocus A | s <
        Real.log (1 + entrySum (I.G.relCocycle.C (SL2.aSL (-1)) y))}
      have hST : {Y | s < Real.log (1 + scY I.G t Y)} = f ⁻¹' T := rfl
      have hbc : backwardClass ν (ν.map f) := ⟨(t : ℝ), Nat.cast_nonneg _, rfl⟩
      have h1 := hSt (ν.map f) hbc s hs
      have hprob : IsProbabilityMeasure (ν.map f) :=
        backwardClass_prob measurable_smul_unitArea ν hbc
      calc ν {Y | s < Real.log (1 + scY I.G t Y)} ≤ ν.map f T := by
            rw [hST]; exact Measure.le_map_apply (measurable_smul_unitArea _).aemeasurable T
        _ = ENNReal.ofReal ((ν.map f).real T) := (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (max C₁ 0 * Real.exp (-c₁ * s)) := ENNReal.ofReal_le_ofReal
            (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) }

/-- **(5.7) for the relative row, abstract form** (tex 2020-2050): `m + 1` is the point from which
one goes back `l` steps.  The three factors bound the backward transport of `E_n ⊕ K` over `l` steps
(contraction of `E_n` and the kernel sum), the quotient action over these steps, and the change of
the reference inverse in one step; their product is at most `C e^{-al}` outside mass `C e^{-bl}`. -/
theorem PrefixIn.delta_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Bd : ℕ → ℕ → Ω → ℝ} {sc : ℕ → Ω → ℝ} {χ K D : ℝ} (H : PrefixIn μ Bd sc χ K D) :
    ∃ C a b : ℝ, 0 < C ∧ 0 < a ∧ 0 < b ∧ ∀ m l : ℕ,
      μ {ω | C * Real.exp (-a * l) < (Bd (m + 1) l ω +
          ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω + 1) * Bd (m + 1) l ω *
            (D * K * (K + sc m ω))} ≤ ENNReal.ofReal (C * Real.exp (-b * l)) := by
  have hK := H.hK
  have hD := H.hD
  have hχ := H.hχ
  set η := -χ / 10 with hηd
  have hη : 0 < η := by rw [hηd]; linarith
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := H.hT η hη
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := H.prefixB_mass hη
  obtain ⟨C₃, c₃, hC₃, hc₃, h₃⟩ := H.prefixS_mass hη
  obtain ⟨C₄, c₄, hc₄, h₄⟩ := H.hS
  set C₅ := D * D * K * (K + 1) * (2 * D + 1) * (1 + 1 / η) with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  set b := min (min c₁ c₂) (min c₃ (c₄ * η)) with hb
  have hb0 : 0 < b := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ (by positivity))
  refine ⟨C₅ + (max C₁ 0 + C₂ + (C₃ + max C₄ 0)), 5 * η, b, by positivity, by positivity, hb0,
    fun m l => ?_⟩
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hexp : ∀ {C' c' : ℝ}, 0 ≤ C' → b ≤ c' →
      C' * Real.exp (-c' * l) ≤ C' * Real.exp (-b * l) := fun hC' hc' =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC'
  set E₁ := {ω | D * Real.exp ((χ + η) * l) < Bd (m + 1) l ω}
  set E₂ := {ω | ∃ t < l, D * Real.exp (η * l) < Bd (m + 1) t ω}
  set E₃ := {ω | ∃ t < l, η * l < Real.log (1 + sc (m + 1 + t) ω)}
  set E₄ := {ω | η * l < Real.log (1 + sc m ω)}
  have hsub : {ω | (C₅ + (max C₁ 0 + C₂ + (C₃ + max C₄ 0))) * Real.exp (-(5 * η) * l) <
      (Bd (m + 1) l ω + ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω + 1) *
        Bd (m + 1) l ω * (D * K * (K + sc m ω))} ⊆ (E₁ ∪ E₂) ∪ (E₃ ∪ E₄) := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_union, not_or, E₁, E₂, E₃, E₄, Set.mem_ofPred_eq, not_lt, not_exists,
      not_and] at hno
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hno
    rw [Set.mem_ofPred_eq] at hω
    refine absurd hω (not_lt.2 ?_)
    set X := Real.exp (η * l) with hX
    have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
    have hscX : ∀ t, Real.log (1 + sc t ω) ≤ η * l → sc t ω ≤ X := fun t ht => by
      have h0 := H.hsc0 t ω
      have := (Real.log_le_iff_le_exp (by linarith)).1 ht
      linarith
    set W := Real.exp ((χ + η) * l) with hW
    have hW0 : 0 < W := Real.exp_pos _
    have hW1 : W ≤ 1 := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by rw [hηd]; linarith) hl0)
    have hsum : ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω ≤ l * (X * (D * X)) := by
      calc _ ≤ ∑ _t ∈ Finset.range l, X * (D * X) := Finset.sum_le_sum fun t ht => by
            have ht' := Finset.mem_range.1 ht
            exact mul_le_mul (hscX _ (g3 t ht')) (g2 t ht') (H.hBd0 _ _ _) (by linarith)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hα : Bd (m + 1) l ω + ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω + 1 ≤
        (2 * D + 1) * (1 + l) * X ^ 2 := by
      have h5 : Bd (m + 1) l ω ≤ D := g1.trans (by nlinarith)
      have h6 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
      have h7 : (0 : ℝ) ≤ l * X ^ 2 := by positivity
      have h8 : (0 : ℝ) ≤ l * X ^ 2 * D := by positivity
      nlinarith
    have hα0 : 0 ≤ Bd (m + 1) l ω +
        ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω + 1 := by
      have h5 := H.hBd0 (m + 1) l ω
      have h6 : 0 ≤ ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω :=
        Finset.sum_nonneg fun t _ => mul_nonneg (H.hsc0 _ _) (H.hBd0 _ _ _)
      linarith
    have hγ : D * K * (K + sc m ω) ≤ D * K * ((K + 1) * X) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := hscX m g4
      nlinarith
    have hγ0 : 0 ≤ D * K * (K + sc m ω) := by
      have := H.hsc0 m ω
      positivity
    have hlin : (1 : ℝ) + l ≤ (1 + 1 / η) * X := by
      have h5 : η * l ≤ X := by
        have := Real.add_one_le_exp (η * l)
        rw [← hX] at this; linarith
      have h6 : (l : ℝ) ≤ 1 / η * X := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hη]; linarith
      nlinarith
    have hfin : X ^ 4 * W = Real.exp (-(5 * η) * l) := by
      rw [hX, hW, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      have : χ = -(10 * η) := by rw [hηd]; ring
      rw [this]; push_cast; ring
    calc _ ≤ (2 * D + 1) * (1 + l) * X ^ 2 * (D * W) * (D * K * ((K + 1) * X)) :=
          mul_le_mul (mul_le_mul hα g1 (H.hBd0 _ _ _) (by positivity)) hγ hγ0 (by positivity)
      _ ≤ (2 * D + 1) * ((1 + 1 / η) * X) * X ^ 2 * (D * W) * (D * K * ((K + 1) * X)) := by gcongr
      _ = C₅ * (X ^ 4 * W) := by rw [hC₅]; ring
      _ = C₅ * Real.exp (-(5 * η) * l) := by rw [hfin]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (Real.exp_pos _).le
  have b1 : μ E₁ ≤ ENNReal.ofReal (max C₁ 0 * Real.exp (-b * l)) := (h₁ (m + 1) l).trans
    (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le).trans (hexp (le_max_right _ _) ((min_le_left _ _).trans
        (min_le_left _ _)))))
  have b2 : μ E₂ ≤ ENNReal.ofReal (C₂ * Real.exp (-b * l)) := (h₂ (m + 1) l l le_rfl).trans
    (ENNReal.ofReal_le_ofReal (hexp hC₂ ((min_le_left _ _).trans (min_le_right _ _))))
  have b3 : μ E₃ ≤ ENNReal.ofReal (C₃ * Real.exp (-b * l)) := (h₃ (m + 1) l l le_rfl).trans
    (ENNReal.ofReal_le_ofReal (hexp hC₃ ((min_le_right _ _).trans (min_le_left _ _))))
  have b4 : μ E₄ ≤ ENNReal.ofReal (max C₄ 0 * Real.exp (-b * l)) := by
    refine (h₄ m (η * l) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show -c₄ * (η * l) = -(c₄ * η) * l by ring]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (hexp (le_max_right _ _) ((min_le_right _ _).trans (min_le_right _ _)))
  have hpos : 0 < Real.exp (-b * l) := Real.exp_pos _
  calc _ ≤ μ ((E₁ ∪ E₂) ∪ (E₃ ∪ E₄)) := measure_mono hsub
    _ ≤ (μ E₁ + μ E₂) + (μ E₃ + μ E₄) := (measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ ≤ (ENNReal.ofReal (max C₁ 0 * Real.exp (-b * l)) + ENNReal.ofReal (C₂ * Real.exp (-b * l))) +
        (ENNReal.ofReal (C₃ * Real.exp (-b * l)) +
          ENNReal.ofReal (max C₄ 0 * Real.exp (-b * l))) :=
        add_le_add (add_le_add b1 b2) (add_le_add b3 b4)
    _ = ENNReal.ofReal ((max C₁ 0 + C₂ + (C₃ + max C₄ 0)) * Real.exp (-b * l)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC₅0.le) hpos.le)

end RelPrefix58
end RationalBilliards
