/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.RetainedRowsOfPatch

/-!
# Lemma 11.5 holds at the visits of a relative stage

`visitFree_exists`: for all large `m` the constants of the visits exist and the exceptional centres
have mass at most `Ce e^{-ce m} / η'`, uniformly in the visit. Paper: tex 4688–4743, 4697,
4886–4891.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat8Rel

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  MixedCase RelForecastTests RelFlat RelFlat.RelBundle RelCocyclePin CocyclePinS RelPins
  Pencils115
variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {G : Cover (g := g) (κ := κ) μ}

/-- the bound of the record that is really used (`visitOf` with any constants `C`) decays -/
theorem visitOf_bound {RW : RelWalk G} {BL : BaseLaw RW} {Λ Dl : ℝ} {L nP : ℕ} {ε : ℝ}
    (hL : 2 ≤ L)
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} (VP : VisitPrem RW BL PS)
    (hr : 1 ≤ G.V.r) (hnP : nP = (G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) (C : VisC RW BL Λ ε PS) (HL : L114 RW Λ)
    (hε : 0 < ε) (hε1 : ε * (L + 3) < (Dl - 1) / 2) (hε2 : ε * L < (2 - Dl) / 2) :
    ∃ Ce ce : ℝ, 0 ≤ Ce ∧ 0 < ce ∧ ∀ (m : ℕ)
      (hm : m0_115 (Λ := Λ) C.hc₀ C.hK one_pos C.hC₅.le hε hε1 hε2 ≤ m)
      (η' : ℝ) (hη' : 0 < η') (Jv : ℕ) (hJv : L * m ≤ Jv) (d : ℕ)
      (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)) (qS : ℕ)
      (Sc₀ : Zg G → Matrix (Fin d) (Fin qS) ℝ) (Cθ thrA thrU : ℝ) (hA : 0 ≤ thrA) (hU : 0 ≤ thrU),
      ((visitOf VP hr hnP hPSm hPSi C hε hε1 hε2 hm (by omega) hη' hJv eV Sc₀ Cθ hA
        hU).toA.toInS.C.B.toIn.toExc HL).bound ≤ Ce * Real.exp (-ce * m) / η' := by
  set Cg : ℝ := max (HL (ε / 2) (half_pos hε)).choose 0 with hCg
  set cg : ℝ := (HL (ε / 2) (half_pos hε)).choose_spec.choose with hcg
  have hcg0 : 0 < cg := (HL (ε / 2) (half_pos hε)).choose_spec.choose_spec.1
  have hCg0 : 0 ≤ Cg := le_max_right _ _
  have hq := C.hq
  have hpm := C.hpm
  have hC₁ := C.hCa
  have hC₂ := C.hCb
  have hC₃ := C.hCd
  set Cm : ℝ := C.Mm.toReal * Real.exp (C.pm * Real.log C.C₀ / C.q) with hCm
  have hCm0 : 0 ≤ Cm := mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  set cm : ℝ := C.pm * ε / (2 * C.q) with hcm
  have hcm0 : 0 < cm := by positivity
  set ce : ℝ := min (min (min C.ca C.cb) (min C.cd cg)) (min cm ε) with hce
  have hce0 : 0 < ce := lt_min (lt_min (lt_min C.hca C.hcb) (lt_min C.hcd hcg0)) (lt_min hcm0 hε)
  have hc₃ := C.hcd
  refine ⟨4 * (C.Ca + C.Cb + (Cg + Cm) + C.Cd + 4), ce, by positivity, hce0, ?_⟩
  intro m hm η' hη' Jv hJv d eV qS Sc₀ Cθ thrA thrU hthrA hthrU
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hN1 : (m : ℝ) ≤ (((L - 1) * m : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left m (by omega)
  have hbd : ∀ e₃ : ℝ, e₃ ≤ (Cg + Cm) * Real.exp (-ce * m) →
      4 * (C.Ca * Real.exp (-C.ca * m) + C.Cb * Real.exp (-C.cb * m) + e₃ +
        C.Cd * Real.exp (-C.cd * (L * m)) + 4 * Real.exp (-(ε * m))) / η' ≤
      4 * (C.Ca + C.Cb + (Cg + Cm) + C.Cd + 4) * Real.exp (-ce * m) / η' := by
    intro e₃ he₃
    have k1 := exp_weaken hC₁ le_rfl (c := ce) (((min_le_left _ _).trans (min_le_left _ _)).trans
      (min_le_left _ _)) hm0
    have k2 := exp_weaken hC₂ le_rfl (c := ce) (((min_le_left _ _).trans (min_le_left _ _)).trans
      (min_le_right _ _)) hm0
    have k3 := exp_weaken hC₃ le_rfl (c := ce) (((min_le_left _ _).trans (min_le_right _ _)).trans
      (min_le_left _ _)) hm0
    have k3' : C.Cd * Real.exp (-C.cd * (L * m)) ≤ C.Cd * Real.exp (-C.cd * m) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₃
      have : (m : ℝ) ≤ L * m := le_mul_of_one_le_left hm0 (by exact_mod_cast (by omega : 1 ≤ L))
      nlinarith
    have k5 := exp_weaken (C₁ := 1) zero_le_one le_rfl (c := ce)
      ((min_le_right _ _).trans (min_le_right _ _)) hm0
    rw [one_mul, one_mul, neg_mul] at k5
    refine div_le_div_of_nonneg_right ?_ hη'.le
    linarith
  refine hbd _ ?_
  have k6 : Cg * Real.exp (-cg * (((L - 1) * m : ℕ) : ℝ)) ≤ Cg * Real.exp (-ce * m) := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCg0).trans (exp_weaken hCg0 le_rfl
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)) hm0)
    nlinarith
  have k7 := (ee_le (Mm := C.Mm) (C₀ := C.C₀) hq hpm hε hN1).trans (exp_weaken hCm0 le_rfl
    (c := ce) ((min_le_right _ _).trans (min_le_left _ _)) hm0)
  rw [add_mul]
  exact add_le_add k6 k7

/-- **The free data of the visits exist for all large `m`, with the bound `hbd`** -/
theorem visitFree_exists {RW : RelWalk G} {BL : BaseLaw RW} {Λ Dl : ℝ} {L nP d : ℕ}
    (hL : 2 ≤ L) (hD1 : 1 < Dl) (hD2 : Dl < 2)
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} (VP : VisitPrem RW BL PS)
    (hr : 1 ≤ G.V.r) (hnP : nP = (G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) (HL : L114 RW Λ)
    (HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λ) (HU : ShearTailU G BL.ρ)
    (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2))
    {δ : ℝ} (hδ : 0 < δ) {Cd εB : ℝ≥0∞} (hCd : Cd ≠ ⊤) (hεB : 0 < εB) :
    ∃ m₁ : ℕ, ∀ mm : ℕ, m₁ ≤ mm → ∀ (Jv : ℕ → ℕ → ℕ) (_ : ∀ N j, L * mm ≤ Jv N j)
      (Mt : ℝ) (_ : 0 ≤ Mt)
      (Hc : unitAreaLocus A → Matrix (Fin nP) (Fin nP) ℝ)
      (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin nP) ℝ)
      (_ : ∀ Y b, eucl (PS Y *ᵥ (Hc Y *ᵥ b)) ≤ Mt * RelPrefix58.qY G PS 0 Y b ∧
        eucl (Kc Y *ᵥ b) ≤ Mt * RelPrefix58.qY G PS 0 Y b)
      (Cθ thrA thrU : ℕ → ℕ → ℝ)
      (_ : ∀ N j, 0 ≤ thrA N j) (_ : ∀ N j, 0 ≤ thrU N j),
      ∃ V : Sat7Rel.VisitFree RW BL d Λ Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP,
        V.Jv = Jv ∧ V.Mt = Mt ∧ V.Hc = Hc ∧ V.Kc = Kc ∧ V.Cθ = Cθ ∧ V.thrA = thrA ∧ V.thrU = thrU ∧
        ∀ N j, Cd * ENNReal.ofReal ((V.EX N j).toA.toInS.C.B.toIn.toExc HL).bound ≤ εB := by
  have hLp : (0 : ℝ) < L + 3 := by positivity
  obtain ⟨ε, hε, hε'⟩ := exists_between (show (0 : ℝ) <
    min ((Dl - 1) / 2 / (L + 3)) ((2 - Dl) / 2 / (L + 3)) from
    lt_min (by have := sub_pos.2 hD1; positivity) (by have := sub_pos.2 hD2; positivity))
  have h1 : ε * (L + 3) < (Dl - 1) / 2 := (lt_div_iff₀ hLp).1 (hε'.trans_le (min_le_left _ _))
  have h2' : ε * (L + 3) < (2 - Dl) / 2 := (lt_div_iff₀ hLp).1 (hε'.trans_le (min_le_right _ _))
  have h2 : ε * L < (2 - Dl) / 2 := by nlinarith
  let C := visC VP hr hnP hPSm hPSi HL HA HU hε
  obtain ⟨Ce, ce, hCe, hce, hb⟩ := visitOf_bound hL VP hr hnP hPSm hPSi C HL hε h1 h2
  have ht : Tendsto (fun m : ℕ => Cd * ENNReal.ofReal (Ce * Real.exp (-ce * m) / δ)) atTop
      (𝓝 0) := by
    have t1 : Tendsto (fun m : ℕ => Ce * Real.exp (-ce * m) / δ) atTop (𝓝 0) := by
      have t0 : Tendsto (fun m : ℕ => Real.exp (-ce * m)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith)
      simpa using (t0.const_mul Ce).div_const δ
    have t2 := ENNReal.tendsto_ofReal t1
    rw [ENNReal.ofReal_zero] at t2
    simpa using ENNReal.Tendsto.const_mul t2 (Or.inr hCd)
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 (ht.eventually (Iic_mem_nhds hεB))
  refine ⟨max (m0_115 (Λ := Λ) C.hc₀ C.hK one_pos C.hC₅.le hε h1 h2) m₂, ?_⟩
  intro mm hmm Jv hJv Mt hMt Hc Kc hcorr Cθ thrA thrU hA hU
  refine ⟨{ hδ := hδ, εv := ε, hεv := hε, hεv1 := h1, hεv2 := h2, hL1 := by omega
            hmv := (le_max_left _ _).trans hmm, Jv := Jv, hJv := hJv, eV := fun _ _ => eV
            Mt := Mt, hMt := hMt, Hc := Hc, Kc := Kc, hcorr := hcorr
            Cθ := Cθ, thrA := thrA, thrU := thrU
            hthrA := hA, hthrU := hU }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun N j => ?_⟩
  rw [Sat7Rel.VisitFree.EX_eq]
  refine le_trans ?_ (hm₂ mm ((le_max_right _ _).trans hmm))
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hb mm _ δ hδ _ _ d _ _ _ _ _ _ _ _)) _

end Sat8Rel
end RationalBilliards
