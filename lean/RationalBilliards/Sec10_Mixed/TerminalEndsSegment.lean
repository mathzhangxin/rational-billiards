/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.ExpansionEnlargedLabels
import RationalBilliards.Sec08_Matching.ExpansionWithSegment

/-!
# The terminal ends of a pair of enlarged labels are joined by a lifted segment

Paper, tex 3143–3150, 4170–4186, 4247–4273 ("Chart continuation gives the common matrix").

* `mix_lift85`: for two enlarged labels of one matching cell and one small patch the marked terminal
  lifts of a retained source and of its corrected partner are the ends of one lifted segment
  (`Sat17Com.LiftSeg`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat18Mix

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix Sat10Inc
  GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix StageIncV3
  DiscreteAssembly MixedAssembly Sat11Com Sat15Disc Sat10Len CaseQFree Sat12Rel Sat16Com Sat17Com
open StageTestsV4 Sat13Disc Sat14Disc Sat14Com
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {GD : GeomData I} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hp1 : p + 1 ≤ I.G.V.dV - 1}
  {Lq : ℝ} {hLq : 0 < Lq} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}

variable {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2} {ℓ : ℕ}

set_option maxHeartbeats 1000000 in
/-- **the lifted segment between the terminal ends of the source and the corrected partner**, at two
enlarged labels of one matching cell (tex 3143–3150, 4170–4186, 4247–4273): the proof of
`Sat16Com.mix_pair85` with `Sat17Com.LiftAll` in place of `Sat15Com.Lem85` -/
theorem mix_lift85 {Kb L : Set I.G.Mt} {Cq c₀ Cα Cs : ℝ} {Bad : ℕ → Set (unitAreaLocus A)}
    {C₈ Cσ δ r₁ θ₁ : ℝ} (hC₈ : 0 ≤ C₈) (hCσ : 0 ≤ Cσ) (hCα : 0 ≤ Cα) (hCs : 0 ≤ Cs)
    (hSu : SupplyN I FI Fl hr1 ℓ Kb L Cq c₀ Bad C₈ Cσ δ r₁ θ₁)
    {ρs δm c₁ C₂ r₂ θ₂ : ℝ} (hLem : LiftAll I.G Kb L ρs δm c₁ C₂ r₂ θ₂)
    {v v' : ELab I p} {j : ℕ} (hv : ((j, v) : ℕ × ELab I p) ∈ GsL D Wf Pc hlq Bq hd)
    (hv' : ((j, v') : ℕ × ELab I p) ∈ GsL D Wf Pc hlq Bq hd) {rp : ℝ} (hrp : rp ≤ r₂)
    (hrp1 : rp ≤ r₁)
    (hab : PairBd (atlE D Wf GD Pc hlq Bq hp1 hLq) Kb ρs rp δm c₁ C₂ (trL (I := I) v)
      (trL (I := I) v'))
    {UseFr : Prop} {ρb cz ct : ℝ} (hcz : 0 < cz) (hct : 0 < ct)
    (hcell : lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (j, alC (D := D) v') =
      lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (j, alC (D := D) v))
    {Dom : Set (Fin (p + 1) → ℝ)}
    (hD : ∀ x ∈ Dom, MixHit D Wf GD Pc hlq Bq hp1 FI Fl hr1 ℓ Kb L Cq c₀ Cα Cs Bad hLq j v x)
    (k₀ : (1 + cRl I.G.V Cs) * (I.G.V.dV * (cz + ct)) ≤ 1 / 2)
    (k₁ : Cσ * Real.exp (-(δ * j)) * (cMix I.G.V Cs C₈ Cα * (cz + ct)) ≤ θ₁)
    (k₂ : cMix I.G.V Cs C₈ Cα * (cz + ct) ≤ θ₂)
    (k₃ : Cσ * Real.exp (-(δ * j)) * (cMix I.G.V Cs C₈ Cα * (cz + ct)) ≤ θ₂) :
    ∀ x ∈ Dom, LiftSeg (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr
        ((RdE D GD D.hlab Pc hlq Bq hLq).ev (v, x))))
      (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr ((RdE D GD D.hlab Pc hlq Bq hLq).ev (v',
        ofS D GD Pc hlq Bq hLq v' (PhiP D Wf GD Pc hlq Bq hp1 j (j, alC (D := D) v)
          (j, alC (D := D) v') (toS D GD Pc hlq Bq hLq v x)))))) := by
  have hgE : v ∈ GsE D Wf Pc hlq Bq := hv.1
  have hgE' : v' ∈ GsE D Wf Pc hlq Bq := hv'.1
  have hgB := GsB_of_GsE hgE
  have hgB' := GsB_of_GsE hgE'
  have hdV : (K.d : ℝ) = I.G.V.dV := by rw [hd]
  have hcc : 0 < cz + ct := add_pos hcz hct
  have hdV0 : (0 : ℝ) ≤ I.G.V.dV := Nat.cast_nonneg _
  have hM := cMix_nonneg I.G.V hCs hC₈ hCα
  have hκ0 : 0 ≤ cMix I.G.V Cs C₈ Cα * (cz + ct) := mul_nonneg hM hcc.le
  have hσ0 : 0 ≤ Cσ * Real.exp (-(δ * j)) := by positivity
  have hpl := planeX_atlB (GD := GD) (hp1 := hp1) hgB hv.2.1
  have hpl' := planeX_atlB (GD := GD) (hp1 := hp1) hgB' hv'.2.1
  have hpart : Partner (atlB D Wf GD Pc hlq Bq hp1) j (trL (I := I) (alC (D := D) v))
      (trL (I := I) (alC (D := D) v')) (toS D GD Pc hlq Bq hLq v '' Dom)
      (PhiP D Wf GD Pc hlq Bq hp1 j (j, alC (D := D) v) (j, alC (D := D) v'))
      (cMix I.G.V Cs C₈ Cα * (cz + ct)) (Cσ * Real.exp (-(δ * j))) := by
    by_cases hne : Dom.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hne, image_empty]
      exact ⟨⊥, ⊥, 0, 0, fun x hx => hx.elim⟩
    obtain ⟨x₁, hx₁⟩ := hne
    have hO₁ := hD x₁ hx₁
    set α := |alE D Wf Pc lq j v| with hα
    have hα0 : 0 ≤ α := abs_nonneg _
    have hEj := Real.exp_pos (-(j : ℝ))
    have hEj1 : Real.exp (-(j : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith)
    obtain ⟨n1, n2⟩ := near_of_lcode (hd := hd) (UseFr := UseFr) (ρb := ρb) hcz hct hv'.2.2.1
      hv'.2.2.2 hO₁.al0 hcell
    have hR0 := cRl_nonneg I.G.V hCs
    have hrl : LinearMap.range (QfM D Wf Pc hlq Bq (j, alC (D := D) v)).mulVecLin ≤ I.G.V.K :=
      hO₁.rel
    have hinj : Function.Injective (Matrix.fromCols (labFrame I.G (atlB D Wf GD Pc hlq Bq hp1)
        (j, trL (I := I) (alC (D := D) v))) (QfM D Wf Pc hlq Bq (j, alC (D := D) v))).mulVec := by
      refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
      have h1 : labFrame I.G (atlB D Wf GD Pc hlq Bq hp1) (j, trL (I := I) (alC (D := D) v)) *ᵥ
          (c ∘ Sum.inl) + QfM D Wf Pc hlq Bq (j, alC (D := D) v) *ᵥ (c ∘ Sum.inr) = 0 := by
        rw [← Matrix.fromCols_mulVec]; exact hc
      have h2 := hO₁.split (labFrame I.G (atlB D Wf GD Pc hlq Bq hp1)
        (j, trL (I := I) (alC (D := D) v)) *ᵥ (c ∘ Sum.inl)) (by
          have h3 : labFrame I.G (atlB D Wf GD Pc hlq Bq hp1) (j, trL (I := I) (alC (D := D) v)) *ᵥ
              (c ∘ Sum.inl) ∈ planeX (atlB D Wf GD Pc hlq Bq hp1)
                (trL (I := I) (alC (D := D) v)) := by
            rw [planeX_eq_labFrame (atlB D Wf GD Pc hlq Bq hp1)
              (a := (j, trL (I := I) (alC (D := D) v))) (cmpl_atlB.2 hgB)]
            exact ⟨_, rfl⟩
          rw [hpl] at h3; exact h3) _ ⟨c ∘ Sum.inr, rfl⟩
      rw [mulVecLin_apply, show _ + QpM _ _ *ᵥ (c ∘ Sum.inr) = 0 from h1, show eucl (0 : Fin _ → ℝ)
        =
        0 by simp [eucl_eq_norm], mul_zero] at h2
      have h4 : QfM D Wf Pc hlq Bq (j, alC (D := D) v) *ᵥ (c ∘ Sum.inr) = 0 := by
        by_contra hn
        exact eucl_ne_zero hn (le_antisymm h2 (eucl_nonneg _))
      have h5 : c ∘ Sum.inr = 0 := inj_QfM hv (h4.trans (mulVec_zero _).symm)
      rw [h4, add_zero] at h1
      have h6 : c ∘ Sum.inl = 0 := labFrame_inj I.G (atlB D Wf GD Pc hlq Bq hp1)
        (a := (j, trL (I := I) (alC (D := D) v))) (cmpl_atlB.2 hgB) (h1.trans (mulVec_zero _).symm)
      funext i
      rcases i with i | i
      · exact congrFun h6 i
      · exact congrFun h5 i
    have hs1 : I.G.V.dV * (cz * Real.exp (-(j : ℝ)) * α) ≤ I.G.V.dV * (cz + ct) := by
      refine mul_le_mul_of_nonneg_left ?_ hdV0
      have a1 : cz * Real.exp (-(j : ℝ)) * α ≤ cz * 1 * 1 := by gcongr; exact hO₁.al1
      linarith
    have hs2 : I.G.V.dV * (cz * Real.exp (-(j : ℝ)) * α + ct * Real.exp (-(j : ℝ))) ≤
        I.G.V.dV * (cz + ct) := by
      refine mul_le_mul_of_nonneg_left ?_ hdV0
      have a1 : cz * Real.exp (-(j : ℝ)) * α ≤ cz * 1 * 1 := by gcongr; exact hO₁.al1
      have a2 : ct * Real.exp (-(j : ℝ)) ≤ ct * 1 := by gcongr
      linarith
    obtain ⟨N, Q, hQN, hQ, hGr, hSz⟩ := graphOp_N (FI := FI) (Fl := Fl) (hr1 := hr1)
      (P := atlB D Wf GD Pc hlq Bq hp1) (a := (j, trL (I := I) (alC (D := D) v)))
      (a' := (j, trL (I := I) (alC (D := D) v'))) (cmpl_atlB.2 hgB) (cmpl_atlB.2 hgB') hrl hinj hCs
      (fun e he w hw => hO₁.split e (by rw [hpl] at he; exact he) w hw)
      (δ₁ := I.G.V.dV * (cz * Real.exp (-(j : ℝ)) * α))
      (δ₂ := I.G.V.dV * (cz * Real.exp (-(j : ℝ)) * α + ct * Real.exp (-(j : ℝ))))
      (by positivity) (by positivity) (by
        refine le_trans ?_ k₀
        rw [add_mul, one_mul]
        exact add_le_add hs1 (mul_le_mul_of_nonneg_left hs2 hR0))
      (fun u hu => by
        rw [hpl]
        have h1 := n1 u (by rw [hpl'] at hu; exact hu)
        rw [hdV] at h1; exact h1)
      (fun u hu => by
        rw [hpl]
        have h1 := n2 u (by rw [hpl'] at hu; exact hu)
        rw [hdV] at h1; exact h1)
    -- the sizes at every source
    have hsz : ∀ x ∈ Dom, _ := fun x hx => hSz (j := j)
      (Y := SL2.aSL (j : ℝ) • I.G.pr ((RdE D GD D.hlab Pc hlq Bq hLq).ev (v, x)))
      (d₁ := I.G.V.dV * cz * Cα) (d₂ := I.G.V.dV * (cz + ct))
      (by
        have a1 := (hD x hx).alb
        calc (I.G.V.dV : ℝ) * (cz * Real.exp (-(j : ℝ)) * α) ≤
            I.G.V.dV * (cz * Real.exp (-(j : ℝ)) * (Cα * bT I FI Fl hr1 j (SL2.aSL (j : ℝ) •
              I.G.pr ((RdE D GD D.hlab Pc hlq Bq hLq).ev (v, x))))) := by gcongr
          _ = _ := by ring)
      (by
        have a1 := hO₁.al1
        calc (I.G.V.dV : ℝ) * (cz * Real.exp (-(j : ℝ)) * α + ct * Real.exp (-(j : ℝ))) ≤
            I.G.V.dV * (cz * Real.exp (-(j : ℝ)) * 1 + ct * Real.exp (-(j : ℝ))) := by gcongr
          _ = _ := by ring)
    set A₀ : ℝ := 2 * (1 + cRl I.G.V Cs) * (I.G.V.dV + 1) with hA₀
    have hA0 : 0 ≤ A₀ := by positivity
    set d₁' := A₀ * (I.G.V.dV * cz * Cα) with hd₁'
    set d₂' := A₀ * cRl I.G.V Cs * (I.G.V.dV * (cz + ct)) with hd₂'
    have hle : C₈ * d₁' + d₂' ≤ cMix I.G.V Cs C₈ Cα * (cz + ct) := by
      have h1 : C₈ * d₁' ≤ A₀ * I.G.V.dV * (C₈ * Cα) * (cz + ct) := by
        calc C₈ * d₁' = A₀ * I.G.V.dV * (C₈ * Cα) * cz := by rw [hd₁']; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc _ ≤ A₀ * I.G.V.dV * (C₈ * Cα) * (cz + ct) + d₂' := by linarith
        _ = _ := by rw [hd₂', cMix, hA₀]; ring
    have hrowc : ‖labRow I.G (atlB D Wf GD Pc hlq Bq hp1) (j, trL (I := I) (alC (D := D) v')) -
        labRow I.G (atlB D Wf GD Pc hlq Bq hp1) (j, trL (I := I) (alC (D := D) v))‖ ≤ r₁ := by
      have h0 : (0 : Fin (p + 1) → ℝ) ∈ Icc (0 : Fin (p + 1) → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1 := (hab.near 0 h0).1
      have e1 := snd_glob_mix (GD := GD) (hp1 := hp1) (hLq := hLq) hgE 0 0
      have e2 := snd_glob_mix (GD := GD) (hp1 := hp1) (hLq := hLq) hgE' 0 0
      show ‖(I.G.dev _).2 - (I.G.dev _).2‖ ≤ _
      rw [e1, e2, ← dist_eq_norm, dist_comm]
      have h2 : dist (I.G.dev ((atlE D Wf GD Pc hlq Bq hp1 hLq).plaqueEv (trL (I := I) v, 0)))
        (I.G.dev ((atlE D Wf GD Pc hlq Bq hp1 hLq).plaqueEv (trL (I := I) v', 0))) < rp := h1
      rw [Prod.dist_eq] at h2
      exact ((le_max_right _ _).trans h2.le).trans hrp1
    have key := hSu (atlB D Wf GD Pc hlq Bq hp1) (j, trL (I := I) (alC (D := D) v))
      (j, trL (I := I) (alC (D := D) v')) (cmpl_atlB.2 hgB) (cmpl_atlB.2 hgB') hrowc
      N Q _ hQN hQ hGr j (toS D GD Pc hlq Bq hLq v '' Dom) d₁' d₂' (by positivity)
      (by positivity) (le_trans (mul_le_mul_of_nonneg_left hle hσ0) k₁) (by
        rintro _ ⟨x, hx, rfl⟩
        have hO := hD x hx
        rw [ev_glob_mix hgE, ev_atlE (hlab := D.hlab) hgE, hpl]
        exact ⟨hO.mem, hO.good, hO.sec, hO.bad, hO.term, hO.qn, hO.row, hO.flag, hO.ang,
          hsz x hx⟩)
    -- a larger number is allowed
    obtain ⟨N, Q, PY, h, hP⟩ := key
    refine ⟨N, Q, PY, h, fun x hx => ?_⟩
    obtain ⟨p1, p2, p3⟩ := hP x hx
    exact ⟨p1, ⟨fun u => (p2.small u).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
      p2.yperp⟩, p3⟩
  have hfine := partner_mix (GD := GD) (hLq := hLq) hgE hgE' (Dom := Dom)
    (fun x hx => mem_image_of_mem _ hx) hpart
  intro x hx
  have h1 := hLem (atlE D Wf GD Pc hlq Bq hp1 hLq) rp (trL (I := I) v) (trL (I := I) v') hrp hab
    j Dom _ _ _ hκ0 hσ0 k₂ k₃ (fun x hx => (hD x hx).cube)
    (fun x hx => by rw [ev_atlE (hlab := D.hlab) hgE]; exact (hD x hx).good)
    (fun x hx => by rw [ev_atlE (hlab := D.hlab) hgE]; exact (hD x hx).term) hfine x hx
  rw [ev_atlE (hlab := D.hlab) hgE, ev_atlE (hlab := D.hlab) hgE'] at h1
  exact h1

end Sat18Mix
end RationalBilliards
