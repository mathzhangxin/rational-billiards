/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec11_Lemmas112_114
import RationalBilliards.Sec11_Relative.PencilAtVisits

/-!
# Lemma 11.5 for the points of a stratum

`Setting.lemma_11_5` (tex 4691–4760): two intervals with a common subplane, simultaneously for all
hyperplanes `K₀` of `K` and all pencils, degenerate ones included, outside one exceptional set of
earlier centers.  For every orbit closure of every stratum and every measure with the hypotheses
of Theorem 1.10, with no further premise.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10
open FlatGr StratumRel RelDirections StageRelV6 StageRelV7 RelFlat RelFlat.RelBundle Sat8Rel
open MixedCase RelForecastTests RelCocyclePin CocyclePinS RelPins Pencils115

section Visit

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW} {Λ Dl η' : ℝ}
  {L m d nP : ℕ} {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ}
  {hr : 1 ≤ G.V.r} {hnP : nP = (G.V.N - 2) / 2} {hPSm : Measurable PS}
  {hPSi : ∀ x, Function.Injective (PS x).mulVec}

/-- **(11.3) at a center outside the exceptional set of a visit**, for every plane `P₊ + K₀` and
every normalized pencil, given by arbitrary vectors `v, w` of `𝓑` (not necessarily orthogonal to
the plane; the pencil may vanish at some `s`) -/
theorem pencil_of_visit (EP : Exc115InPenA RW BL Λ Dl η' L m d PS hr hnP hPSm hPSi)
    (HL : L114 RW Λ) (hN : 2 ≤ G.V.N - 2) {z : EP.Z} (hz : z ∉ (EP.toInS.C.B.toIn.toExc HL).B)
    {P0 : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin (qP (G.V.N - 2) G.V.r)) ℝ} (hP0 : gramDet P0 = 1)
    (hP0E : colSpan (hatFrame G.relCocycle (EP.pz z) (PS (EP.pz z))) ≤ colSpan P0)
    (hP0K : colSpan P0 ≤ colSpan (hatFrame G.relCocycle (EP.pz z) (PS (EP.pz z))) ⊔
      Kspace (G.V.N - 2) G.V.r) (v w : Fin (G.V.N - 2 + G.V.r) → ℝ)
    (hn : Real.sqrt (gramDet (snocCol P0 v)) + Real.sqrt (gramDet (snocCol P0 w)) = 1) :
    volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ Real.sqrt (gramDet (G.relCocycle.M
      (SL2.aSL ((L : ℝ) * m) * SL2.uSL s) (EP.pz z) * snocCol P0 (v + s • w))) <
        Real.exp (Λ * (L * m) - Dl * m)} ≤ ENNReal.ofReal η' := by
  have hpos : 0 < gramDet P0 := by rw [hP0]; exact one_pos
  obtain ⟨ca, hca⟩ := exists_orth_residual P0 hpos v
  obtain ⟨cb, hcb⟩ := exists_orth_residual P0 hpos w
  set v' := v - P0 *ᵥ ca with hv'
  set w' := w - P0 *ᵥ cb with hw'
  have hsub : ∀ (B : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin (G.V.N - 2 + G.V.r)) ℝ) (s : ℝ),
      gramDet (B * snocCol P0 (v' + s • w')) = gramDet (B * snocCol P0 (v + s • w)) := by
    intro B s
    have e : v' + s • w' = v + s • w - P0 *ᵥ (ca + s • cb) := by
      rw [hv', hw', Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]; abel
    rw [e, mul_snocCol, mul_snocCol, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      gramDet_snocCol_sub]
  have hdim : iPpin (G.V.N - 2) G.V.r + 2 ≤ d := hdim_pin EP.eV hN
  have key := PencilApprox.two_interval_all (M := augM EP.eV P0) (by rw [gramDet_augM]; exact hP0)
    hdim (fun s => blk EP.eV (G.relCocycle.M (SL2.aSL ((L : ℝ) * m) * SL2.uSL s) (EP.pz z)))
    (thr := Real.exp (Λ * (L * m) - Dl * m)) (δ := η') (fun v₁ w₁ hv₁ hw₁ hn₁ hnd => by
      obtain ⟨q, hq, h1, h2, h3⟩ := EP.hpar HL z hP0 hP0E hP0K v₁ w₁ hv₁ hw₁ hn₁ hnd
      have h := (EP.toInS.C.B.toIn.toExc HL).hoff z hz q hq
      rw [h1, h2, h3] at h
      have hT : ∀ s, (EP.toInS.C.B.toIn.toExc HL).T z s =
          blk EP.eV (G.relCocycle.M (SL2.aSL ((L : ℝ) * m) * SL2.uSL s) (EP.pz z)) := fun s =>
        (EP.hT z s).trans (EP.hTrpin _ _)
      simp only [hT] at h
      exact h)
    (embV EP.eV v') (embV EP.eV w') ((perp_augM_iff _ _ _).2 ⟨v', rfl, hca⟩)
    ((perp_augM_iff _ _ _).2 ⟨w', rfl, hcb⟩) (by
      rw [gramDet_snoc_augM, gramDet_snoc_augM, hv', hw', gramDet_snocCol_sub,
        gramDet_snocCol_sub]
      exact hn)
  simp only [embV_add_smul, gramDet_blk_snoc, hsub] at key
  refine (ENNReal.le_ofReal_iff_toReal_le ?_ ?_).2 key
  · exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun s hs => hs.1)
  · exact ENNReal.toReal_nonneg.trans key

end Visit

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) a frame of `P₊ = Ê_n` at the earlier center `Z` (tex 4692): the decaying lift to
`𝓑 = B ⊕ K` of an orthonormal frame of `E_n = F_n(Z)` (the series (5.2)) -/
noncomputable abbrev Phat (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k)
    (Z : unitAreaLocus S.P.A) : Matrix (Fin (S.I.G.V.N - 2 + S.I.G.V.r)) (Fin S.nB) ℝ :=
  hatFrame S.I.G.relCocycle Z (S.I.canonFrames S.FI Fl S.nB Z)

/-- (D) the kernel `K = ker (𝓑 → B)` -/
noncomputable abbrev Ksub : Submodule ℝ S.VB := Kspace (S.I.G.V.N - 2) S.I.G.V.r

/-- **Lemma 11.5 (Two intervals with a common subplane)** (tex 4691–4702): "At an earlier center put
`P₊ = Ê_n`.  Let `K₀` range over all hyperplanes of `K`, and choose any volume wedge `p₀` of
`P₊ + K₀`.  Take affine pencils `W(s) = v + s w` with `v, w ∈ p₀ ∧ 𝓑` and `‖v‖_J + ‖w‖_J = 1` […].
Let `1 < D_loss < 2`, let `L ≥ 2` be a fixed integer, and let `R = L m ≤ j`.  Outside mass
`C e^{-cm}` under `ρ_j`, simultaneously for all these pencils and hyperplanes, (11.3)
`|{s ∈ [-1,1] : ‖(⋀^{d₀} A(a_R u_s, Z)) W(s)‖_J < e^{Λ_n R - D_loss m}}| ≤ C e^{-cm}`."

`ν` is a measure with the hypotheses of Theorem 1.10, `ρ_j = (a_{-j})_* ν`, and `F_•` is a canonical
flag of all the `ρ_j` (Proposition 5.3 (i), `Initial.exists_flag`).  The standing assumption
"`n > 0` and `r = dim K > 0`" (tex 4539) is `hn`, `hr`.  The exceptional set `B` of centers does not
depend on `K₀`, `p₀`, `v`, `w`.  The plane `P₊ + K₀` is given by an orthonormal frame `P₀`, with
`d₀ - 1 = n + r - 1` columns (so `K₀` is a hyperplane of `K`), and an element `p₀ ∧ v` of
`p₀ ∧ 𝓑` by any vector `v ∈ 𝓑`.  The coordinates of `𝓑` are Hodge orthonormal, so
`‖p₀ ∧ v‖_J = (gramDet [P₀ | v])^{1/2}`, and the same after transport.  The pencils that vanish for
some `s` are included. -/
theorem lemma_11_5 {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ j : ℕ, S.I.IsCanonFlag S.FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl)
    (hn : 1 ≤ S.nB) (hr : 1 ≤ S.I.G.V.r) {L : ℕ} (hL : 2 ≤ L) {D : ℝ} (hD1 : 1 < D) (hD2 : D < 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m j : ℕ, L * m ≤ j →
      ∃ B : Set (unitAreaLocus S.P.A), MeasurableSet B ∧
        (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) B ≤ ENNReal.ofReal (C * Real.exp (-c * m)) ∧
        ∀ Z ∉ B, ∀ K₀ ≤ S.Ksub,
          ∀ P₀ : Matrix (Fin (S.I.G.V.N - 2 + S.I.G.V.r)) (Fin (S.nB + S.I.G.V.r - 1)) ℝ,
          gramDet P₀ = 1 → colSpan P₀ = colSpan (S.Phat Fl Z) ⊔ K₀ → ∀ v w : S.VB,
          Real.sqrt (gramDet (snocCol P₀ v)) + Real.sqrt (gramDet (snocCol P₀ w)) = 1 →
          volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
            Real.sqrt (gramDet (S.I.G.relCocycle.M (SL2.aSL ((L : ℝ) * m) * SL2.uSL s) Z *
              snocCol P₀ (v + s • w))) < Real.exp (S.Λ S.nB * (L * m) - D * m)} ≤
            ENNReal.ofReal (C * Real.exp (-c * m)) := by
  have := S.isProb
  have := S.coverFacts
  have := h.prob
  have hgood := h.ae_good
  have hN : 2 ≤ S.I.G.V.N - 2 := by
    have hd : S.dimB = S.I.G.V.N - 2 := rfl
    have : 1 ≤ S.dimB / 2 := hn
    omega
  choose Cb hCb hH using fun a : S.Loci => h.height a.1 a.2
  obtain ⟨C₀, qm, hC₀, hqm, hCz⟩ := Sat10Top.starSI_Cz_le S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I
  obtain ⟨C₁, hC₁⟩ := Sat10Top.relArel_bound S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I
  let BL : BaseLaw (S.relWalk Cb) := ⟨ν, h.uInv, fun M a => hH a M⟩
  have HL := S.relL114 Cb hCb
  have HA : RelTailsUp S.I.G.relCocycle (backwardClass BL.ρ) (S.Λ S.nB) :=
    relTailsUp_stratum S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support S.hdich S.huniq
      (Sat6.hlen S.P.𝔐) S.I S.FI S.osel ν h.uInv h.sys h.height hgood
  have hℓsys := Sat10Top.ofReal_exp_logSys_le S.P.𝔐 (p := 3 / 2) (by norm_num)
  have HU : ShearTailU S.I.G BL.ρ := Sat10Top.shearTailU S.I ν hgood
    (measurable_const.add (S.P.𝔐.lowerSemicontinuous_sysInv S.hg S.hκ (by norm_num)).measurable)
    (Sat10Top.integral_one_add ν h.sys) (Sat10Top.logSys S.P.𝔐) hℓsys zero_le_two hC₁
  have hFl0 : S.I.IsCanonFlag S.FI ν Fl := by
    have h0 := hFl 0
    simpa only [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul, Measure.map_id'] using h0
  have hPSm : Measurable (S.I.canonFrames S.FI Fl S.nB) := canonFrames_hPSm S.I S.FI ν Fl hFl0
  have hPSi := canonFrames_hPSi S.I S.FI Fl
  have VP : VisitPrem (S.relWalk Cb) BL (S.I.canonFrames S.FI Fl S.nB) :=
    Sat10Top.visitPrem S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support S.hdich S.huniq
      (Sat6.hlen S.P.𝔐) S.I S.FI S.osel ν h.uInv h.sys h.height hgood (by omega) Fl hFl
      (S.relWalk Cb) BL rfl (Sat10Top.logSys S.P.𝔐)
      (Sat10Top.measurable_logSys_smul S.hg S.hκ S.P.𝔐) hℓsys hC₀ hqm hCz
  -- the slack
  have hLp : (0 : ℝ) < L + 3 := by positivity
  obtain ⟨ε, hε, hε'⟩ := exists_between (show (0 : ℝ) <
    min ((D - 1) / 2 / (L + 3)) ((2 - D) / 2 / (L + 3)) from
    lt_min (by have := sub_pos.2 hD1; positivity) (by have := sub_pos.2 hD2; positivity))
  have h1 : ε * (L + 3) < (D - 1) / 2 := (lt_div_iff₀ hLp).1 (hε'.trans_le (min_le_left _ _))
  have h2' : ε * (L + 3) < (2 - D) / 2 := (lt_div_iff₀ hLp).1 (hε'.trans_le (min_le_right _ _))
  have h2 : ε * L < (2 - D) / 2 := by nlinarith
  obtain ⟨V⟩ := nonempty_visC VP hr rfl hPSm hPSi HL HA HU hε
  obtain ⟨Ce, ce, hCe, hce, hb⟩ := visitOf_bound hL VP hr rfl hPSm hPSi V HL hε h1 h2
  set m₀ := m0_115 (Λ := S.Λ S.nB) V.hc₀ V.hK one_pos V.hC₅.le hε h1 h2 with hm₀
  set C : ℝ := max (max Ce 1) (Real.exp (ce / 2 * m₀)) with hC
  have hC1 : 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC0 : 0 < C := by linarith
  refine ⟨C, ce / 2, hC0, by positivity, fun mm j hj => ?_⟩
  have hprj : IsProbabilityMeasure (ν.map fun y : unitAreaLocus S.P.A => SL2.aSL (-(j : ℝ)) • y) :=
    (h.earlier j).prob
  by_cases hm : m₀ ≤ mm
  swap
  · -- small `m`: every center is exceptional
    refine ⟨univ, MeasurableSet.univ, ?_, fun Z hZ => absurd (mem_univ Z) hZ⟩
    rw [measure_univ, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : (mm : ℝ) ≤ m₀ := by exact_mod_cast (not_le.1 hm).le
    calc (1 : ℝ) = Real.exp (ce / 2 * mm) * Real.exp (-(ce / 2) * mm) := by
          rw [← Real.exp_add]; simp
      _ ≤ C * Real.exp (-(ce / 2) * mm) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact (Real.exp_le_exp.2 (by nlinarith)).trans (le_max_right _ _)
  · set η' : ℝ := Real.exp (-(ce / 2) * mm) with hη'
    have hη0 : 0 < η' := Real.exp_pos _
    set EB := visitOf VP hr rfl hPSm hPSi V hε h1 h2 hm (by omega) hη0 hj
      (Equiv.refl (Fin (S.I.G.V.N - 2 + S.I.G.V.r + 2))) (fun _ => (0 : Matrix _ (Fin 0) ℝ)) 0
      le_rfl le_rfl with hEB
    set E := EB.toA.toInS.C.B.toIn.toExc HL with hE
    have hbd : E.bound ≤ Ce * Real.exp (-ce * mm) / η' := hb mm hm η' hη0 j hj _ _ _ _ _ _ _ _ _
    have hgm := Sheets717.measurableSet_good (G := S.I.G)
    let B₀ : Set (Zg S.I.G) := E.B
    have hB₀ : MeasurableSet B₀ := E.hBm
    refine ⟨Subtype.val '' B₀ ∪ (S.I.G.good)ᶜ, (hgm.subtype_image hB₀).union hgm.compl, ?_, ?_⟩
    · have hg0 : (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) (S.I.G.good)ᶜ = 0 :=
        (h.earlier j).ae_good
      refine (measure_union_le _ _).trans ?_
      rw [hg0, add_zero, ← map_nuG hgood j, Measure.map_apply measurable_subtypeVal
        (hgm.subtype_image hB₀), preimage_image_eq _ Subtype.val_injective]
      have h3 : nuG S.I.G ν j B₀ ≤ ENNReal.ofReal E.bound := exc_measure_le EB.toA.toInS.C.B.toIn HL
      refine h3.trans (ENNReal.ofReal_le_ofReal (hbd.trans ?_))
      rw [hη', div_le_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add]
      have e : -(ce / 2) * (mm : ℝ) + -(ce / 2) * mm = -ce * mm := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
        (Real.exp_pos _).le
    · intro Z hZ K₀ hK₀ P₀ hP₀ hspan v w hn1
      have hZg : Z ∈ S.I.G.good := by
        by_contra h0
        exact hZ (Or.inr h0)
      have hZB : (⟨Z, hZg⟩ : Zg S.I.G) ∉ B₀ := fun h0 => hZ (Or.inl ⟨_, h0, rfl⟩)
      refine (pencil_of_visit EB.toA HL hN (z := (⟨Z, hZg⟩ : Zg S.I.G)) hZB (P0 := P₀) hP₀
        (hspan ▸ le_sup_left) (hspan ▸ sup_le_sup_left hK₀ _) v w hn1).trans ?_
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hη0.le hC1)

end Setting

end Sat21
end RationalBilliards
