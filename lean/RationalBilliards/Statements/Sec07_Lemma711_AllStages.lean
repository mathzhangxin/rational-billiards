/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec07_TransportFactor

/-!
# Lemma 7.11 (Transport rule) at all stages, with the factor `b_j` of (5.8)

* `transport_rule_neg`: the transport rule at a negative stage;
* `StageData.planeN`, `StageData.thetaN`: the planes `F_k`, `F_{k-1}` and the centered measures at
  the negative stages;
* `Setting.lemma_7_11_all` (tex 2543–2551): the positive and the negative stages, `b_j` being
  `StageData.b`, the norm of the transport `F_j/G_j → F_Y/G_Y`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups Pointwise

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10
open Centered Units2 Thm18.StratumInputs Thm18.StratumInputs.CoordData Thm18.CaseMeas
  Thm18.CaseQFree Sat10Mix Sat8Depth Sat13Disc

section Negative

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}

/-- the data of a negative stage are carried by the diagonal flow (Lemma 5.7, second sentence) -/
theorem negData_flowD (t : ℝ) (I7 : Sec7Inputs I.G)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRη : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hRη' : ∀ᵐ x ∂(η.map fun y => SL2.aSL t • y), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) {D : I.CoordData (I.dwn k) 0}
    (hD : I.NegData FI Kc Γm Γp Fl k η D) :
    I.NegData FI Kc Γm Γp Fl k (η.map fun y => SL2.aSL t • y) (flowD D t) := by
  have hdV := I.dV_eq
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hfin' : IsFiniteMeasure (η.map fun y : unitAreaLocus A => SL2.aSL t • y) := inferInstance
  have hm1 : I.dwn k + 1 + (k + 1) = I.G.V.dV := by unfold StratumInputs.dwn; omega
  have hm2 : I.dwn k + 2 + (k - 1 + 1) = I.G.V.dV := by unfold StratumInputs.dwn; omega
  have hG' : ∀ᵐ p ∂(I.G.lift (η.map fun y => SL2.aSL t • y)),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (I.G.pr p) :=
    I.ae_lift_of_ae _ (hRη'.mono fun x hx p hp => hp ▸ hx)
  have hG : ∀ᵐ q ∂(I.G.lift η), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (I.G.pr q) :=
    I.ae_lift_of_ae _ (hRη.mono fun x hx p hp => hp ▸ hx)
  have hE := CanonPlanes.ae_gEneg_mem FI Fl Kc Γm Γp I7 (FlagFlow.hR_of_hRd I hRd) hgap
    (η.map fun y => SL2.aSL t • y) hRη' hk1 hkn
  have hprop : ∀ᵐ p ∂(I.G.lift (η.map fun y => SL2.aSL t • y)),
      (∀ v, (flowD D t).A p *ᵥ v ∈
        LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k p).mulVecLin) ∧
      Function.Injective ((flowD D t).A p).mulVec ∧
      (∀ v, (I.G.dev p).2 ⬝ᵥ ((flowD D t).A p *ᵥ v) = 0) ∧
      (flowD D t).e p ∈ LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) p).mulVecLin ∧
      (flowD D t).e p ∉ LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k p).mulVecLin := by
    rw [ae_lift_map_aSL_iff] at hG' ⊢
    filter_upwards [hG', hG, hD] with q hpg hqg ⟨⟨hA1, hA2, hA3, he1, he2⟩, _⟩
    set p := SL2.aSL t • q with hp
    have hrel : ∀ i ≤ (I.G.V.N - 2) / 2, LinearMap.range (I.relPl FI Fl i p).mulVecLin =
        LinearMap.range (I.relPl FI Fl i q).mulVecLin := fun i hi =>
      FlagFlow.range_relPl_eq_of_diag I hRd hgap hi t (hqg.2 q rfl) (hpg.2 p rfl)
        (by rw [hp, aSL_neg_smul_smul])
    have hr1 : LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k p).mulVecLin =
        LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin := by
      rw [(I.WnegF_spec FI Fl (hkn.trans hNB) hm1 hpg.1.1).1,
        (I.WnegF_spec FI Fl (hkn.trans hNB) hm1 hqg.1.1).1, hrel k hkn]
    have hr2 : LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) p).mulVecLin =
        LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) q).mulVecLin := by
      rw [(I.WnegF_spec FI Fl (by omega) hm2 hpg.1.1).1,
        (I.WnegF_spec FI Fl (by omega) hm2 hqg.1.1).1, hrel (k - 1) (by omega)]
    have hAe : (flowD D t).A p = D.A q := by simp only [flowD, hp, aSL_neg_smul_smul]
    have hee : (flowD D t).e p = D.e q := by simp only [flowD, hp, aSL_neg_smul_smul]
    have hdev : (I.G.dev p).2 = Real.exp (-t) • (I.G.dev q).2 := by rw [hp, I.G.dev_aSL]
    rw [hr1, hr2, hAe, hee]
    exact ⟨hA1, hA2, fun v => by rw [hdev, smul_dotProduct, hA3, smul_zero], he1, he2⟩
  refine (hprop.and (I.hlink_of_props (flowD D t) _ (I.WnegF FI Fl (I.dwn k + 1) k)
    (I.WnegF FI Fl (I.dwn k + 2) (k - 1)) hprop ?_ ?_ ?_ _ hE)).mono fun p hp => hp
  · exact hG'.mono fun p hp => (I.WnegF_spec FI Fl (by omega) hm2 hp.1.1).2
  · filter_upwards [hG'] with p hp
    rw [(I.WnegF_spec FI Fl (hkn.trans hNB) hm1 hp.1.1).1]
    exact I.dev_snd_mem_omegaPerp FI Fl k hp.1.1
  · filter_upwards [hG'] with p hp
    rw [(I.WnegF_spec FI Fl (hkn.trans hNB) hm1 hp.1.1).1,
      (I.WnegF_spec FI Fl (by omega) hm2 hp.1.1).1]
    refine I.omegaPerp_anti ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact I.range_relPl_le FI Fl hp.1.2.1 (by omega)

/-- the assertion of Lemma 7.11 at one marked point `q` over the earlier label `ζ`, for the time
`t`, at a negative stage: `p = a_t q`, `F = F_k`, `G = F_{k-1}` the planes at `q`, `f, f'` unit
representatives at the two ends -/
theorem transport_rule_neg (I7 : Sec7Inputs I.G) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) (t : ℝ)
    (ζ : Measure (unitAreaLocus A)) [IsFiniteMeasure ζ]
    (hRη : ∀ᵐ x ∂ζ, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hRη' : ∀ᵐ x ∂(ζ.map fun y => SL2.aSL t • y), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcη : ∀ᵐ x ∂ζ, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hcη' : ∀ᵐ x ∂(ζ.map fun y => SL2.aSL t • y), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.comp p ∈ I.G.completeC) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {D₀ D₁ : I.CoordData (I.dwn k) 0} (hD₀ : I.NegData FI Kc Γm Γp Fl k ζ D₀)
    (hD₁ : I.NegData FI Kc Γm Γp Fl k (ζ.map fun y => SL2.aSL t • y) D₁)
    (hsec : I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k ζ) ζ) :
    ∀ᵐ q ∂(I.G.lift ζ),
      (∀ i, i ≤ (I.G.V.N - 2) / 2 → absFn I FI Fl i (SL2.aSL t • q) = absFn I FI Fl i q) ∧
      ∀ f ∈ absFn I FI Fl k q, ∀ f' ∈ absFn I FI Fl k q,
        qnorm I q (absFn I FI Fl (k - 1) q) f = 1 →
        qnorm I (SL2.aSL t • q) (absFn I FI Fl (k - 1) q) f' = 1 →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          f' - (σ * (qnorm I (SL2.aSL t • q) (absFn I FI Fl (k - 1) q) f)⁻¹) • f ∈
            absFn I FI Fl (k - 1) q ∧
          ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
            centered D₁ (ζ.map fun y => SL2.aSL t • y) (SL2.aSL t • q) f' =
              r • (centered D₀ ζ q f).map fun x =>
                (σ * Real.exp t * (qnorm I (SL2.aSL t • q) (absFn I FI Fl (k - 1) q) f)⁻¹ * x.1,
                  Real.exp t • x.2) := by
  have hdV := I.dV_eq
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hm1 : I.dwn k + 1 + (k + 1) = I.G.V.dV := by unfold StratumInputs.dwn; omega
  have hm2 : I.dwn k + 2 + (k - 1 + 1) = I.G.V.dV := by unfold StratumInputs.dwn; omega
  have hfin' : IsFiniteMeasure (ζ.map fun y : unitAreaLocus A => SL2.aSL t • y) := inferInstance
  have hR := FlagFlow.hR_of_hRd I hRd
  have hQt := negData_flowD t I7 hRd hgap ζ hRη hRη' hk1 hkn hD₀
  have hsec' := FlagFlow.secAt_gWneg_map_aSL I7 hRd hgap hkn ζ t hRη hRη' hsec
  have hg₀ := I.ae_good_neg I7 FI Fl Kc Γm Γp hR hgap ζ hRη hcη hk1 hkn hD₀ hsec
  have hgt := I.ae_good_neg I7 FI Fl Kc Γm Γp hR hgap _ hRη' hcη' hk1 hkn hQt hsec'
  have hg₁ := I.ae_good_neg I7 FI Fl Kc Γm Γp hR hgap _ hRη' hcη' hk1 hkn hD₁ hsec'
  have hbase : ∀ᵐ p ∂(I.G.lift (ζ.map fun y => SL2.aSL t • y)), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae _ (hRη'.mono fun x hx p hp => hp ▸ hx.1)
  have hq0 : ∀ (E E' : I.CoordData (I.dwn k) 0) (p : I.G.Mt), QRel E E' p := fun E E' p q =>
    ⟨0, 0, by
      have e1 : q = 0 := Subsingleton.elim _ _
      have e2 : (cW (dq := 0) (0 : Ew (I.dwn k)) + CoordData.cq 0 : IZ (I.dwn k) 0 → ℝ) = 0 := by
        funext x
        rcases x with (x | x) | (x | x) 
        · simp [cW, CoordData.cq]
        · simp [cW, CoordData.cq]
        · simp [cW, CoordData.cq]
        · exact x.elim0
      rw [e1, e2, mulVec_zero, mulVec_zero]⟩
  have hfr : ∀ᵐ p ∂(I.G.lift (ζ.map fun y => SL2.aSL t • y)), FrameRelQ (flowD D₀ t) D₁ p :=
    (ae_frameRel_neg FI Fl Kc Γm Γp hk1 hkn hQt hD₁ hbase).mono fun p hp =>
      ⟨hp, hq0 _ _ p, hq0 _ _ p⟩
  have hιQ : (flowD D₀ t).ιQ = D₁.ιQ := Matrix.ext fun _ j => j.elim0
  have hA := ae_zetaU_change I7 _ (flowD D₀ t) D₁ hιQ hfr hgt hg₁
  have hB := ae_zetaU_flow D₀ t I7 ζ hg₀ hgt
  have hG' : ∀ᵐ p ∂(I.G.lift (ζ.map fun y => SL2.aSL t • y)),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (I.G.pr p) :=
    I.ae_lift_of_ae _ (hRη'.mono fun x hx p hp => hp ▸ hx)
  have hG : ∀ᵐ q ∂(I.G.lift ζ), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (I.G.pr q) :=
    I.ae_lift_of_ae _ (hRη.mono fun x hx p hp => hp ▸ hx)
  have hP₁ : ∀ᵐ p ∂(I.G.lift (ζ.map fun y => SL2.aSL t • y)), ∀ v, D₁.A p *ᵥ v ∈
      LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k p).mulVecLin :=
    Filter.Eventually.mono hD₁ fun p hp => hp.1.1
  rw [ae_lift_map_aSL_iff] at hA hG' hP₁
  filter_upwards [hA, hB, hG', hG, hD₀, hP₁] with q ⟨a, ha, ⟨c₀, v₀, he⟩, k₀, hk0, hkt, hk⟩
    ⟨k', hk0', hkt', hk'⟩ hpg hqg ⟨⟨hA1, hA2, hA3, he1, he2⟩, _⟩ hB1
  set p := SL2.aSL t • q with hp
  have hrel : ∀ i ≤ (I.G.V.N - 2) / 2, LinearMap.range (I.relPl FI Fl i p).mulVecLin =
      LinearMap.range (I.relPl FI Fl i q).mulVecLin := fun i hi =>
    FlagFlow.range_relPl_eq_of_diag I hRd hgap hi t (hqg.2 q rfl) (hpg.2 p rfl)
      (by rw [hp, aSL_neg_smul_smul])
  have hx : (I.G.dev p).1 = Real.exp t • (I.G.dev q).1 := by rw [hp, I.G.dev_aSL]
  have hFe : ∀ i, i ≤ (I.G.V.N - 2) / 2 → absFn I FI Fl i p = absFn I FI Fl i q := fun i hi => by
    rw [absFn, absFn, hrel i hi, hx, Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.2 (Real.exp_pos t).ne')]
  refine ⟨hFe, fun f hf f' hf' hn hn' => ?_⟩
  set G := absFn I FI Fl (k - 1) q with hGd
  have hWk := I.WnegF_spec FI Fl (hkn.trans hNB) hm1 hqg.1.1
  have hWk' := I.WnegF_spec FI Fl (by omega : k - 1 ≤ I.G.V.N - 2) hm2 hqg.1.1
  rw [hWk.1] at hA1 he2
  rw [(I.WnegF_spec FI Fl (hkn.trans hNB) hm1 hpg.1.1).1, hrel k hkn] at hB1
  have hy : (I.G.dev q).2 ∈ I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin) :=
    I.dev_snd_mem_omegaPerp FI Fl k hqg.1.1
  have hFm : ∀ u, u ∈ absFn I FI Fl k q ↔ pairA I (I.G.dev q).1 u = 0 ∧
      ∀ w ∈ I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin), pairA I w u = 0 :=
    fun u => mem_annPl_span
  -- a vector of `F` that does not pair with `e` is in `G`
  have hker : ∀ u ∈ absFn I FI Fl k q, pairA I (D₀.e q) u = 0 → u ∈ G := by
    intro u hu h0
    obtain ⟨hu1, hu2⟩ := (hFm u).1 hu
    have hle : I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin) ≤
        LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) q).mulVecLin := by
      rw [hWk'.1]
      refine I.omegaPerp_anti ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact I.range_relPl_le FI Fl hqg.1.2.1 (by omega)
    refine mem_annPl_span.2 ⟨hu1, fun w hw => ?_⟩
    obtain ⟨b, v, d, rfl⟩ := RelPlanes.exists_coeffs_of_dim hWk'.2 (I.dev_snd_ne_zero q) hy hA1 hA2
      hA3 he2 hle he1 w (by rw [hWk'.1]; exact hw)
    rw [pairA_add_left, pairA_add_left, pairA_smul_left, pairA_smul_left, hu2 _ hy,
      hu2 _ (hA1 v), h0, mul_zero, mul_zero, add_zero, add_zero]
  have hef : pairA I (D₀.e q) f ≠ 0 := fun h0 => by
    rw [qnorm_eq_zero q G (hker f hf h0)] at hn
    exact zero_ne_one hn
  set c := pairA I (D₀.e q) f' / pairA I (D₀.e q) f with hc
  have hcf : pairA I (D₀.e q) f' = c * pairA I (D₀.e q) f := by rw [hc]; field_simp
  have hgG : f' - c • f ∈ G := by
    refine hker _ (Submodule.sub_mem _ hf' (Submodule.smul_mem _ _ hf)) ?_
    rw [sub_eq_add_neg, ← neg_smul, pairA_add_right, pairA_smul_right, hcf]; ring
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_zero] at hgG
    rw [qnorm_eq_zero p G hgG] at hn'
    exact zero_ne_one hn'
  set b := qnorm I p G f with hb
  have hcb : |c| * b = 1 := by
    rw [← hn', hb, ← qnorm_smul_add p G f hc0 hgG]
    congr 1; abel
  have hb0 : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hcb; exact zero_ne_one hcb
  have hcb' : |c| = b⁻¹ := eq_inv_of_mul_eq_one_left hcb
  obtain ⟨σ, hσ, hcσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ c = σ * b⁻¹ := by
    rcases abs_choice c with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, ← hcb', h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [← hcb', h]; ring⟩
  refine ⟨σ, hσ, by rw [← hcσ]; exact hgG, k₀ * k', mul_ne_zero hk0 hk0',
    ENNReal.mul_ne_top hkt hkt', ?_⟩
  -- the scalar units
  have hee : (flowD D₀ t).e p = D₀.e q := by simp only [flowD, hp, aSL_neg_smul_smul]
  obtain ⟨-, hf2⟩ := (hFm f').1 hf'
  have hyp : (I.G.dev p).2 = Real.exp (-t) • (I.G.dev q).2 := by rw [hp, I.G.dev_aSL]
  have hae : pairA I (D₀.e q) f' = a * pairA I (D₁.e p) f' := by
    rw [← hee, he, pairA_add_left, pairA_add_left, pairA_smul_left, pairA_smul_left, hyp,
      pairA_smul_left, hf2 _ hy, hf2 _ (hB1 v₀), mul_zero, mul_zero, zero_add, zero_add]
  rw [centered, centered, hk, hk']
  have m1 : ∀ u : ℝ, Measurable fun x : ℝ × (Fin 0 → ℝ) => (x.1 * u, x.2) := fun u => by
    fun_prop
  have m2 : ∀ u w : ℝ, Measurable fun x : ℝ × (Fin 0 → ℝ) => (u * x.1, w • x.2) :=
    fun u w => by fun_prop
  rw [Measure.map_smul _ (measurable_dilQ _ _).aemeasurable, smul_smul,
    Measure.map_smul _ (m1 _).aemeasurable, Measure.map_map (measurable_dilQ _ _)
      (measurable_dilQ _ _), Measure.map_map (m1 _) ((measurable_dilQ _ _).comp
      (measurable_dilQ _ _)), Measure.map_map (m2 _ _) (m1 _)]
  congr 2
  funext x
  simp only [Function.comp_apply, dilQ_apply, LinearEquiv.refl_apply,
    LinearEquiv.smulOfNeZero_apply]
  refine Prod.ext ?_ rfl
  show a * (Real.exp t * x.1) * pairA I (D₁.e p) f' =
    σ * Real.exp t * b⁻¹ * (x.1 * pairA I (D₀.e q) f)
  calc _ = Real.exp t * x.1 * (a * pairA I (D₁.e p) f') := by ring
    _ = Real.exp t * x.1 * (c * pairA I (D₀.e q) f) := by rw [← hae, hcf]
    _ = _ := by rw [hcσ]; ring

/-- the flat planes of consecutive dimensions: a vector of `F` outside `G` -/
lemma exists_mem_notMem_flat {r : ℕ} {z : FlatBundle FI r} {z' : FlatBundle FI (r + 1)}
    {p : I.G.Mt} {G F : Submodule ℝ (Fin I.G.V.N → ℝ)} (hG : FlatPlaneAt FI z p G)
    (hF : FlatPlaneAt FI z' p F) : ∃ f ∈ F, f ∉ G := by
  have key : ∀ {k : ℕ} {z : FlatBundle FI k} {U : Submodule ℝ (Fin I.G.V.N → ℝ)},
      FlatPlaneAt FI z p U → Module.finrank ℝ U = k := by
    rintro k z U ⟨Q, -, rfl⟩
    rw [← CanonFr.range_colFrame' Q.2.1 Q.2.2,
      LinearMap.finrank_range_of_inj (FlatGr.colFrame_injective Q.2.1 Q.2.2),
      Module.finrank_fin_fun]
  by_contra hcon
  push Not at hcon
  have := Submodule.finrank_mono (show F ≤ G from hcon)
  rw [key hG, key hF] at this
  omega

end Negative

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

namespace StageData

variable (D : S.StageData ν)

/-- (D) the plane `F = F_k` of the negative stage `k` at the marked point `p`, in the flat absolute
coordinates (`absFn`): the annihilator of `P = πD`, `D = π⁻¹F_k^⊥`; `G = F_{k-1}` is
`D.planeN (k - 1) p` -/
noncomputable def planeN (k : ℕ) (p : S.I.G.Mt) : Submodule ℝ (Fin S.I.G.V.N → ℝ) :=
  absFn S.I S.FI D.Fl k p

/-- (D) the centered measure at `p` of the label `η` at the negative stage `k`, the scalar being the
pairing with `f` (`centered`); there `Q = 0` and `W⁺/W` "is just the scalar line" (tex 2498): the
second factor is a point -/
noncomputable def thetaN (k : ℕ) (η : Measure (unitAreaLocus S.P.A)) (p : S.I.G.Mt)
    (f : Fin S.I.G.V.N → ℝ) : Measure (ℝ × (Fin 0 → ℝ)) :=
  centered (S.I.Dneg S.FI Kc (Γm S.I) (Γp S.I) D.Fl k η) η p f

end StageData

variable (S) in
/-- (D) **the transport rule (7.5) along one marked path** from `q` to `p = a_j q`, for the planes
`G ⊂ F` (the same at the two ends in the flat coordinates), the factor `b` and the centered measures
`θ` at `q` and `θ'` at `p`, as functions of the representative of `F/G` that gives the scalar:

* `b > 0` is the norm of the transport `F/G → F/G` from the Hodge quotient norm at `q` to that at
  `p`: `‖f‖_p = b ‖f‖_q` on `F`;
* `F/G` has unit representatives at both ends;
* for all unit representatives `f` at `q` and `f'` at `p` there is a sign `σ` with
  `f' = σ b⁻¹ f` modulo `G` ("the terminal unit pulls back to a representative with quotient norm
  `b_j⁻¹`", tex 2554–2555), and `θ' = r · ((t, z) ↦ (σ e^j b⁻¹ t, e^j z))_* θ`, `0 < r < ∞`. -/
def TransportRule {d : ℕ} (F G : Submodule ℝ (Fin S.I.G.V.N → ℝ)) (q p : S.I.G.Mt) (j : ℕ) (b : ℝ)
    (θ θ' : (Fin S.I.G.V.N → ℝ) → Measure (ℝ × (Fin d → ℝ))) : Prop :=
  0 < b ∧ (∀ f ∈ F, qnorm S.I p G f = b * qnorm S.I q G f) ∧
  (∃ f ∈ F, qnorm S.I q G f = 1) ∧ (∃ f' ∈ F, qnorm S.I p G f' = 1) ∧
  ∀ f ∈ F, ∀ f' ∈ F, qnorm S.I q G f = 1 → qnorm S.I p G f' = 1 →
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ f' - (σ * b⁻¹) • f ∈ G ∧ ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
      θ' f' = r • (θ f).map fun x => (σ * Real.exp j * b⁻¹ * x.1, Real.exp j • x.2)

theorem transportRule_of {d : ℕ} {F G : Submodule ℝ (Fin S.I.G.V.N → ℝ)} {q p : S.I.G.Mt} {j : ℕ}
    {b : ℝ} {θ θ' : (Fin S.I.G.V.N → ℝ) → Measure (ℝ × (Fin d → ℝ))} (hFG : ∃ f ∈ F, f ∉ G)
    (hb : ∀ f ∈ F, b * qnorm S.I q G f = qnorm S.I p G f)
    (h : ∀ f ∈ F, ∀ f' ∈ F, qnorm S.I q G f = 1 → qnorm S.I p G f' = 1 →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ f' - (σ * (qnorm S.I p G f)⁻¹) • f ∈ G ∧
        ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧ θ' f' = r • (θ f).map fun x =>
          (σ * Real.exp j * (qnorm S.I p G f)⁻¹ * x.1, Real.exp j • x.2)) :
    TransportRule S F G q p j b θ θ' := by
  refine ⟨?_, fun f hf => (hb f hf).symm, exists_unitRep q hFG, exists_unitRep p hFG,
    fun f hf f' hf' hn hn' => ?_⟩
  · obtain ⟨f, hf, hfG⟩ := hFG
    have h1 := qnorm_pos q G hfG
    have h2 := qnorm_pos p G hfG
    rw [← hb f hf] at h2
    exact (pos_iff_pos_of_mul_pos h2).2 h1
  · have h1 := h f hf f' hf' hn hn'
    rwa [← hb f hf, hn, mul_one] at h1

/-- **Lemma 7.11 (Transport rule)** (tex 2543–2551), with **(7.5)**, at the positive and the
negative stages: "A transport from time `-j` to time zero changes the scalar and the kernel
coordinates of (7.3) respectively by `(t, z) ↦ (± e^j b_j⁻¹ t, e^j z)`, and the centered measures
are transported accordingly, up to a scalar. This holds also in charts whose norms on `F/G` depend
on the actual center."

For almost every label `η` of `ν`, every stage at which `η` has section volume (without it there is
no centered measure) and every `j`, let `η_j = (a_{-j})_* η` be the label at the time `-j`.  For
almost every marked point `q` over `η_j`, with `p = a_j q` the end of its lifted path and
`Y = pr p`, the transport rule `TransportRule` holds with `b_j = D.b … j Y`, the factor of (5.8)
(tex 1946–1957), the norm of the transport `F_j/G_j → F_Y/G_Y`:

* positive stages `0 ≤ ℓ < n`: `F = F_{2n-ℓ}`, `G = F_{2n-ℓ-1}`, and `θ` is on `ℝ ⊕ Q`;
* negative stages `1 ≤ k ≤ n`: `F = F_k`, `G = F_{k-1}`, and `θ` is on the scalar line (`Q = 0`).

The planes are defined as the annihilators of `P = πD` ((7.2), tex 2465, 2497); the first clause
says that they are the planes of the canonical flag at `Y`, read at `p`, the second one that they
are the same at the two ends (flat transport is the identity in the marked coordinates).

Differences.  The norms are the Hodge norms at the two ends ("in charts whose norms on `F/G` depend
on the actual center").  The two ends are the ends of one path in the marked cover; the change of
the lift of the terminal point by a deck map is `StageData.GoodLabel.sameUnits_pos`.  The neutral
stage `ℓ = n` has no centered measure in the paper either. -/
theorem lemma_7_11_all (h : S.Initial ν) (D : S.StageData ν) :
    ∀ᵐ z ∂ν,
      (∀ (ℓ : ℕ) (hℓ : ℓ < D.n), D.SecPos ℓ (D.lab z) → ∀ j : ℕ,
        ∀ᵐ q ∂(S.I.G.lift ((D.lab z).map fun y => SL2.aSL (-(j : ℝ)) • y)),
          (FlatPlaneAt S.FI (D.Fl (S.I.rkP ℓ + 1) (S.I.rkP_succ_le hℓ)
              (τB S.FI (S.I.G.pr (SL2.aSL (j : ℝ) • q)))).1 (SL2.aSL (j : ℝ) • q)
              (D.planeF ℓ (D.lab z) (SL2.aSL (j : ℝ) • q)) ∧
            FlatPlaneAt S.FI (D.Fl (S.I.rkP ℓ) (Nat.le_of_succ_le (S.I.rkP_succ_le hℓ))
              (τB S.FI (S.I.G.pr (SL2.aSL (j : ℝ) • q)))).1 (SL2.aSL (j : ℝ) • q)
              (D.planeF (ℓ + 1) (D.lab z) (SL2.aSL (j : ℝ) • q))) ∧
          (∀ i ≤ D.n, D.planeF i (D.lab z) (SL2.aSL (j : ℝ) • q) =
            D.planeF i ((D.lab z).map fun y => SL2.aSL (-(j : ℝ)) • y) q) ∧
          TransportRule S (D.planeF ℓ ((D.lab z).map fun y => SL2.aSL (-(j : ℝ)) • y) q)
            (D.planeF (ℓ + 1) ((D.lab z).map fun y => SL2.aSL (-(j : ℝ)) • y) q) q
            (SL2.aSL (j : ℝ) • q) j
            (D.b (S.I.rkP_succ_le hℓ) j (S.I.G.pr (SL2.aSL (j : ℝ) • q)))
            (D.theta (D.dimStab (D.lab z)) ℓ
              ((D.lab z).map fun y => SL2.aSL (-(j : ℝ)) • y) q)
            (D.theta (D.dimStab (D.lab z)) ℓ (D.lab z) (SL2.aSL (j : ℝ) • q))) ∧
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ D.n), D.SecNeg k (D.lab z) → ∀ j : ℕ,
        ∀ᵐ q ∂(S.I.G.lift ((D.lab z).map fun y => SL2.aSL (-(j : ℝ)) • y)),
          (FlatPlaneAt S.FI (D.Fl (S.I.rknP k + 1) (S.I.rknP_succ_le hk1 hk)
              (τB S.FI (S.I.G.pr (SL2.aSL (j : ℝ) • q)))).1 (SL2.aSL (j : ℝ) • q)
              (D.planeN k (SL2.aSL (j : ℝ) • q)) ∧
            FlatPlaneAt S.FI (D.Fl (S.I.rknP k) (Nat.le_of_succ_le (S.I.rknP_succ_le hk1 hk))
              (τB S.FI (S.I.G.pr (SL2.aSL (j : ℝ) • q)))).1 (SL2.aSL (j : ℝ) • q)
              (D.planeN (k - 1) (SL2.aSL (j : ℝ) • q))) ∧
          (∀ i ≤ D.n, D.planeN i (SL2.aSL (j : ℝ) • q) = D.planeN i q) ∧
          TransportRule S (D.planeN k q) (D.planeN (k - 1) q) q (SL2.aSL (j : ℝ) • q) j
            (D.b (S.I.rknP_succ_le hk1 hk) j (S.I.G.pr (SL2.aSL (j : ℝ) • q)))
            (D.thetaN k ((D.lab z).map fun y => SL2.aSL (-(j : ℝ)) • y) q)
            (D.thetaN k (D.lab z) (SL2.aSL (j : ℝ) • q)) := by
  have := h.prob
  have := S.isProb
  have := S.coverFacts
  have h2n := StageRelV6.two_mul_half_dimB S.I
  have hbind := (labelData_of_isLabelling ν h.uInv D.lab D.isLab).bind
  have hrd : ∀ᵐ z ∂ν, ∀ j : ℕ, ∀ᵐ x ∂(D.lab z),
      S.I.RdGood S.FI D.Fl (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) (SL2.aSL (-(j : ℝ)) • x) :=
    ae_all_iff.2 fun j => ae_ae_of_bind ν D.lab D.isLab.1 hbind
      (ae_of_ae_map (continuous_const_smul _).measurable.aemeasurable (D.flag.2.2 j))
  -- the planes of the canonical flag at the terminal points
  have hπ := D.flag.1.2.1
  have hpl : ∀ᵐ Y ∂ν, (∀ k hk, PerpAt S.I S.FI D.Fl k hk Y) ∧
      ∀ r (hr : r + 1 ≤ S.I.G.V.N - 2), ∃ c : Matrix (Fin (r + 1)) (Fin r) ℝ,
        frS S.FI r (D.Fl r (Nat.le_of_succ_le hr) (τB S.FI Y)).1 =
          frS S.FI (r + 1) (D.Fl (r + 1) hr (τB S.FI Y)).1 * c := by
    refine Filter.Eventually.and ?_ ?_
    · refine ae_all_iff.2 fun k => ?_
      by_cases hk : k ≤ S.I.G.V.N - 2
      · exact (ae_perpAt S.hg S.hκ S.x₀ ν h.ae_good h.uInv h.height D.flag.1 k hk).mono
          fun _ hx _ => hx
      · exact Eventually.of_forall fun _ hk' => absurd hk' hk
    · refine ae_all_iff.2 fun r => ?_
      by_cases hr : r + 1 ≤ S.I.G.V.N - 2
      · exact (ae_nestB S.hg S.hκ S.x₀ ν h.ae_good h.uInv h.height D.flag.1 r hr).mono
          fun _ hx _ => hx
      · exact Eventually.of_forall fun _ hr' => absurd hr' hr
  filter_upwards [StageData.ae_goodLabel h D, hrd, lemma_7_11 h D,
    ae_ae_of_bind ν D.lab D.isLab.1 hbind hpl] with z H hz h711 hplz
  have := H.prob
  set η := D.lab z with hη
  have hback : ∀ j : ℕ, ((η.map fun y : unitAreaLocus S.P.A => SL2.aSL (-(j : ℝ)) • y).map
      fun y : unitAreaLocus S.P.A => SL2.aSL (j : ℝ) • y) = η := fun j => by
    rw [Measure.map_map (continuous_const_smul _).measurable
      (continuous_const_smul _).measurable]
    have e : ((fun y : unitAreaLocus S.P.A => SL2.aSL (j : ℝ) • y) ∘
        fun y => SL2.aSL (-(j : ℝ)) • y) = id := funext fun y => by
      simp only [Function.comp_apply, id, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero,
        one_smul]
    rw [e, Measure.map_id]
  -- the facts at the terminal points of the marked paths
  have hT : ∀ j : ℕ, ∀ᵐ q ∂(S.I.G.lift (η.map fun y => SL2.aSL (-(j : ℝ)) • y)),
      S.I.G.pr (SL2.aSL (j : ℝ) • q) ∈ S.I.G.good ∧
      (∀ k hk, PerpAt S.I S.FI D.Fl k hk (S.I.G.pr (SL2.aSL (j : ℝ) • q))) ∧
      ∀ r (hr : r + 1 ≤ S.I.G.V.N - 2), ∃ c : Matrix (Fin (r + 1)) (Fin r) ℝ,
          frS S.FI r (D.Fl r (Nat.le_of_succ_le hr)
          (τB S.FI (S.I.G.pr (SL2.aSL (j : ℝ) • q)))).1 =
        frS S.FI (r + 1) (D.Fl (r + 1) hr
          (τB S.FI (S.I.G.pr (SL2.aSL (j : ℝ) • q)))).1 * c := fun j => by
    have h1 : ∀ᵐ p ∂(S.I.G.lift η), S.I.G.pr p ∈ S.I.G.good ∧
        (∀ k hk, PerpAt S.I S.FI D.Fl k hk (S.I.G.pr p)) ∧
        ∀ r (hr : r + 1 ≤ S.I.G.V.N - 2), ∃ c : Matrix (Fin (r + 1)) (Fin r) ℝ,
          frS S.FI r (D.Fl r (Nat.le_of_succ_le hr)
          (τB S.FI (S.I.G.pr p))).1 = frS S.FI (r + 1) (D.Fl (r + 1) hr
            (τB S.FI (S.I.G.pr p))).1 * c :=
      S.I.ae_lift_of_ae η ((H.good.and hplz).mono fun x hx p hp => hp ▸ ⟨hx.1, hx.2.1, hx.2.2⟩)
    rw [← hback j, ae_lift_map_aSL_iff] at h1
    exact h1
  refine ⟨fun ℓ hℓ hsec j => ?_, fun k hk1 hk hsec j => ?_⟩
  · have hr : S.I.rkP ℓ + (ℓ + 1) = S.I.G.V.N - 2 := by
      have : ℓ < (S.I.G.V.N - 2) / 2 := hℓ
      unfold StratumInputs.rkP
      omega
    filter_upwards [h711 ℓ hℓ hsec j, hT j] with q ⟨hF, _, _, hq⟩ ⟨t1, t2, t3⟩
    set p := SL2.aSL (j : ℝ) • q with hp
    set ζ := η.map fun y : unitAreaLocus S.P.A => SL2.aSL (-(j : ℝ)) • y with hζ
    have hpF : FlatPlaneAt S.FI (D.Fl (S.I.rkP ℓ + 1) (S.I.rkP_succ_le hℓ)
        (τB S.FI (S.I.G.pr p))).1 p (D.planeF ℓ η p) :=
      flatPlaneAt_pos hπ t1 t2 rfl η (by omega)
    have hpG : FlatPlaneAt S.FI (D.Fl (S.I.rkP ℓ) (Nat.le_of_succ_le (S.I.rkP_succ_le hℓ))
        (τB S.FI (S.I.G.pr p))).1 p (D.planeF (ℓ + 1) η p) :=
      flatPlaneAt_pos hπ t1 t2 rfl η (by omega)
    refine ⟨⟨hpF, hpG⟩, hF, ?_⟩
    have e0 := hF ℓ hℓ.le
    have e1 := hF (ℓ + 1) hℓ
    refine transportRule_of (by rw [← e0, ← e1]; exact exists_mem_notMem_flat hpG hpF)
      (fun f hf => ?_) fun f hf f' hf' hn hn' => ?_
    · have h1 := bT_mul_qnorm t1 rfl (t3 _ (S.I.rkP_succ_le hℓ)) hpG hpF j (f := f)
        (by rw [e0]; exact hf)
      rw [hp, aSL_neg_smul_smul, ← hp, e1] at h1
      exact h1
    · have h1 := hq f f' ⟨hf, hn⟩ ⟨by rw [e0]; exact hf', by rw [e1]; exact hn'⟩
      rw [e1] at h1
      exact h1
  · have hkn : k ≤ (S.I.G.V.N - 2) / 2 := hk
    set ζ := η.map fun y : unitAreaLocus S.P.A => SL2.aSL (-(j : ℝ)) • y with hζ
    have hfin : IsFiniteMeasure ζ := inferInstance
    have hme : MeasurableEmbedding fun y : unitAreaLocus S.P.A => SL2.aSL (-(j : ℝ)) • y :=
      (Homeomorph.smul (SL2.aSL (-(j : ℝ)))).measurableEmbedding
    have hRζ : ∀ᵐ x ∂ζ, S.I.RdGood S.FI D.Fl (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) x :=
      hme.ae_map_iff.2 (hz j)
    have hcζ : ∀ᵐ x ∂ζ, ∀ p : S.I.G.Mt, S.I.G.pr p = x → S.I.G.comp p ∈ S.I.G.completeC := by
      refine hme.ae_map_iff.2 (H.compl.mono fun x hx p hp => ?_)
      have h1 := hx (SL2.aSL (j : ℝ) • p) (by
        rw [S.I.G.pr_smul, hp, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul])
      have h2 := S.I.G.complete_τa (-(j : ℝ)) _ h1
      rwa [← S.I.G.comp_a, aSL_neg_smul_smul] at h2
    have hRη' := H.rd
    have hcη' := H.compl
    have hRd := D.diag
    have hsecζ : S.I.SecAt (S.I.gWneg S.FI D.Fl (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) k ζ) ζ :=
      FlagFlow.secAt_gWneg_map_aSL S.i7 hRd (gap_Γ S.I) hkn η (-(j : ℝ)) H.rd hRζ hsec
    have hD₀ := S.I.Dneg_spec S.FI Kc (Γm S.I) (Γp S.I) (S.I.negData_exists S.i7 D.Fl
      D.flag.1.1 D.hR57 (gap_Γ S.I) ζ hRζ hk1 hkn)
    have hD₁ := S.I.Dneg_spec S.FI Kc (Γm S.I) (Γp S.I) (H.negData hk1 hk)
    have key := transport_rule_neg (I := S.I) (FI := S.FI) (Fl := D.Fl) S.i7 hRd (gap_Γ S.I)
      (j : ℝ) ζ hRζ (by rw [hback j]; exact hRη') hcζ (by rw [hback j]; exact hcη') hk1 hkn hD₀
      (by rw [hback j]; exact hD₁) hsecζ
    rw [hback j] at key
    filter_upwards [key, hT j] with q ⟨hF, hq⟩ ⟨t1, t2, t3⟩
    set p := SL2.aSL (j : ℝ) • q with hp
    have hr0 : S.I.rknP k = k - 1 := S.I.rknP_eq hkn
    have hr1 : S.I.rknP k + 1 = k := by omega
    have hpF : FlatPlaneAt S.FI (D.Fl (S.I.rknP k + 1) (S.I.rknP_succ_le hk1 hk)
        (τB S.FI (S.I.G.pr p))).1 p (D.planeN k p) := by
      have h1 := flatPlaneAt_neg hπ t1 t2 (p := p) rfl (S.I.rknP_succ_le hk1 hk)
      have e : absFn S.I S.FI D.Fl (S.I.rknP k + 1) p = D.planeN k p := by
        rw [StageData.planeN, hr1]
      rwa [e] at h1
    have hpG : FlatPlaneAt S.FI (D.Fl (S.I.rknP k) (Nat.le_of_succ_le (S.I.rknP_succ_le hk1 hk))
        (τB S.FI (S.I.G.pr p))).1 p (D.planeN (k - 1) p) := by
      have h1 := flatPlaneAt_neg hπ t1 t2 (p := p) rfl
        (Nat.le_of_succ_le (S.I.rknP_succ_le hk1 hk))
      have e : absFn S.I S.FI D.Fl (S.I.rknP k) p = D.planeN (k - 1) p := by
        rw [StageData.planeN, hr0]
      rwa [e] at h1
    refine ⟨⟨hpF, hpG⟩, hF, ?_⟩
    have e0 : D.planeN k p = D.planeN k q := hF k hkn
    have e1 : D.planeN (k - 1) p = D.planeN (k - 1) q := hF (k - 1) (by omega)
    refine transportRule_of (by rw [← e0, ← e1]; exact exists_mem_notMem_flat hpG hpF)
      (fun f hf => ?_) fun f hf f' hf' hn hn' => hq f hf f' hf' hn hn'
    have h1 := bT_mul_qnorm t1 rfl (t3 _ (S.I.rknP_succ_le hk1 hk)) hpG hpF j (f := f)
      (by rw [e0]; exact hf)
    rw [hp, aSL_neg_smul_smul, ← hp, e1] at h1
    exact h1

end Setting

end Sat21
end RationalBilliards
