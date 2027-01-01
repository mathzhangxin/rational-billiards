/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.EarlierCentreBounds

/-!
# The two bounds at the centres of Lemma 11.5, as source restrictions

Paper, tex 4745–4749 and 4861–4862.  `SrcBd` is the set of the terminal points `ω` at whose
earlier point `a_{-J} ω` the splitting `S^{[J]}` and the slope of `Ê_n` are bounded.

* `exists_srcBd`: its complement has mass at most `ε` for **every** `J`, the constants being chosen
  before `J`, before the terminal choice of the splitting and before the lengths `L, m`.
* `hang_rankOne`: the slope bound of `Sat7Rel.RowGeo` (rank one) from the bounds of the two rows: no
  loss at all.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat11Com

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58 Cor59Alg

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
  {P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ}

variable (G P) in
/-- **the sources with bounded splitting and bounded slope at the earlier point** `a_{-J} ω` (tex
4747–4749, 4861) -/
def SrcBd (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (CS Cl : ℝ) (J : ℕ) :
    Set (unitAreaLocus A) :=
  {ω | 0 < gramDet (P ω) ∧ ω ∈ SplitBd G P Hc Kc CS J ∧ SL2.aSL (-(J : ℝ)) • ω ∈ LiftBd G P Cl}

/-- **One pair of constants for all visits** (tex 4747–4749, 1743–1752): order `M, ε`, then `C_S,
C_l`, then the terminal choice and the visit -/
theorem exists_srcBd {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {χ : ℝ}
    (HS : RelPrefixTail G P ρ χ) (HI : Sat8Rel.InvTail G ρ) (LT : Sat8Rel.LiftTail G ρ P)
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ CS Cl : ℝ, 0 ≤ CS ∧ 0 ≤ Cl ∧ ∀ (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
      (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ),
      (∀ Y b, eucl (P Y *ᵥ (Hc Y *ᵥ b)) ≤ M * qY G P 0 Y b ∧
        eucl (Kc Y *ᵥ b) ≤ M * qY G P 0 Y b) →
      ∀ J : ℕ, ρ (SrcBd G P Hc Kc CS Cl J)ᶜ ≤ ε := by
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨CS, hCS, h1⟩ := exists_splitBd G P HS HI hM hε2
  obtain ⟨Cl, hCl, h2⟩ := exists_liftBd G P LT hε2
  refine ⟨CS, Cl, hCS, hCl, fun Hc Kc hcorr J => ?_⟩
  have hsub : (SrcBd G P Hc Kc CS Cl J)ᶜ ⊆ {Y | ¬ 0 < gramDet (P Y)} ∪
      ((SplitBd G P Hc Kc CS J)ᶜ ∪
        (fun x : unitAreaLocus A => SL2.aSL (-(J : ℝ)) • x) ⁻¹' (LiftBd G P Cl)ᶜ) := by
    intro ω hω
    by_contra hno
    simp only [mem_union, not_or, mem_ofPred_eq, not_not, mem_compl_iff, mem_preimage] at hno
    exact hω ⟨hno.1, hno.2.1, hno.2.2⟩
  calc _ ≤ ρ {Y | ¬ 0 < gramDet (P Y)} + (ρ (SplitBd G P Hc Kc CS J)ᶜ +
        ρ ((fun x : unitAreaLocus A => SL2.aSL (-(J : ℝ)) • x) ⁻¹' (LiftBd G P Cl)ᶜ)) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add_right (measure_union_le _ _) _))
    _ ≤ 0 + (ε / 2 + ε / 2) := add_le_add (le_of_eq (ae_iff.1 HS.1))
        (add_le_add (h1 Hc Kc hcorr J) (h2 J))
    _ = ε := by rw [zero_add, ENNReal.add_halves]

/-- **the field `PairGeo.hSc`** (tex 4747–4748) at a centre whose source is in `SrcBd`, for every
splitting pinned to `𝒫 S^{[J]}` (`CocyclePinS.PinS`; for the visits: `Sat10Rel.visitFree_EP`) -/
theorem Sc_le_of_srcBd {RW : RelWalk G} {BL : BaseLaw RW} {Λ Dl η' : ℝ} {L m' d i : ℕ}
    {E : Exc115InS RW BL Λ Dl η' L m' d i} {Mt : ℝ} (Pn : PinS E P Mt) {CS Cl : ℝ} {z : E.C.B.Z}
    (hz : SL2.aSL (E.Jv : ℝ) • E.pz z ∈ SrcBd G P Pn.Hc Pn.Kc CS Cl E.Jv)
    (θ : Fin E.C.qS → ℝ) : eucl (E.C.Sc z *ᵥ θ) ≤ CS * eucl θ := by
  set Y := SL2.aSL (E.Jv : ℝ) • E.pz z with hY
  have h1 := hz.2.1 (bθ G P E.Jv Y fun k => θ (Pn.eθ.symm k))
  have hq : qY G P E.Jv Y (bθ G P E.Jv Y fun k => θ (Pn.eθ.symm k)) = eucl θ := by
    rw [qY, bθ, qf_onz (GY_pos' G P hz.1 E.Jv)]
    have : (fun k => θ (Pn.eθ.symm k)) ⬝ᵥ (fun k => θ (Pn.eθ.symm k)) = θ ⬝ᵥ θ := by
      simp only [dotProduct]
      exact Equiv.sum_comp Pn.eθ.symm (fun k => θ k * θ k)
    rw [this]; rfl
  rw [Pn.hScpin, eucl_embV]
  rwa [hq] at h1

open Sat10Rel Sat6RelGraph in
/-- **the field `PairGeo.hang`** (tex 4861) at a pair of labels with one retained row whose source
is in `SrcBd`; hypotheses: fields of `PairGeo` at this row (`ha, hs, hPD, hDP, hxs, hptc, hPd, hXn,
hXi`), with `x = pr p` the centre -/
theorem hang_of_srcBd {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s : ℕ}
    (Pl : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) {a : ℕ × Pl.𝒜}
    (ha : Pl.cmp a.2 ∈ G.completeC)
    (hs : Module.finrank ℝ (relQnat G Pl hd a) = Module.finrank ℝ G.V.K - s)
    {Pd : Submodule ℝ (En K.d)} (hPD : Pd ≤ colSp (coneMatK G Pl hd a))
    (hDP : colSp (coneMatK G Pl hd a) ≤ Pd ⊔ Kc G hd)
    (eV : Fin K.d ≃ Fin (G.V.N - 2 + G.V.r + 2)) {p : G.Mt} (hp : G.pr p ∈ G.good)
    (hptc : G.comp p = Pl.cmp a.2) {xs : Fin G.V.dV → ℝ} (hxs : G.V.Ωf (labRow G Pl a) xs ≠ 0)
    (hPd : Pd = ((colSpan (hatFrame G.relCocycle (G.pr p) (P (G.pr p)))).map (frV G p) ⊔
      Submodule.span ℝ {xs, labRow G Pl a}).map
        ((toE K.d).toLinearMap ∘ₗ (rowCastL G hd).toLinearMap))
    {CX CS Cl : ℝ} (hCX : 0 ≤ CX) (hCl : 0 ≤ Cl)
    (hXn : ∀ v, ‖mChart G hd eV p xs v‖ ≤ CX * eucl v)
    (hXi : ∀ v, eucl ((mChart G hd eV p xs).symm v) ≤ CX * ‖v‖)
    {Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ}
    {Kc' : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ} {J : ℕ} {ω : unitAreaLocus A}
    (hω : ω ∈ SrcBd G P Hc Kc' CS Cl J) (hpω : G.pr p = SL2.aSL (-(J : ℝ)) • ω) :
    ∀ v ∈ colSp (coneMatK G Pl hd a), ∀ q ∈ relQ G Pl hd s a,
      ‖q‖ ≤ CX * ((1 + Cl) * CX) * ‖q + v‖ := by
  have hy2 : (G.dev p).2 = labRow G Pl a :=
    G.comp_fiber _ _ (hptc.trans
      (Pl.comp_plaqueEv (y := (a.2, 0)) (show Pl.cmp a.2 ∈ G.completeC from ha)).symm)
  exact hang_of_lift Pl hd hs hPD hDP eV hp hy2 hxs hPd hCX hCl hXn hXi (by rw [hpω]; exact hω.2.2)

/-! ## Rank one -/

/-- in rank one the radical of `Ω` is cut out by one unit pair of rows -/
lemma mem_K_of_pair (V : VModel) (hN : V.N = 2) {x y k : Fin V.dV → ℝ} (hxy : V.Ωf x y = 1)
    (hx : V.Ωf k x = 0) (hy : V.Ωf k y = 0) : k ∈ V.K := by
  have hyx : V.Ωf y x = -1 := by
    have h := V.Ωf_self (x + y)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, V.Ωf_self, V.Ωf_self,
      hxy] at h
    linarith
  have hli : LinearIndependent ℝ ![V.absP x, V.absP y] := by
    refine LinearIndependent.pair_iff.2 fun a b h => ?_
    have h1 : ∀ w, V.Ωf (a • x + b • y) w = 0 := fun w => by
      rw [VModel.Ωf_apply, map_add, map_smul, map_smul, h, zero_dotProduct]
    have h2 := h1 y
    have h3 := h1 x
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, V.Ωf_self, hxy] at h2
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, V.Ωf_self, hyx] at h3
    simp only [smul_eq_mul] at h2 h3
    constructor <;> linarith
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp [hN])
  refine (V.mem_K_iff k).2 fun w => ?_
  have hw : V.absP w ∈ Submodule.span ℝ (range ![V.absP x, V.absP y]) := by
    rw [htop]; exact Submodule.mem_top
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
    singleton_union] at hw
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hw
  have h1 : V.Ωf k w = V.Ωf k (a • x + b • y) := by
    rw [VModel.Ωf_apply, VModel.Ωf_apply, map_add, map_smul, map_smul, hab]
  rw [h1, map_add, map_smul, map_smul, hx, hy, smul_zero, smul_zero, add_zero]

/-- **the slope bound in rank one** (tex 4861, 4880–4881: `V = D ⊕ Q`; clause 4 of
`Sat7Rel.RowGeo`): it follows from the bounds of the two rows `x, y ∈ D`, `Ω(x, y) = 1` -/
theorem hang_rankOne {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s : ℕ}
    (Pl : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) (hN : G.V.N = 2)
    {a : ℕ × Pl.𝒜} (hs : Module.finrank ℝ (relQnat G Pl hd a) = Module.finrank ℝ G.V.K - s)
    {x : En K.d} (hx : x ∈ colSp (coneMatK G Pl hd a))
    (hy : WithLp.toLp 2 (rowCast G hd (labRow G Pl a)) ∈ colSp (coneMatK G Pl hd a))
    (hxy : WithLp.ofLp x ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G Pl a) = 1)
    {Cx CY Com : ℝ} (hCx : 0 ≤ Cx) (hxn : ‖x‖ ≤ Cx)
    (hyn : ‖WithLp.toLp 2 (rowCast G hd (labRow G Pl a))‖ ≤ CY)
    (hom : ∀ u v : En K.d, |WithLp.ofLp u ⬝ᵥ omK G hd *ᵥ WithLp.ofLp v| ≤ Com * ‖u‖ * ‖v‖)
    (hCom : 0 ≤ Com) :
    ∀ v ∈ colSp (coneMatK G Pl hd a), ∀ q ∈ relQ G Pl hd s a,
      ‖q‖ ≤ (1 + 2 * Com * Cx * CY) * ‖q + v‖ := by
  intro v hv q hq
  set y : En K.d := WithLp.toLp 2 (rowCast G hd (labRow G Pl a)) with hyd
  have hCY : 0 ≤ CY := (norm_nonneg _).trans hyn
  -- the form on the coordinates
  let e : (Fin G.V.dV → ℝ) ≃ₗ[ℝ] En K.d := (rowCastL G hd).trans (toE K.d)
  have he : ∀ u w : Fin G.V.dV → ℝ,
      WithLp.ofLp (e u) ⬝ᵥ omK G hd *ᵥ WithLp.ofLp (e w) = G.V.Ωf u w := fun u w =>
    omK_apply G hd u w
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨v', rfl⟩ := e.surjective v
  obtain ⟨q', rfl⟩ := e.surjective q
  have hye : y = e (labRow G Pl a) := rfl
  set y' := labRow G Pl a
  have hxy' : G.V.Ωf x' y' = 1 := by rw [← he]; exact hxy
  have hyx' : G.V.Ωf y' x' = -1 := by
    have h := G.V.Ωf_self (x' + y')
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, G.V.Ωf_self, G.V.Ωf_self,
      hxy'] at h
    linarith
  set k' := v' - G.V.Ωf v' y' • x' + G.V.Ωf v' x' • y' with hk'
  have hkK : k' ∈ G.V.K := by
    refine mem_K_of_pair G.V hN hxy' ?_ ?_
    · rw [hk', map_add, map_sub, map_smul, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, G.V.Ωf_self, hyx']
      simp only [smul_eq_mul]; ring
    · rw [hk', map_add, map_sub, map_smul, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, G.V.Ωf_self, hxy']
      simp only [smul_eq_mul]; ring
  have hkc : e k' ∈ Kc G hd := ⟨_, ⟨k', hkK, rfl⟩, rfl⟩
  have hkD : e k' ∈ colSp (coneMatK G Pl hd a) := by
    rw [hk', map_add, map_sub, map_smul, map_smul]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hx))
      (Submodule.smul_mem _ _ hy)
  rw [relQ_of_eq G Pl hd hs] at hq
  have horth : ⟪e q', e k'⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hq.1 _ ⟨hkD, hkc⟩
  have h1 : ‖e q'‖ ≤ ‖e q' + e k'‖ := by
    have h := norm_add_sq_real (e q') (e k')
    rw [horth, mul_zero, add_zero] at h
    exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖e k'‖]) (norm_nonneg _) |>.2
  have hqK : q' ∈ G.V.K := by
    obtain ⟨_, ⟨k, hk, rfl⟩, hke⟩ := hq.2
    have : e k = e q' := hke
    rwa [← e.injective this]
  have hq0 : ∀ w, G.V.Ωf q' w = 0 := (G.V.mem_K_iff q').1 hqK
  set w := e q' + e v' with hw
  have hwy : |G.V.Ωf v' y'| ≤ Com * ‖w‖ * CY := by
    have h2 := hom w (e y')
    rw [hw, ← map_add, he, map_add, LinearMap.add_apply, hq0, zero_add, map_add, ← hw] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hyn (by positivity))
  have hwx : |G.V.Ωf v' x'| ≤ Com * ‖w‖ * Cx := by
    have h2 := hom w (e x')
    rw [hw, ← map_add, he, map_add, LinearMap.add_apply, hq0, zero_add, map_add, ← hw] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hxn (by positivity))
  have h3 : e q' + e k' = w - G.V.Ωf v' y' • e x' + G.V.Ωf v' x' • e y' := by
    rw [hk', map_add, map_sub, map_smul, map_smul, hw]; abel
  refine h1.trans ?_
  rw [h3]
  have h4 : ‖G.V.Ωf v' y' • e x'‖ ≤ Com * ‖w‖ * CY * Cx := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hwy hxn (norm_nonneg _) (by positivity)
  have h5 : ‖G.V.Ωf v' x' • e y'‖ ≤ Com * ‖w‖ * Cx * CY := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hwx hyn (norm_nonneg _) (by positivity)
  calc _ ≤ ‖w‖ + ‖G.V.Ωf v' y' • e x'‖ + ‖G.V.Ωf v' x' • e y'‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ (1 + 2 * Com * Cx * CY) * ‖w‖ := by nlinarith

end Sat11Com
end RationalBilliards
