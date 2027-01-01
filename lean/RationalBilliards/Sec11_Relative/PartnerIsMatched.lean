/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.RetainedRowsRankOne
import RationalBilliards.Sec11_Relative.TerminalPointsFlat

/-!
# The corrected partner is the matched point

Paper, tex 4785–4815. "Project `x` to `D'` along `C_j ⊕ Q` and divide by the pairing with `y'`."
The matched point of a retained row is constructed from the definitions of the objects:

* `splitV`: the splitting `S^{[j]}` with image `C_j` at a marked earlier point, in `V` (no
  coordinates, no visit record); `range_Sc_eq`: it is the splitting of the record of Lemma 11.5;
* `IsMatch`: the correction `w ∈ C_j ⊕ Q` with `x + w ∈ D'`.
* `MatchEq`: **the equation of the corrected partner**, the tie of the map `Φp` of the patch to
  the paper: where the projection is well defined, the point is `(x + w) / Ω(x + w, y')` on the
  partner's plaque;
* `PatchBox`: the source and the partner's plaque lie in one conical period box of radius `r`;
* `termRow_of_match`, `termRow0_of_match`: with these, and the terminal points of the source and of
  the corrected partner in the graph over one label, the row satisfies `TermRow` (`TermRow0`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat11Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open MixRel22 (lwP)
open Sat7Rel Sat10Rel

section Abstract

/-- **The correction exists, is unique and small** (tex 4786–4795), for the parts `Sp`, `Γ` of a
vector along `C_j` and `Q`: `v - Sp v - Γ v ∈ D`, both parts vanish on `D`, `W = C_j ⊕ Q` -/
theorem match_unique {d : ℕ} {D W : Submodule ℝ (En d)} {Sp Γ : En d →ₗ[ℝ] En d}
    {H : En d →L[ℝ] En d} {CSp CΓ β : ℝ} (hCSp : 0 ≤ CSp) (hCΓ : 0 ≤ CΓ) (hβ : 0 ≤ β)
    (hDm : ∀ v, v - Sp v - Γ v ∈ D) (hS0 : ∀ v ∈ D, Sp v = 0) (hΓ0 : ∀ v ∈ D, Γ v = 0)
    (hW : ∀ v, Sp v + Γ v ∈ W) (hW' : ∀ w ∈ W, w = Sp w + Γ w)
    (hSn : ∀ v, ‖Sp v‖ ≤ CSp * ‖v‖) (hΓn : ∀ v, ‖Γ v‖ ≤ CΓ * ‖v‖)
    (hH : ∀ v ∈ D, ‖H v‖ ≤ β * ‖v‖) (hs : (1 + CSp + CΓ) * β ≤ 1 / 2) {x : En d} (hx : x ∈ D) :
    ∃ w ∈ W, (∃ u ∈ D, x + w = u + H u) ∧ ‖w‖ ≤ 2 * (1 + (1 + CSp + CΓ)) * β * ‖x‖ ∧
      ∀ w' ∈ W, (∃ u ∈ D, x + w' = u + H u) → w' = w := by
  set PD : En d →L[ℝ] En d := LinearMap.toContinuousLinearMap (LinearMap.id - Sp - Γ) with hPD
  have hPDa : ∀ v, PD v = v - Sp v - Γ v := fun v => rfl
  have hPDn : ‖PD‖ ≤ 1 + CSp + CΓ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hPDa]
    calc ‖v - Sp v - Γ v‖ ≤ ‖v‖ + ‖Sp v‖ + ‖Γ v‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖v‖ + CSp * ‖v‖ + CΓ * ‖v‖ := add_le_add (add_le_add le_rfl (hSn v)) (hΓn v)
      _ = (1 + CSp + CΓ) * ‖v‖ := by ring
  have hP1 : ∀ v ∈ D, PD v = v := fun v hv => by
    rw [hPDa, hS0 v hv, hΓ0 v hv, sub_zero, sub_zero]
  have hPW0 : ∀ w ∈ W, PD w = 0 := fun w hw => by
    rw [hPDa, sub_sub, ← hW' w hw, sub_self]
  obtain ⟨w, hw, hu, hn, -⟩ := Sat9Rel.exists_match (D := D) (W := W) (PD := PD) (H := H) (Γ := 0)
    (fun v => by rw [hPDa]; exact hDm v) hP1 (fun v hv => by
      rw [hPDa, sub_sub, sub_eq_zero] at hv
      rw [hv]; exact hW v) hPDn hβ hH hs (fun _ _ => rfl) (CΓ := 0) (by simp) hx
  refine ⟨w, hw, hu, hn, fun w' hw' ⟨u', hu', he'⟩ => ?_⟩
  obtain ⟨u, huD, he⟩ := hu
  have h1 : w' - w = (u' - u) + H (u' - u) := by
    rw [map_sub]
    have : w' - w = (x + w') - (x + w) := by abel
    rw [this, he, he']; abel
  have h2 : PD (w' - w) = 0 := hPW0 _ (W.sub_mem hw' hw)
  have hd : u' - u ∈ D := D.sub_mem hu' huD
  have h3 : u' - u = -PD (H (u' - u)) := by
    rw [h1, map_add, hP1 _ hd] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have h4 : ‖u' - u‖ ≤ 1 / 2 * ‖u' - u‖ := by
    calc ‖u' - u‖ = ‖PD (H (u' - u))‖ := by conv_lhs => rw [h3, norm_neg]
      _ ≤ (1 + CSp + CΓ) * (β * ‖u' - u‖) := (PD.le_of_opNorm_le hPDn _).trans
          (mul_le_mul_of_nonneg_left (hH _ hd) (by positivity))
      _ = (1 + CSp + CΓ) * β * ‖u' - u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have h5 : u' - u = 0 := norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
  rw [h5, map_zero, add_zero] at h1
  exact sub_eq_zero.1 h1

end Abstract

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-! ## 1. The objects -/

/-- **The splitting `S^{[j]}` of the paper at a marked earlier point `p`**, as a map to `V`, with image
`C_j` (tex 4745–4749, 1984–1993, 4532): with `Y = a_j pr(p)` the terminal point, the class with
orthonormal coordinates `θ` goes to `M(a_{-j}, Y) σ_*(b)`, read in the marked harmonic frame of `𝓑`
at `p`; `Hc, Kc` the terminal correction of `σ_*` -/
noncomputable def splitV (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (j : ℕ) (p : G.Mt) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  frV G p ∘ₗ (G.relCocycle.M (SL2.aSL (-(j : ℝ))) (SL2.aSL (j : ℝ) • G.pr p)).mulVecLin ∘ₗ
    Sat9Rel.termL G PS (Hc (SL2.aSL (j : ℝ) • G.pr p)) (Kc (SL2.aSL (j : ℝ) • G.pr p))
      (SL2.aSL (j : ℝ) • G.pr p) ∘ₗ
    ((GY G PS j (SL2.aSL (j : ℝ) • G.pr p))ᵀ * GY G PS j (SL2.aSL (j : ℝ) • G.pr p)).mulVecLin ∘ₗ
    (onz ((GY G PS j (SL2.aSL (j : ℝ) • G.pr p))ᵀ *
      GY G PS j (SL2.aSL (j : ℝ) • G.pr p))).mulVecLin

/-- the marked point of a plaque datum (label and section coordinate) -/
noncomputable def ptOf {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} (P : PlaqueAtlas G Wf p₁)
    (ζ : (ℕ × P.𝒜) × (Fin p₁ → ℝ)) : G.Mt := P.plaqueEv (PlaqueAtlasT.untime P ζ)

section Defs

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ}
  (P : PlaqueAtlas G Wf p₁)

/-- **The correction of a source row** (tex 4786–4788): `w = v_C + v_Q`, `v_C ∈ C_j`, `v_Q ∈ Q`, with
`x + w ∈ D'`; `p` the marked source, `a` its plaque label, `a'` the partner's label, `D'` the graph
of `H` over `D` -/
def IsMatch {K : DiscreteConstants} (hd : K.d = G.V.dV) (s : ℕ) {n : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (j : ℕ) (p : G.Mt) (a a' : ℕ × P.𝒜)
    (w : En K.d) : Prop :=
  w ∈ (LinearMap.range (splitV G PS Hc Kc j p)).map (cst G hd).toLinearMap ⊔ relQ G P hd s a ∧
  ∃ u ∈ colSp (coneMatK G P hd a), cst G hd (G.dev p).1 + w =
    u + Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') u

/-- **The equation of the corrected partner** (D; tex 4786–4788: "project `x` to `D'` along
`C_j ⊕ Q` and divide by the pairing with `y'`"): `ζ` the plaque datum of the earlier source, `a'` the
drawn label, `ζ'` the plaque datum of the corrected partner.  Where the projection is defined (there
is exactly one correction `w`) and the pairing is positive, `ζ'` is a datum of the same time, on the
partner's component, with first row `(x + w) / Ω(x + w, y')`.  The label of `ζ'` is not asserted to be
`a'` (a plaque is cut into cubes, and the corrected point may lie in the next one).  Elsewhere
nothing is said -/
def MatchEq (s : ℕ) {n : ℕ} (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (j : ℕ)
    (ζ : (ℕ × P.𝒜) × (Fin p₁ → ℝ)) (a' : ℕ × P.𝒜) (ζ' : (ℕ × P.𝒜) × (Fin p₁ → ℝ)) : Prop :=
  ∀ (K : DiscreteConstants) (hd : K.d = G.V.dV) (w : En K.d),
    IsMatch P hd s PS Hc Kc j (ptOf P ζ) ζ.1 a' w →
    (∀ w', IsMatch P hd s PS Hc Kc j (ptOf P ζ) ζ.1 a' w' → w' = w) →
    0 < G.V.Ωf ((G.dev (ptOf P ζ)).1 + (cst G hd).symm w) (labRow G P a') →
    ζ'.1.1 = j ∧ G.comp (ptOf P ζ') = P.cmp a'.2 ∧
      (G.dev (ptOf P ζ')).1 =
        (G.V.Ωf ((G.dev (ptOf P ζ)).1 + (cst G hd).symm w) (labRow G P a'))⁻¹ •
          ((G.dev (ptOf P ζ)).1 + (cst G hd).symm w)

/-- **The source and the partner's plaque lie in one box** (G; tex 4783–4785, 2187–2188): there is a
conical period box of radius `r` at the marked source `p`; over the partner's row `y'` it lies in the
component of the partner's plaque; `y'` is in the box, with `|Ω(x, y') - 1| ‖y‖ < r` (the patches are
small compared with `r`) -/
def PatchBox (r : ℝ) (p : G.Mt) (a' : ℕ × P.𝒜) : Prop :=
  (∃ σ : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → G.Mt, ConeBox G p r σ ∧
    ∀ v ∈ ball (G.dev p).1 r, G.comp (σ (v, labRow G P a')) = P.cmp a'.2) ∧
  |G.V.Ωf (G.dev p).1 (labRow G P a') - 1| * ‖(G.dev p).2‖ < r ∧
  labRow G P a' ∈ ball (G.dev p).2 r

end Defs

/-- in the box, the point over `(x + w, y')` is the corrected partner -/
theorem box_eq {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {p₁ : ℕ} (P : PlaqueAtlas G Wf p₁) {r : ℝ} {p : G.Mt} {a' : ℕ × P.𝒜}
    {σ : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → G.Mt} (hσ : ConeBox G p r σ)
    (hσc : ∀ v ∈ ball (G.dev p).1 r, G.comp (σ (v, labRow G P a')) = P.cmp a'.2)
    (hy : labRow G P a' ∈ ball (G.dev p).2 r) {v : Fin G.V.dV → ℝ} (hv : v ∈ ball (G.dev p).1 r)
    {q : G.Mt} (hqc : G.comp q ∈ G.completeC) (hqa : G.comp q = P.cmp a'.2)
    (hqx : (G.dev q).1 = (G.V.Ωf v (labRow G P a'))⁻¹ • v) : σ (v, labRow G P a') = q :=
  G.eq_of_dev_fst_eq hqc ((hσc v hv).trans hqa.symm)
    ((congrArg Prod.fst (hσ.dev (v, labRow G P a') ⟨hv, hy⟩)).trans hqx.symm)

/-! ## 2. The splitting of the visit record -/

/-- **the image of the splitting of the record of Lemma 11.5, in the chart of the center, is `C_j`** -/
theorem range_Sc_eq {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Λ Dl η' : ℝ} {L mm i : ℕ} {K : DiscreteConstants} (hd : K.d = G.V.dV)
    {E : Exc115InS RW BL Λ Dl η' L mm K.d i} {n : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {Mt : ℝ} (Pn : PinS E PS Mt)
    {z : E.C.B.Z} {p : G.Mt} (hpz : G.pr p = E.pz z) (hp : G.pr p ∈ G.good) {xs : Fin G.V.dV → ℝ}
    (hxs : G.V.Ωf (G.dev p).2 xs ≠ 0) {j : ℕ} (hJ : E.Jv = j) :
    LinearMap.range ((mChart G hd E.eV p xs).toLinearMap ∘ₗ (E.C.Sc z).mulVecLin) =
      (LinearMap.range (splitV G PS Pn.Hc Pn.Kc j p)).map (cst G hd).toLinearMap := by
  have key : ∀ θ : Fin E.C.qS → ℝ, mChart G hd E.eV p xs (E.C.Sc z *ᵥ θ) =
      cst G hd (splitV G PS Pn.Hc Pn.Kc j p fun k => θ (Pn.eθ.symm k)) := by
    intro θ
    rw [Pn.hScpin z θ, embV_eq_aug, mChart_aug hd E.eV hp hxs, ← hpz, hJ]
    simp only [Pi.zero_apply, zero_smul, add_zero]
    rfl
  ext v
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, (key θ).symm⟩
  · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
    refine ⟨fun k => θ (Pn.eθ k), (key _).trans ?_⟩
    simp only [Equiv.apply_symm_apply]
    rfl

/-! ## 3. Rank at least two -/

/-- `P₊ + K ⊆ D + Q` at a label with `dim Q = dim K - s` -/
theorem Kc_le_sup {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {p₁ : ℕ} (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) {s : ℕ}
    {a : ℕ × P.𝒜} (hs : Module.finrank ℝ (relQnat G P hd a) = Module.finrank ℝ G.V.K - s) :
    Kc G hd ≤ colSp (coneMatK G P hd a) ⊔ relQ G P hd s a := by
  rw [relQ_of_eq G P hd hs]
  have h1 := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (K₁ := colSp (coneMatK G P hd a) ⊓ Kc G hd) (K₂ := Kc G hd) inf_le_right
  conv_lhs => rw [← h1]
  exact sup_le_sup inf_le_left le_rfl

set_option maxHeartbeats 800000 in
/-- **The row has its matched point** (tex 4785–4815), see the module docstring -/
theorem termRow_of_match {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s p : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} {hr : 1 ≤ G.V.r}
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c : ℝ}
    {j : ℕ} {l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)}
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi} {HL : L114 RW Λn}
    {P57 : Plane57 G PS}
    {Ret : Set (Fin (p + 1) → ℝ)}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    {ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z}
    {Cπ Cb Cx CG CY CS CX Hl : ℝ} {M : ℕ}
    (Q : PairGeo s P hd Rf c j l EX HL P57 Ret b dsp ctr Cπ Cb Cx CG CY CS CX Hl M)
    {t : Fin (p + 1) → ℝ} (ht : t ∈ Ret) {Mt : ℝ} (Pn : PinS EX.toA.toInS PS Mt)
    (hinj : Function.Injective EX.toA.toInS.pz) (hzg : ∀ z, EX.toA.toInS.pz z ∈ G.good)
    (hF : Sat9Rel.FlagAt G PS EX.toA.toInS.Jv (EX.toA.toInS.pz (ctr t)))
    (hJ : EX.toA.toInS.Jv = j) (hCπ : 0 ≤ Cπ) (hCS : 0 ≤ CS) (hCX : 0 ≤ CX) (hCG : 0 ≤ CG)
    (hc : 0 ≤ c) {r : ℝ}
    (hs : (1 + CX * (CS * CX) + Cπ * (1 + CX * (CS * CX))) * (CG * c * Real.exp (-(j : ℝ))) ≤ 1 / 2)
    (hwr : 2 * (1 + (1 + CX * (CS * CX) + Cπ * (1 + CX * (CS * CX)))) *
      (CG * c * Real.exp (-(j : ℝ))) * max Cx 0 < r)
    (hbox : PatchBox P r (Q.pt t) l.2) {ζ ζ' : (ℕ × P.𝒜) × (Fin p₁ → ℝ)} (hζ : ptOf P ζ = Q.pt t)
    (hζa : ζ.1 = l.1.2) (hEq : MatchEq P s PS Pn.Hc Pn.Kc j ζ l.2 ζ')
    (hζ'c : P.cmp ζ'.1.2 ∈ G.completeC)
    {Γg : Set (ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A)}
    {η : ProbabilityMeasure (unitAreaLocus A)} (hηs : (η, SL2.aSL (j : ℝ) • G.pr (Q.pt t)) ∈ Γg)
    (hηp : (η, PlaqueAtlasT.toZero P ζ'.1.1 ζ') ∈ Γg) : TermRow Q r Γg η t := by
  set QX := Q.toPairGeoX hinj hzg with hQX
  obtain ⟨Pr, hPrD, hPrQ, hPrm, hPrn⟩ := Sat9Rel.exists_slopeProj hCπ Q.hang
  have hy2 : (G.dev (Q.pt t)).2 = labRow G P l.1.2 :=
    G.comp_fiber _ _ ((Q.hptc t ht).trans
      (P.comp_plaqueEv (y := (l.1.2.2, 0)) (show P.cmp l.1.2.2 ∈ G.completeC from Q.ha)).symm)
  have hgd : G.pr (Q.pt t) ∈ G.good := by rw [Q.hpt t ht]; exact hzg _
  have hxs : G.V.Ωf (G.dev (Q.pt t)).2 Q.xs ≠ 0 := by rw [hy2]; exact Q.hxs
  set Xc := mChart G hd EX.toA.toInS.eV (Q.pt t) Q.xs with hXc
  have hXK : (Kspace (G.V.N - 2) G.V.r).map
      (Xc.toLinearMap ∘ₗ Sat6RelGraph.augL EX.toA.toInS.eV) = Kc G hd := QX.hXK t ht
  obtain ⟨z, hzc⟩ : ∃ z : EX.toA.toInS.C.B.Z, z = ctr t := ⟨_, rfl⟩
  have hF : Sat9Rel.FlagAt G PS EX.toA.toInS.Jv (EX.toA.toInS.pz z) := by subst hzc; exact hF
  have hptz : G.pr (Q.pt t) = EX.toA.toInS.pz z := by subst hzc; exact Q.hpt t ht
  have hScz : ∀ θ, eucl (EX.toA.toInS.C.Sc z *ᵥ θ) ≤ CS * eucl θ := by subst hzc; exact Q.hSc t ht
  have hXP : ∀ u ∈ colSpan (hatFrame G.relCocycle (EX.toA.toInS.pz z)
      (PS (EX.toA.toInS.pz z))), ∀ s, Xc (aug EX.toA.toInS.eV u s) ∈ Q.Pd := by
    subst hzc; exact QX.hXP t ht
  have hXP' : ∀ v ∈ Q.Pd, ∃ u ∈ colSpan (hatFrame G.relCocycle (EX.toA.toInS.pz z)
      (PS (EX.toA.toInS.pz z))), ∃ s, v = Xc (aug EX.toA.toInS.eV u s) := by
    subst hzc; exact QX.hXP' t ht
  set Sp := Sat9Rel.splitPart Pn z Xc with hSp
  set Γ := Sat9Rel.gammaR Pn z Xc Pr with hΓ
  have hKQ := Kc_le_sup P hd Q.hs
  have hDP : ∀ v ∈ colSp (coneMatK G P hd l.1.2), v ∈ Q.Pd ⊔ Kc G hd := fun v hv => Q.hDP hv
  have hPQ : Q.Pd ⊔ Kc G hd ≤ colSp (coneMatK G P hd l.1.2) ⊔ relQ G P hd s l.1.2 :=
    sup_le (Q.hPD.trans le_sup_left) hKQ
  have hS0 : ∀ v ∈ Q.Pd ⊔ Kc G hd, Sp v = 0 := fun v hv =>
    Sat9Rel.splitPart_zero Pn hF hXK hXP' hv
  have hΓ0 : ∀ v ∈ Q.Pd ⊔ Kc G hd, Γ v = Pr v := fun v hv =>
    Sat9Rel.gammaR_of_mem Pn hF hXK hXP' Pr hv
  have hSr : ∀ θ, Sp (Xc (EX.toA.toInS.C.Sc z *ᵥ θ)) =
      Xc (EX.toA.toInS.C.Sc z *ᵥ θ) := fun θ => by
    rw [hSp, Sat9Rel.splitPart_apply, LinearEquiv.symm_apply_apply, Sat9Rel.Sc_eq Pn z θ,
      Sat9Rel.unB_aug, Sat9Rel.thetaZ_left Pn hF, Sat9Rel.Sc_eq Pn z θ]
  have hΓr : ∀ θ, Γ (Xc (EX.toA.toInS.C.Sc z *ᵥ θ)) = 0 := fun θ =>
    Sat9Rel.gammaR_split Pn hF Pr θ
  have hrowV : cst G hd (G.dev (Q.pt t)).1 = Q.x₀ + ∑ k, t k • Q.w k := Q.hptx t ht
  set W := LinearMap.range (Xc.toLinearMap ∘ₗ (EX.toA.toInS.C.Sc z).mulVecLin) ⊔
    relQ G P hd s l.1.2 with hWdef
  have hWe : W = (LinearMap.range (splitV G PS Pn.Hc Pn.Kc j (Q.pt t))).map
      (cst G hd).toLinearMap ⊔ relQ G P hd s l.1.2 := by
    rw [hWdef, range_Sc_eq hd Pn hptz hgd hxs hJ]
  have hCSp : 0 ≤ CX * (CS * CX) := mul_nonneg hCX (mul_nonneg hCS hCX)
  have hCΓ : 0 ≤ Cπ * (1 + CX * (CS * CX)) := mul_nonneg hCπ (add_nonneg zero_le_one hCSp)
  have he0 := (Real.exp_pos (-(j : ℝ))).le
  have hβ : 0 ≤ CG * c * Real.exp (-(j : ℝ)) := mul_nonneg (mul_nonneg hCG hc) he0
  have hxD : cst G hd (G.dev (Q.pt t)).1 ∈ colSp (coneMatK G P hd l.1.2) := by
    rw [hrowV]; exact Q.hrow t ht
  obtain ⟨w, hwW, hwu, hwn, hwq⟩ := match_unique (D := colSp (coneMatK G P hd l.1.2)) (W := W)
    (Sp := Sp) (Γ := Γ.toLinearMap) (H := Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j l.1.2 l.2))
    hCSp hCΓ hβ
    (fun v => by
      have h1 := hPQ (Sat9Rel.sub_splitPart_mem Pn hF hXK hXP v)
      obtain ⟨d', hd', q, hq, he⟩ := Submodule.mem_sup.1 h1
      have h2 : Γ v = q := by
        change Pr (v - Sp v) = q
        rw [← he, map_add, hPrD _ hd', hPrQ _ hq, zero_add]
      change v - Sp v - Γ v ∈ _
      rw [h2, ← he, add_sub_cancel_right]
      exact hd')
    (fun v hv => hS0 v (hDP v hv)) (fun v hv => (hΓ0 v (hDP v hv)).trans (hPrD v hv))
    (fun v => Submodule.add_mem_sup ⟨_, rfl⟩ (hPrm _))
    (fun w hw => by
      obtain ⟨v, ⟨θ, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.1 hw
      have hqP := Submodule.mem_sup_right (S := Q.Pd) (relQ_le G P hd s l.1.2 hq)
      change Xc (EX.toA.toInS.C.Sc z *ᵥ θ) + q =
        Sp (Xc (EX.toA.toInS.C.Sc z *ᵥ θ) + q) + Γ (Xc (EX.toA.toInS.C.Sc z *ᵥ θ) + q)
      rw [map_add, map_add, hSr, hΓr, hS0 q hqP, hΓ0 q hqP, hPrQ q hq, add_zero, zero_add])
    (fun v => by
      rw [hSp, Sat9Rel.splitPart_apply, mul_assoc, mul_assoc]
      exact (Q.hXn t ht _).trans (mul_le_mul_of_nonneg_left ((hScz _).trans
        (mul_le_mul_of_nonneg_left ((Sat9Rel.thetaZ_le Pn hF _).trans
          ((Sat9Rel.eucl_unB_le _ _).trans (Q.hXi t ht v))) hCS)) hCX))
    (fun v => Γ.le_of_opNorm_le (Sat9Rel.gammaR_le Pn hF hCX hCS (Q.hXn t ht) (Q.hXi t ht)
      hScz hPrn) v)
    (fun v hv => by
      change ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j l.1.2 l.2) v‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg he0]
      calc _ ≤ Real.exp (-(j : ℝ)) * (CG * c * ‖v‖) := mul_le_mul_of_nonneg_left (Q.hHc v hv) he0
        _ = _ := by ring) hs hxD
  obtain ⟨⟨σ, hσ, hσc⟩, hq1, hyb⟩ := hbox
  have hwb : (G.dev (Q.pt t)).1 + (cst G hd).symm w ∈ ball (G.dev (Q.pt t)).1 r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    calc ‖(cst G hd).symm w‖ ≤ ‖cst G hd ((cst G hd).symm w)‖ := norm_le_cst hd _
      _ = ‖w‖ := by rw [LinearEquiv.apply_symm_apply]
      _ ≤ _ := hwn
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (by rw [hrowV]; exact (Q.hxn t ht).trans (le_max_left _ _)) (by positivity)
      _ < r := hwr
  have hM : ∀ w', IsMatch P hd s PS Pn.Hc Pn.Kc j (ptOf P ζ) ζ.1 l.2 w' ↔
      w' ∈ W ∧ ∃ u ∈ colSp (coneMatK G P hd l.1.2), cst G hd (G.dev (Q.pt t)).1 + w' =
        u + Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j l.1.2 l.2) u := fun w' => by
    rw [IsMatch, hζ, hζa, hWe]
  obtain ⟨hj', hc', hx'⟩ := hEq K hd w ((hM w).2 ⟨hwW, hwu⟩)
    (fun w' hw' => hwq w' ((hM w').1 hw').1 ((hM w').1 hw').2)
    (by rw [hζ]; exact hσ.pos ((G.dev (Q.pt t)).1 + (cst G hd).symm w, labRow G P l.2) ⟨hwb, hyb⟩)
  rw [hζ] at hx'
  have hcc : G.comp (ptOf P ζ') ∈ G.completeC := by
    rw [ptOf, P.comp_plaqueEv (y := PlaqueAtlasT.untime P ζ') hζ'c]; exact hζ'c
  have hσe := box_eq P hσ hσc hyb hwb hcc hc' hx'
  refine ⟨hηs, σ, w, hσ, ?_, ?_, hq1, hwb, hyb, ?_⟩
  · subst hzc; exact hwW
  · obtain ⟨u, hu, he⟩ := hwu
    exact ⟨u, hu, by rw [← hrowV]; exact he⟩
  · rw [hσe, ← hj']; exact hηp

/-! ## 4. Rank one -/

set_option maxHeartbeats 800000 in
/-- **The row has its matched point in rank one** (tex 4953–4957): `C_j = 0`, the correction is in
`Q` -/
theorem termRow0_of_match (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s : ℕ} (P : PlaqueAtlas I.G Wf p)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (hN : I.G.V.N = 2) (hp : p = 1 + s)
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cπ Cb Cx CG CY : ℝ} {pc : ℕ}
    {b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a)}
    {j : ℕ} {a a' : ℕ × P.𝒜} {x₀ : En K.d} {w : Fin (pc + 1) → En K.d}
    {dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ I.G.V.K - s) → ℝ)}
    {t : Fin (pc + 1) → ℝ} (hR : RowGeo I P hd Rf c Cπ Cb Cx CG CY b j a a' x₀ w dsp t)
    {nP : ℕ} (hnP : nP = (I.G.V.N - 2) / 2)
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin nP) (Fin nP) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin I.G.V.r) (Fin nP) ℝ)
    (hCπ : 0 ≤ Cπ) (hCG : 0 ≤ CG) (hc : 0 ≤ c) {r : ℝ}
    (hs : (1 + 0 + Cπ) * (CG * c * Real.exp (-(j : ℝ))) ≤ 1 / 2)
    (hwr : 2 * (1 + (1 + 0 + Cπ)) * (CG * c * Real.exp (-(j : ℝ))) * max Cx 0 < r)
    {ζ ζ' : (ℕ × P.𝒜) × (Fin p → ℝ)} (hζc : I.G.comp (ptOf P ζ) = P.cmp a.2)
    (hζx : cst I.G hd (I.G.dev (ptOf P ζ)).1 = x₀ + ∑ k, t k • w k)
    (hbox : PatchBox P r (ptOf P ζ) a')
    (hζa : ζ.1 = a) (hEq : MatchEq P s PS Hc Kc j ζ a' ζ')
    (hζ'c : P.cmp ζ'.1.2 ∈ I.G.completeC)
    {Γg : Set (ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A)}
    {η : ProbabilityMeasure (unitAreaLocus A)} (hηs : (η, SL2.aSL (j : ℝ) • I.G.pr (ptOf P ζ)) ∈ Γg)
    (hηp : (η, PlaqueAtlasT.toZero P ζ'.1.1 ζ') ∈ Γg) :
    TermRow0 I.G P hd s j a a' (x₀ + ∑ k, t k • w k) r Γg η := by
  obtain ⟨ha, hsd, htr, hang, hbas, hrk, hyn0, hyD, hyD', hyn, hH, ht, hx, hxn, hx1, hpos,
    htime, hz⟩ := hR
  set q := ptOf P ζ with hq
  have hco := Sat6RelRankOne.isCompl_rankOne I P hd hN hp ha hsd
  have hPr : ∀ v, ‖Sat6RelRankOne.projQ hco v‖ ≤ Cπ * ‖v‖ := by
    intro v
    have h1 := hang _ (Sat6RelRankOne.sub_projQ_mem hco v) _ (Sat6RelRankOne.projQ_mem hco v)
    rwa [add_sub_cancel] at h1
  have hnP0 : nP = 0 := by omega
  have hW : (LinearMap.range (splitV I.G PS Hc Kc j q)).map (cst I.G hd).toLinearMap ⊔
      relQ I.G P hd s a = relQ I.G P hd s a := by
    have h0 : splitV I.G PS Hc Kc j q = 0 := by
      subst hnP0
      refine LinearMap.ext fun θ => ?_
      rw [Subsingleton.elim θ 0, map_zero, map_zero]
    rw [h0, LinearMap.range_zero, Submodule.map_bot, bot_sup_eq]
  have he0 := (Real.exp_pos (-(j : ℝ))).le
  have hβ : 0 ≤ CG * c * Real.exp (-(j : ℝ)) := mul_nonneg (mul_nonneg hCG hc) he0
  obtain ⟨w', hwW, hwu, hwn, hwq⟩ := match_unique (D := colSp (coneMatK I.G P hd a))
    (W := relQ I.G P hd s a) (Sp := 0) (Γ := (Sat6RelRankOne.projQ hco).toLinearMap)
    (H := Real.exp (-(j : ℝ)) • mCLM (relHm I.G P hd j a a')) le_rfl hCπ hβ
    (fun v => by
      rw [LinearMap.zero_apply, sub_zero]; exact Sat6RelRankOne.sub_projQ_mem hco v)
    (fun _ _ => rfl) (fun v hv => Sat6RelRankOne.projQ_of_mem_D hco hv)
    (fun v => by rw [LinearMap.zero_apply, zero_add]; exact Sat6RelRankOne.projQ_mem hco v)
    (fun w hw => by
      rw [LinearMap.zero_apply, zero_add]; exact (Sat6RelRankOne.projQ_of_mem_Q hco hw).symm)
    (fun v => by simp) hPr
    (fun v hv => by
      change ‖Real.exp (-(j : ℝ)) • mCLM (relHm I.G P hd j a a') v‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg he0]
      calc _ ≤ Real.exp (-(j : ℝ)) * (CG * c * ‖v‖) := mul_le_mul_of_nonneg_left (hH v hv) he0
        _ = _ := by ring) hs (x := cst I.G hd (I.G.dev q).1) (by rw [hζx]; exact hx)
  obtain ⟨⟨σ, hσ, hσc⟩, hq1, hyb⟩ := hbox
  have hwb : (I.G.dev q).1 + (cst I.G hd).symm w' ∈ ball (I.G.dev q).1 r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    calc ‖(cst I.G hd).symm w'‖ ≤ ‖cst I.G hd ((cst I.G hd).symm w')‖ := norm_le_cst hd _
      _ = ‖w'‖ := by rw [LinearEquiv.apply_symm_apply]
      _ ≤ _ := hwn
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (by rw [hζx]; exact hxn.trans (le_max_left _ _)) (by positivity)
      _ < r := hwr
  have hM : ∀ w₁, IsMatch P hd s PS Hc Kc j q ζ.1 a' w₁ ↔
      w₁ ∈ relQ I.G P hd s a ∧ ∃ u ∈ colSp (coneMatK I.G P hd a), cst I.G hd (I.G.dev q).1 + w₁ =
        u + Real.exp (-(j : ℝ)) • mCLM (relHm I.G P hd j a a') u := fun w₁ => by
    rw [IsMatch, hζa, hW]
  obtain ⟨hj', hc', hx'⟩ := hEq K hd w' ((hM w').2 ⟨hwW, hwu⟩)
    (fun w₁ hw₁ => hwq w₁ ((hM w₁).1 hw₁).1 ((hM w₁).1 hw₁).2)
    (hσ.pos ((I.G.dev q).1 + (cst I.G hd).symm w', labRow I.G P a') ⟨hwb, hyb⟩)
  have hcc : I.G.comp (ptOf P ζ') ∈ I.G.completeC := by
    rw [ptOf, P.comp_plaqueEv (y := PlaqueAtlasT.untime P ζ') hζ'c]; exact hζ'c
  have hσe := box_eq P hσ hσc hyb hwb hcc hc' hx'
  refine ⟨q, hζc, hζx, hηs, σ, w', hσ, hwW, ?_, hq1, hwb, hyb, ?_⟩
  · obtain ⟨u, hu, he⟩ := hwu
    exact ⟨u, hu, by rw [← hζx]; exact he⟩
  · rw [hσe, ← hj']; exact hηp

end Sat11Rel
end RationalBilliards
