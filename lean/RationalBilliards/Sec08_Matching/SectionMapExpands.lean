/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscretePatches

/-!
# The section map of a discrete stage expands on its branches

The plaque is the section `Ω(·, y) = 1` of its plane `D` (`exists_point_of_plane`, tex 2838–2842).
From the operators of the correction equation at a pair of labels and a matrix `T`, Lemma 8.5 (tex
3224–3246) on the retained source domain `𝖣_{m,T}(a, a')` (`domQ`), with constants chosen in the
paper's order (`exists_lem85`).
-/

open MeasureTheory Set Filter Topology Matrix Metric ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open Sat10Inc Sat11Com ChartRestStage Sat12Rel Sat7DiscMsg DiscreteBuilder24
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 StratumSkel PatchCharts StageCodingV3 Sat9Box Sat14Disc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Ops

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p)

/-- the plane `D = span(x, y, …)` of a label: the span of the first rows of its plaque (tex 2838) -/
noncomputable def planeX (a : P.𝒜) : Submodule ℝ (Fin G.V.dV → ℝ) :=
  Submodule.span ℝ (range (rowX P a))

variable {P}

lemma rowX_affine {a : P.𝒜} (ha : P.cmp a ∈ G.completeC) (z : Fin p → ℝ) :
    rowX P a z = rowX P a 0 + G.secι (P.cmp a) (P.Lsec a z) := by
  have h : ∀ z, rowX P a z = G.secX (P.cmp a) + G.secι (P.cmp a) (P.w₀ a + P.Lsec a z) :=
    fun z => by
      show (G.dev (G.Φ (P.cmp a) (P.w₀ a + P.Lsec a z))).1 = _
      rw [(G.sec_spec ha).2.2.2]
  rw [h, h, map_zero, add_zero, map_add, add_assoc]

/-- **the plaque is the section `Ω(·, y) = 1` of its plane** (tex 2838–2842) -/
theorem exists_point_of_plane {a : P.𝒜} (ha : P.cmp a ∈ G.completeC) {v : Fin G.V.dV → ℝ}
    (hv : v ∈ planeX P a) (h1 : G.V.Ωf v (G.dev (P.plaqueEv (a, 0))).2 = 1) :
    ∃ z, rowX P a z = v := by
  set y := (G.dev (P.plaqueEv (a, 0))).2 with hy
  have ho : ∀ z, G.V.Ωf (rowX P a z) y = 1 := fun z => by
    rw [hy, snd_const ha 0 z]; exact G.dev_area _
  have hsp : ∀ v ∈ planeX P a, ∃ (t : ℝ) (z : Fin p → ℝ),
      v = t • rowX P a 0 + G.secι (P.cmp a) (P.Lsec a z) := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => ∃ (t : ℝ) (z : Fin p → ℝ),
      v = t • rowX P a 0 + G.secι (P.cmp a) (P.Lsec a z)) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨z, rfl⟩
      exact ⟨1, z, by rw [one_smul]; exact rowX_affine ha z⟩
    · exact ⟨0, 0, by simp⟩
    · rintro _ _ _ _ ⟨t, z, rfl⟩ ⟨t', z', rfl⟩
      exact ⟨t + t', z + z', by rw [map_add, map_add, add_smul]; abel⟩
    · rintro c _ _ ⟨t, z, rfl⟩
      exact ⟨c * t, c • z, by rw [map_smul, map_smul, smul_add, smul_smul]⟩
  obtain ⟨t, z, rfl⟩ := hsp v hv
  have h2 : G.V.Ωf (G.secι (P.cmp a) (P.Lsec a z)) y = 0 := by
    have := ho z
    rw [rowX_affine ha z, map_add, LinearMap.add_apply, ho 0] at this
    linarith
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, ho 0, h2, add_zero,
    smul_eq_mul, mul_one] at h1
  exact ⟨z, by rw [rowX_affine ha z, h1, one_smul]⟩

variable (P)

/-- **The operators of eq:v0 at a pair of labels `a, a'` and a matrix `T = ρ(γ)⁻¹`** (D; tex
3063–3075, 3084–3091; mixed: 4157–4166, 4192–4200): `N = 𝒩_a ⊕ Q` a complement of `D`,
`h = h₀ π_D`, `D'` the graph of `h₀`; `P_Y` a projection with kernel `T D` and image in `Y₂^⊥`,
fixing `Q`.  Stronger than the paper: nothing (the paper takes one such `P_Y`) -/
structure CorrOps (a a' : P.𝒜) (N Q : Submodule ℝ (Fin G.V.dV → ℝ)) (γ : G.Γ)
    (PY h : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)) : Prop where
  compl : IsCompl (planeX P a) N
  le : Q ≤ N
  hN : ∀ v, h v ∈ N
  h0 : ∀ v ∈ N, h v = 0
  graph : ∀ v ∈ planeX P a, v + h v ∈ planeX P a'
  proj : ∀ v, PY (PY v) = PY v
  ker : ∀ v, PY v = 0 ↔ G.ρ γ v ∈ planeX P a
  im : ∀ v, G.V.Ωf (PY v) (G.ρ γ⁻¹ (G.dev (P.plaqueEv (a, 0))).2) = 0
  fix : ∀ v ∈ Q, PY v = v

/-- **the two numbers of the correction** (tex 3121–3124: "`‖T R_T h₀‖ ≪ (c + c_r) d` and
`‖R_T h₀‖ = o(1)` by eq:yperp at the terminal source") -/
structure CorrBd (a : P.𝒜) (γ : G.Γ) (j : ℕ) (PY h : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ))
    (κ₀ σ : ℝ) : Prop where
  small : ∀ v, Real.exp j * ‖PY (G.ρ γ⁻¹ (h v))‖ ≤ κ₀ * ‖v‖
  yperp : ∀ u, G.V.Ωf u (G.ρ γ⁻¹ (G.dev (P.plaqueEv (a, 0))).2) = 0 →
    Real.exp (-(j : ℝ)) * ‖G.ρ γ u‖ ≤ σ * ‖u‖

variable {P}

lemma CorrOps.toOp {a a' : P.𝒜} {N Q : Submodule ℝ (Fin G.V.dV → ℝ)} {γ : G.Γ}
    {PY h : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)} (H : CorrOps P a a' N Q γ PY h) {j : ℕ}
    {κ₀ σ : ℝ} (B : CorrBd P a γ j PY h κ₀ σ) (ha : P.cmp a ∈ G.completeC) (x : Fin p → ℝ) :
    CorrOp γ j (G.dev (P.plaqueEv (a, x))).2 PY h κ₀ σ := by
  rw [snd_const ha x 0]
  exact ⟨H.im, B.small, B.yperp⟩

/-- **the correction exists and is unique** ("The operator to invert is within `o(1)` of the
identity", tex 3128–3129) -/
theorem exists_corr {γ : G.Γ} {j : ℕ} {y : Fin G.V.dV → ℝ}
    {PY h : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)} {κ₀ σ : ℝ} (H : CorrOp γ j y PY h κ₀ σ)
    (hσ : 0 ≤ σ) (hs : σ * κ₀ ≤ 1 / 2) (x : Fin G.V.dV → ℝ) :
    ∃ w, IsCorr γ PY h x w ∧ ∀ w', IsCorr γ PY h x w' → w' = w := by
  set T : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
    (G.ρ γ).toLinearMap ∘ₗ PY ∘ₗ (G.ρ γ⁻¹).toLinearMap ∘ₗ h with hT
  have hTa : ∀ v, T v = G.ρ γ (PY (G.ρ γ⁻¹ (h v))) := fun _ => rfl
  have hn : ∀ v, ‖T v‖ ≤ 1 / 2 * ‖v‖ := fun v =>
    (H.norm_le hσ v).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  obtain ⟨S, hS⟩ : ∃ S : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ), S = LinearMap.id - T := ⟨_, rfl⟩
  have hinj : Function.Injective S := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
    rw [hS] at hv
    have h1 : v = T v := by
      have : v - T v = 0 := hv
      exact sub_eq_zero.1 this
    have h2 := hn v
    rw [← h1] at h2
    exact norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
  obtain ⟨V, hV⟩ := (LinearMap.injective_iff_surjective.1 hinj) x
  have hV' : V - T V = x := by rw [← hV, hS]; rfl
  have e : x + (V - x) = V := by abel
  refine ⟨V - x, ?_, fun w' hw' => ?_⟩
  · show V - x = G.ρ γ (PY (G.ρ γ⁻¹ (h (x + (V - x)))))
    rw [e, ← hTa, ← hV']; abel
  · have h1 : S (x + w') = x := by
      rw [hS]
      show x + w' - T (x + w') = x
      rw [hTa, ← show w' = _ from hw']; abel
    have h2 := hinj (h1.trans hV.symm)
    rw [← h2]; abel

/-- **the equation of the corrected partner can be met** (tex 3126–3141): the point
`(x + v₀) / Ω(x + v₀, y')` lies on the partner's plaque -/
theorem exists_partner {a a' : P.𝒜} (ha : P.cmp a ∈ G.completeC) (ha' : P.cmp a' ∈ G.completeC)
    {N Q : Submodule ℝ (Fin G.V.dV → ℝ)} {γ : G.Γ}
    {PY h : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)} (H : CorrOps P a a' N Q γ PY h) {j : ℕ}
    {κ₀ σ : ℝ} (B : CorrBd P a γ j PY h κ₀ σ) (hσ : 0 ≤ σ) (hs : σ * κ₀ ≤ 1 / 2)
    (x : Fin p → ℝ) : ∃ w, IsCorr γ PY h (rowX P a x) w ∧
      (G.V.Ωf (rowX P a x + w) (G.dev (P.plaqueEv (a', 0))).2 ≠ 0 →
        ∃ Φ, rowX P a' Φ = (G.V.Ωf (rowX P a x + w) (G.dev (P.plaqueEv (a', Φ))).2)⁻¹ •
          (rowX P a x + w)) := by
  obtain ⟨w, hw, -⟩ := exists_corr (H.toOp B ha x) hσ hs (rowX P a x)
  refine ⟨w, hw, fun hne => ?_⟩
  have h1 : rowX P a x + w ∈ planeX P a' := corr_mem (fun v hv => (H.ker v).1 hv) H.proj H.h0
    H.graph H.hN (Submodule.subset_span ⟨x, rfl⟩) hw
  obtain ⟨z, hz⟩ := exists_point_of_plane ha' ((planeX P a').smul_mem
    (G.V.Ωf (rowX P a x + w) (G.dev (P.plaqueEv (a', 0))).2)⁻¹ h1) (by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne])
  exact ⟨z, by rw [snd_const ha' z 0]; exact hz⟩

variable (P)

/-- **The equation of the corrected partner at all sources of one pair of labels** (D, with the two
numbers; tex 3126–3141): the operator `h` and the complement `N` belong to the pair, the projection
`P_Y` to the pair and the matrix; `Φ x` is the cube coordinate of the partner of `x` -/
def Partner (j : ℕ) (a a' : P.𝒜) (Dom : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → Fin p → ℝ)
    (κ₀ σ : ℝ) : Prop :=
  ∃ (N Q : Submodule ℝ (Fin G.V.dV → ℝ)) (PY : G.Γ → (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ))
    (h : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)), ∀ x ∈ Dom,
      CorrOps P a a' N Q (Sat13Rel.trMat G j (P.plaqueEv (a, x)))
        (PY (Sat13Rel.trMat G j (P.plaqueEv (a, x)))) h ∧
      CorrBd P a (Sat13Rel.trMat G j (P.plaqueEv (a, x))) j
        (PY (Sat13Rel.trMat G j (P.plaqueEv (a, x)))) h κ₀ σ ∧
      ∃ w, IsCorr (Sat13Rel.trMat G j (P.plaqueEv (a, x)))
        (PY (Sat13Rel.trMat G j (P.plaqueEv (a, x)))) h (rowX P a x) w ∧
          rowX P a' (Φ x) = (G.V.Ωf (rowX P a x + w) (G.dev (P.plaqueEv (a', Φ x))).2)⁻¹ •
            (rowX P a x + w)

/-- **the numbers of Lemma 8.5** for the compact sets `K, L`, the neighbourhood `Vt`, the margin
`ρ`,
the margin `δ` of the cube coordinates and the constants of the plaques -/
def Lem85 (G : Cover (g := g) (κ := κ) μ) (K L Vt : Set G.Mt) (ρ δ c₁ C₂ r₀ θ : ℝ) (CT : ℝ≥0) :
    Prop :=
  ∀ {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) (r : ℝ)
    (a a' : P.𝒜), r ≤ r₀ → PairBd P K ρ r δ c₁ C₂ a a' →
    ∀ (j : ℕ) (Dom : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → Fin p → ℝ) (κ₀ σ : ℝ), 0 ≤ κ₀ → 0 ≤ σ →
      κ₀ ≤ θ → σ * κ₀ ≤ θ → MeasurableSet Dom → Dom ⊆ Icc 0 1 →
      (∀ x ∈ Dom, G.pr (P.plaqueEv (a, x)) ∈ G.good) →
      (∀ x ∈ Dom, G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a, x))) ∈ L) →
      Partner P j a a' Dom Φ κ₀ σ →
      ExpandsOn Dom Φ 1 CT ∧ ∀ x ∈ Dom, dist x (Φ x) ≤ δ ∧
        Sat13Rel.trMat G j (P.plaqueEv (a', Φ x)) = Sat13Rel.trMat G j (P.plaqueEv (a, x)) ∧
        G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a', Φ x))) ∈ Vt

/-- **Lemma 8.5** (tex 3224–3246): the numbers exist.  Order: `K, L, Vt, ρ, c₁, C₂, δ`, then
`r₀, θ, C_T` -/
theorem exists_lem85 (hlb : SysLB 𝔐 μ) (hsh : ShearBound 𝔐 G)
    {K L Vt : Set G.Mt} (hK : IsCompact K) (hL : IsCompact L) (hLf : L ⊆ interior (fdom G))
    (hVt : IsOpen Vt) (hLV : L ⊆ Vt) {ρ : ℝ} (hρ : 0 < ρ) {δ c₁ C₂ : ℝ} (hδ : 0 < δ)
    (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) :
    ∃ r₀ > 0, ∃ θ > 0, ∃ CT : ℝ≥0, Lem85 G K L Vt ρ δ c₁ C₂ r₀ θ CT := by
  obtain ⟨r₀, hr₀, θ, hθ, CT, H⟩ := exists_lemma85_corr hlb hsh hK hL hLf hVt hLV hρ hδ hc₁ hC₂
  refine ⟨r₀, hr₀, θ, hθ, CT, ?_⟩
  intro Wf p P r a a' hr hab j Dom Φ κ₀ σ hκ hσ h1 h2 hDm hDI hgd hter ⟨N, Q, PY, h, hP⟩
  exact H P r a a' hr hab j Dom Φ PY h κ₀ σ hκ hσ h1 h2 hDm hDI hgd hter
    (fun x hx => (hP x hx).1.toOp (hP x hx).2.1 hab.cmpl x) fun x hx => (hP x hx).2.2

end Ops

/-! ## The field `hexp` of the discrete patches -/

section Disc

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
  (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)]
  (C : CodeIn (atl D Wf)) (HL : ℕ → Set (unitAreaLocus A)) (n : ℕ)
  {pt : Code I.G → ℕ} (hpt : Measurable pt) {Kp : ℕ} (Ap : Fin Kp → Set (Code I.G))
  (W : ℕ → unitAreaLocus A → ℝ) (Bst : ℝ) (Rs : ℕ → Set (unitAreaLocus A))

/-- **the retained source domain `𝖣_{m,T}(a, a')`** of a label, all matrices together (tex
3244–3246): the hits of the patch, retained, whose selected integer is `m` -/
def domQ (i : Fin Kp) (N j : ℕ) (m : ℤ) (a : Lb D Wf n) : Set (Fin p → ℝ) :=
  {x | (a, x) ∈ hitQ D Wf ν S C HL n hpt Ap i j ∧
    PlaqueAtlasT.toZero (atl (sub D n) Wf) j (a, x) ∈ Rs j ∧
      mjOf W Bst (patchHs (fun j => rdQ D Wf n j) (hitQ D Wf ν S C HL n hpt Ap i)) N j
        (PlaqueAtlasT.toZero (atl (sub D n) Wf) j (a, x)) = m}

variable {HL Ap Rs W}

lemma measurableSet_domQ (hHL : ∀ j, MeasurableSet (HL j)) (hAp : ∀ i, MeasurableSet (Ap i))
    (hW : ∀ i, Measurable (W i)) (hRs : ∀ j, MeasurableSet (Rs j)) (i : Fin Kp) (N j : ℕ) (m : ℤ)
    (a : Lb D Wf n) : MeasurableSet (domQ D Wf ν S C HL n hpt Ap W Bst Rs i N j m a) := by
  have hH : ∀ j, MeasurableSet (hitQ D Wf ν S C HL n hpt Ap i j) := fun j =>
    measurableSet_hitD (sub D n) Wf (hAp i) (measurableSet_GdQ D Wf ν S C n hpt hHL hAp) j
  have h1 : Measurable fun x : Fin p → ℝ => (a, x) := measurable_prodMk_left
  have h2 := (PlaqueAtlasT.measurable_toZero (atl (sub D n) Wf) j).comp h1
  have h3 := ((measurable_mjOf hW Bst (Hs := patchHs (fun j => rdQ D Wf n j)
    (hitQ D Wf ν S C HL n hpt Ap i)) (fun j => PlaqueAtlasT.measurable_earlyPt
      (atl (sub D n) Wf) j (hH j)) N j).comp h2) (measurableSet_singleton m)
  exact (h1 (hH j)).inter ((h2 (hRs j)).inter h3)

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- almost every label of the outer sections belongs to the patch -/
lemma ae_mem_lawQ (hHL : ∀ j, MeasurableSet (HL j)) {A₀ : Set (Code I.G)} (hA : MeasurableSet A₀)
    (j : ℕ) : ∀ᵐ a ∂(lawQ D Wf ν S C HL n A₀ j), a.2 ∈ A₀ := by
  have hι := PlaqueAtlasT.measurable_earlyPt (atl (sub D n) Wf) j
  have hO := measurableSet_outQ D Wf ν C n hHL hA j
  have e : lawQ D Wf ν S C HL n A₀ j = ((stageMeas ν lab S).restrict
      (rdQ D Wf n j ⁻¹' outQ D Wf ν C HL n A₀ j)).map fun ω => (rdQ D Wf n j ω).1 := by
    rw [lawQ, outerLaw, Measure.restrict_map hι hO, Measure.fst, Measure.map_map measurable_fst hι]
    rfl
  rw [e]
  exact (ae_map_iff (measurable_fst.comp hι).aemeasurable (measurable_snd hA)).2
    ((ae_restrict_mem (hι hO)).mono fun ω h => h.2.1)

end Disc

end Sat15Com
end RationalBilliards
