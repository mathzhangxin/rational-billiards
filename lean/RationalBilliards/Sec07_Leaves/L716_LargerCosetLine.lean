/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.CosetSections
import RationalBilliards.Sec07_Leaves.L716_FromBoxes

/-!
# The box argument of Lemma 7.16 for the line of the larger coset

The paper lets the line of the mixed case depend on the larger coset ("The line can vary with `b`",
tex 2610–2611). Here the box argument of Lemma 7.16 (tex 2634–2657) is carried out for that line:
`BoxQ.ΛQ` is the logarithmic multiplier of a leaf per unit of its line, and `BoxQ.lemma716Q_of_M`
gives the second half of the lemma once this multiplier vanishes.
-/
open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace BoxQ

open Thm18 Thm18.StratumInputs Dynamics Moduli Centered LabelMeas Units2 CosetSec

section Shear

variable {dw dq : ℕ}

/-- the shear of the coordinates (7.3) taking the mixed line `ℝ (1, l)` to the scalar line -/
def shQ (l : Fin dq → ℝ) (z : Ew dw × Tq dq) : Ew dw × Tq dq := (z.1, (z.2.1, z.2.2 - z.2.1 • l))

/-- the inverse shear -/
def unQ (l : Fin dq → ℝ) (z : Ew dw × Tq dq) : Ew dw × Tq dq := (z.1, (z.2.1, z.2.2 + z.2.1 • l))

lemma continuous_shQ (l : Fin dq → ℝ) : Continuous (shQ (dw := dw) l) := by
  unfold shQ; fun_prop

lemma continuous_unQ (l : Fin dq → ℝ) : Continuous (unQ (dw := dw) l) := by
  unfold unQ; fun_prop

lemma unQ_shQ (l : Fin dq → ℝ) (z : Ew dw × Tq dq) : unQ l (shQ l z) = z := by
  simp [shQ, unQ]

lemma shQ_unQ (l : Fin dq → ℝ) (z : Ew dw × Tq dq) : shQ l (unQ l z) = z := by
  simp [shQ, unQ]

/-- the mixed direction `(0, (1, l))` -/
noncomputable abbrev uL (dw : ℕ) (l : Fin dq → ℝ) : Ew dw × Tq dq := ((0 : Ew dw), ((1 : ℝ), l))

lemma shQ_add_smul (l : Fin dq → ℝ) (z : Ew dw × Tq dq) (s : ℝ) :
    shQ l (z + s • uL dw l) = shQ l z + s • CoordData.uS dw dq := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [shQ]
  · simp [shQ]
  · funext k
    simp only [shQ, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, CoordData.uS, uL, Pi.zero_apply]
    ring

/-- a locally finite measure stays locally finite under the shear -/
lemma isLocallyFiniteMeasure_map_shQ (l : Fin dq → ℝ) (θ : Measure (Ew dw × Tq dq))
    [IsLocallyFiniteMeasure θ] : IsLocallyFiniteMeasure (θ.map (shQ l)) := by
  refine CoordData.isLocallyFiniteMeasure_of_balls fun n => ?_
  rw [Measure.map_apply (continuous_shQ l).measurable Metric.isClosed_closedBall.measurableSet]
  have he : shQ l ⁻¹' Metric.closedBall (0 : Ew dw × Tq dq) n =
      unQ l '' Metric.closedBall 0 n := by
    ext z
    constructor
    · intro hz; exact ⟨shQ l z, hz, unQ_shQ l z⟩
    · rintro ⟨y, hy, rfl⟩; simpa [mem_preimage, shQ_unQ] using hy
  rw [he]
  exact ((isCompact_closedBall _ _).image (continuous_unQ l)).measure_lt_top

lemma map_shQ_ne_zero (l : Fin dq → ℝ) {θ : Measure (Ew dw × Tq dq)} (h : θ ≠ 0) :
    θ.map (shQ l) ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (fun ρ : Measure (Ew dw × Tq dq) => ρ univ) h0
  simp only [Measure.map_apply (continuous_shQ l).measurable MeasurableSet.univ, preimage_univ] at h1
  exact Measure.measure_univ_eq_zero.1 h1

end Shear

section Mult

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

variable {dw dq dq' : ℕ} {Dl : I.CoordData dw dq} (D : CDQ.CoordDataQ Dl dq')
  (η : Measure (unitAreaLocus A))

/-- **The leaf at `p` in the coordinates (7.3), sheared** (`shQ`) so that the line `ℝ(1, lq)` of
the larger coset of `p` (tex 2593–2596) becomes the scalar line `ℝ(1, 0)`. -/
noncomputable def θS (p : I.G.Mt) : Measure (Ew dw × Tq dq) :=
  (Dl.θc η p).map (shQ (D.lq (Dl.qc p)))

/-- the sheared leaves form a measurable family (the shear depends measurably on the larger
coset, `measurable_lq`) -/
lemma measurable_θS : Measurable (θS D η) := by
  have := Dl.isSFiniteKernel_dis η
  have hsh : Measurable fun x : (Fin dq → ℝ) × (Ew dw × Tq dq) => shQ x.1 x.2 := by
    unfold shQ; fun_prop
  have hF : Measurable fun q : I.G.Mt × I.G.Mt => shQ (D.lq (Dl.qc q.1)) (Dl.F q) :=
    hsh.comp ((D.measurable_lq.comp (Dl.measurable_qc.comp measurable_fst)).prodMk
      Dl.measurable_F)
  have h := measurable_map_kernel (Kernel.comap (Dl.dis η).2 Dl.qc Dl.measurable_qc) hF
  convert h using 1
  funext p
  rw [θS, CoordData.θc, Measure.map_map (continuous_shQ _).measurable
    (show Measurable (fun p' => Dl.F (p, p')) from Dl.measurable_F.comp measurable_prodMk_left)]
  rfl

/-- **The multiplier of the leaf per unit of the line of its larger coset** (tex 2636: "the
absolute logarithmic multiplier"): `Lexp` of the sheared leaf along the scalar direction.  It equals
`|λ|` whenever the leaf has the multiplier `e^{λ s}` along `(0, (1, lq))` (`Lexp_eq`). -/
noncomputable def ΛQ (p : I.G.Mt) : ℝ := Lexp (θS D η) (fun _ => CoordData.uS dw dq) p

/-- `ΛQ` is measurable (proved, no hypothesis) -/
lemma measurable_ΛQ : Measurable (ΛQ D η) := measurable_Lexp_const (measurable_θS D η) _

variable (Dl) in
/-- **The coordinates (7.3) at `p` of the coset direction** `e (qc p)` (the section representative
of `v̂ + z₀` of the larger coset of `p`, tex 4113–4115). -/
noncomputable def ceQ (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (p : I.G.Mt) : IZ dw dq → ℝ :=
  Dl.Lm p *ᵥ I.G.secι (I.G.comp p) (e (Dl.qc p))

variable (Dl) in
/-- the scalar coordinate (7.3) of the coset direction at `p` -/
noncomputable def cq (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (p : I.G.Mt) : ℝ :=
  ceQ Dl e p (Sum.inr (Sum.inl ()))

/-- **The constructed multiplier per unit of the coset direction** at an upstairs center:
`|cq p| · ΛQ p` (tex 2636; coset version of `CoordData.Mup`).  By `abs_lam_eqQ`, a chosen leaf with
the multiplier `e^{λt}` along `e (b, a)` has `|λ| = MQ` at its good linked points. -/
noncomputable def MQ (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (p : I.G.Mt) : ℝ :=
  |cq Dl e p| * ΛQ D η p

lemma MQ_nonneg (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) (p : I.G.Mt) :
    0 ≤ MQ D η e p :=
  mul_nonneg (abs_nonneg _) (Lexp_nonneg _ _ _)

/-- **`MQ` is the absolute rate along the coset direction**: at a good center `p` whose coset
direction is linked (`LinkQ`: `e (qc p) ∈ W + t'(e + ι_Q lq)`, `t' ≠ 0`), with nonzero leaf, an
exponential multiplier `e^{κ s}` of `θc p` along the coordinate vector of `e (qc p)` gives
`MQ p = |κ|` (flat volume along `W`, `flat_all`; shear to the scalar line; `Lexp_eq`). -/
theorem MQ_eq_of_rate (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    {p : I.G.Mt} (hG : Dl.Good η p) (hlk : LinkQ D e p) (h0 : Dl.θc η p ≠ 0) {κ : ℝ}
    (hκ : ∀ s : ℝ, (Dl.θc η p).map (· + s • convL dw dq (ceQ Dl e p)) =
      ENNReal.ofReal (Real.exp (κ * s)) • Dl.θc η p) :
    MQ D η e p = |κ| := by
  obtain ⟨w₀, t', ht', hl⟩ := hlk
  set l := D.lq (Dl.qc p) with hldef
  set cmv : IZ dw dq → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) l) with hcmv
  have hce : ceQ Dl e p = CoordData.cW (dq := dq) w₀ + t' • cmv := by
    unfold ceQ
    rw [hl, mixVec_eq_Z D p, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, Dl.Lm_Z_mulVec hG.1]
  have hcq : cq Dl e p = t' := by
    simp [cq, hce, CoordData.cW, hcmv]
  have hconv : convL dw dq (ceQ Dl e p) = (w₀, 0) + t' • uL dw l := by
    rw [hce, map_add, map_smul, CoordData.convL_cW]
    congr 2
  have hloc : IsLocallyFiniteMeasure (Dl.θc η p) :=
    CoordData.isLocallyFiniteMeasure_of_balls hG.2.1
  have hκ' : ∀ s : ℝ, (Dl.θc η p).map (· + s • uL dw l) =
      ENNReal.ofReal (Real.exp (κ / t' * s)) • Dl.θc η p := by
    intro s
    have h2 : (Dl.θc η p).map (· + ((s / t') • w₀, (0 : Tq dq))) = Dl.θc η p :=
      Dl.flat_all η hG _
    calc (Dl.θc η p).map (· + s • uL dw l)
        = ((Dl.θc η p).map (· + ((s / t') • w₀, (0 : Tq dq)))).map (· + s • uL dw l) := by
          rw [h2]
      _ = (Dl.θc η p).map (· + (s / t') • convL dw dq (ceQ Dl e p)) := by
          rw [Measure.map_map (measurable_add_const _) (measurable_add_const _)]
          congr 1
          funext z
          simp only [Function.comp_apply, hconv, smul_add, smul_smul]
          rw [div_mul_cancel₀ s ht']
          refine Prod.ext ?_ ?_
          · simp
          · simp
      _ = ENNReal.ofReal (Real.exp (κ / t' * s)) • Dl.θc η p := by
          rw [hκ (s / t')]
          congr 3
          ring
  have hmult : ∀ u : ℝ, (θS D η p).map (· + u • CoordData.uS dw dq) =
      ENNReal.ofReal (Real.exp (κ / t' * u)) • θS D η p := by
    intro u
    rw [θS, Measure.map_map (measurable_add_const _) (continuous_shQ _).measurable]
    have e1 : (fun z => z + u • CoordData.uS dw dq) ∘ shQ (D.lq (Dl.qc p)) =
        shQ l ∘ (· + u • uL dw l) := funext fun z => (shQ_add_smul l z u).symm
    rw [e1, ← Measure.map_map (continuous_shQ _).measurable (measurable_add_const _), hκ' u,
      Measure.map_smul _ (continuous_shQ _).measurable.aemeasurable]
  have hlS : IsLocallyFiniteMeasure (θS D η p) := isLocallyFiniteMeasure_map_shQ _ _
  have hx := Lexp_eq (θ := θS D η) (u := fun _ => CoordData.uS dw dq) (b := p) hlS
    (map_shQ_ne_zero _ h0) hmult
  rw [MQ, hcq, ΛQ, ← hx, abs_div, mul_div_cancel₀ _ (abs_ne_zero.2 ht')]

/-- the chosen larger-coset leaf of `(b, a)` read in the section coordinates of `b` -/
noncomputable abbrev secL (Dl : I.CoordData dw dq) (η : Measure (unitAreaLocus A)) (b : I.G.Cmp)
    (a : Fin I.G.V.dV → ℝ) : Measure (Fin (I.G.V.dV - 1) → ℝ) :=
  ((Dl.dis η).2 (b, a)).comap (I.G.Φ b)

/-- **From almost every center to almost every point of almost every chosen leaf**: a property
holding at almost every point of the counting lift holds, for almost every complete component
`b` of the chosen component disintegration (`fst_condKernel`) and almost every larger coset `a`,
at almost every point of the chosen leaf of `(b, a)` (nested partitions, `secLeaf_nested`). -/
theorem ae_leaf_of_ae_lift (I7 : Sec7Inputs I.G) [IsFiniteMeasure η] {P : I.G.Mt → Prop}
    (h : ∀ᵐ p ∂(I.G.lift η), P p) :
    ∀ᵐ b ∂(Dl.dis η).1.fst, b ∈ I.G.completeC → ∀ᵐ a ∂((Dl.dis η).1.condKernel b),
      ∀ᵐ w ∂(secL Dl η b a), P (I.G.Φ b w) := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := CoordData.measurableEq_index I7
  have hdis := Dl.dis_spec η I7
  have h0 := hdis.fst_condKernel
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hb : ∀ᵐ b ∂(Dl.dis η).1.fst,
      (((Dl.dis η).1.condKernel b).bind fun a => (Dl.dis η).2 (b, a)) N = 0 := by
    rw [h0.measure_eq N hNm] at hN0
    exact (lintegral_eq_zero_iff (h0.measurable_leaf N hNm)).1 hN0
  filter_upwards [hb] with b hbN hbc
  have hΦ := Cover.measurableEmbedding_Φ I7 hbc
  have hnest := Dl.secLeaf_nested η I7 hbc
  have hsl : ((((Dl.dis η).1.condKernel b).bind fun a => (Dl.dis η).2 (b, a)).comap
      (I.G.Φ b)) (I.G.Φ b ⁻¹' N) = 0 := by
    rw [hΦ.comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) hbN
  have h1 := hnest.measure_eq _ (hΦ.measurable hNm)
  rw [hsl] at h1
  filter_upwards [(lintegral_eq_zero_iff (hnest.measurable_leaf _ (hΦ.measurable hNm))).1
    h1.symm] with a ha
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ha] with w hw
  by_contra hc
  exact hw (hNsub hc)

/-- **The multiplier of a chosen leaf along the coset direction, read in the coordinates (7.3)**:
if the chosen leaf of the larger coset of `p = Φ_b w₀`, read in section coordinates, has the
multiplier `e^{λt}` along `e (qc p)`, then the leaf `θc p` has the multiplier `e^{λt}` along the
coordinate vector `convL (ceQ p)` of `e (qc p)` ((7.3) is affine in the displacement). -/
theorem rate_of_secLeaf (I7 : Sec7Inputs I.G) [IsFiniteMeasure η]
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) {b : I.G.Cmp}
    (hbc : b ∈ I.G.completeC) (w₀ : Fin (I.G.V.dV - 1) → ℝ) (lam : ℝ)
    (hlam : ∀ t : ℝ, (((Dl.dis η).2 (Dl.qc (I.G.Φ b w₀))).comap (I.G.Φ b)).map
      (· + t • e (Dl.qc (I.G.Φ b w₀))) = ENNReal.ofReal (Real.exp (lam * t)) •
        ((Dl.dis η).2 (Dl.qc (I.G.Φ b w₀))).comap (I.G.Φ b)) :
    ∀ t : ℝ, (Dl.θc η (I.G.Φ b w₀)).map (· + t • convL dw dq (ceQ Dl e (I.G.Φ b w₀))) =
      ENNReal.ofReal (Real.exp (lam * t)) • Dl.θc η (I.G.Φ b w₀) := by
  intro t
  set p := I.G.Φ b w₀ with hp
  set L := ((Dl.dis η).2 (Dl.qc p)).comap (I.G.Φ b) with hL
  set Fp : (Fin (I.G.V.dV - 1) → ℝ) → Ew dw × Tq dq := fun w' => Dl.F (p, I.G.Φ b w') with hFp
  have hFpm : Measurable Fp :=
    Dl.measurable_F.comp (measurable_const.prodMk (I.G.measurable_Φ b))
  have hθ : Dl.θc η p = L.map Fp := Dl.θc_eq_map η I7 hbc w₀
  have hce : ceQ Dl e p = Dl.Lm p *ᵥ I.G.secι b (e (Dl.qc p)) := by
    unfold ceQ; rw [I.G.comp_Φ b hbc w₀]
  have hshift : ∀ w', Fp (w' + t • e (Dl.qc p)) = Fp w' + t • convL dw dq (ceQ Dl e p) :=
    fun w' => by
      simp only [hFp]
      rw [Dl.F_Φ hbc, Dl.F_Φ hbc, show w' + t • e (Dl.qc p) - w₀ = (w' - w₀) + t • e (Dl.qc p)
        by abel, map_add, Matrix.mulVec_add, map_add, map_smul, Matrix.mulVec_smul, ← hce,
        map_smul]
  rw [hθ, Measure.map_map (measurable_add_const _) hFpm]
  have e1 : (fun z => z + t • convL dw dq (ceQ Dl e p)) ∘ Fp = Fp ∘ (· + t • e (Dl.qc p)) :=
    funext fun w' => (hshift w').symm
  rw [e1, ← Measure.map_map hFpm (measurable_add_const _), hlam t,
    Measure.map_smul _ hFpm.aemeasurable]

/-- **The multiplier of a chosen leaf along the coset direction is the constructed `MQ`** (the
coset version of `CoordData.abs_lam_eq`; tex 2636–2637, 2470–2477, 2648): at a good center
`p = Φ_b w₀` whose coset direction is linked (`LinkQ`), if the chosen leaf of the larger coset of
`p` read in section coordinates is nonzero and has the multiplier `e^{λt}` along `e (qc p)`, then
`|λ| = MQ p`. -/
theorem abs_lam_eqQ (I7 : Sec7Inputs I.G) [IsFiniteMeasure η]
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) {b : I.G.Cmp}
    (hbc : b ∈ I.G.completeC) {w₀ : Fin (I.G.V.dV - 1) → ℝ} (hG : Dl.Good η (I.G.Φ b w₀))
    (hlk : LinkQ D e (I.G.Φ b w₀))
    (hL0 : ((Dl.dis η).2 (Dl.qc (I.G.Φ b w₀))).comap (I.G.Φ b) ≠ 0) (lam : ℝ)
    (hlam : ∀ t : ℝ, (((Dl.dis η).2 (Dl.qc (I.G.Φ b w₀))).comap (I.G.Φ b)).map
      (· + t • e (Dl.qc (I.G.Φ b w₀))) = ENNReal.ofReal (Real.exp (lam * t)) •
        ((Dl.dis η).2 (Dl.qc (I.G.Φ b w₀))).comap (I.G.Φ b)) :
    |lam| = MQ D η e (I.G.Φ b w₀) := by
  have hFpm : Measurable fun w' => Dl.F (I.G.Φ b w₀, I.G.Φ b w') :=
    Dl.measurable_F.comp (measurable_const.prodMk (I.G.measurable_Φ b))
  have hne : Dl.θc η (I.G.Φ b w₀) ≠ 0 := by
    intro h0
    apply hL0
    have h1 := congrArg (fun ρ : Measure (Ew dw × Tq dq) => ρ univ) h0
    simp only [Dl.θc_eq_map η I7 hbc w₀, Measure.map_apply hFpm MeasurableSet.univ,
      preimage_univ] at h1
    exact Measure.measure_univ_eq_zero.1 h1
  exact (MQ_eq_of_rate D η e hG hlk hne (rate_of_secLeaf η I7 e hbc w₀ lam hlam)).symm

/-- a center whose `J_x` contains the line of its larger coset is retained -/
lemma mem_GsetU_of_lineQ {p : I.G.Mt}
    (h : lineal (rayStab (Tq dq) (Dl.zetaU η p)) =
      Submodule.span ℝ {((1 : ℝ), D.lq (Dl.qc p))}) : p ∈ Dl.GsetU η := by
  have hlin : ((1 : ℝ), D.lq (Dl.qc p)) ∈ lineal (rayStab (Tq dq) (Dl.zetaU η p)) := by
    rw [h]; exact Submodule.mem_span_singleton_self _
  by_contra hpn
  have h2 := lineal_le _ hlin
  rw [Dl.zetaU_of_not_mem η hpn, SetLike.mem_coe, mem_rayStab] at h2
  have h3 := eq_zero_of_preservesRay_dirac (by simpa only [vadd_eq_add] using h2)
  have h4 := congrArg Prod.fst h3
  simp at h4

/-- **At a center of the mixed case the leaf has an exponential multiplier along the line of its
larger coset** (the line `ℝ(1, lq)` of `J_x` acts on the leaf, `exists_map_snd_of_rayStabU`;
"For a connected line the image multiplier is exponential", tex 2584–2586). -/
theorem exists_rate_lineQ {p : I.G.Mt}
    (h : lineal (rayStab (Tq dq) (Dl.zetaU η p)) =
      Submodule.span ℝ {((1 : ℝ), D.lq (Dl.qc p))}) (h0 : Dl.θc η p ≠ 0) :
    ∃ lam : ℝ, ∀ s : ℝ, (Dl.θc η p).map (· + s • uL dw (D.lq (Dl.qc p))) =
      ENNReal.ofReal (Real.exp (lam * s)) • Dl.θc η p := by
  have hpG := mem_GsetU_of_lineQ D η h
  have hG : Dl.Good η p := Dl.GoodU_one η hpG
  have := isLocallyFiniteMeasure_of_closedBall (Dl.θc η p) hG.2.1
  have hlin : ((1 : ℝ), D.lq (Dl.qc p)) ∈ lineal (rayStab (Tq dq) (Dl.zetaU η p)) := by
    rw [h]; exact Submodule.mem_span_singleton_self _
  have hmul : ∀ s : ℝ, ∃ c : ℝ, 0 < c ∧
      (Dl.θc η p).map (· + s • uL dw (D.lq (Dl.qc p))) = ENNReal.ofReal c • Dl.θc η p := by
    intro s
    have hmem : (s, s • D.lq (Dl.qc p)) ∈ rayStab (Tq dq) (Dl.zetaU η p) := by
      have h2 := (lineal _).smul_mem s hlin
      simp only [Prod.smul_mk, smul_eq_mul, mul_one] at h2
      exact lineal_le _ h2
    obtain ⟨c, hc0, hct, hc⟩ := Dl.exists_map_snd_of_rayStabU η hpG hmem
    refine ⟨c.toReal, ENNReal.toReal_pos hc0 hct, ?_⟩
    rw [ENNReal.ofReal_toReal hct, ← hc]
    congr 1
    funext z
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp
    · funext k; simp
  choose cf hcf0 hcf using hmul
  obtain ⟨lam, hlam⟩ := exists_exp_multiplier (Dl.θc η p) h0 _ cf hcf0 hcf
  exact ⟨lam, fun s => by rw [hcf s, hlam s]⟩

variable (Dl) in
/-- **The chosen larger-coset leaves with the coset line and the link to an upstairs multiplier
`M`** (coset version of `BoxCosM`, on the chosen disintegration): for almost every complete
component `b` and almost every larger coset `a`, the chosen leaf of `(b, a)` read in section
coordinates, if nonzero, is moved by translation along `e (b, a)` to positive multiples of itself
(field 1), and a multiplier `e^{λt}` along `e (b, a)` has `|λ| = M` at almost all of its points
(the link). -/
def BoxCosQ (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) (M : I.G.Mt → ℝ) :
    Prop :=
  ∀ᵐ b ∂(Dl.dis η).1.fst, b ∈ I.G.completeC → ∀ᵐ a ∂((Dl.dis η).1.condKernel b),
    secL Dl η b a ≠ 0 →
      (∀ t : ℝ, ∃ c : ℝ, 0 < c ∧
        (secL Dl η b a).map (· + t • e (b, a)) = ENNReal.ofReal c • secL Dl η b a) ∧
      ∀ lam : ℝ, (∀ t : ℝ, (secL Dl η b a).map (· + t • e (b, a)) =
        ENNReal.ofReal (Real.exp (lam * t)) • secL Dl η b a) →
          ∀ᵐ w ∂(secL Dl η b a), |lam| = M (I.G.Φ b w)

/-- **`BoxCosQ` for the coset line** (proved): field 1 by `leafQuasiQ` (the mixed line of the
larger coset acts on its leaf), the link by `abs_lam_eqQ`, at almost every point of almost every
chosen leaf (`ae_leaf_of_ae_lift`).  Hypotheses: `I7` (G); `η` finite (D); `hcase` (the case
`ScalSetQ` at almost every complete center: Corollary 7.15 with the line selection, and the link
`LinkQ`, D); `hgood` (good centers of `Dl` almost everywhere, `ae_good_of_secAt`); `hM` (`M` a
version of `MQ`). -/
theorem boxCosQ_of_good (I7 : Sec7Inputs I.G) [IsFiniteMeasure η]
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (hcase : I.CaseAt (· ∈ ScalSetQ D e η) η) (hgood : ∀ᵐ p ∂(I.G.lift η), Dl.Good η p)
    (M : I.G.Mt → ℝ) (hM : ∀ᵐ p ∂(I.G.lift η), M p = MQ D η e p) :
    BoxCosQ Dl η e M := by
  have hP : ∀ᵐ p ∂(I.G.lift η), (I.G.comp p ∈ I.G.completeC → p ∈ ScalSetQ D e η) ∧
      Dl.Good η p ∧ M p = MQ D η e p := by
    filter_upwards [hcase, hgood, hM] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [ae_leaf_of_ae_lift η I7 hP] with b hb hbc
  filter_upwards [hb hbc] with a ha hL0
  have hcompΦ : ∀ w, I.G.comp (I.G.Φ b w) = b := I.G.comp_Φ b hbc
  have hcarr : ∀ᵐ w ∂(secL Dl η b a), qpS Dl b w = a := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Dl.secLeafC_compl_null η I7 hbc a)]
      with w hw
    by_contra h
    exact hw h
  refine ⟨fun t => ?_, fun lam hlam => ?_⟩
  · have hS : ∀ᵐ w ∂(secL Dl η b a), I.G.Φ b w ∈ ScalSetQ D e η := by
      filter_upwards [ha] with w hw
      exact hw.1 (by rw [hcompΦ]; exact hbc)
    exact leafQuasiQ D I7 η e hbc a hL0 hS t
  · filter_upwards [ha, hcarr] with w hw hwa
    obtain ⟨hsc, hG, hMw⟩ := hw
    have hq : Dl.qc (I.G.Φ b w) = (b, a) := by rw [qc_Φ Dl hbc w, hwa]
    have hlk : LinkQ D e (I.G.Φ b w) := (hsc (by rw [hcompΦ]; exact hbc)).2
      (by rw [hcompΦ]; exact hbc)
    rw [hMw]
    refine abs_lam_eqQ D η I7 e hbc hG hlk (by rw [hq]; exact hL0) lam ?_
    rw [hq]
    exact hlam

/-- **(7.6) at time `0` on the cover for the coset line** (tex 2638–2647; coset version of
`lift_box_leM`): with the multiplier per unit chart length `M q / ℓe (qc q)` (`ℓe (b, a) > 0` the
chart length of `e (b, a)`, D) and the translation of each point `w` by `± δ / ℓe` times the coset
direction `e (b, qpS w)` of its own larger coset (G: `hmarg`), on the chosen disintegration. -/
theorem lift_box_leQ (I7 : Sec7Inputs I.G) [IsFiniteMeasure η]
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (M : I.G.Mt → ℝ) (hMm : Measurable M) (hcos : BoxCosQ Dl η e M)
    (hcompl : I.G.lift η (I.G.comp ⁻¹' I.G.completeCᶜ) = 0)
    (ℓe : I.G.Cmp × (Fin I.G.V.dV → ℝ) → ℝ) (hℓm : Measurable ℓe) (hℓpos : ∀ c, 0 < ℓe c)
    {δ : ℝ} (hδ : 0 < δ) (P Q : Set I.G.Mt) (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (hmarg : ∀ b ∈ I.G.completeC, ∀ w, I.G.Φ b w ∈ P → ∀ sg : ℝ, (sg = 1 ∨ sg = -1) →
      I.G.Φ b (w + (sg * (δ / ℓe (b, qpS Dl b w))) • e (b, qpS Dl b w)) ∈ Q) (B0 : ℝ) :
    I.G.lift η (P ∩ {q | B0 ≤ M q / ℓe (Dl.qc q)}) ≤
      ENNReal.ofReal (Real.exp (-δ * B0)) * I.G.lift η Q := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := CoordData.measurableEq_index I7
  have h0 := (Dl.dis_spec η I7).fst_condKernel
  have hΛm : Measurable fun q => M q / ℓe (Dl.qc q) := hMm.div (hℓm.comp Dl.measurable_qc)
  have hPΛ : MeasurableSet (P ∩ {q | B0 ≤ M q / ℓe (Dl.qc q)}) :=
    hP.inter (measurableSet_le measurable_const hΛm)
  rw [h0.measure_eq _ hPΛ, h0.measure_eq _ hQ, ← lintegral_const_mul _
    (h0.measurable_leaf _ hQ)]
  have hCm : MeasurableSet I.G.completeC := I.G.measurableSet_completeC
  have hN0m : MeasurableSet (I.G.comp ⁻¹' I.G.completeCᶜ) := I.G.measurable_comp hCm.compl
  have hinc : ∀ᵐ b ∂(Dl.dis η).1.fst,
      (((Dl.dis η).1.condKernel b).bind fun a => (Dl.dis η).2 (b, a))
        (I.G.comp ⁻¹' I.G.completeCᶜ) = 0 := by
    have h := h0.measure_eq _ hN0m
    rw [hcompl] at h
    exact (lintegral_eq_zero_iff (h0.measurable_leaf _ hN0m)).1 h.symm
  refine lintegral_mono_ae ?_
  filter_upwards [hcos, hinc, Cover.ae_isLocallyFiniteMeasure_leaf I7 η h0] with b hb hbinc
    hbloc
  set κb := ((Dl.dis η).1.condKernel b).bind fun a => (Dl.dis η).2 (b, a) with hκb
  by_cases hbc : b ∈ I.G.completeC
  swap
  · have h1 : κb (I.G.comp ⁻¹' I.G.completeC) = 0 := h0.fiber b _ hCm hbc
    have h0' : κb (P ∩ {q | B0 ≤ M q / ℓe (Dl.qc q)}) = 0 := by
      refine measure_mono_null (fun q _ => ?_) (measure_union_null h1 hbinc)
      by_cases hq : I.G.comp q ∈ I.G.completeC
      · exact Or.inl hq
      · exact Or.inr hq
    rw [h0']
    exact zero_le
  have hΦ := Cover.measurableEmbedding_Φ I7 hbc
  have hmap := Cover.map_secLeaf I7 h0 hbc
  have hread : ∀ E, MeasurableSet E → κb E = (κb.comap (I.G.Φ b)) (I.G.Φ b ⁻¹' E) :=
    fun E hE => by
      have h := congrArg (fun ρ : Measure I.G.Mt => ρ E) hmap
      simp only [Measure.map_apply hΦ.measurable hE] at h
      exact h.symm
  have hnest := Dl.secLeaf_nested η I7 hbc
  rw [hread _ hPΛ, hread _ hQ, hnest.measure_eq _ (hΦ.measurable hPΛ),
    hnest.measure_eq _ (hΦ.measurable hQ), ← lintegral_const_mul _ (hnest.measurable_leaf _ _)]
  swap; exact hΦ.measurable hQ
  have hθloc : IsLocallyFiniteMeasure (κb.comap (I.G.Φ b)) := by
    have := hbloc
    exact Cover.secLeaf_isLocallyFiniteMeasure (κ' := fun b' =>
      ((Dl.dis η).1.condKernel b').bind fun a => (Dl.dis η).2 (b', a)) I7 hbc
  have hlocA := ae_isLocallyFiniteMeasure_of_disint hnest
  refine lintegral_mono_ae ?_
  filter_upwards [hlocA, hb hbc] with a hal hla
  by_cases h0a : secL Dl η b a = 0
  · simp [h0a]
  obtain ⟨h1, hlk⟩ := hla h0a
  have := hal
  have hcarr : secL Dl η b a {w | qpS Dl b w = a}ᶜ = 0 := Dl.secLeafC_compl_null η I7 hbc a
  have ht0 : 0 < δ / ℓe (b, a) := div_pos hδ (hℓpos _)
  have hset : I.G.Φ b ⁻¹' (P ∩ {q | B0 ≤ M q / ℓe (Dl.qc q)}) ∩ {w | qpS Dl b w = a} =
      (I.G.Φ b ⁻¹' P ∩ {w | qpS Dl b w = a}) ∩ {w | B0 ≤ M (I.G.Φ b w) / ℓe (b, a)} := by
    ext w
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, h3⟩, ?_⟩
      rwa [qc_Φ Dl hbc w, h3] at h2
    · rintro ⟨⟨h1, h3⟩, h2⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rwa [qc_Φ Dl hbc w, h3]
  rw [← measure_inter_conull (s := I.G.Φ b ⁻¹' (P ∩ {q | B0 ≤ M q / ℓe (Dl.qc q)})) hcarr,
    hset]
  refine Box716.leaf_box_bound (secL Dl η b a) (e (b, a)) h1 hδ ht0 _ _ (hΦ.measurable hQ)
    (fun w hw sg hsg => ?_) _ (fun lam hlam => ?_) B0
  · have h := hmarg b hbc w hw.1 sg hsg
    rw [show qpS Dl b w = a from hw.2] at h
    exact h
  · filter_upwards [hlk lam hlam] with w hw
    rw [hw]
    field_simp [(hℓpos (b, a)).ne']

private lemma aSL_smul_inv3 (j : ℝ) {Z : Type*} [MulAction SL(2, ℝ) Z] (q : Z) :
    SL2.aSL j • SL2.aSL (-j) • q = q := by
  rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]

/-- **(7.6) on the restriction of the label to a box at time `-j`, for the coset line** (tex
2636–2647; coset version of `measure_inner_ge_le_boxM`): the box multiplier is
`L_{j,i}(x) = M(a_j s_i x) / ℓe_{j,i}(qc (a_j s_i x))`, the multiplier per unit of the coset
direction at the marked lift pulled back to time `0`, divided by the Euclidean quotient length of
that direction in the chart of the box (D). -/
theorem measure_inner_ge_le_boxQ (I7 : Sec7Inputs I.G) [IsFiniteMeasure η]
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (M : I.G.Mt → ℝ) (hMm : Measurable M) (hcos : BoxCosQ Dl η e M)
    (hcompl : I.G.lift η (I.G.comp ⁻¹' I.G.completeCᶜ) = 0)
    (inner outer : Set (unitAreaLocus A)) (hin : MeasurableSet inner)
    (hout : MeasurableSet outer) (hio : inner ⊆ outer)
    (s : unitAreaLocus A → I.G.Mt) (hsm : Measurable s) (hspr : ∀ x ∈ outer, I.G.pr (s x) = x)
    (hsimg : ∀ E, MeasurableSet E → E ⊆ outer → MeasurableSet (s '' E))
    (ℓe : I.G.Cmp × (Fin I.G.V.dV → ℝ) → ℝ) (hℓm : Measurable ℓe) (hℓpos : ∀ c, 0 < ℓe c)
    {δ : ℝ} (hδ : 0 < δ) (j : ℕ)
    (hmargin : ∀ x ∈ inner, ∀ b ∈ I.G.completeC, ∀ w, I.G.Φ b w = SL2.aSL (j : ℝ) • s x →
      ∀ sg : ℝ, (sg = 1 ∨ sg = -1) → SL2.aSL (-(j : ℝ)) •
        I.G.Φ b (w + (sg * (δ / ℓe (b, qpS Dl b w))) • e (b, qpS Dl b w)) ∈ s '' outer)
    (B0 : ℝ) :
    (η.map fun x => SL2.aSL (-(j : ℝ)) • x)
        (inner ∩ {x | B0 ≤ M (SL2.aSL (j : ℝ) • s x) / ℓe (Dl.qc (SL2.aSL (j : ℝ) • s x))}) ≤
      ENNReal.ofReal (Real.exp (-δ * B0)) * (η.map fun x => SL2.aSL (-(j : ℝ)) • x) outer := by
  set h : SL(2, ℝ) := SL2.aSL (-(j : ℝ)) with hh
  have hψ : Measurable fun q : I.G.Mt => h • q := (I.G.continuous_smul_const h).measurable
  have hsj : Measurable fun x => SL2.aSL (j : ℝ) • s x :=
    (I.G.continuous_smul_const _).measurable.comp hsm
  have hΛm : Measurable fun x => M (SL2.aSL (j : ℝ) • s x) /
      ℓe (Dl.qc (SL2.aSL (j : ℝ) • s x)) :=
    (hMm.comp hsj).div (hℓm.comp (Dl.measurable_qc.comp hsj))
  set E := inner ∩ {x | B0 ≤ M (SL2.aSL (j : ℝ) • s x) / ℓe (Dl.qc (SL2.aSL (j : ℝ) • s x))}
    with hEdef
  have hE : MeasurableSet E := hin.inter (measurableSet_le measurable_const hΛm)
  have hEo : E ⊆ outer := fun x hx => hio hx.1
  have hsE := hsimg E hE hEo
  have hsO := hsimg outer hout subset_rfl
  have hsI := hsimg inner hin hio
  set P : Set I.G.Mt := (fun q => h • q) ⁻¹' (s '' inner) with hP
  set Q : Set I.G.Mt := (fun q => h • q) ⁻¹' (s '' outer) with hQ
  have hle := lift_box_leQ η I7 e M hMm hcos hcompl ℓe hℓm hℓpos hδ P Q (hψ hsI) (hψ hsO)
    (fun b hb w hw sg hsg => by
      obtain ⟨x, hx, hxw⟩ := hw
      have hw' : I.G.Φ b w = SL2.aSL (j : ℝ) • s x := by
        rw [hxw, hh, aSL_smul_inv3]
      exact hmargin x hx b hb w hw' sg hsg) B0
  rw [← I.G.lift_image_sheet _ s hspr hE hEo hsE, ← I.G.lift_image_sheet _ s hspr hout subset_rfl
    hsO, I.G.lift_map_smul, Measure.map_apply hψ hsE, Measure.map_apply hψ hsO]
  refine le_trans (measure_mono ?_) hle
  rintro q ⟨x, ⟨hxi, hxB⟩, hxq⟩
  have hq : q = SL2.aSL (j : ℝ) • s x := by
    have := congrArg (fun z => SL2.aSL (j : ℝ) • z) hxq
    simp only [hh, aSL_smul_inv3] at this
    exact this.symm
  refine ⟨⟨x, hxi, hxq⟩, ?_⟩
  show B0 ≤ M q / ℓe (Dl.qc q)
  rw [hq]
  exact hxB

/-- **A measurable version of `MQ`**, given the measurability (a.e.) of the scalar coordinate
`cq` of the coset direction (D). -/
noncomputable def MQmes (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (hcq : AEMeasurable (cq Dl e) (I.G.lift η)) (p : I.G.Mt) : ℝ :=
  |hcq.mk _ p| * ΛQ D η p

lemma measurable_MQmes (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (hcq : AEMeasurable (cq Dl e) (I.G.lift η)) : Measurable (MQmes D η e hcq) :=
  (continuous_abs.measurable.comp hcq.measurable_mk).mul (measurable_ΛQ D η)

lemma MQmes_nonneg (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (hcq : AEMeasurable (cq Dl e) (I.G.lift η)) (p : I.G.Mt) : 0 ≤ MQmes D η e hcq p :=
  mul_nonneg (abs_nonneg _) (Lexp_nonneg _ _ _)

lemma ae_MQmes_eq (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (hcq : AEMeasurable (cq Dl e) (I.G.lift η)) :
    ∀ᵐ p ∂(I.G.lift η), MQmes D η e hcq p = MQ D η e p := by
  filter_upwards [hcq.ae_eq_mk] with p hp
  simp only [MQmes, MQ, hp]

/-- **`Lemma716Q` from the vanishing of the multiplier per unit of the coset direction** (tex
2634, 2657: "Hence the multiplier is trivial"): at almost every point of almost every nonzero
chosen leaf the center is good, linked, and carries the multiplier `0`, which is `|λ|` by
`abs_lam_eqQ`. -/
theorem lemma716Q_of_M (I7 : Sec7Inputs I.G) [IsFiniteMeasure η]
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (hcase : I.CaseAt (· ∈ ScalSetQ D e η) η) (hgood : ∀ᵐ p ∂(I.G.lift η), Dl.Good η p)
    (M : I.G.Mt → ℝ) (hM : ∀ᵐ p ∂(I.G.lift η), M p = MQ D η e p)
    (hM0 : ∀ᵐ p ∂(I.G.lift η), M p = 0) : Lemma716Q Dl η e := by
  have hP : ∀ᵐ p ∂(I.G.lift η), (I.G.comp p ∈ I.G.completeC → p ∈ ScalSetQ D e η) ∧
      Dl.Good η p ∧ M p = MQ D η e p ∧ M p = 0 := by
    filter_upwards [hcase, hgood, hM, hM0] with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  filter_upwards [ae_leaf_of_ae_lift η I7 hP] with b hb hbc
  filter_upwards [hb hbc] with a ha hL0 lam hlam
  have hcompΦ : ∀ w, I.G.comp (I.G.Φ b w) = b := I.G.comp_Φ b hbc
  have hcarr : ∀ᵐ w ∂(secL Dl η b a), qpS Dl b w = a := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Dl.secLeafC_compl_null η I7 hbc a)]
      with w hw
    by_contra h
    exact hw h
  have : (ae (secL Dl η b a)).NeBot := ae_neBot.2 hL0
  obtain ⟨w, ⟨hsc, hG, hMw, hM0w⟩, hwa⟩ := (ha.and hcarr).exists
  have hq : Dl.qc (I.G.Φ b w) = (b, a) := by rw [qc_Φ Dl hbc w, hwa]
  have hlk : LinkQ D e (I.G.Φ b w) := (hsc (by rw [hcompΦ]; exact hbc)).2
    (by rw [hcompΦ]; exact hbc)
  have h := abs_lam_eqQ D η I7 e hbc hG hlk (by rw [hq]; exact hL0) lam (by rw [hq]; exact hlam)
  rw [← hMw, hM0w] at h
  exact abs_eq_zero.1 h

end Mult

end BoxQ
end RationalBilliards
