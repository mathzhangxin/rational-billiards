/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.SectionMapExpands
import RationalBilliards.Sec10_Mixed.PatchesFromEnlargedPlaques

/-!
# The enlarged sections and the enlarged cubes as plaque atlases

Paper, tex 4111–4132, 4247–4262, 4279–4288. Lemma 8.5 and the explicit Borel partner
(`Sat15Com.Lem85`, `Sat15Com.PhiB`) are statements on a plaque atlas.

* `extAtl`: a Borel family of affine frames, on a Borel set of labels, as a plaque atlas (the other
  labels, which are never used, lie on the incomplete component or read a point as a base point);
* `atlB`: the enlarged sections `D̃` of the plaque labels, with the coordinates `(z, s)` of
  `Sat15Mix.evB` (base point `+ L 𝖴 z + s (v̂ + z₀)`);
* `atlE`: the enlarged cubes, with their cube coordinate;
* `ev_glob_mix`, `rowX_glob_mix`, `planeX_glob_mix`: the cube of a label is a cube of the section of
  its plaque label;
* `partner_mix`: the partner equation on the enlarged sections gives it on the enlarged cubes.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Com

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix Sat10Inc
  GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- an injective matrix, for the labels that are never used -/
def junkM (n q : ℕ) : Matrix (Fin n) (Fin q) ℝ := fun i k => if (i : ℕ) = k then 1 else 0

lemma junkM_inj {n q : ℕ} (h : q ≤ n) : Function.Injective (junkM n q).mulVec := by
  intro x y hxy
  funext k
  have h1 := congrFun hxy ⟨k, k.2.trans_le h⟩
  have e : ∀ z : Fin q → ℝ, (junkM n q *ᵥ z) ⟨k, k.2.trans_le h⟩ = z k := fun z => by
    simp only [mulVec, dotProduct, junkM]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      have : (k : ℕ) ≠ b := fun h' => hb (Fin.ext h'.symm)
      simp [this]
    · simp
  rwa [e, e] at h1

section Ext

variable (D : AtlasData I.G lab Wst p) {𝒞 : Type} [MeasurableSpace 𝒞] [TopologicalSpace 𝒞]
  [PolishSpace 𝒞] [BorelSpace 𝒞] [Nonempty 𝒞] {q : ℕ}

open Classical in
/-- the component of a label of `extAtl` -/
noncomputable def extC (cm : 𝒞 → I.G.Cmp) (Gs : Set 𝒞)
    (a : Bool × 𝒞 × ℝ × (Fin (I.G.V.dV - 1) → ℝ)) : I.G.Cmp :=
  if a.1 = true then (if a.2.1 ∈ Gs then cm a.2.1 else D.b₀)
    else cmpDec I.G D.hstd D.b₀ a.2.2.1

/-- the base point of a label of `extAtl` -/
def extW (w : 𝒞 → Fin (I.G.V.dV - 1) → ℝ)
    (a : Bool × 𝒞 × ℝ × (Fin (I.G.V.dV - 1) → ℝ)) : Fin (I.G.V.dV - 1) → ℝ :=
  if a.1 = true then w a.2.1 else a.2.2.2

open Classical in
/-- the directions of a label of `extAtl` -/
noncomputable def extM (M : 𝒞 → Matrix (Fin (I.G.V.dV - 1)) (Fin q) ℝ) (Gs : Set 𝒞)
    (a : Bool × 𝒞 × ℝ × (Fin (I.G.V.dV - 1) → ℝ)) : Matrix (Fin (I.G.V.dV - 1)) (Fin q) ℝ :=
  if a.1 = true ∧ a.2.1 ∈ Gs then M a.2.1 else junkM _ _

omit [TopologicalSpace 𝒞] [PolishSpace 𝒞] [BorelSpace 𝒞] [Nonempty 𝒞] in
lemma measurable_extC {cm : 𝒞 → I.G.Cmp} (hcm : Measurable cm) {Gs : Set 𝒞}
    (hGs : MeasurableSet Gs) : Measurable (extC D cm Gs) := by
  classical
  exact Measurable.ite (measurable_fst (measurableSet_singleton true))
    (Measurable.ite (measurable_snd.fst hGs) (hcm.comp measurable_snd.fst) measurable_const)
    ((measurable_cmpDec I.G D.hstd D.b₀).comp measurable_snd.snd.fst)

omit [TopologicalSpace 𝒞] [PolishSpace 𝒞] [BorelSpace 𝒞] [Nonempty 𝒞] in
lemma measurable_extM {M : 𝒞 → Matrix (Fin (I.G.V.dV - 1)) (Fin q) ℝ} (hM : Measurable M)
    {Gs : Set 𝒞} (hGs : MeasurableSet Gs) : Measurable (extM (I := I) M Gs) := by
  classical
  exact Measurable.ite ((measurable_fst (measurableSet_singleton true)).inter
    (measurable_snd.fst hGs)) (hM.comp measurable_snd.fst) measurable_const

/-- **a Borel family of affine frames as a plaque atlas**: `cm` the component, `w` the base point,
`M` the directions of a label, injective on the Borel set `Gs` of the genuine labels -/
noncomputable def extAtl (hq : q ≤ I.G.V.dV - 1) {cm : 𝒞 → I.G.Cmp} (hcm : Measurable cm)
    {w : 𝒞 → Fin (I.G.V.dV - 1) → ℝ} (hw : Measurable w)
    {M : 𝒞 → Matrix (Fin (I.G.V.dV - 1)) (Fin q) ℝ} (hM : Measurable M) {Gs : Set 𝒞}
    (hGs : MeasurableSet Gs) (hinj : ∀ c ∈ Gs, Function.Injective (M c).mulVec) :
    PlaqueAtlas I.G (fun _ => ⊤) q where
  𝒜 := Bool × 𝒞 × ℝ × (Fin (I.G.V.dV - 1) → ℝ)
  cmp := extC D cm Gs
  hcmp := measurable_extC D hcm hGs
  w₀ := extW w
  Lsec a := (extM M Gs a).mulVecLin
  hLinj a := by
    classical
    show Function.Injective (extM M Gs a).mulVec
    unfold extM
    split_ifs with h
    · exact hinj _ h.2
    · exact junkM_inj hq
  hev := by
    refine D.hj.comp (((measurable_extC D hcm hGs).comp measurable_fst).prodMk
      (Measurable.add ?_ ?_))
    · exact Measurable.ite (measurable_fst.fst (measurableSet_singleton true))
        (hw.comp measurable_fst.snd.fst) measurable_fst.snd.snd.snd
    · exact CoordData.measurable_mulVec_gen ((measurable_extM hM hGs).comp measurable_fst)
        measurable_snd
  rd q' := ((false, Classical.arbitrary 𝒞, cmpCode I.G D.hstd (I.G.comp q'), D.wq q'), 0)
  hrd := (measurable_const.prodMk (measurable_const.prodMk (((measurable_cmpCode I.G D.hstd).comp
    I.G.measurable_comp).prodMk D.measurable_wq))).prodMk measurable_const
  hrd_ev q' hq' := by
    have h1 : extC D cm Gs (false, Classical.arbitrary 𝒞, cmpCode I.G D.hstd (I.G.comp q'),
        D.wq q') = I.G.comp q' := cmpDec_cmpCode I.G D.hstd D.b₀ _
    refine ⟨h1, ?_⟩
    rw [h1, map_zero, add_zero]
    exact EnlIn.Φ_wq D hq'
  out := ((false, Classical.arbitrary 𝒞, cmpCode I.G D.hstd D.b₀, 0), 0)
  hout := by
    have h1 : extC D cm Gs (false, Classical.arbitrary 𝒞, cmpCode I.G D.hstd D.b₀, 0) = D.b₀ :=
      cmpDec_cmpCode I.G D.hstd D.b₀ _
    rw [h1]; exact D.hb₀

variable {D} {hq : q ≤ I.G.V.dV - 1} {cm : 𝒞 → I.G.Cmp} {hcm : Measurable cm}
  {w : 𝒞 → Fin (I.G.V.dV - 1) → ℝ} {hw : Measurable w}
  {M : 𝒞 → Matrix (Fin (I.G.V.dV - 1)) (Fin q) ℝ} {hM : Measurable M} {Gs : Set 𝒞}
  {hGs : MeasurableSet Gs} {hinj : ∀ c ∈ Gs, Function.Injective (M c).mulVec}

/-- the genuine label `c` in the atlas -/
def trL (c : 𝒞) : Bool × 𝒞 × ℝ × (Fin (I.G.V.dV - 1) → ℝ) := (true, c, 0, 0)

lemma measurable_trL : Measurable (trL (I := I) : 𝒞 → _) :=
  measurable_const.prodMk (measurable_id.prodMk measurable_const)

lemma cmp_ext {c : 𝒞} (hc : c ∈ Gs) :
    (extAtl D hq hcm hw hM hGs hinj).cmp (trL (I := I) c) = cm c := by
  show extC D cm Gs (true, c, 0, 0) = _
  simp [extC, hc]

lemma ev_ext {c : 𝒞} (hc : c ∈ Gs) (x : Fin q → ℝ) :
    (extAtl D hq hcm hw hM hGs hinj).plaqueEv (trL (I := I) c, x) =
      I.G.Φ (cm c) (w c + M c *ᵥ x) := by
  show I.G.Φ (extC D cm Gs (true, c, 0, 0)) (extW w (true, c, 0, 0) +
    (extM M Gs (true, c, 0, 0)).mulVecLin x) = _
  simp [extC, extW, extM, hc]

/-- a label is complete exactly when it is genuine, if the genuine ones are -/
lemma cmpl_ext (h : ∀ c ∈ Gs, cm c ∈ I.G.completeC) {c : 𝒞} :
    (extAtl D hq hcm hw hM hGs hinj).cmp (trL (I := I) c) ∈ I.G.completeC ↔ c ∈ Gs := by
  classical
  by_cases hc : c ∈ Gs
  · rw [cmp_ext hc]; exact ⟨fun _ => hc, fun _ => h c hc⟩
  · refine ⟨fun h' => absurd ?_ D.hb₀, fun h' => absurd h' hc⟩
    have e : (extAtl D hq hcm hw hM hGs hinj).cmp (trL (I := I) c) = D.b₀ := by
      show extC D cm Gs (true, c, 0, 0) = _
      simp [extC, hc]
    rwa [e] at h'

end Ext

/-! ## The two enlarged atlases -/

section Mix

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (GD : GeomData I) (Pc : CaseParam.PCoord I (Lbl I) dw dq)
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)

/-- the frame of the enlarged section of a plaque label: `L 𝖴`, then the direction `v̂ + z₀` (tex
4117) -/
noncomputable def MB (b : Code I.G) : Matrix (Fin (I.G.V.dV - 1)) (Fin (p + 1)) ℝ :=
  (Matrix.of (Fin.snoc (α := fun _ => Fin (I.G.V.dV - 1) → ℝ) (fun k => D.L • D.frm b k)
    (eB D Wf Pc.D (DmL Pc.D lq hlq Bq) (0, b)))).transpose

/-- the plaque labels with a genuine enlarged section -/
def GsB : Set (Code I.G) :=
  {b | D.cmpOf b ∈ I.G.completeC ∧
    0 < Real.sqrt (resid (D.frm b) (eB D Wf Pc.D (DmL Pc.D lq hlq Bq) (0, b)) ⬝ᵥ
      resid (D.frm b) (eB D Wf Pc.D (DmL Pc.D lq hlq Bq) (0, b)))}

lemma MB_mulVec (b : Code I.G) (t : Fin (p + 1) → ℝ) :
    MB D Wf Pc hlq Bq b *ᵥ t = D.Lsec b (fun k => t k.castSucc) +
      t (Fin.last p) • eB D Wf Pc.D (DmL Pc.D lq hlq Bq) (0, b) := by
  ext i
  simp only [MB, mulVec, dotProduct, transpose_apply, of_apply, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D.Lsec_apply,
    Finset.sum_apply, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · ring

include GD in
lemma measurable_eB0 : Measurable fun b : Code I.G =>
    eB D Wf Pc.D (DmL Pc.D lq hlq Bq) ((0, b) : ℕ × (atl D Wf).𝒜) :=
  (measurable_eB D Wf Pc hlq Bq GD).comp measurable_prodMk_left

include GD in
lemma measurable_MB : Measurable (MB D Wf Pc hlq Bq) := by
  refine Measurable.of_eval_matrix _ fun i k => ?_
  refine Fin.lastCases ?_ (fun k => ?_) k
  · have h : Measurable fun b : Code I.G =>
        eB D Wf Pc.D (DmL Pc.D lq hlq Bq) ((0, b) : ℕ × (atl D Wf).𝒜) i :=
      (measurable_pi_apply i).comp (measurable_eB0 D Wf GD Pc hlq Bq)
    have e : (fun b : Code I.G => MB D Wf Pc hlq Bq b i (Fin.last p)) = fun b =>
        eB D Wf Pc.D (DmL Pc.D lq hlq Bq) ((0, b) : ℕ × (atl D Wf).𝒜) i := by
      funext b; simp [MB]
    rw [e]; exact h
  · have h : Measurable fun b => D.L * D.frm b k i :=
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp D.measurable_frm)).const_mul _
    simpa [MB] using h

include GD in
lemma measurableSet_GsB : MeasurableSet (GsB D Wf Pc hlq Bq) := by
  have hr := measurable_resid D.measurable_frm (measurable_eB0 D Wf GD Pc hlq Bq)
  exact (D.measurable_cmpOf I.G.measurableSet_completeC).inter (measurableSet_lt
    (measurable_const (a := (0 : ℝ)))
      (Real.continuous_sqrt.measurable.comp (Sat8Rel.measurable_dotP hr hr)))

lemma MB_inj {b : Code I.G} (hb : b ∈ GsB D Wf Pc hlq Bq) :
    Function.Injective (MB D Wf Pc hlq Bq b).mulVec := by
  set f := D.frm b with hf
  set e := eB D Wf Pc.D (DmL Pc.D lq hlq Bq) ((0, b) : ℕ × (atl D Wf).𝒜) with he
  have ho : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0 := D.F.orth (D.lbl b) (D.cmpOf b)
  have hr : 0 < resid f e ⬝ᵥ resid f e := Real.sqrt_pos.1 hb.2
  refine (injective_iff_map_eq_zero (MB D Wf Pc hlq Bq b).mulVecLin).2 fun t ht => ?_
  have ht' : D.L • ∑ k, t k.castSucc • f k + t (Fin.last p) • e = 0 := by
    rw [← D.Lsec_apply b, ← MB_mulVec]; exact ht
  have h1 : t (Fin.last p) = 0 := by
    have h2 := congrArg (fun v => v ⬝ᵥ resid f e) ht'
    have h3 : ∀ k, f k ⬝ᵥ resid f e = 0 := fun k => dot_resid ho e k
    have h4 : e ⬝ᵥ resid f e = resid f e ⬝ᵥ resid f e := by
      have h5 : e = resid f e + ∑ k, (f k ⬝ᵥ e) • f k := by unfold resid; abel
      have h6 := congrArg (fun v => v ⬝ᵥ resid f e) h5
      simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, h3, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, add_zero] at h6
      exact h6
    simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, h3, h4, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, zero_add, zero_dotProduct] at h2
    exact (mul_eq_zero.1 h2).resolve_right hr.ne'
  have h2 : ∀ k : Fin p, t k.castSucc = 0 := fun k => by
    rw [h1, zero_smul, add_zero] at ht'
    have h3 := congrArg (fun v => f k ⬝ᵥ v) ((smul_eq_zero.1 ht').resolve_left D.hL.ne')
    simpa [dotProduct_sum, dotProduct_smul, ho] using h3
  funext k
  refine Fin.lastCases h1 h2 k

/-- **the enlarged sections `D̃` of the plaque labels as a plaque atlas** (D; tex 4111–4132) -/
noncomputable def atlB (hp1 : p + 1 ≤ I.G.V.dV - 1) : PlaqueAtlas I.G (fun _ => ⊤) (p + 1) :=
  extAtl D hp1 D.measurable_cmpOf (w := fun b : Code I.G => b.2.1) measurable_snd.fst
    (measurable_MB D Wf GD Pc hlq Bq) (measurableSet_GsB D Wf GD Pc hlq Bq)
    (fun _ h => MB_inj D Wf Pc hlq Bq h)

/-- the frame of an enlarged cube -/
noncomputable def ME (Lq : ℝ) (v : ELab I p) : Matrix (Fin (I.G.V.dV - 1)) (Fin (p + 1)) ℝ :=
  (Matrix.of fun k => Lq • v.2.2.1 k).transpose

lemma ME_mulVec (Lq : ℝ) (v : ELab I p) (t : Fin (p + 1) → ℝ) :
    ME Lq v *ᵥ t = sh v.2.2.1 Lq t := by
  ext i
  simp only [ME, mulVec, dotProduct, transpose_apply, of_apply, sh, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma measurable_ME (Lq : ℝ) : Measurable (ME (I := I) (p := p) Lq) := by
  refine Measurable.of_eval_matrix _ fun i k => ?_
  have h0 : Measurable fun v : ELab I p => v.2.2.1 := measurable_snd.snd.fst
  have h : Measurable fun v : ELab I p => Lq * v.2.2.1 k i :=
    ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp h0)).const_mul _
  simpa [ME] using h

/-- the genuine labels of enlarged cubes (`Sat15Mix.GenE`; the visit plays no role) -/
def GsE : Set (ELab I p) := {v | ((0, v) : ℕ × ELab I p) ∈ GenE D Wf Pc.D (DmL Pc.D lq hlq Bq)}

include GD in
lemma measurableSet_GsE : MeasurableSet (GsE (p := p) D Wf Pc hlq Bq) :=
  measurable_prodMk_left (measurableSet_GenE D Wf Pc hlq Bq GD)

variable {D Wf Pc hlq Bq}

/-- the frame of a genuine enlarged cube is orthonormal -/
lemma GsE_orth {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq) (k l : Fin (p + 1)) :
    v.2.2.1 k ⬝ᵥ v.2.2.1 l = if k = l then 1 else 0 := by
  obtain ⟨-, h2, h3, -, h5⟩ := hv
  have ho : ∀ k l, frL v k ⬝ᵥ frL v l = if k = l then 1 else 0 := by
    rw [← h3]; exact D.F.orth _ _
  have hr : resid (frL v) v.2.2.2.2 ≠ 0 := fun h => by
    have h6 : 0 < Real.sqrt (resid (frL v) v.2.2.2.2 ⬝ᵥ resid (frL v) v.2.2.2.2) := h5
    rw [h] at h6; simp at h6
  have h7 : v.2.2.1 = frPlus (frL v) v.2.2.2.2 := h2
  rw [h7]
  exact frPlus_orth ho hr k l

lemma ME_inj {Lq : ℝ} (hLq : 0 < Lq) {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq) :
    Function.Injective (ME Lq v).mulVec := by
  refine (injective_iff_map_eq_zero (ME Lq v).mulVecLin).2 fun t ht => ?_
  have ht' : sh v.2.2.1 Lq t = 0 := by rw [← ME_mulVec]; exact ht
  funext k
  have h3 := congrArg (fun u => v.2.2.1 k ⬝ᵥ u) ((smul_eq_zero.1 ht').resolve_left hLq.ne')
  simpa [dotProduct_sum, dotProduct_smul, GsE_orth hv] using h3

variable (D Wf Pc hlq Bq)

/-- **the enlarged cubes as a plaque atlas** (D; tex 4279) -/
noncomputable def atlE (hp1 : p + 1 ≤ I.G.V.dV - 1) {Lq : ℝ} (hLq : 0 < Lq) :
    PlaqueAtlas I.G (fun _ => ⊤) (p + 1) :=
  extAtl D hp1 (cm := cmpL (D := D)) ((measurable_cmpDec I.G D.hstd D.b₀).comp measurable_fst)
    (w := fun v : ELab I p => v.2.1) measurable_snd.fst (measurable_ME Lq)
    (measurableSet_GsE D Wf GD Pc hlq Bq) (fun _ h => ME_inj hLq h)

/-! ## The cube of a label is a cube of the section of its plaque label -/

variable {D Wf GD Pc hlq Bq} {hp1 : p + 1 ≤ I.G.V.dV - 1} {hlab : Measurable lab} {Lq : ℝ}
  {hLq : 0 < Lq}

lemma GsB_of_GsE {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq) :
    alC (D := D) v ∈ GsB D Wf Pc hlq Bq := by
  obtain ⟨h1, -, h3, h4, h5⟩ := hv
  refine ⟨h1, ?_⟩
  have h4' : eB D Wf Pc.D (DmL Pc.D lq hlq Bq) (0, alC (D := D) v) = v.2.2.2.2 := h4
  rw [h3, h4']; exact h5

lemma cmp_atlB {b : Code I.G} (hb : b ∈ GsB D Wf Pc hlq Bq) :
    (atlB D Wf GD Pc hlq Bq hp1).cmp (trL (I := I) b) = D.cmpOf b := cmp_ext hb

lemma cmpl_atlE {v : ELab I p} :
    (atlE D Wf GD Pc hlq Bq hp1 hLq).cmp (trL (I := I) v) ∈ I.G.completeC ↔
      v ∈ GsE D Wf Pc hlq Bq :=
  cmpl_ext fun _ (h : _ ∈ GsE D Wf Pc hlq Bq) => h.1

lemma cmpl_atlB {b : Code I.G} :
    (atlB D Wf GD Pc hlq Bq hp1).cmp (trL (I := I) b) ∈ I.G.completeC ↔
      b ∈ GsB D Wf Pc hlq Bq :=
  cmpl_ext fun _ (h : _ ∈ GsB D Wf Pc hlq Bq) => h.1

/-- the points of `atlB` are those of the enlarged section -/
lemma ev_atlB {b : Code I.G} (hb : b ∈ GsB D Wf Pc hlq Bq) (t : Fin (p + 1) → ℝ) :
    (atlB D Wf GD Pc hlq Bq hp1).plaqueEv (trL (I := I) b, t) =
      evB D Wf Pc.D (DmL Pc.D lq hlq Bq) (0, b) t := by
  refine (ev_ext hb t).trans ?_
  rw [MB_mulVec, ← add_assoc]
  rfl

/-- the points of `atlE` are those of the reading by the enlarged cubes -/
lemma ev_atlE {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq) (x : Fin (p + 1) → ℝ) :
    (atlE D Wf GD Pc hlq Bq hp1 hLq).plaqueEv (trL (I := I) v, x) =
      (RdE D GD hlab Pc hlq Bq hLq).ev (v, x) := by
  refine (ev_ext hv x).trans ?_
  rw [ME_mulVec]
  rfl

/-- the coordinate of a point of the cube `v` in the enlarged section -/
noncomputable def toS (D : AtlasData I.G lab Wst p) (GD : GeomData I)
    (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) {Lq : ℝ} (hLq : 0 < Lq) (v : ELab I p)
    (x : Fin (p + 1) → ℝ) : Fin (p + 1) → ℝ :=
  (enlMix D Pc.D (DmL Pc.D lq hlq Bq) (measurable_eMix GD D.hlab Pc (DmL Pc.D lq hlq Bq) hlq)
    hLq).zcC (v, x)

/-- the coordinate in the cube `v` of a point of the enlarged section -/
noncomputable def ofS (D : AtlasData I.G lab Wst p) (GD : GeomData I)
    (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) {Lq : ℝ} (hLq : 0 < Lq) (v : ELab I p)
    (t : Fin (p + 1) → ℝ) : Fin (p + 1) → ℝ :=
  czI D (enlMix D Pc.D (DmL Pc.D lq hlq Bq)
    (measurable_eMix GD D.hlab Pc (DmL Pc.D lq hlq Bq) hlq) hLq) v t

lemma toS_ofS {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq) (t : Fin (p + 1) → ℝ) :
    toS D GD Pc hlq Bq hLq v (ofS D GD Pc hlq Bq hLq v t) = t :=
  zcC_czI (Wf := Wf) (Dl := Pc.D) (Dq := DmL Pc.D lq hlq Bq) _ (a := (0, v)) hv t

/-- **the point of the cube with coordinate `x` is the point of the section with coordinate
`toS x`** (tex 4117–4132) -/
theorem ev_glob_mix {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq) (x : Fin (p + 1) → ℝ) :
    (atlB D Wf GD Pc hlq Bq hp1).plaqueEv (trL (I := I) (alC (D := D) v),
      toS D GD Pc hlq Bq hLq v x) =
        (atlE D Wf GD Pc hlq Bq hp1 hLq).plaqueEv (trL (I := I) v, x) := by
  rw [ev_atlB (GsB_of_GsE hv), ev_atlE (hlab := D.hlab) hv]
  exact (ev_eq_evB (Wf := Wf) (Dl := Pc.D) (Dq := DmL Pc.D lq hlq Bq) (enlMix D Pc.D
    (DmL Pc.D lq hlq Bq) (measurable_eMix GD D.hlab Pc (DmL Pc.D lq hlq Bq) hlq) hLq)
      (a := (0, v)) hv x).symm

lemma rowX_glob_mix {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq) (x : Fin (p + 1) → ℝ) :
    rowX (atlB D Wf GD Pc hlq Bq hp1) (trL (I := I) (alC (D := D) v))
      (toS D GD Pc hlq Bq hLq v x) =
        rowX (atlE D Wf GD Pc hlq Bq hp1 hLq) (trL (I := I) v) x :=
  congrArg (fun q => (I.G.dev q).1) (ev_glob_mix hv x)

lemma rowX_fine_mix {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq) (t : Fin (p + 1) → ℝ) :
    rowX (atlE D Wf GD Pc hlq Bq hp1 hLq) (trL (I := I) v) (ofS D GD Pc hlq Bq hLq v t) =
      rowX (atlB D Wf GD Pc hlq Bq hp1) (trL (I := I) (alC (D := D) v)) t := by
  rw [← rowX_glob_mix hv, toS_ofS hv]

/-- the planes agree -/
theorem planeX_glob_mix {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq) :
    planeX (atlB D Wf GD Pc hlq Bq hp1) (trL (I := I) (alC (D := D) v)) =
      planeX (atlE D Wf GD Pc hlq Bq hp1 hLq) (trL (I := I) v) := by
  unfold planeX
  congr 1
  ext u
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨ofS D GD Pc hlq Bq hLq v t, rowX_fine_mix hv t⟩
  · rintro ⟨x, rfl⟩
    exact ⟨toS D GD Pc hlq Bq hLq v x, rowX_glob_mix hv x⟩

/-- the second rows agree -/
lemma snd_glob_mix {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq) (t x : Fin (p + 1) → ℝ) :
    (I.G.dev ((atlB D Wf GD Pc hlq Bq hp1).plaqueEv (trL (I := I) (alC (D := D) v), t))).2 =
      (I.G.dev ((atlE D Wf GD Pc hlq Bq hp1 hLq).plaqueEv (trL (I := I) v, x))).2 := by
  rw [snd_const ((cmpl_atlB (GD := GD) (hp1 := hp1)).2 (GsB_of_GsE hv)) t
    (toS D GD Pc hlq Bq hLq v x), ev_glob_mix hv]

/-- **the partner equation on the enlarged sections gives it on the enlarged cubes** (tex 2894,
4247–4262): the planes, the second rows and the marked points are the same, only the cube
coordinates differ -/
theorem partner_mix {j : ℕ} {v v' : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq)
    (hv' : v' ∈ GsE D Wf Pc hlq Bq) {Dom Dom' : Set (Fin (p + 1) → ℝ)}
    (hD : ∀ x ∈ Dom, toS D GD Pc hlq Bq hLq v x ∈ Dom')
    {Φ : (Fin (p + 1) → ℝ) → Fin (p + 1) → ℝ} {κ₀ σ : ℝ}
    (h : Partner (atlB D Wf GD Pc hlq Bq hp1) j (trL (I := I) (alC (D := D) v))
      (trL (I := I) (alC (D := D) v')) Dom' Φ κ₀ σ) :
    Partner (atlE D Wf GD Pc hlq Bq hp1 hLq) j (trL (I := I) v) (trL (I := I) v') Dom
      (fun x => ofS D GD Pc hlq Bq hLq v' (Φ (toS D GD Pc hlq Bq hLq v x))) κ₀ σ := by
  obtain ⟨N, Q, PY, h₀, H⟩ := h
  refine ⟨N, Q, PY, h₀, fun x hx => ?_⟩
  obtain ⟨H1, H2, w, H3, H4⟩ := H _ (hD x hx)
  have e := planeX_glob_mix (GD := GD) (hp1 := hp1) (hLq := hLq) hv
  have e' := planeX_glob_mix (GD := GD) (hp1 := hp1) (hLq := hLq) hv'
  have es := snd_glob_mix (GD := GD) (hp1 := hp1) (hLq := hLq) hv 0 0
  rw [ev_glob_mix hv] at H1 H2 H3
  rw [rowX_glob_mix hv] at H3 H4
  refine ⟨⟨?_, H1.le, H1.hN, H1.h0, ?_, H1.proj, ?_, ?_, H1.fix⟩, ⟨H2.small, ?_⟩, w, H3, ?_⟩
  · rw [← e]; exact H1.compl
  · rw [← e, ← e']; exact H1.graph
  · rw [← e]; exact H1.ker
  · rw [← es]; exact H1.im
  · rw [← es]; exact H2.yperp
  · rw [rowX_fine_mix hv', H4, snd_glob_mix (hLq := hLq) hv' _
      (ofS D GD Pc hlq Bq hLq v' (Φ (toS D GD Pc hlq Bq hLq v x)))]

end Mix

end Sat16Com
end RationalBilliards
