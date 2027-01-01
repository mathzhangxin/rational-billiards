/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.StagePlanesTransport

/-!
# The geometry of a plaque label of the mixed case

Section 10 speaks of the objects `D`, `S`, `Q`, `z₀`, `D̃` of a plaque label. `MixGeo` lists their
relations at a point of the marked cover; `labGeo_codeOf` gives them at the plaque label of the
point, which has the same larger coset (`qc_codeOf`). Paper: tex 4100–4141, 4153–4161, 4281–4288,
4130–4132.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  StageIncV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas Sat8Rel Centered
  MixedCoset StageTestsV4 StageGoodBlocks GeomCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- **The facts of the mixed case at a point `q` with the ergodic label `η`**, a theorem at almost
every source and every visit, not an input.  `Dl` the coordinate data of `η`, `Dq` the mixed line,
`W` the stage plane, `top` the case `ℓ = 0`:
* `hc`: the component is complete; `fr`: the frame `(y, A, e, ι_Q)` is direct, orthogonal to `y`,
  and `(y, A)` spans the stage plane (tex 2457–2482);
* `stab`: `S(η) ⊂ W`; `rel`: the line projects nontrivially to `Q` (tex 4104–4105);
* `qK, qS, orth`: `K = S(η) ⊕ Q` and `Q = K ⊖ S(η)` (tex 4103);
* `iso`: `span(W, e) = span(y, S, Ê_{ℓ+1})` is isotropic for the intersection form (the canonical
  flag is isotropic, tex 1698–1731, and `Ê_{ℓ+1}` is orthogonal to both rows, tex 4096);
* `top0`: for `ℓ = 0` the plane `W` is `span(y, S)` (tex 4100–4102 with `Ê_0 = 0`). -/
structure MixGeo (Dl : I.CoordData dw dq) {dq' : ℕ} (Dq : CDQ.CoordDataQ Dl dq')
    (W : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (top : Prop)
    (η : Measure (unitAreaLocus A)) (q : I.G.Mt) : Prop where
  hc : I.G.comp q ∈ I.G.completeC
  fr : FrameAt Dl W q
  stab : I.relStab η ≤ LinearMap.range (Mw Dl q).mulVecLin
  rel : relQ Dq (Dl.qc q) ≠ 0
  qK : ∀ z, Dl.ιQ *ᵥ z ∈ I.G.V.K
  qS : ∀ v ∈ I.G.V.K, ∃ u ∈ I.relStab η, ∃ z, v = u + Dl.ιQ *ᵥ z
  orth : OrthQ I η Dl
  iso : ∀ v ∈ LinearMap.range (Mw Dl q).mulVecLin ⊔ Submodule.span ℝ {Dl.e q},
    ∀ w ∈ LinearMap.range (Mw Dl q).mulVecLin ⊔ Submodule.span ℝ {Dl.e q}, I.G.V.Ωf v w = 0
  top0 : top → LinearMap.range (Mw Dl q).mulVecLin ≤
    I.relStab η ⊔ Submodule.span ℝ {(I.G.dev q).2}

/-- the unit vector `z₀` of a point for the label with data `Dl, Dq` (tex 4110–4111) -/
noncomputable def zU {Dl : I.CoordData dw dq} {dq' : ℕ} (Dq : CDQ.CoordDataQ Dl dq')
    (c : I.G.Cmp × (Fin I.G.V.dV → ℝ)) : Fin I.G.V.dV → ℝ := unitS (relQ Dq c) • relQ Dq c

lemma Mw_congr (Dl : I.CoordData dw dq) {q q' : I.G.Mt} (h : I.G.comp q = I.G.comp q') :
    Mw Dl q = Mw Dl q' := by
  simp only [Mw, I.G.comp_fiber q q' h, Dl.const_A q q' h]

lemma mixU_congr {Dl : I.CoordData dw dq} {dq' : ℕ} (Dq : CDQ.CoordDataQ Dl dq') {q q' : I.G.Mt}
    (h : Dl.qc q = Dl.qc q') : mixU Dq q = mixU Dq q' := by
  have h1 : I.G.comp q = I.G.comp q' := congrArg Prod.fst h
  show unitS (relQ Dq (Dl.qc q)) • (Dl.e q + Dl.ιQ *ᵥ Dq.lq (Dl.qc q)) = _
  rw [h, Dl.const_e q q' h1]; rfl

namespace MixGeo

variable {Dl : I.CoordData dw dq} {dq' : ℕ} {Dq : CDQ.CoordDataQ Dl dq'}
  {W : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {top : Prop}
  {η : Measure (unitAreaLocus A)} {q : I.G.Mt}

/-- the facts depend on the larger coset only -/
theorem congr (H : MixGeo Dl Dq W top η q) {q' : I.G.Mt} (h : Dl.qc q = Dl.qc q') :
    MixGeo Dl Dq W top η q' := by
  have h1 : I.G.comp q = I.G.comp q' := congrArg Prod.fst h
  have h2 := I.G.comp_fiber q q' h1
  have h3 := Mw_congr Dl h1
  refine ⟨h1 ▸ H.hc, ⟨?_, ?_, ?_⟩, h3 ▸ H.stab, h ▸ H.rel, H.qK, H.qS, H.orth, ?_, ?_⟩
  · have := H.fr.1
    rwa [Full, Dl.Z_eq_of_comp h1] at this
  · have := H.fr.2.1
    rwa [Dl.Z_eq_of_comp h1, h2] at this
  · rw [← h1, ← h3]; exact H.fr.2.2
  · rw [← h3, ← Dl.const_e q q' h1]; exact H.iso
  · rw [← h3, ← h2]; exact H.top0

/-- **`|z₀| = 1`** (tex 4111) -/
theorem eucl_zU (H : MixGeo Dl Dq W top η q) : eucl (zU Dq (Dl.qc q)) = 1 := eucl_relU Dq H.rel

lemma zU_eq (c : I.G.Cmp × (Fin I.G.V.dV → ℝ)) :
    zU Dq c = Dl.ιQ *ᵥ (unitS (relQ Dq c) • Dq.lq c) := by
  rw [zU, Sat11Mix.relQ, Matrix.mulVec_smul]

/-- `z₀ ∈ K` -/
theorem zU_mem (H : MixGeo Dl Dq W top η q) (c) : zU Dq c ∈ I.G.V.K := by
  rw [zU_eq]; exact H.qK _

/-- `z₀ ⟂ S` -/
theorem zU_perp (H : MixGeo Dl Dq W top η q) (c) {v : Fin I.G.V.dV → ℝ} (hv : v ∈ I.relStab η) :
    zU Dq c ⬝ᵥ v = 0 := by
  rw [zU_eq, dotProduct_comm]; exact H.orth v hv _

/-- `v̂ + z₀ = e/|ι_Q lq| + z₀` -/
lemma mixU_split (q : I.G.Mt) : mixU Dq q =
    unitS (relQ Dq (Dl.qc q)) • Dl.e q + zU Dq (Dl.qc q) := mixU_eq Dq q

/-- a vector of `K` is orthogonal to everything -/
lemma form_K {v : Fin I.G.V.dV → ℝ} (hv : v ∈ I.G.V.K) (u : Fin I.G.V.dV → ℝ) :
    I.G.V.Ωf v u = 0 := by
  rw [VModel.Ωf_apply]
  have : I.G.V.absP v = 0 := hv
  rw [this, zero_dotProduct]

/-- `W` is orthogonal to `y` -/
theorem Mw_y (H : MixGeo Dl Dq W top η q) (u) : I.G.V.Ωf (Mw Dl q *ᵥ u) (I.G.dev q).2 = 0 := by
  rw [Mw_mulVec_eq_Z]; exact H.fr.2.1 _

/-- `v̂ + z₀` is orthogonal to `y` -/
theorem mixU_y (H : MixGeo Dl Dq W top η q) : I.G.V.Ωf (mixU Dq q) (I.G.dev q).2 = 0 := by
  rw [mixU, mixQ_eq_Z, map_smul, LinearMap.smul_apply, H.fr.2.1, smul_zero]

/-- **a vector of `span(W, e) + K` orthogonal to one row of the enlarged section is orthogonal to
the
whole plane** `ℝ x + W + ℝ (v̂ + z₀)` (tex 4218, 4252: "both terms kill `Ê_ℓ`"; the mixed vector) -/
theorem perp_all (H : MixGeo Dl Dq W top η q) {v k x' : Fin I.G.V.dV → ℝ} (hk : k ∈ I.G.V.K)
    {u : Fin (dw + 1) → ℝ} {c : ℝ} (hv : v = Mw Dl q *ᵥ u + c • Dl.e q + k)
    {t₁ c₁ : ℝ} {u₁ : Fin (dw + 1) → ℝ} (ht₁ : t₁ ≠ 0)
    (hx' : x' = t₁ • (I.G.dev q).1 + Mw Dl q *ᵥ u₁ + c₁ • mixU Dq q) (h0 : I.G.V.Ωf v x' = 0)
    (t₂ c₂ : ℝ) (u₂ : Fin (dw + 1) → ℝ) :
    I.G.V.Ωf v (t₂ • (I.G.dev q).1 + Mw Dl q *ᵥ u₂ + c₂ • mixU Dq q) = 0 := by
  have hk2 : ∀ w k' : Fin I.G.V.dV → ℝ, k' ∈ I.G.V.K → I.G.V.Ωf w k' = 0 := fun w k' hk' => by
    rw [I.Ωf_anti, form_K hk', neg_zero]
  have key : ∀ (c' : ℝ) (u' : Fin (dw + 1) → ℝ), I.G.V.Ωf v (Mw Dl q *ᵥ u' + c' • mixU Dq q) = 0 :=
    fun c' u' => by
      have h1 := H.iso (Mw Dl q *ᵥ u + c • Dl.e q)
        (Submodule.add_mem_sup ⟨u, rfl⟩ (Submodule.smul_mem _ _
          (Submodule.mem_span_singleton_self _)))
        (Mw Dl q *ᵥ u' + (c' * unitS (relQ Dq (Dl.qc q))) • Dl.e q)
        (Submodule.add_mem_sup ⟨u', rfl⟩ (Submodule.smul_mem _ _
          (Submodule.mem_span_singleton_self _)))
      have e : Mw Dl q *ᵥ u' + c' • mixU Dq q = (Mw Dl q *ᵥ u' +
          (c' * unitS (relQ Dq (Dl.qc q))) • Dl.e q) + c' • zU Dq (Dl.qc q) := by
        rw [mixU_split, smul_add, smul_smul, add_assoc]
      rw [e, map_add, hk2 _ _ (I.G.V.K.smul_mem _ (H.zU_mem _)), add_zero, hv,
        map_add I.G.V.Ωf _ k, LinearMap.add_apply, h1, form_K hk, add_zero]
  have h2 : I.G.V.Ωf v (I.G.dev q).1 = 0 := by
    rw [hx', add_assoc, map_add, key, add_zero, map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left ht₁
  rw [add_assoc, map_add, key, map_smul, h2, smul_zero, add_zero]

/-- **the larger coset of a point in the enlarged section** (tex 4117–4119, 4130–4132): a point of
the same component whose first row is in `ℝ x + W + ℝ (v̂ + z₀)` has the same larger coset -/
theorem qc_eq (H : MixGeo Dl Dq W top η q) {q' : I.G.Mt} (hc : I.G.comp q' = I.G.comp q)
    {t c : ℝ} {u : Fin (dw + 1) → ℝ}
    (h : (I.G.dev q').1 = t • (I.G.dev q).1 + Mw Dl q *ᵥ u + c • mixU Dq q) :
    Dl.qc q' = Dl.qc q := by
  have hc' : I.G.comp q' ∈ I.G.completeC := hc ▸ H.hc
  have hy := I.G.comp_fiber q' q hc
  have ht : t = 1 := by
    have h1 := area_one hc'
    rw [h, hy] at h1
    simpa [H.Mw_y, H.mixU_y, area_one H.hc] using h1
  have h2 : Dl.Mm q *ᵥ (I.G.dev q').1 = Dl.Mm q *ᵥ (I.G.dev q).1 := by
    rw [h, ht, one_smul, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Mw_mulVec_eq_Z,
      mixU, mixQ_eq_Z, Matrix.mulVec_smul, Dl.Mm_Z_mulVec H.fr.1, Dl.Mm_Z_mulVec H.fr.1]
    simp
  exact Prod.ext hc (by
    show Dl.Mm q' *ᵥ (I.G.dev q').1 = Dl.Mm q *ᵥ (I.G.dev q).1
    rw [Dl.Mm_eq_of_comp hc, h2])

end MixGeo

/-! ## 2. The plaque labels -/

section Label

variable {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ} (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (top : Prop)

/-- the base point of a plaque label -/
noncomputable def lbase (a : ℕ × (atl D Wf).𝒜) : I.G.Mt := (atl D Wf).plaqueEv (a.2, 0)

/-- **the ergodic label and the larger coset of a plaque label**: the data on which
`z₀`, `v̂`, `S`, `Q` depend (tex 4281–4288: "All these are functions of the two labels at the
prescribed integer time … constant on the enlarged source section") -/
noncomputable def secC (a : ℕ × (atl D Wf).𝒜) : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) :=
  (D.lbl a.2, (Dl (D.lbl a.2)).qc (lbase D Wf a))

/-- the facts at the base point of a plaque label -/
def LabGeo (a : ℕ × (atl D Wf).𝒜) : Prop :=
  MixGeo (Dl (D.lbl a.2)) (Dq (D.lbl a.2)) (Wst (D.lbl a.2)) top (D.lbl a.2) (lbase D Wf a)

/-- the facts at a point, with the ergodic label of the point -/
def PtGeo (Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (q : I.G.Mt) : Prop :=
  MixGeo (Dl (lab (I.G.pr q))) (Dq (lab (I.G.pr q))) (Wst (lab (I.G.pr q))) top (lab (I.G.pr q)) q

variable {D Wf Dl Dq top}

/-- the base point is in the component of the label, also for the values of the atlas outside the
complete components -/
lemma comp_lbase {a : ℕ × (atl D Wf).𝒜} (h : D.cmpOf a.2 ∈ I.G.completeC) :
    I.G.comp (lbase D Wf a) = D.cmpOf a.2 := I.G.comp_Φ _ h _

/-- **the plaque label of a point has the larger coset of the point** (tex 4117–4119) -/
theorem qc_codeOf {q : I.G.Mt} (H : PtGeo Dl Dq top Wst lab q) (hp : p = dw + 1) (j : ℕ) :
    (Dl (lab (I.G.pr q))).qc (lbase D Wf (j, D.codeOf q)) = (Dl (lab (I.G.pr q))).qc q := by
  have hv : sh (D.frq q) D.L (D.zq q) ∈ Wst (lab (I.G.pr q)) (I.G.comp q) :=
    sh_mem D ((H.fr.finrank H.hc).trans hp.symm) _
  have h1 := H.fr.qc_add H.hc (Dq (lab (I.G.pr q))) (Submodule.mem_sup_left hv)
    (D.codeOf q).2.1
  have hw : (D.codeOf q).2.1 + sh (D.frq q) D.L (D.zq q) = D.wq q := D.w0q_add
  rw [hw, EnlIn.Φ_wq D H.hc] at h1
  rw [h1]
  have h : lbase D Wf (j, D.codeOf q) = I.G.Φ (D.cmpOf (D.codeOf q)) (D.codeOf q).2.1 := by
    show I.G.Φ (D.cmpOf (D.codeOf q)) ((D.codeOf q).2.1 + D.Lsec (D.codeOf q) 0) = _
    rw [map_zero, add_zero]
  rw [h, D.cmpOf_codeOf]

/-- **the facts at the plaque label of a point** -/
theorem labGeo_codeOf {q : I.G.Mt} (H : PtGeo Dl Dq top Wst lab q) (hp : p = dw + 1) (j : ℕ) :
    LabGeo D Wf Dl Dq top (j, D.codeOf q) := by
  have h1 := qc_codeOf (Wf := Wf) (D := D) H hp j
  have h2 := H.congr h1.symm
  have h3 : D.lbl (D.codeOf q) = lab (I.G.pr q) := D.lbl_codeOf H.hc
  unfold LabGeo
  rw [h3]
  exact h2

/-- **the plane of a label is `ℝ x + W`** (tex 2510–2512, 4100–4102) -/
theorem LabGeo.range_cone {a : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a) (hp : p = dw + 1)
    (hc : D.cmpOf a.2 ∈ I.G.completeC) :
    LinearMap.range (coneV I.G (atl D Wf) a.2) = Submodule.span ℝ {(I.G.dev (lbase D Wf a)).1} ⊔
      LinearMap.range (Mw (Dl (D.lbl a.2)) (lbase D Wf a)).mulVecLin := by
  have hcb := comp_lbase (Wf := Wf) hc
  have hdim := (H.fr.finrank H.hc).trans hp.symm
  rw [hcb] at hdim
  have hr : LinearMap.range ((atl D Wf).Lsec a.2) = Wst (D.lbl a.2) (D.cmpOf a.2) :=
    D.toLabelAtlasL.hLrange a.2 hdim
  have hs : (cmpData I.G ((atl D Wf).cmp a.2)).2.2 = I.G.secι (D.cmpOf a.2) :=
    Sat13Rel.cmpData_eq_secι hc
  rw [Sat13Rel.range_coneV_eq _ _ 0, ← dev_plaqueEv_fst I.G _ hc, hr, hs]
  congr 1
  have h2 := H.fr.2.2
  have h3 := H.fr.range_le H.hc
  rw [hcb] at h2 h3
  show (Wst (D.lbl a.2) (D.cmpOf a.2)).map (I.G.secι (D.cmpOf a.2)) = _
  rw [h2, Submodule.map_comap_eq, inf_eq_right.2 h3]

/-- the enlarged plane `D̃` of a label (tex 4117) -/
noncomputable def dtL (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (Dl : Lbl I → I.CoordData dw dq)
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (a : ℕ × (atl D Wf).𝒜) :
    Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  LinearMap.range (coneV I.G (atl D Wf) a.2) ⊔
    Submodule.span ℝ {vecU I (atl D Wf) D.lbl Dl Dq a}

/-- the base point of a label has its first row in the plane of the label -/
lemma dev_lbase_mem {a : ℕ × (atl D Wf).𝒜} (hc : D.cmpOf a.2 ∈ I.G.completeC) :
    (I.G.dev (lbase D Wf a)).1 ∈ LinearMap.range (coneV I.G (atl D Wf) a.2) := by
  have h := dev_plaqueEv_fst I.G (P := atl D Wf) (a := a.2) hc 0
  exact ⟨_, h.symm⟩

/-- **A label with the same ergodic label, component and enlarged plane has the same larger coset**
("At a fixed `y` the enlarged plane determines the local coset", tex 4130–4132) -/
theorem LabGeo.secC_eq {a a' : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a') (hp : p = dw + 1)
    (hc : D.cmpOf a'.2 ∈ I.G.completeC) (h1 : D.lbl a.2 = D.lbl a'.2)
    (h2 : D.cmpOf a.2 = D.cmpOf a'.2) (h3 : dtL D Wf Dl Dq a = dtL D Wf Dl Dq a') :
    secC D Wf Dl a = secC D Wf Dl a' := by
  have hc' : D.cmpOf a.2 ∈ I.G.completeC := h2 ▸ hc
  have hm : (I.G.dev (lbase D Wf a)).1 ∈ dtL D Wf Dl Dq a' :=
    h3 ▸ Submodule.mem_sup_left (dev_lbase_mem hc')
  rw [dtL, H.range_cone hp hc] at hm
  obtain ⟨w, hw, v, hv, hwv⟩ := Submodule.mem_sup.1 hm
  obtain ⟨x, hx, _, ⟨u, rfl⟩, hxu⟩ := Submodule.mem_sup.1 hw
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have h4 := H.qc_eq (q' := lbase D Wf a) ((comp_lbase hc').trans (h2.trans (comp_lbase hc).symm))
    (t := t) (c := c) (u := u) (by rw [← hwv, ← hxu]; rfl)
  refine Prod.ext h1 ?_
  show (Dl (D.lbl a.2)).qc _ = (Dl (D.lbl a'.2)).qc _
  rw [h1]; exact h4

/-- the facts pass to a label with the same data -/
theorem LabGeo.of_secC {a a' : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a')
    (h : secC D Wf Dl a = secC D Wf Dl a') : LabGeo D Wf Dl Dq top a := by
  have h1 : D.lbl a.2 = D.lbl a'.2 := congrArg Prod.fst h
  have h2 : (Dl (D.lbl a.2)).qc (lbase D Wf a) = (Dl (D.lbl a'.2)).qc (lbase D Wf a') :=
    congrArg Prod.snd h
  rw [h1] at h2
  unfold LabGeo
  rw [h1]
  exact MixGeo.congr H h2.symm

end Label

end Sat14Mix
end RationalBilliards
