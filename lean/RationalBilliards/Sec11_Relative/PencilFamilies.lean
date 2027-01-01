/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.TestDegreeAndWedge

/-!
# Lemma 11.5 for a family of pencils that depends on the centre

"At an earlier center put `P₊ = Ê_n` … choose any volume wedge `p₀` of `P₊ + K₀`. Take affine
pencils `W(s) = v + sw` with `v, w ∈ p₀ ∧ 𝓑` and `‖v‖_J + ‖w‖_J = 1`" (tex 4694–4697). The
parameters are read at each centre from a fixed parameter space through the frame of the centre
(`Triple`), so that Lemma 11.5 for a fixed family gives the lemma for the family that varies with
the centre.
-/

open Matrix MeasureTheory Set
open scoped MatrixGroups

namespace RationalBilliards
namespace Pencils115

open MixedCase StageRelV6 StageRelV7 CocyclePinS RelPins

section LinAlg

variable {n q : ℕ}

/-- the matrix with columns `X j` -/
def colsM (X : Fin q → Fin n → ℝ) : Matrix (Fin n) (Fin q) ℝ := Matrix.of fun i j => X j i

lemma colSpan_eq_range (F : Matrix (Fin n) (Fin q) ℝ) :
    colSpan F = LinearMap.range F.mulVecLin := by
  rw [Matrix.range_mulVecLin]; rfl

lemma mem_colSpan_iff {F : Matrix (Fin n) (Fin q) ℝ} {v : Fin n → ℝ} :
    v ∈ colSpan F ↔ ∃ w, F *ᵥ w = v := by
  rw [colSpan_eq_range]; rfl

lemma colSpan_mul (G : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin q) ℝ) :
    colSpan (G * X) = (colSpan X).map G.mulVecLin := by
  rw [colSpan_eq_range, colSpan_eq_range, Matrix.mulVecLin_mul, LinearMap.range_comp]

lemma colSpan_smul {c : ℝ} (hc : c ≠ 0) (X : Matrix (Fin n) (Fin q) ℝ) :
    colSpan (c • X) = colSpan X := by
  ext v
  rw [mem_colSpan_iff, mem_colSpan_iff]
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨c • w, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul]⟩
  · rintro ⟨w, rfl⟩
    refine ⟨c⁻¹ • w, ?_⟩
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

lemma gramDet_smul (c : ℝ) (M : Matrix (Fin n) (Fin q) ℝ) :
    gramDet (c • M) = (c ^ 2) ^ q * gramDet M := by
  have h : (c • M)ᵀ * (c • M) = (c ^ 2) • (Mᵀ * M) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  rw [gramDet, h, Matrix.det_smul, Fintype.card_fin, gramDet]

/-- **the frame `G X` rescaled to volume one** -/
noncomputable def nrm (G : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin q) ℝ) :
    Matrix (Fin n) (Fin q) ℝ :=
  (gramDet (G * X)) ^ (-(1 / (2 * (q : ℝ)))) • (G * X)

lemma nrm_scale_pos {G : Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin q) ℝ}
    (h : 0 < gramDet (G * X)) : 0 < (gramDet (G * X)) ^ (-(1 / (2 * (q : ℝ)))) :=
  Real.rpow_pos_of_pos h _

lemma gramDet_nrm {G : Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin q) ℝ}
    (h : 0 < gramDet (G * X)) : gramDet (nrm G X) = 1 := by
  rw [nrm, gramDet_smul]
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp [gramDet]
  · have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h.le, ← Real.rpow_mul h.le]
    have e : -(1 / (2 * (q : ℝ))) * ((2 : ℕ) : ℝ) * (q : ℝ) = -1 := by
      field_simp; norm_num
    rw [e, Real.rpow_neg_one, inv_mul_cancel₀ h.ne']

lemma colSpan_nrm {G : Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin q) ℝ}
    (h : 0 < gramDet (G * X)) : colSpan (nrm G X) = (colSpan X).map G.mulVecLin := by
  rw [nrm, colSpan_smul (nrm_scale_pos h).ne', colSpan_mul]

lemma nrm_of_unit {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det)
    {M : Matrix (Fin n) (Fin q) ℝ} (hM : gramDet M = 1) : nrm G (G⁻¹ * M) = M := by
  rw [nrm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.one_mul, hM, Real.one_rpow,
    one_smul]

lemma gramDet_mul_pos {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det)
    {X : Matrix (Fin n) (Fin q) ℝ} (hX : 0 < gramDet X) : 0 < gramDet (G * X) :=
  gramDet_mul_left_pos hG ((gramDet_pos_iff X).1 hX)

/-- **the orthogonal projection onto the complement of the columns of `M`** -/
noncomputable def prj (M : Matrix (Fin n) (Fin q) ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  y - M *ᵥ ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ y))

lemma prj_perp {M : Matrix (Fin n) (Fin q) ℝ} (hM : 0 < gramDet M) (y : Fin n → ℝ) :
    Mᵀ *ᵥ prj M y = 0 := by
  have hu : IsUnit (Mᵀ * M).det := isUnit_iff_ne_zero.2 hM.ne'
  rw [prj, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, sub_self]

lemma prj_of_perp (M : Matrix (Fin n) (Fin q) ℝ) {y : Fin n → ℝ} (hy : Mᵀ *ᵥ y = 0) :
    prj M y = y := by
  rw [prj, hy, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]

lemma prj_add_smul (M : Matrix (Fin n) (Fin q) ℝ) (y y' : Fin n → ℝ) (b : ℝ) :
    prj M (y + b • y') = prj M y + b • prj M y' := by
  simp only [prj, Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]
  abel

lemma mem_colSpan_of_prj_eq_zero (M : Matrix (Fin n) (Fin q) ℝ) {y : Fin n → ℝ}
    (h : prj M y = 0) : y ∈ colSpan M :=
  mem_colSpan_iff.2 ⟨_, (sub_eq_zero.1 h).symm⟩

lemma eucl_eq_zero_iff (v : Fin n → ℝ) : eucl v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h' : v ⬝ᵥ v = 0 := by
      have := Real.sqrt_eq_zero'.1 h
      exact le_antisymm this (dotProduct_self_star_nonneg v)
    exact dotProduct_self_eq_zero.1 h'
  · rintro rfl; simp [eucl]

/-- the raw pencil vector at a raw parameter: `prj (nrm G X) (G y)` -/
noncomputable def pv (G : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin q) ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  prj (nrm G X) (G *ᵥ y)

/-- the normalizing sum `‖pv y‖ + ‖pv y'‖` -/
noncomputable def nn (G : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin q) ℝ)
    (y y' : Fin n → ℝ) : ℝ :=
  eucl (pv G X y) + eucl (pv G X y')

/-- **the raw parameters**: a frame (as its columns) and two pencil vectors -/
abbrev Raw (n q : ℕ) := (Fin q → Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

/-- **the nondegenerate raw parameters**: independent columns, and the pencil `y + b y'` never
meets their span -/
def GoodRaw (n q : ℕ) : Set (Raw n q) :=
  {p | 0 < gramDet (colsM p.1) ∧ ∀ b : ℝ, p.2.1 + b • p.2.2 ∉ colSpan (colsM p.1)}

lemma pv_add_smul_ne {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det) {p : Raw n q}
    (hp : p ∈ GoodRaw n q) (b : ℝ) :
    pv G (colsM p.1) p.2.1 + b • pv G (colsM p.1) p.2.2 ≠ 0 := by
  intro h0
  have hpos := gramDet_mul_pos hG hp.1
  rw [pv, pv, ← prj_add_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add] at h0
  have hm := mem_colSpan_of_prj_eq_zero _ h0
  rw [colSpan_nrm hpos] at hm
  obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 hm
  have hinj : Function.Injective G.mulVec := Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 hG)
  have : x = p.2.1 + b • p.2.2 := hinj hxe
  exact hp.2 b (this ▸ hx)

lemma nn_pos {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det) {p : Raw n q}
    (hp : p ∈ GoodRaw n q) : 0 < nn G (colsM p.1) p.2.1 p.2.2 := by
  rcases (add_nonneg (eucl_nonneg (pv G (colsM p.1) p.2.1))
    (eucl_nonneg (pv G (colsM p.1) p.2.2))).lt_or_eq with h | h
  · exact h
  · exfalso
    have h1 : eucl (pv G (colsM p.1) p.2.1) = 0 := by
      have := eucl_nonneg (pv G (colsM p.1) p.2.2)
      have := eucl_nonneg (pv G (colsM p.1) p.2.1)
      linarith
    have := pv_add_smul_ne hG hp 0
    rw [zero_smul, add_zero] at this
    exact this ((eucl_eq_zero_iff _).1 h1)

end LinAlg

section Triple

variable {n q : ℕ}

/-- the first normalized pencil vector -/
noncomputable def pn₁ (G : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin q) ℝ)
    (y y' : Fin n → ℝ) : Fin n → ℝ :=
  (nn G X y y')⁻¹ • pv G X y

/-- the second normalized pencil vector -/
noncomputable def pn₂ (G : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin q) ℝ)
    (y y' : Fin n → ℝ) : Fin n → ℝ :=
  (nn G X y y')⁻¹ • pv G X y'

/-- a unit frame with a normalized pencil orthogonal to it that never vanishes -/
abbrev Trip (n q : ℕ) := Matrix (Fin n) (Fin q) ℝ × (Fin n → ℝ) × (Fin n → ℝ)

/-- **the frame and the normalized pencil read from a raw parameter through `G`** -/
noncomputable def trip (G : Matrix (Fin n) (Fin n) ℝ) (p : Raw n q) : Trip n q :=
  (nrm G (colsM p.1), pn₁ G (colsM p.1) p.2.1 p.2.2, pn₂ G (colsM p.1) p.2.1 p.2.2)

/-- **the structural conditions on a frame and a pencil** ("a unit wedge `p₀`", tex 4868; "Take
affine pencils `W(s) = v + sw` with `v, w ∈ p₀ ∧ 𝓑` and `‖v‖_J + ‖w‖_J = 1`", tex 4688–4697; the
pencil never vanishes) -/
def Struct (t : Trip n q) : Prop :=
  gramDet t.1 = 1 ∧ t.1ᵀ *ᵥ t.2.1 = 0 ∧ t.1ᵀ *ᵥ t.2.2 = 0 ∧ eucl t.2.1 + eucl t.2.2 = 1 ∧
    ∀ b : ℝ, t.2.1 + b • t.2.2 ≠ 0

lemma trip_struct {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det) {p : Raw n q}
    (hp : p ∈ GoodRaw n q) : Struct (trip G p) := by
  have hpos := gramDet_mul_pos hG hp.1
  have hnrm := gramDet_nrm hpos
  have hnn := nn_pos hG hp
  have hnr : 0 < gramDet (nrm G (colsM p.1)) := by rw [hnrm]; exact one_pos
  refine ⟨hnrm, ?_, ?_, ?_, ?_⟩
  · simp only [trip, pn₁, pv, Matrix.mulVec_smul, prj_perp hnr, smul_zero]
  · simp only [trip, pn₂, pv, Matrix.mulVec_smul, prj_perp hnr, smul_zero]
  · simp only [trip, pn₁, pn₂, eucl_smul, abs_inv, abs_of_pos hnn]
    rw [← mul_add]
    exact inv_mul_cancel₀ hnn.ne'
  · intro b h0
    simp only [trip, pn₁, pn₂] at h0
    rw [smul_comm, ← smul_add] at h0
    exact pv_add_smul_ne hG hp b ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero hnn.ne'))

/-- the raw parameter of a structural frame and pencil through `G` -/
noncomputable def rawOf (G : Matrix (Fin n) (Fin n) ℝ) (t : Trip n q) : Raw n q :=
  (fun j i => (G⁻¹ * t.1) i j, G⁻¹ *ᵥ t.2.1, G⁻¹ *ᵥ t.2.2)

lemma colsM_rawOf (G : Matrix (Fin n) (Fin n) ℝ) (t : Trip n q) :
    colsM (rawOf G t).1 = G⁻¹ * t.1 := by
  ext i j; rfl

/-- **every structural frame and pencil is read from exactly one raw parameter** (the exact hit
used for the parameter matching of Lemma 11.6) -/
lemma rawOf_mem {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det) {t : Trip n q}
    (ht : Struct t) : rawOf G t ∈ GoodRaw n q := by
  obtain ⟨h1, hv, hw, -, hnd⟩ := ht
  have hGi : IsUnit (G⁻¹).det := Matrix.isUnit_nonsing_inv_det G hG
  have ht1 : 0 < gramDet t.1 := by rw [h1]; exact one_pos
  refine ⟨?_, fun b hb => ?_⟩
  · rw [colsM_rawOf]; exact gramDet_mul_pos hGi ht1
  · rw [colsM_rawOf, mem_colSpan_iff] at hb
    obtain ⟨w, hw'⟩ := hb
    have e : t.1 *ᵥ w = t.2.1 + b • t.2.2 := by
      have := congrArg (fun v => G *ᵥ v) hw'
      simp only [rawOf, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG,
        Matrix.one_mul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.one_mulVec] at this
      exact this
    have h0 : (t.1ᵀ * t.1) *ᵥ w = 0 := by
      rw [← Matrix.mulVec_mulVec, e, Matrix.mulVec_add, Matrix.mulVec_smul, hv, hw, smul_zero,
        add_zero]
    have hu : IsUnit (t.1ᵀ * t.1) := (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 ht1.ne')
    have hw0 : w = 0 := Matrix.mulVec_injective_iff_isUnit.2 hu (by rw [h0, Matrix.mulVec_zero])
    exact hnd b (by rw [← e, hw0, Matrix.mulVec_zero])

lemma trip_rawOf {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det) {t : Trip n q}
    (ht : Struct t) : trip G (rawOf G t) = t := by
  obtain ⟨h1, hv, hw, hn, -⟩ := ht
  have hGG : ∀ u : Fin n → ℝ, G *ᵥ (G⁻¹ *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  have hM : nrm G (colsM (rawOf G t).1) = t.1 := by rw [colsM_rawOf, nrm_of_unit hG h1]
  have hpv : pv G (colsM (rawOf G t).1) (rawOf G t).2.1 = t.2.1 := by
    rw [pv, hM]; simp only [rawOf]; rw [hGG, prj_of_perp _ hv]
  have hpw : pv G (colsM (rawOf G t).1) (rawOf G t).2.2 = t.2.2 := by
    rw [pv, hM]; simp only [rawOf]; rw [hGG, prj_of_perp _ hw]
  have hnn : nn G (colsM (rawOf G t).1) (rawOf G t).2.1 (rawOf G t).2.2 = 1 := by
    rw [nn, hpv, hpw, hn]
  simp only [trip, pn₁, pn₂, hM, hpv, hpw, hnn, inv_one, one_smul]

/-! ### Continuity and measurability of the reading -/

lemma continuous_colsM : Continuous (colsM : (Fin q → Fin n → ℝ) → Matrix (Fin n) (Fin q) ℝ) :=
  continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply j)

lemma continuous_gramDet : Continuous (gramDet : Matrix (Fin n) (Fin q) ℝ → ℝ) :=
  (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det

lemma continuous_eucl : Continuous (eucl : (Fin n → ℝ) → ℝ) :=
  (continuous_id.dotProduct continuous_id).sqrt

lemma Continuous.prj' {α : Type*} [TopologicalSpace α] {M : α → Matrix (Fin n) (Fin q) ℝ}
    {y : α → Fin n → ℝ} (hM : Continuous M) (hy : Continuous y) (hpos : ∀ a, 0 < gramDet (M a)) :
    Continuous fun a => prj (M a) (y a) := by
  have hA : Continuous fun a => (M a)ᵀ * M a := hM.matrix_transpose.matrix_mul hM
  have hinv : Continuous fun a => ((M a)ᵀ * M a)⁻¹ := by
    have e : (fun a => ((M a)ᵀ * M a)⁻¹) =
        fun a => ((M a)ᵀ * M a).det⁻¹ • ((M a)ᵀ * M a).adjugate := by
      funext a; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [e]
    exact (hA.matrix_det.inv₀ fun a => (hpos a).ne').smul hA.matrix_adjugate
  exact hy.sub (hM.matrix_mulVec (hinv.matrix_mulVec (hM.matrix_transpose.matrix_mulVec hy)))

/-- the domain of the reading: an invertible `G` and a nondegenerate raw parameter -/
def Dom (n q : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ × Raw n q) :=
  {x | IsUnit x.1.det ∧ x.2 ∈ GoodRaw n q}

/-- **the reading is continuous** on its domain, jointly in `G` and the raw parameter -/
theorem continuous_trip : Continuous fun x : Dom n q => trip x.1.1 x.1.2 := by
  have hG : Continuous fun x : Dom n q => x.1.1 := continuous_fst.comp continuous_subtypeVal
  have hX : Continuous fun x : Dom n q => colsM x.1.2.1 :=
    continuous_colsM.comp (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))
  have hy : Continuous fun x : Dom n q => x.1.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal))
  have hy' : Continuous fun x : Dom n q => x.1.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal))
  have hpos : ∀ x : Dom n q, 0 < gramDet (x.1.1 * colsM x.1.2.1) :=
    fun x => gramDet_mul_pos x.2.1 x.2.2.1
  have hGX : Continuous fun x : Dom n q => x.1.1 * colsM x.1.2.1 := hG.matrix_mul hX
  have hnrm : Continuous fun x : Dom n q => nrm x.1.1 (colsM x.1.2.1) :=
    ((continuous_gramDet.comp hGX).rpow_const fun x => Or.inl (hpos x).ne').smul hGX
  have hnrmpos : ∀ x : Dom n q, 0 < gramDet (nrm x.1.1 (colsM x.1.2.1)) := fun x => by
    rw [gramDet_nrm (hpos x)]; exact one_pos
  have hpv : Continuous fun x : Dom n q => pv x.1.1 (colsM x.1.2.1) x.1.2.2.1 :=
    Continuous.prj' hnrm (hG.matrix_mulVec hy) hnrmpos
  have hpw : Continuous fun x : Dom n q => pv x.1.1 (colsM x.1.2.1) x.1.2.2.2 :=
    Continuous.prj' hnrm (hG.matrix_mulVec hy') hnrmpos
  have hnn : Continuous fun x : Dom n q => (nn x.1.1 (colsM x.1.2.1) x.1.2.2.1 x.1.2.2.2)⁻¹ :=
    ((continuous_eucl.comp hpv).add (continuous_eucl.comp hpw)).inv₀
      fun x => (nn_pos x.2.1 x.2.2).ne'
  exact hnrm.prodMk ((hnn.smul hpv).prodMk (hnn.smul hpw))

/-- **the reading of a measurable choice is measurable** -/
theorem measurable_trip {Z : Type*} [MeasurableSpace Z] {G : Z → Matrix (Fin n) (Fin n) ℝ}
    (hGm : Measurable G) (hGu : ∀ z, IsUnit (G z).det) {Θ : Z → Raw n q} (hΘ : Measurable Θ)
    (hΘg : ∀ z, Θ z ∈ GoodRaw n q) : Measurable fun z => trip (G z) (Θ z) := by
  let f : Z → Dom n q := fun z => ⟨(G z, Θ z), hGu z, hΘg z⟩
  have h : Measurable f := (hGm.prodMk hΘ).subtype_mk
  have h2 : Measurable fun x : Dom n q => trip x.1.1 x.1.2 := continuous_trip.measurable
  have h3 := h2.comp h
  simp only [Function.comp_def, f] at h3
  exact h3

end Triple

/-! ### A measurable completion of a frame to a basis -/

section Complete

variable {n k : ℕ}

/-- the square matrix whose first `k` columns are those of `M` and whose other columns are those
of `Q` -/
def fill (M : Matrix (Fin n) (Fin k) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if h : (j : ℕ) < k then M i ⟨j, h⟩ else Q i j

lemma fill_apply_lt (M : Matrix (Fin n) (Fin k) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    {j : Fin n} (h : (j : ℕ) < k) : fill M Q i j = M i ⟨j, h⟩ := by
  simp [fill, h]

private lemma exists_extend (M : Matrix (Fin n) (Fin k) ℝ)
    (hM : LinearIndependent ℝ fun j i => M i j) :
    ∀ m : ℕ, k + m ≤ n → ∃ f : Fin (k + m) → Fin n → ℝ, LinearIndependent ℝ f ∧
      ∀ j : Fin k, f (Fin.castAdd m j) = fun i => M i j := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨fun j i => M i j, hM, fun j => rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨f, hf, hfM⟩ := ih (by omega)
    have hlt : k + m < Module.finrank ℝ (Fin n → ℝ) := by
      rw [Module.finrank_fin_fun]; omega
    obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hf hlt
    refine ⟨Fin.snoc f x, hx, fun j => ?_⟩
    have e : (Fin.castAdd (m + 1) j : Fin (k + m + 1)) = Fin.castSucc (Fin.castAdd m j) :=
      Fin.ext rfl
    rw [e, Fin.snoc_castSucc, hfM]

/-- **basis completion**: a frame with independent columns is the beginning of a basis -/
lemma exists_fill_det_ne (hk : k ≤ n) (M : Matrix (Fin n) (Fin k) ℝ)
    (hM : LinearIndependent ℝ fun j i => M i j) : ∃ Q, (fill M Q).det ≠ 0 := by
  obtain ⟨f, hf, hfM⟩ := exists_extend M hM (n - k) (by omega)
  have hkn : k + (n - k) = n := by omega
  refine ⟨Matrix.of fun i j => f (Fin.cast hkn.symm j) i, ?_⟩
  have hcol : (fill M (Matrix.of fun i j => f (Fin.cast hkn.symm j) i)).col =
      f ∘ Fin.cast hkn.symm := by
    funext j i
    simp only [Matrix.col, Matrix.transpose_apply, Function.comp_apply]
    by_cases h : (j : ℕ) < k
    · rw [fill_apply_lt _ _ _ h]
      have e : (Fin.cast hkn.symm j : Fin (k + (n - k))) = Fin.castAdd (n - k) ⟨j, h⟩ :=
        Fin.ext rfl
      rw [e, hfM]
    · simp [fill, h]
  have hli : LinearIndependent ℝ
      (fill M (Matrix.of fun i j => f (Fin.cast hkn.symm j) i)).col := by
    rw [hcol]; exact hf.comp _ (Fin.cast_injective _)
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_col_iff_isUnit.1 hli)).ne_zero

lemma continuous_fill (M : Matrix (Fin n) (Fin k) ℝ) :
    Continuous fun Q : Fin n → Fin n → ℝ => fill M (Matrix.of Q) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : (j : ℕ) < k
  · simp only [fill, Matrix.of_apply, h]; exact continuous_const
  · simp only [fill, Matrix.of_apply, h]
    exact (continuous_apply j).comp (continuous_apply i)

lemma exists_seq_fill (hk : k ≤ n) (M : Matrix (Fin n) (Fin k) ℝ)
    (hM : LinearIndependent ℝ fun j i => M i j) :
    ∃ i : ℕ, (fill M (Matrix.of (TopologicalSpace.denseSeq (Fin n → Fin n → ℝ) i))).det ≠ 0 := by
  obtain ⟨Q, hQ⟩ := exists_fill_det_ne hk M hM
  have ho : IsOpen {Q : Fin n → Fin n → ℝ | (fill M (Matrix.of Q)).det ≠ 0} :=
    isOpen_ne_fun (continuous_fill M).matrix_det continuous_const
  exact (TopologicalSpace.denseRange_denseSeq _).exists_mem_open ho ⟨Q, hQ⟩

variable {Z : Type*} [MeasurableSpace Z]

open Classical in
/-- the index of the first term of the dense sequence completing `M z` -/
noncomputable def selIdx (hk : k ≤ n) (M : Z → Matrix (Fin n) (Fin k) ℝ)
    (hM : ∀ z, LinearIndependent ℝ fun j i => M z i j) (z : Z) : ℕ :=
  Nat.find (exists_seq_fill hk (M z) (hM z))

/-- **the measurable completion**: `selG z` is invertible and its first `k` columns are those of
`M z` -/
noncomputable def selG (hk : k ≤ n) (M : Z → Matrix (Fin n) (Fin k) ℝ)
    (hM : ∀ z, LinearIndependent ℝ fun j i => M z i j) (z : Z) : Matrix (Fin n) (Fin n) ℝ :=
  fill (M z) (Matrix.of (TopologicalSpace.denseSeq (Fin n → Fin n → ℝ) (selIdx hk M hM z)))

omit [MeasurableSpace Z] in
lemma selG_det (hk : k ≤ n) (M : Z → Matrix (Fin n) (Fin k) ℝ)
    (hM : ∀ z, LinearIndependent ℝ fun j i => M z i j) (z : Z) :
    IsUnit (selG hk M hM z).det := by
  classical
  exact isUnit_iff_ne_zero.2 (Nat.find_spec (exists_seq_fill hk (M z) (hM z)))

omit [MeasurableSpace Z] in
lemma selG_apply_lt (hk : k ≤ n) (M : Z → Matrix (Fin n) (Fin k) ℝ)
    (hM : ∀ z, LinearIndependent ℝ fun j i => M z i j) (z : Z) (i : Fin n) {j : Fin n}
    (h : (j : ℕ) < k) : selG hk M hM z i j = M z i ⟨j, h⟩ :=
  fill_apply_lt _ _ _ h

lemma measurable_fill_const {M : Z → Matrix (Fin n) (Fin k) ℝ} (hMm : Measurable M)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Measurable fun z => fill (M z) Q := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  by_cases h : (j : ℕ) < k
  · simp only [fill, Matrix.of_apply, h]; exact hMm.eval_matrix
  · simp only [fill, Matrix.of_apply, h]; exact measurable_const

lemma measurable_selG (hk : k ≤ n) {M : Z → Matrix (Fin n) (Fin k) ℝ} (hMm : Measurable M)
    (hM : ∀ z, LinearIndependent ℝ fun j i => M z i j) : Measurable (selG hk M hM) := by
  classical
  set D := TopologicalSpace.denseSeq (Fin n → Fin n → ℝ)
  have hA : ∀ i, MeasurableSet {z | (fill (M z) (Matrix.of (D i))).det ≠ 0} := fun i =>
    (measurableSet_eq_fun (measurable_matrix_det (measurable_fill_const hMm _))
      measurable_const).compl
  have hidx : Measurable (selIdx hk M hM) := by
    refine measurable_to_countable' fun i => ?_
    have e : selIdx hk M hM ⁻¹' {i} = {z | (fill (M z) (Matrix.of (D i))).det ≠ 0} ∩
        ⋂ j ∈ Finset.range i, {z | (fill (M z) (Matrix.of (D j))).det ≠ 0}ᶜ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, selIdx]
      rw [Nat.find_eq_iff]
      simp only [D, ne_eq, not_not]
    rw [e]
    exact (hA i).inter (Finset.measurableSet_biInter _ fun j _ => (hA j).compl)
  have hf : Measurable fun x : Z × ℕ => fill (M x.1) (Matrix.of (D x.2)) :=
    measurable_from_prod_countable_left fun i => by
      simpa using measurable_fill_const hMm (Matrix.of (D i))
  exact hf.comp (measurable_id.prodMk hidx)

end Complete

/-! ### The reference frame of the relative directions -/

section RelRef

variable {nB r nP q : ℕ}

/-- the standard frame of `K` in `𝓑 = B ⊕ K` (the last `r` coordinates) -/
def Kfr (nB r : ℕ) : Matrix (Fin (nB + r)) (Fin r) ℝ :=
  Matrix.of fun i c => if (i : ℕ) = nB + c then 1 else 0

lemma mem_Kspace_iff (v : Fin (nB + r) → ℝ) :
    v ∈ Kspace nB r ↔ ∀ a : Fin nB, v (Fin.castAdd r a) = 0 := by
  simp only [Kspace, LinearMap.mem_ker, funext_iff, LinearMap.funLeft_apply,
    Pi.zero_apply]

lemma Kfr_mulVec_castAdd (w : Fin r → ℝ) (a : Fin nB) :
    (Kfr nB r *ᵥ w) (Fin.castAdd r a) = 0 := by
  simp only [Kfr, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.val_castAdd]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [ite_eq_right (by omega), zero_mul]

lemma Kfr_mulVec_natAdd (w : Fin r → ℝ) (c : Fin r) :
    (Kfr nB r *ᵥ w) (Fin.natAdd nB c) = w c := by
  simp only [Kfr, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.val_natAdd]
  rw [Finset.sum_eq_single c (fun c' _ hc' => by
    rw [ite_eq_right (fun h => hc' (Fin.ext (by omega))), zero_mul]) (by simp),
    ite_eq_left rfl, one_mul]

lemma colSpan_Kfr : colSpan (Kfr nB r) = Kspace nB r := by
  ext v
  rw [mem_colSpan_iff, mem_Kspace_iff]
  constructor
  · rintro ⟨w, rfl⟩ a; exact Kfr_mulVec_castAdd w a
  · intro hv
    refine ⟨fun c => v (Fin.natAdd nB c), funext fun i => ?_⟩
    refine Fin.addCases (fun a => ?_) (fun c => ?_) i
    · rw [Kfr_mulVec_castAdd, hv]
    · rw [Kfr_mulVec_natAdd]

/-- the frame `[E | K]` of `E + K` -/
def Mrel (E : Matrix (Fin (nB + r)) (Fin nP) ℝ) : Matrix (Fin (nB + r)) (Fin (nP + r)) ℝ :=
  Matrix.of fun i j => Fin.addCases (fun a => E i a) (fun c => Kfr nB r i c) j

lemma Mrel_mulVec (E : Matrix (Fin (nB + r)) (Fin nP) ℝ) (g : Fin (nP + r) → ℝ) :
    Mrel E *ᵥ g =
      E *ᵥ (fun a => g (Fin.castAdd r a)) + Kfr nB r *ᵥ (fun c => g (Fin.natAdd nP c)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fin.sum_univ_add, Mrel, Matrix.of_apply,
    Fin.addCases_left, Fin.addCases_right]

/-- **`[E | K]` has independent columns** when `E` meets `K` only in `0` injectively (for the
lifted frame `Ê = [P; lift P]`: when `P` is a frame, `hatFrame_transv`) -/
lemma Mrel_linearIndependent {E : Matrix (Fin (nB + r)) (Fin nP) ℝ}
    (hE : ∀ a : Fin nP → ℝ, (∀ i : Fin nB, (E *ᵥ a) (Fin.castAdd r i) = 0) → a = 0) :
    LinearIndependent ℝ fun j i => Mrel E i j := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : Mrel E *ᵥ g = 0 := by
    rw [← hg]; funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [Mrel_mulVec] at hg'
  have ha : (fun a => g (Fin.castAdd r a)) = 0 := hE _ fun i => by
    have := congrFun hg' (Fin.castAdd r i)
    rwa [Pi.add_apply, Kfr_mulVec_castAdd, add_zero] at this
  rw [ha, Matrix.mulVec_zero, zero_add] at hg'
  intro j
  refine Fin.addCases (fun a => congrFun ha a) (fun c => ?_) j
  have := congrFun hg' (Fin.natAdd nB c)
  rwa [Kfr_mulVec_natAdd] at this

/-- the reference frame of `E`: the first `nP` coordinate vectors -/
def E0 (nB r nP : ℕ) : Matrix (Fin (nB + r)) (Fin nP) ℝ :=
  Matrix.of fun i b => if (i : ℕ) = b then 1 else 0

/-- the reference frame of `K`: the next `r` coordinate vectors -/
def K0 (nB r nP : ℕ) : Matrix (Fin (nB + r)) (Fin r) ℝ :=
  Matrix.of fun i c => if (i : ℕ) = nP + c then 1 else 0

lemma mul_E0 {G : Matrix (Fin (nB + r)) (Fin (nB + r)) ℝ} (hP : nP ≤ nB)
    {E : Matrix (Fin (nB + r)) (Fin nP) ℝ}
    (hG : ∀ i (j : Fin (nB + r)) (h : (j : ℕ) < nP + r), G i j = Mrel E i ⟨j, h⟩) :
    G * E0 nB r nP = E := by
  ext i b
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨b, by omega⟩ : Fin (nB + r))]
  · rw [hG i _ (Nat.lt_of_lt_of_le b.2 (Nat.le_add_right _ _))]
    have e : (⟨b, Nat.lt_of_lt_of_le b.2 (Nat.le_add_right _ _)⟩ : Fin (nP + r)) =
        Fin.castAdd r b := Fin.ext rfl
    simp [e, Mrel, E0]
  · intro j _ hj
    simp only [E0, Matrix.of_apply]
    rw [ite_eq_right (fun h => hj (Fin.ext h)), mul_zero]
  · simp

lemma mul_K0 {G : Matrix (Fin (nB + r)) (Fin (nB + r)) ℝ} (hP : nP ≤ nB)
    {E : Matrix (Fin (nB + r)) (Fin nP) ℝ}
    (hG : ∀ i (j : Fin (nB + r)) (h : (j : ℕ) < nP + r), G i j = Mrel E i ⟨j, h⟩) :
    G * K0 nB r nP = Kfr nB r := by
  ext i c
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨nP + c, by omega⟩ : Fin (nB + r))]
  · rw [hG i _ (by simp)]
    have e : (⟨nP + c, by simp⟩ : Fin (nP + r)) = Fin.natAdd nP c := Fin.ext rfl
    simp [e, Mrel, K0]
  · intro j _ hj
    simp only [K0, Matrix.of_apply]
    rw [ite_eq_right (fun h => hj (Fin.ext h)), mul_zero]
  · simp

/-- **the reference parameter set**: the raw frames between the reference frames of `E` and of
`E + K` -/
def SRef (nB r nP q : ℕ) : Set (Raw (nB + r) q) :=
  {p | colSpan (E0 nB r nP) ≤ colSpan (colsM p.1) ∧
    colSpan (colsM p.1) ≤ colSpan (E0 nB r nP) ⊔ colSpan (K0 nB r nP)}

/-- **the admissible frames and pencils at a center** whose lifted frame is `E`: a unit frame
`p₀` with `Ê_n ⊆ span p₀ ⊆ Ê_n + K` ("At an earlier center put `P₊ = Ê_n`", "choose any volume
wedge `p₀` of `P₊ + K₀`", `K₀` a hyperplane of `K`, tex 4694–4695) and a normalized pencil of
`p₀ ∧ 𝓑` that never vanishes (tex 4688–4697) -/
def Adm (E : Matrix (Fin (nB + r)) (Fin nP) ℝ) (t : Trip (nB + r) q) : Prop :=
  Struct t ∧ colSpan E ≤ colSpan t.1 ∧ colSpan t.1 ≤ colSpan E ⊔ Kspace nB r

lemma span_transport {G : Matrix (Fin (nB + r)) (Fin (nB + r)) ℝ} (hG : IsUnit G.det)
    {E : Matrix (Fin (nB + r)) (Fin nP) ℝ} (hE : G * E0 nB r nP = E)
    (hK : G * K0 nB r nP = Kfr nB r) (X : Matrix (Fin (nB + r)) (Fin q) ℝ) :
    (colSpan (E0 nB r nP) ≤ colSpan X ↔ colSpan E ≤ colSpan (G * X)) ∧
    (colSpan X ≤ colSpan (E0 nB r nP) ⊔ colSpan (K0 nB r nP) ↔
      colSpan (G * X) ≤ colSpan E ⊔ Kspace nB r) := by
  have hinj : Function.Injective G.mulVecLin := Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 hG)
  rw [← colSpan_Kfr, ← hE, ← hK, colSpan_mul, colSpan_mul, colSpan_mul, ← Submodule.map_sup]
  exact ⟨(Submodule.map_le_map_iff_of_injective hinj _ _).symm,
    (Submodule.map_le_map_iff_of_injective hinj _ _).symm⟩

lemma trip_adm {G : Matrix (Fin (nB + r)) (Fin (nB + r)) ℝ} (hG : IsUnit G.det)
    {E : Matrix (Fin (nB + r)) (Fin nP) ℝ} (hE : G * E0 nB r nP = E)
    (hK : G * K0 nB r nP = Kfr nB r) {p : Raw (nB + r) q} (hp : p ∈ GoodRaw (nB + r) q)
    (hpS : p ∈ SRef nB r nP q) : Adm E (trip G p) := by
  have hc : colSpan (trip G p).1 = colSpan (G * colsM p.1) := by
    simp only [trip]; rw [colSpan_nrm (gramDet_mul_pos hG hp.1), colSpan_mul]
  have ht := span_transport hG hE hK (colsM p.1)
  exact ⟨trip_struct hG hp, hc ▸ ht.1.1 hpS.1, hc ▸ ht.2.1 hpS.2⟩

lemma rawOf_SRef {G : Matrix (Fin (nB + r)) (Fin (nB + r)) ℝ} (hG : IsUnit G.det)
    {E : Matrix (Fin (nB + r)) (Fin nP) ℝ} (hE : G * E0 nB r nP = E)
    (hK : G * K0 nB r nP = Kfr nB r) {t : Trip (nB + r) q} (ht : Adm E t) :
    rawOf G t ∈ SRef nB r nP q := by
  have ht' := span_transport hG hE hK (colsM (rawOf G t).1)
  have e : G * colsM (rawOf G t).1 = t.1 := by
    rw [colsM_rawOf, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]
  rw [e] at ht'
  exact ⟨ht'.1.2 ht.2.1, ht'.2.2 ht.2.2⟩

/-- the reference raw parameter: the first `q` coordinate vectors and the pencil `e_q` -/
def refRaw (nB r q : ℕ) : Raw (nB + r) q :=
  (fun j i => if (i : ℕ) = j then 1 else 0, fun i => if (i : ℕ) = q then 1 else 0, 0)

lemma colsM_refRaw_mulVec (w : Fin q → ℝ) (i : Fin (nB + r)) :
    (colsM (refRaw nB r q).1 *ᵥ w) i = if h : (i : ℕ) < q then w ⟨i, h⟩ else 0 := by
  simp only [colsM, refRaw, Matrix.mulVec, dotProduct, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin q) (fun j _ hj => by
      rw [ite_eq_right (fun h' => hj (Fin.ext h'.symm)), zero_mul]) (by simp), ite_eq_left rfl,
      one_mul]
  · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), zero_mul]

/-- **the reference parameter set is not empty** (`1 ≤ r` and `dim p₀ = n + r - 1`, the paper's
`d₀ - 1`, tex 4694) -/
lemma refRaw_mem (hr : 1 ≤ r) (hq : q + 1 = nP + r) (hP : nP ≤ nB) :
    refRaw nB r q ∈ GoodRaw (nB + r) q ∧ refRaw nB r q ∈ SRef nB r nP q := by
  have hqn : q < nB + r := by omega
  refine ⟨⟨?_, fun b hb => ?_⟩, ?_, ?_⟩
  · refine (gramDet_pos_iff _).2 fun w w' hw => funext fun j => ?_
    have := congrFun hw ⟨j, by omega⟩
    rwa [colsM_refRaw_mulVec, colsM_refRaw_mulVec, dite_eq_left j.2, dite_eq_left j.2] at this
  · obtain ⟨w, hw⟩ := mem_colSpan_iff.1 hb
    have := congrFun hw ⟨q, hqn⟩
    rw [colsM_refRaw_mulVec, dite_eq_right (lt_irrefl _)] at this
    simp [refRaw] at this
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨b, rfl⟩
    refine Submodule.subset_span ⟨⟨b, by omega⟩, funext fun i => ?_⟩
    simp [colsM, refRaw, E0]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    by_cases hj : (j : ℕ) < nP
    · refine Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, hj⟩, funext fun i => ?_⟩)
      simp [colsM, refRaw, E0]
    · refine Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j - nP, by omega⟩,
        funext fun i => ?_⟩)
      simp only [K0, colsM, refRaw, Matrix.of_apply]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩

end RelRef

/-! ### The pinned frame `[x, y, p₀]`: continuity, nondegeneracy, the volume link -/

section Pinned

variable {d k c : ℕ}

lemma continuous_embV' (e : Fin d ≃ Fin (k + 2)) {α : Type*} [TopologicalSpace α]
    {u : α → Fin k → ℝ} (hu : Continuous u) : Continuous fun a => embV e (u a) := by
  refine continuous_pi fun i => ?_
  simp only [embV]
  generalize e i = j
  refine Fin.addCases (fun a => ?_) (fun t => ?_) j
  · simp only [Fin.append_left]; exact (continuous_apply a).comp hu
  · simp only [Fin.append_right]; exact continuous_const

lemma continuous_augM' (e : Fin d ≃ Fin (k + 2)) {α : Type*} [TopologicalSpace α]
    {F : α → Matrix (Fin k) (Fin c) ℝ} (hF : Continuous F) : Continuous fun a => augM e (F a) := by
  refine continuous_matrix fun i j => ?_
  refine Fin.addCases (fun t => ?_) (fun b => ?_) j
  · simp only [augM, Matrix.of_apply, Fin.addCases_left]; exact continuous_const
  · simp only [augM, Matrix.of_apply, Fin.addCases_right, aug]
    generalize e i = j'
    refine Fin.addCases (fun a => ?_) (fun t => ?_) j'
    · simp only [Fin.append_left]; exact hF.matrix_elem a b
    · simp only [Fin.append_right]; exact continuous_const

lemma continuous_snocCol' {α : Type*} [TopologicalSpace α] {M : α → Matrix (Fin d) (Fin c) ℝ}
    {v : α → Fin d → ℝ} (hM : Continuous M) (hv : Continuous v) :
    Continuous fun a => snocCol (M a) (v a) := by
  refine continuous_matrix fun i j => ?_
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp only [snocCol_last]; exact (continuous_apply i).comp hv
  · simp only [snocCol_castSucc]; exact hM.matrix_elem i j'

/-- the wedge `[x, y, p₀, v + s w]` of a frame and a pencil, as a function of both and of `s` -/
lemma continuous_wedgeM (e : Fin d ≃ Fin (k + 2)) :
    Continuous fun x : Trip k c × ℝ =>
      snocCol (augM e x.1.1) (embV e x.1.2.1 + x.2 • embV e x.1.2.2) :=
  continuous_snocCol' (continuous_augM' e (continuous_fst.comp continuous_fst))
    ((continuous_embV' e (continuous_fst.comp (continuous_snd.comp continuous_fst))).add
      (continuous_snd.smul (continuous_embV' e
        (continuous_snd.comp (continuous_snd.comp continuous_fst)))))

lemma continuous_wsq0 (e : Fin d ≃ Fin (k + 2)) :
    Continuous fun x : Trip k c × ℝ =>
      Real.sqrt (gramDet (snocCol (augM e x.1.1) (embV e x.1.2.1 + x.2 • embV e x.1.2.2))) :=
  (continuous_gramDet.comp (continuous_wedgeM e)).sqrt

lemma continuous_wsq (e : Fin d ≃ Fin (k + 2)) :
    Continuous fun x : Matrix (Fin d) (Fin d) ℝ × (Trip k c × ℝ) =>
      Real.sqrt (gramDet (x.1 * snocCol (augM e x.2.1.1)
        (embV e x.2.1.2.1 + x.2.2 • embV e x.2.1.2.2))) :=
  (continuous_gramDet.comp (continuous_fst.matrix_mul
    ((continuous_wedgeM e).comp continuous_snd))).sqrt

lemma embV_add_smul (e : Fin d ≃ Fin (k + 2)) (u u' : Fin k → ℝ) (b : ℝ) :
    embV e u + b • embV e u' = embV e (u + b • u') := by
  funext a
  simp only [embV, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  generalize e a = j
  refine Fin.addCases (fun t => ?_) (fun t => ?_) j <;> simp

lemma embV_eq_zero_iff (e : Fin d ≃ Fin (k + 2)) (u : Fin k → ℝ) : embV e u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext a
    have := congrFun h (e.symm (Fin.castAdd 2 a))
    simpa [embV] using this
  · rintro rfl
    funext a
    simp only [embV, Pi.zero_apply]
    generalize e a = j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j <;> simp

/-- the `J`-norm of a pencil vector of `p₀ ∧ 𝓑` is its Euclidean norm -/
lemma sqrt_gramDet_snoc_augM (e : Fin d ≃ Fin (k + 2)) {F : Matrix (Fin k) (Fin c) ℝ}
    (hF : gramDet F = 1) {u : Fin k → ℝ} (hu : Fᵀ *ᵥ u = 0) :
    Real.sqrt (gramDet (snocCol (augM e F) (embV e u))) = eucl u := by
  rw [gramDet_snoc_augM, gramDet_snocCol_of_orth _ _ hu, hF, one_mul]; rfl

/-- **`hW` for a structural frame and pencil**: under an invertible pinned transport `A ⊕ 1₂` the
wedge `[x, y, p₀, v + b w]` is nondegenerate -/
lemma gramDet_struct_pos (e : Fin d ≃ Fin (k + 2)) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsUnit A.det) {t : Trip k c} (ht : Struct t) (b : ℝ) :
    0 < gramDet (blk e A * snocCol (augM e t.1) (embV e t.2.1 + b • embV e t.2.2)) := by
  obtain ⟨h1, hv, hw, -, hnd⟩ := ht
  rw [embV_add_smul]
  refine gramDet_blk_snoc_pos e hA h1 ?_ (hnd b)
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv, hw, smul_zero, add_zero]

/-- the wedge `p₀ ∧ (v + b w)` of a structural frame and pencil, moved by an invertible `A`, is
nondegenerate -/
lemma gramDet_struct_pos' {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsUnit A.det) {t : Trip k c}
    (ht : Struct t) (b : ℝ) : 0 < gramDet (A * snocCol t.1 (t.2.1 + b • t.2.2)) := by
  obtain ⟨h1, hv, hw, -, hnd⟩ := ht
  have hu : t.1ᵀ *ᵥ (t.2.1 + b • t.2.2) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv, hw, smul_zero, add_zero]
  have hpos : 0 < gramDet (snocCol t.1 (t.2.1 + b • t.2.2)) := by
    rw [gramDet_snocCol_of_orth _ _ hu, h1, one_mul]
    exact lt_of_le_of_ne (dotProduct_self_star_nonneg _)
      (Ne.symm (dotProduct_self_eq_zero.not.2 (hnd b)))
  exact gramDet_mul_left_pos hA ((gramDet_pos_iff _).1 hpos)

/-- the factorization `a_R u_{b + e^{-2m} t} = a_N u_t · a_m u_b` (`R = L m = N + m`) -/
lemma aSL_uSL_factor {N m L : ℕ} (hN : (N : ℝ) = (L - 1) * m) (b t : ℝ) :
    SL2.aSL ((L : ℝ) * m) * SL2.uSL (b + Real.exp (-(2 * m)) * t) =
      SL2.aSL N * SL2.uSL t * (SL2.aSL (m : ℝ) * SL2.uSL b) := by
  have h1 : SL2.uSL t * SL2.aSL (m : ℝ) =
      SL2.aSL (m : ℝ) * SL2.uSL (Real.exp (-(2 * m)) * t) := by
    rw [SL2.aSL_mul_uSL_comm, ← mul_assoc, ← Real.exp_add]
    simp
  have hR : (N : ℝ) + m = L * m := by rw [hN]; ring
  rw [mul_assoc (SL2.aSL N), ← mul_assoc (SL2.uSL t), h1, mul_assoc, ← mul_assoc (SL2.aSL N),
    SL2.aSL_mul, SL2.uSL_mul, hR, add_comm (Real.exp (-(2 * m)) * t)]

end Pinned

end Pencils115

/-! ## A family of pencils that depends on the centre -/

section PenIn

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  MixedCase RelForecastTests RelFlat RelFlat.RelBundle RelCocyclePin CocyclePinS RelPins
  Pencils115
open scoped ENNReal

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **the lifted frame meets `K` only in `0`**: if `P` is a frame (independent columns), the
vectors of `Ê = [P; lift P]` with vanishing `B`-part are `0` (the `B`-part of `Ê a` is `P a`) -/
lemma hatFrame_transv {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {dB r nP : ℕ}
    (R : RelCocycle Ω dB r) (x : Ω) {P : Matrix (Fin dB) (Fin nP) ℝ}
    (hP : Function.Injective P.mulVec) (a : Fin nP → ℝ)
    (ha : ∀ i : Fin dB, (hatFrame R x P *ᵥ a) (Fin.castAdd r i) = 0) : a = 0 := by
  refine hP ?_
  rw [Matrix.mulVec_zero]
  funext i
  have := ha i
  simpa [hatFrame, Matrix.mulVec, dotProduct] using this

lemma measurable_hatFrame (G : Cover (g := g) (κ := κ) μ) {nP : ℕ} {Z : Type*}
    [MeasurableSpace Z] {pz : Z → unitAreaLocus A} (hpz : Measurable pz)
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} (hPS : Measurable PS) :
    Measurable fun z => hatFrame G.relCocycle (pz z) (PS (pz z)) := by
  have hl := (measurable_relLift G PS hPS).comp hpz
  refine Measurable.of_eval_matrix _ fun i j => ?_
  refine Fin.addCases (fun a => ?_) (fun c => ?_) i
  · simp only [hatFrame, Matrix.of_apply, Fin.addCases_left]
    exact (hPS.comp hpz).eval_matrix
  · simp only [hatFrame, Matrix.of_apply, Fin.addCases_right]
    exact hl.eval_matrix

lemma measurable_Mrel {nB r nP : ℕ} {Z : Type*} [MeasurableSpace Z]
    {E : Z → Matrix (Fin (nB + r)) (Fin nP) ℝ} (hE : Measurable E) :
    Measurable fun z => Mrel (E z) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  refine Fin.addCases (fun a => ?_) (fun c => ?_) j
  · simp only [Mrel, Matrix.of_apply, Fin.addCases_left]; exact hE.eval_matrix
  · simp only [Mrel, Matrix.of_apply, Fin.addCases_right]; exact measurable_const

/-- the relative cocycle is invertible (`M = [[A, 0], [C, 1]]` with `A` symplectic) -/
lemma isUnit_det_relM (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    IsUnit (G.relCocycle.M h x).det := by
  rw [RelCocycle.M, RelPlanes.det_extMat]
  exact isUnit_det_of_symp G.relCocycle.J_orth (G.relCocycle.A_symp h x)

/-- the volume link `hlinkJ_augM` for planes whose dimension is `c + 1` up to an equality -/
theorem hlinkJ_augM_cast {G : Cover (g := g) (κ := κ) μ} {c e' : ℕ} (hce : c + 1 = e')
    {w : G.Mt × GrV G e'} (hz : planeInBR G w) (hx : G.pr w.1 ∈ G.good) (h : SL(2, ℝ))
    {dd : ℕ} (e : Fin dd ≃ Fin (G.V.N - 2 + G.V.r + 2))
    (A₁ : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin (G.V.N - 2 + G.V.r)) ℝ)
    (F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin c) ℝ) (u : Fin (G.V.N - 2 + G.V.r) → ℝ)
    (hW : 0 < gramDet (A₁ * snocCol F u)) (hWs : colSpan (A₁ * snocCol F u) = readR G w) :
    jR e' h w ^ 2 * gramDet (blk e A₁ * snocCol (augM e F) (embV e u)) =
      gramDet (blk e (G.relCocycle.M h (G.pr w.1)) *
        (blk e A₁ * snocCol (augM e F) (embV e u))) := by
  subst hce
  exact RelPins.hlinkJ_augM hz hx h e A₁ F u hW hWs

end PenIn

section PenConv

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  MixedCase RelForecastTests RelFlat RelFlat.RelBundle RelCocyclePin CocyclePinS RelPins
  Pencils115
open scoped ENNReal

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW} {Λ Dl η' : ℝ}
  {L m d nP : ℕ} {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ}

/-- **the parameter space of Lemma 11.5 for the relative tests**: nondegenerate raw parameters (a
frame of `q = d₀ - 1` columns and a pencil never meeting its span), read at each center through the
reference frame `G_z` -/
abbrev ParPen (G : Cover (g := g) (κ := κ) μ) :=
  {p : Raw (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r) //
    p ∈ GoodRaw (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)}

end PenConv

end RationalBilliards
