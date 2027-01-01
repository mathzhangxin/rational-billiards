/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.GridFromCoding

/-!
# The message cells of the mixed stage

The code of a plaque datum of the mixed case (`CellDat.code`, tex 3597–3606, 4170–4179): patches
and first-row cell, visit, sign and logarithm of `α`, and the cells of the planes at the two
meshes. `exists_gridL`: with this code the messages of the retained sources determine the grid of
Section 10.5.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Mix

section Code

open ExperimentCore DiscreteAssembly DiscreteLoss MixedAssembly MixedRelCounts StratumMixed Sat11Com
  Sat12Mix StageIncV3 Sat13Mix MixedCase

/-! ## 1. The code -/

/-- the values of the code of a message -/
abbrev MCode (d : ℕ) : Type := KeyM d × (Fin (d * d) → ℤ) × (Fin (d * d) → ℤ)

/-- the data of the matching rule at a plaque label (D, tex 4170-4179): `px` the coarse index of a
plaque datum, `al` the coefficient `α`, `yv` the second row, `Zb, Zt` the coordinates of `D̃ + Q'`
and `D̃`, `bd` whether `ℓ > 0`, `q` whether `Q' ≠ 0`, the side `ρb` of the row bins and the
constants
of the two meshes -/
structure CellDat (𝒜 : Type) (p d : ℕ) where
  px : (ℕ × 𝒜) × (Fin p → ℝ) → ℕ
  al : ℕ × 𝒜 → ℝ
  yv : ℕ × 𝒜 → Fin d → ℝ
  Zb : ℕ × 𝒜 → Fin (d * d) → ℝ
  Zt : ℕ × 𝒜 → Fin (d * d) → ℝ
  bd : Bool
  q : Bool
  ρb : ℝ
  cz : ℝ
  ct : ℝ

namespace CellDat
variable {𝒜 : Type} {p d : ℕ} (C : CellDat 𝒜 p d)

/-- the mesh `cd|α|` "fixed by this bin" (tex 4172-4173) of a label -/
noncomputable def mb (a : ℕ × 𝒜) : ℝ :=
  C.cz * Real.exp (-(a.1 : ℝ)) * Real.exp ((sgnBin (C.al a)).1 : ℝ)

/-- the mesh `c_r d` (tex 4174) of a label -/
noncomputable def mt (a : ℕ × 𝒜) : ℝ := C.ct * Real.exp (-(a.1 : ℝ))

/-- the matching cell of a label, without the coarse index (tex 4170-4179) -/
noncomputable def lcode (a : ℕ × 𝒜) :
    (ℕ × (ℤ × Bool) × (Fin d → ℤ)) × (Fin (d * d) → ℤ) × (Fin (d * d) → ℤ) :=
  ((a.1, sgnBin (C.al a), if C.bd then bin C.ρb (C.yv a) else 0),
    bin (C.mb a) (C.Zb a), if C.q then bin (C.mt a) (C.Zt a) else 0)

/-- **the code of a plaque datum** (tex 3597-3606, 4170-4179) -/
noncomputable def code (y : (ℕ × 𝒜) × (Fin p → ℝ)) : MCode d :=
  ((C.px y, (C.lcode y.1).1), (C.lcode y.1).2)

variable [MeasurableSpace 𝒜]

/-- measurability of a code, from that of its data -/
theorem measurable_lcode (h2 : Measurable C.al) (h3 : Measurable C.yv) (h4 : Measurable C.Zb)
    (h5 : Measurable C.Zt) : Measurable C.lcode := by
  have hj : Measurable fun a : ℕ × 𝒜 => (a.1 : ℝ) := measurable_from_nat.comp measurable_fst
  have hs : Measurable fun a : ℕ × 𝒜 => sgnBin (C.al a) := by
    have : Measurable sgnBin := by
      unfold sgnBin
      refine ((Real.measurable_log.comp continuous_abs.measurable).floor).prodMk ?_
      exact measurable_to_bool (by
        have : (fun x : ℝ => decide (0 < x)) ⁻¹' {true} = Ioi 0 := by ext; simp
        rw [this]; exact measurableSet_Ioi)
    exact this.comp h2
  have hb : ∀ {n : ℕ} {m : ℕ × 𝒜 → ℝ} {f : ℕ × 𝒜 → Fin n → ℝ}, Measurable m → Measurable f →
      Measurable fun a => bin (m a) (f a) := fun hm hf =>
    measurable_pi_iff.2 fun k => (((measurable_pi_apply k).comp hf).div hm).floor
  have hmb : Measurable C.mb := (measurable_const.mul (Real.measurable_exp.comp hj.neg)).mul
    (Real.measurable_exp.comp ((measurable_of_countable (fun x : ℤ => (x : ℝ))).comp
      (measurable_fst.comp hs)))
  have hmt : Measurable C.mt := measurable_const.mul (Real.measurable_exp.comp hj.neg)
  refine (measurable_fst.prodMk (hs.prodMk ?_)).prodMk ((hb hmb h4).prodMk ?_)
  · split_ifs
    · exact hb measurable_const h3
    · exact measurable_const
  · split_ifs
    · exact hb hmt h5
    · exact measurable_const

theorem measurable_code (h1 : Measurable C.px) (h2 : Measurable C.al) (h3 : Measurable C.yv)
    (h4 : Measurable C.Zb) (h5 : Measurable C.Zt) : Measurable C.code := by
  have h := (C.measurable_lcode h2 h3 h4 h5).comp
    (measurable_fst : Measurable fun y : (ℕ × 𝒜) × (Fin p → ℝ) => y.1)
  exact (h1.prodMk h.fst).prodMk h.snd

end CellDat

/-! ## 2. The coding of `MixedGridL` from the code -/

variable {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ}

/-- the mesh `cd|α|` of a source -/
noncomputable def mR (Mo : MixedObjects S h) (c : ℝ) (j : ℕ) (ω : S.X) : ℝ :=
  c * Real.exp (-(j : ℝ)) * Real.exp ((sgnBin (Mo.alpha j ω)).1 : ℝ)
/-- the mesh `c_r d` of a source -/
noncomputable def mT (c : ℝ) (j : ℕ) : ℝ := c * Real.exp (-(j : ℝ))

/-- the full code of the paper's message of a retained source: patch, visit, sign and bin of `α`,
row bin, cell of `D̃ + Q'`, cell of `D̃` if `q` -/
noncomputable def code (Mo : MixedObjects S h) (Db Dt : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ))
    (pk : ℕ → ℕ → S.X → ℕ) (q : Bool) (cz ct : ℝ) (N j : ℕ) (ω : S.X) :
    KeyM K.d × (Fin (K.d * K.d) → ℤ) × (Fin (K.d * K.d) → ℤ) :=
  ((pk N j ω, j, sgnBin (Mo.alpha j ω), if Mo.binned then bin Mo.ρb (S.y N j ω) else 0),
    bin (mR Mo cz j ω) (fun i => projCoord rfl (Db j ω) i),
    if q then bin (mT ct j) (fun i => projCoord rfl (Dt j ω) i) else 0)

section CL
variable (Mo : MixedObjects S h) (Db Dt : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ))
    (pk : ℕ → ℕ → S.X → ℕ) (q : Bool) (cz ct : ℝ) (N j : ℕ) (ω : S.X)
lemma code_pk : (code Mo Db Dt pk q cz ct N j ω).1.1 = pk N j ω := rfl
lemma code_jv : (code Mo Db Dt pk q cz ct N j ω).1.2.1 = j := rfl
lemma code_key : (code Mo Db Dt pk q cz ct N j ω).1 = (pk N j ω, j, sgnBin (Mo.alpha j ω),
    if Mo.binned then bin Mo.ρb (S.y N j ω) else 0) := rfl
lemma code_b (i) : (code Mo Db Dt pk q cz ct N j ω).2.1 i =
    ⌊projCoord rfl (Db j ω) i / mR Mo cz j ω⌋ := rfl
lemma code_t (i) : (code Mo Db Dt pk true cz ct N j ω).2.2 i =
    ⌊projCoord rfl (Dt j ω) i / mT ct j⌋ := rfl
lemma code_f : (code Mo Db Dt pk false cz ct N j ω).2.2 = 0 := by
  simp [code]
lemma mesh_b : meshR cz (code Mo Db Dt pk q cz ct N j ω).1 = mR Mo cz j ω := rfl
lemma mesh_t : meshT ct (code Mo Db Dt pk q cz ct N j ω).1 = mT ct j := rfl
end CL

/-- **The coding `MixedGridL` when the messages of the retained sources are the paper's**: equal
messages iff equal codes, finitely many patches.  The meshes shrink with the visit; `Np` does not
depend on it. -/
theorem exists_gridL [Countable S.Msg] (Mo : MixedObjects S h)
    (Db Dt : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) (q : Bool) {cz ct : ℝ} (hcz : 0 < cz)
    (hct : 0 < ct) (Np : ℕ) (pk : ℕ → ℕ → S.X → ℕ)
    (hpk : ∀ N j, ∀ ω ∈ S.Ret N j, pk N j ω < Np)
    (hcode : ∀ N j ω N' j' ω', ω ∈ S.Ret N j → ω' ∈ S.Ret N' j' →
      (S.msg N j ω = S.msg N' j' ω' ↔
        code Mo Db Dt pk q cz ct N j ω = code Mo Db Dt pk q cz ct N' j' ω')) :
    ∃ G : MixedGridL Mo Db Dt, G.Np = Np ∧ G.q = q ∧ G.cz = cz ∧ G.ct = ct := by
  classical
  obtain ⟨en, hen⟩ := exists_injective_nat S.Msg
  obtain ⟨C, hCr, hCn⟩ : ∃ C : S.Msg → KeyM K.d × (Fin (K.d * K.d) → ℤ) × (Fin (K.d * K.d) → ℤ),
      (∀ N j ω, ω ∈ S.Ret N j → C (S.msg N j ω) = code Mo Db Dt pk q cz ct N j ω) ∧
      ∀ μ, (¬ ∃ N j ω, ω ∈ S.Ret N j ∧ S.msg N j ω = μ) → (C μ).1.1 = Np + en μ := by
    have hex : ∀ μ, ∃ c : KeyM K.d × (Fin (K.d * K.d) → ℤ) × (Fin (K.d * K.d) → ℤ),
        (∀ N j ω, ω ∈ S.Ret N j → S.msg N j ω = μ → c = code Mo Db Dt pk q cz ct N j ω) ∧
        ((¬ ∃ N j ω, ω ∈ S.Ret N j ∧ S.msg N j ω = μ) → c.1.1 = Np + en μ) := by
      intro μ
      by_cases hμ : ∃ N j ω, ω ∈ S.Ret N j ∧ S.msg N j ω = μ
      · obtain ⟨N, j, ω, hω, e⟩ := hμ
        exact ⟨code Mo Db Dt pk q cz ct N j ω,
          fun N' j' ω' hω' e' => (hcode _ _ _ _ _ _ hω hω').1 (e.trans e'.symm),
          fun hn => absurd ⟨N, j, ω, hω, e⟩ hn⟩
      · exact ⟨((Np + en μ, 0, (0, true), 0), 0, 0),
          fun N' j' ω' hω' e' => absurd ⟨N', j', ω', hω', e'⟩ hμ, fun _ => rfl⟩
    choose C hC using hex
    exact ⟨C, fun N j ω hω => (hC _).1 N j ω hω rfl, fun μ => (hC μ).2⟩
  obtain ⟨key, hkey⟩ : ∃ key : S.Msg → KeyM K.d, ∀ μ, key μ = ((C μ).1.1, (C μ).1.2.1,
      Mo.msgBin μ, if Mo.binned then Mo.rowBin μ else 0) := ⟨_, fun _ => rfl⟩
  have hkeyR : ∀ N j ω, ω ∈ S.Ret N j → key (S.msg N j ω) = (code Mo Db Dt pk q cz ct N j ω).1 := by
    intro N j ω hω
    rw [hkey, hCr N j ω hω, Mo.hmsgBin N j ω hω, code_pk, code_jv, code_key]
    by_cases hb : Mo.binned = true
    · rw [ite_eq_left hb, ite_eq_left hb, Mo.hcurBin hb N j ω hω]
    · rw [ite_eq_right hb, ite_eq_right hb]
  have hfl : ∀ {m x : ℝ}, 0 < m → |m * (⌊x / m⌋ : ℝ) - x| ≤ m := by
    intro m x hm
    have h1 := Int.floor_le (x / m)
    have h2 := Int.lt_floor_add_one (x / m)
    rw [le_div_iff₀ hm] at h1
    rw [div_lt_iff₀ hm] at h2
    rw [abs_le]; constructor <;> nlinarith
  have hbin : ∀ {n : ℕ} {m : ℝ} (_ : 0 < m) (f : Fin n → ℤ),
      bin m (fun i => m * (f i : ℝ)) = f := by
    intro n m hm f
    funext i
    change ⌊m * (f i : ℝ) / m⌋ = f i
    rw [mul_div_cancel_left₀ _ hm.ne', Int.floor_intCast]
  refine ⟨{
    Np := Np
    kp := fun μ => (C μ).1.1
    hkp := fun N j ω hω => by rw [hCr N j ω hω, code_pk]; exact hpk N j ω hω
    jv := fun μ => (C μ).1.2.1
    hjv := fun N j ω hω => by rw [hCr N j ω hω, code_jv]
    q := q
    cz := cz
    hcz := hcz
    ct := ct
    hct := hct
    zb := fun μ i => meshR cz (key μ) * ((C μ).2.1 i : ℝ)
    zt' := fun μ i => meshT ct (key μ) * ((C μ).2.2 i : ℝ)
    hmsg_code := ?_
    hzb := ?_
    hzt := ?_ }, rfl, rfl, rfl, rfl⟩
  · intro μ μ' h1 h2 h3
    simp only [← hkey] at h1 h2 h3
    have hk1 : (key μ).1 = (key μ').1 := by rw [h1]
    rw [hkey, hkey] at hk1
    rw [hbin (meshR_pos hcz _), hbin (meshR_pos hcz _)] at h2
    rw [hbin (meshT_pos hct _), hbin (meshT_pos hct _)] at h3
    by_cases hμ : ∃ N j ω, ω ∈ S.Ret N j ∧ S.msg N j ω = μ <;>
      by_cases hμ' : ∃ N j ω, ω ∈ S.Ret N j ∧ S.msg N j ω = μ'
    · obtain ⟨N, j, ω, hω, rfl⟩ := hμ
      obtain ⟨N', j', ω', hω', rfl⟩ := hμ'
      refine (hcode _ _ _ _ _ _ hω hω').2 ?_
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [← hkeyR _ _ _ hω, ← hkeyR _ _ _ hω']; exact h1
      · rw [← hCr _ _ _ hω, ← hCr _ _ _ hω']; exact h2
      · cases q
        · rw [code_f, code_f]
        · rw [← hCr _ _ _ hω, ← hCr _ _ _ hω']; exact h3 rfl
    · exfalso
      obtain ⟨N, j, ω, hω, rfl⟩ := hμ
      have h4 : (C (S.msg N j ω)).1.1 < Np := by rw [hCr _ _ _ hω, code_pk]; exact hpk _ _ _ hω
      have h5 := hCn μ' hμ'
      have h6 : (C (S.msg N j ω)).1.1 = (C μ').1.1 := hk1
      omega
    · exfalso
      obtain ⟨N, j, ω, hω, rfl⟩ := hμ'
      have h4 : (C (S.msg N j ω)).1.1 < Np := by rw [hCr _ _ _ hω, code_pk]; exact hpk _ _ _ hω
      have h5 := hCn μ hμ
      have h6 : (C μ).1.1 = (C (S.msg N j ω)).1.1 := hk1
      omega
    · have h5 := hCn μ hμ
      have h5' := hCn μ' hμ'
      have h6 : (C μ).1.1 = (C μ').1.1 := hk1
      exact hen (by omega)
  · intro N j ω hω i
    simp only [← hkey]
    have e : meshR cz (key (S.msg N j ω)) = mR Mo cz j ω := by rw [hkeyR N j ω hω, mesh_b]
    have hp : 0 < mR Mo cz j ω := by rw [← e]; exact meshR_pos hcz _
    rw [e, hCr N j ω hω, code_b]
    exact hfl hp
  · intro hq N j ω hω i
    simp only [← hkey]
    have e : meshT ct (key (S.msg N j ω)) = mT ct j := by rw [hkeyR N j ω hω, mesh_t]
    have hp : 0 < mT ct j := by rw [← e]; exact meshT_pos hct _
    subst hq
    rw [e, hCr N j ω hω, code_t]
    exact hfl hp

/-- the retained visits of a skeleton, named through the facts of the skeleton -/
abbrev retOf (_ : GridGiven S) : ℕ → ℕ → Set S.X := S.Ret

/-! ## 3. The objects of the mixed experiment, read from the messages -/

section Objs

variable {𝒜 : Type} {p : ℕ}

/-- **What the skeleton of the stage satisfies when its cells are the code** (tex 3597-3606,
4170-4179): `e` reads the code from a message, `ι j ω` the plaque datum of the earlier point.
Proved for the stage (`Sat15Mix.codeOf_skel`). -/
structure CodeOf (S : Skeleton K.dc p₀) (C : CellDat 𝒜 p K.d) (e : S.Msg → MCode K.d)
    (ι : ℕ → S.X → (ℕ × 𝒜) × (Fin p → ℝ)) : Prop where
  code : ∀ N j, ∀ ω ∈ S.Ret N j, e (S.msg N j ω) = C.code (ι j ω)
  inj : ∀ N j ω N' j' ω', ω ∈ S.Ret N j → ω' ∈ S.Ret N' j' →
    e (S.msg N j ω) = e (S.msg N' j' ω') → S.msg N j ω = S.msg N' j' ω'
  time : ∀ j ω, (ι j ω).1.1 = j
  row : ∀ N j, ∀ ω ∈ S.Ret N j, C.yv (ι j ω).1 = S.y N j ω

/-- **The objects of the mixed experiment from the code** (D, tex 4171-4179): the bins of `α` and
of the second row are read from the message. -/
noncomputable def CodeOf.objs {S : Skeleton K.dc p₀} {C : CellDat 𝒜 p K.d} {e : S.Msg → MCode K.d}
    {ι : ℕ → S.X → (ℕ × 𝒜) × (Fin p → ℝ)} (H : CodeOf S C e ι) (hG : GridGiven S)
    (hρ : 0 < C.ρb) (h : ℕ) : MixedObjects S h where
  alpha := fun j ω => C.al (ι j ω).1
  msgBin := fun μ => (e μ).1.2.2.1
  hmsgBin := fun N j ω hω => by rw [H.code N j ω hω]; rfl
  ρb := C.ρb
  hρb := hρ
  binned := C.bd
  rowBin := fun μ => (e μ).1.2.2.2
  hrowBin := fun N j ω hω => by
    rw [← S.hmsg_out N j (j + h) ω hω, H.code N (j + h) ω hω.2, ← hG.row N j h ω hω,
      ← H.row N (j + h) ω hω.2]
    rfl
  hcurBin := fun hb N j ω hω => by
    rw [H.code N j ω hω, ← H.row N j ω hω]
    show (if C.bd = true then _ else _) = _
    rw [ite_eq_left hb]

/-- **The coding of the messages by the cells of `D̃ + Q'` and `D̃`** (D, tex 4170-4179): from the
code, if at the retained sources the recorded coordinates are those of the planes. -/
theorem CodeOf.exists_grid {S : Skeleton K.dc p₀} [Countable S.Msg] {C : CellDat 𝒜 p K.d}
    {e : S.Msg → MCode K.d} {ι : ℕ → S.X → (ℕ × 𝒜) × (Fin p → ℝ)} (H : CodeOf S C e ι)
    (hG : GridGiven S) (hρ : 0 < C.ρb) (h : ℕ) {Db Dt : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)}
    (hb : ∀ N j, ∀ ω ∈ S.Ret N j, ∀ i, C.Zb (ι j ω).1 i = projCoord rfl (Db j ω) i)
    (ht : C.q = true → ∀ N j, ∀ ω ∈ S.Ret N j, ∀ i,
      C.Zt (ι j ω).1 i = projCoord rfl (Dt j ω) i)
    (hcz : 0 < C.cz) (hct : 0 < C.ct) {Np : ℕ} (hN : ∀ y, C.px y < Np) :
    ∃ G : MixedGridL (H.objs hG hρ h) Db Dt, G.Np = Np ∧ G.q = C.q ∧ G.cz = C.cz ∧ G.ct = C.ct := by
  have key : ∀ N j ω, ω ∈ S.Ret N j →
      Sat15Mix.code (H.objs hG hρ h) Db Dt (fun _ j ω => C.px (ι j ω)) C.q C.cz C.ct N j ω =
        C.code (ι j ω) := by
    intro N j ω hω
    have h1 := H.time j ω
    have h2 := H.row N j ω hω
    have h3 : (fun i => projCoord rfl (Db j ω) i) = C.Zb (ι j ω).1 :=
      funext fun i => (hb N j ω hω i).symm
    refine Prod.ext (Prod.ext rfl (Prod.ext h1.symm (Prod.ext rfl ?_))) (Prod.ext ?_ ?_)
    · show (if C.bd = true then bin C.ρb (S.y N j ω) else 0) = if C.bd = true then _ else _
      rw [h2]
    · show bin (C.cz * Real.exp (-(j : ℝ)) * _) (fun i => projCoord rfl (Db j ω) i) =
        bin (C.cz * Real.exp (-((ι j ω).1.1 : ℝ)) * _) _
      rw [h3, h1]; rfl
    · show (if C.q = true then bin (C.ct * Real.exp (-(j : ℝ)))
        (fun i => projCoord rfl (Dt j ω) i) else 0) = if C.q = true then
          bin (C.ct * Real.exp (-((ι j ω).1.1 : ℝ))) _ else 0
      by_cases hq : C.q = true
      · rw [ite_eq_left hq, ite_eq_left hq, h1,
          show (fun i => projCoord rfl (Dt j ω) i) = C.Zt (ι j ω).1 from
            funext fun i => (ht hq N j ω hω i).symm]
      · rw [ite_eq_right hq, ite_eq_right hq]
  refine exists_gridL (H.objs hG hρ h) Db Dt C.q hcz hct Np (fun _ j ω => C.px (ι j ω))
    (fun N j ω _ => hN _) fun N j ω N' j' ω' hω hω' => ?_
  rw [key _ _ _ hω, key _ _ _ hω', ← H.code _ _ _ hω, ← H.code _ _ _ hω']
  exact ⟨fun h => congrArg e h, H.inj _ _ _ _ _ _ hω hω'⟩

end Objs

end Code

end Sat15Mix
end RationalBilliards
