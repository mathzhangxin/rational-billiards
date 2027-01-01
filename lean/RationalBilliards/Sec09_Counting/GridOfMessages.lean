/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.DiscreteGrid
import RationalBilliards.Sec09_Counting.DiscreteMessageCode

/-!
# The grid of the constructed messages

Paper, Definition 9.1(c) (tex 3600–3610), 3903–3911: the message consists of the integer, the
patches, the cells of the planes, the coarse first-row cell and the selected patch with its integer
and its cell.  The cell of a selected patch records the cells of **the same planes** at the integers
`m'-1, m', m'+1`, `|m' - m| ≤ 1`; given the cell at `m` each of them is one of nine
(`exists_offset`). So for the code `stdCode` the finite part of the message, a remainder with a
fixed number of values and the cells of the two planes determine the message: `Sat12Disc.GridLow`
is constructed (`std_gridLow`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Disc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 ChartRestStage Sat12Disc
open Dynamics Moduli Thm18 StageCodingV3 StageGoodBlocks StageGraphObjs StageChartsV2 StratumCharts

section Offset

/-- **the cell at a near integer** (tex 2877: "Use dyadic plane cells by rounding the depths"): the
cell of a number at the side `c e^{-m₁}`, `|m₁ - m| ≤ 2`, is one of nine, given its cell at `c
e^{-m}` -/
lemma exists_offset {c x : ℝ} (hc : 0 < c) {m m₁ : ℤ} (hm : |m₁ - m| ≤ 2) : ∃ o : Fin 9,
    ⌊x / (c * Real.exp (-(m₁ : ℝ)))⌋ =
      ⌊Real.exp ((m₁ : ℝ) - m) * (⌊x / (c * Real.exp (-(m : ℝ)))⌋ : ℝ)⌋ + ((o : ℕ) : ℤ) := by
  set u := x / (c * Real.exp (-(m : ℝ))) with hu
  set r := Real.exp ((m₁ : ℝ) - m) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 8 := by
    have h1 : (m₁ : ℝ) - m ≤ 2 := by exact_mod_cast (abs_le.1 hm).2
    have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 := Real.exp_pos (1 : ℝ)
    calc r ≤ Real.exp 2 := Real.exp_le_exp.2 h1
      _ ≤ 8 := by rw [h2]; nlinarith
  have e : x / (c * Real.exp (-(m₁ : ℝ))) = r * u := by
    rw [hu, hr, Real.exp_sub, Real.exp_neg, Real.exp_neg]
    field_simp
  rw [e]
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h3 : r * (⌊u⌋ : ℝ) ≤ r * u := mul_le_mul_of_nonneg_left h1 hr0.le
  have h4 : r * u < r * (⌊u⌋ : ℝ) + ((8 : ℤ) : ℝ) := by
    have := mul_lt_mul_of_pos_left h2 hr0
    push_cast; nlinarith
  have h5 := Int.floor_le_floor h3
  have h6 : ⌊r * u⌋ ≤ ⌊r * (⌊u⌋ : ℝ)⌋ + 8 := by
    rw [← Int.floor_add_intCast]; exact Int.floor_le_floor h4.le
  exact ⟨⟨(⌊r * u⌋ - ⌊r * (⌊u⌋ : ℝ)⌋).toNat, by omega⟩, by
    show ⌊r * u⌋ = ⌊r * (⌊u⌋ : ℝ)⌋ + (((⌊r * u⌋ - ⌊r * (⌊u⌋ : ℝ)⌋).toNat : ℕ) : ℤ)
    omega⟩

end Offset

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas G Wf p} {K : DiscreteConstants} {hd : K.d = G.V.dV}

/-- **the cell of a selected patch** (tex 3600–3605, 2897–2899): an index `t`, the patch index and
the
cells of the code of the label `a` at the integers `m'-1, m', m'+1` -/
noncomputable def patchCell (C : CodeIn P) (j t : ℕ) (m' : ℤ) (a : ℕ × P.𝒜) : ℕ :=
  Encodable.encode ((t, C.pidx a),
    (fun s : Fin 3 => cellZ (C.c * Real.exp (-((m' + ((s : ℕ) : ℤ) - 1 : ℤ) : ℝ))) (C.pc a)),
    cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc a))

/-- **the form of a message** at a visit `j` of a source with label `a`: `m` the integer, `Nt` the
number of the indices of the selected patches -/
def MsgForm (C : CodeIn P) (Kp Nt j : ℕ) (a : ℕ × P.𝒜) (x : ℤ × (C.Cell × ℕ)) : Prop :=
  x.2.1.1 = C.pidx a ∧ x.2.1.2.1 = cellZ (C.c * Real.exp (-(x.1 : ℝ))) (C.pc a) ∧
  x.2.1.2.2.1 = cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc a) ∧
  (x.2.2 = 0 ∨ ∃ i < Kp, ∃ (m' : ℤ), ∃ t < Nt, |m' - x.1| ≤ 1 ∧
    x.2.2 = Encodable.encode (i, m', patchCell C j t m' a) + 1)

variable {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)}
    {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)} {hlbl : Measurable lbl} {pix : ℕ × P.𝒜 → ℕ}
    {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr} {hδ : 0 < δ}

/-- the remainders of a message: the index of the selected patch and the places of its three cells
-/
abbrev Rst (K : DiscreteConstants) (Nt : ℕ) : Type :=
  Fin Nt × (Fin 3 → Fin (K.d * K.d + K.d * K.d) → Fin 9)

/-- the plane cells from the cells of the coordinates -/
def rP (K : DiscreteConstants) (q : Bool) (b : Fin (K.d * K.d + K.d * K.d) → ℤ) :
    Fin (K.d * K.d + K.d * K.d) → ℤ :=
  Fin.append (fun i => b (Fin.natAdd _ i)) (fun i => if q then 0 else b (Fin.castAdd _ i))

/-- the graph cells from the cells of the coordinates -/
def rG (K : DiscreteConstants) (q : Bool) (b : Fin (K.d * K.d + K.d * K.d) → ℤ) :
    Fin (K.d * K.d) → ℤ := fun i => if q then b (Fin.castAdd _ i) else 0

/-- **the message from its finite part, the cells of the coordinates and the remainder** -/
noncomputable def recM (q : Bool) (LC : GeomAtlas.LabelCode (unitAreaLocus A))
    (hlbl : Measurable lbl) (hpix : Measurable pix) (hc : 0 < c) (hcr : 0 < cr) (hδ : 0 < δ)
    {Nt : ℕ} (Kp : ℕ) (k0 : Key0 p) (b : Fin (K.d * K.d + K.d * K.d) → ℤ) (k : Rst K Nt) :
    ℤ × ((stdCode G P hd q LC hlbl hpix hc hcr hδ).Cell × ℕ) :=
  (k0.1, (k0.2.1, rP K q b, rG K q b, k0.2.2.1),
    if k0.2.2.2.1 = Kp then 0 else
      Encodable.encode (k0.2.2.2.1, k0.2.2.2.2.1 + k0.1, Encodable.encode (((k.1 : ℕ), k0.2.1),
        (fun s : Fin 3 => (fun l => ⌊Real.exp (((k0.2.2.2.2.1 + k0.1 + ((s : ℕ) : ℤ) - 1 : ℤ) : ℝ) -
          k0.1) * ((rP K q b l : ℤ) : ℝ)⌋ + (((k.2 s l : Fin 9) : ℕ) : ℤ) :
            Fin (K.d * K.d + K.d * K.d) → ℤ)), rG K q b)) + 1)

/-- the cells of the coordinates of a message -/
lemma bin_zStd_right (x : ℤ × ((stdCode G P hd q LC hlbl hpix hc hcr hδ).Cell × ℕ))
    (i : Fin (K.d * K.d)) : bin 1 (zStd q LC hlbl hpix hc hcr hδ x) (Fin.natAdd _ i) =
      x.2.1.2.1 (Fin.castAdd (K.d * K.d) i) := by
  unfold bin zStd
  rw [Fin.append_right, div_one]
  exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩

lemma bin_zStd_left (x : ℤ × ((stdCode G P hd q LC hlbl hpix hc hcr hδ).Cell × ℕ))
    (i : Fin (K.d * K.d)) : bin 1 (zStd q LC hlbl hpix hc hcr hδ x) (Fin.castAdd _ i) =
      if q then x.2.1.2.2.1 i else x.2.1.2.1 (Fin.natAdd (K.d * K.d) i) := by
  unfold bin zStd
  rw [Fin.append_left, div_one]
  exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩

/-- **a message that occurs is determined** -/
theorem exists_recM {Kp Nt j : ℕ} {a : ℕ × P.𝒜} (hNt : 0 < Nt)
    {x : ℤ × ((stdCode G P hd q LC hlbl hpix hc hcr hδ).Cell × ℕ)}
    (hx : MsgForm (stdCode G P hd q LC hlbl hpix hc hcr hδ) Kp Nt j a x) :
    ∃ k : Rst K Nt, x = recM q LC hlbl hpix hc hcr hδ Kp
      (key0 (stdCode G P hd q LC hlbl hpix hc hcr hδ) Kp x)
      (bin 1 (zStd q LC hlbl hpix hc hcr hδ x)) k := by
  obtain ⟨M, ⟨pi, cP, cG, cz⟩, e⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := hx
  simp only at h1 h2 h3 h4
  set x : ℤ × ((stdCode G P hd q LC hlbl hpix hc hcr hδ).Cell × ℕ) := (M, (pi, cP, cG, cz), e)
    with hxd
  have eP : rP K q (bin 1 (zStd q LC hlbl hpix hc hcr hδ x)) = cP := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [rP, Fin.append_left, bin_zStd_right]
    · rw [rP, Fin.append_right, bin_zStd_left]
      cases q
      · rfl
      · have h5 := congrFun h2 (Fin.natAdd (K.d * K.d) i)
        unfold cellZ at h5
        rw [std_pc_right] at h5
        simp only [↓reduceIte, zero_div, Int.floor_zero] at h5 ⊢
        exact h5.symm
  have eG : rG K q (bin 1 (zStd q LC hlbl hpix hc hcr hδ x)) = cG := by
    funext i
    rw [rG, bin_zStd_left]
    cases q
    · have h5 := congrFun h3 i
      unfold cellZ at h5
      rw [std_gc] at h5
      simp only [Bool.false_eq_true, ↓reduceIte, zero_div, Int.floor_zero] at h5 ⊢
      exact h5.symm
    · rfl
  rcases h4 with h4 | ⟨i, hi, m', t, ht, hm, h4⟩
  · refine ⟨(⟨0, hNt⟩, fun _ _ => 0), ?_⟩
    have h5 : selDec Kp M e = (Kp, M, 0) := by rw [h4]; simp [selDec, Sat7DiscMsg.firstDec]
    have h6 : (key0 (stdCode G P hd q LC hlbl hpix hc hcr hδ) Kp x).2.2.2.1 = Kp :=
      congrArg Prod.fst h5
    rw [recM, eP, eG, ite_eq_left h6, hxd, h4]
    rfl
  · have ho : ∀ (s : Fin 3) (l : Fin (K.d * K.d + K.d * K.d)), ∃ o : Fin 9,
        cellZ (c * Real.exp (-((m' + ((s : ℕ) : ℤ) - 1 : ℤ) : ℝ)))
          ((stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a) l =
        ⌊Real.exp (((m' + ((s : ℕ) : ℤ) - 1 : ℤ) : ℝ) - M) * ((cP l : ℤ) : ℝ)⌋ +
          ((o : ℕ) : ℤ) := fun s l => by
      rw [h2]
      refine exists_offset hc ?_
      have hs := s.2
      rw [abs_le] at hm ⊢
      constructor <;> omega
    choose o ho using ho
    refine ⟨(⟨t, ht⟩, o), ?_⟩
    have h5 : selDec Kp M e = (i, m', patchCell (stdCode G P hd q LC hlbl hpix hc hcr hδ) j t m' a)
      := by
      rw [h4, selDec, Sat7DiscMsg.firstDec, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
        Encodable.encodek]
      rfl
    have h6 : (key0 (stdCode G P hd q LC hlbl hpix hc hcr hδ) Kp x).2.2.2.1 = i :=
      congrArg Prod.fst h5
    have h7 : (key0 (stdCode G P hd q LC hlbl hpix hc hcr hδ) Kp x).2.2.2.2.1 +
        (key0 (stdCode G P hd q LC hlbl hpix hc hcr hδ) Kp x).1 = m' := by
      show (selDec Kp M e).2.1 - M + M = m'
      rw [h5]; ring
    have h8 : (key0 (stdCode G P hd q LC hlbl hpix hc hcr hδ) Kp x).2.1 = pi := rfl
    have h9 : (key0 (stdCode G P hd q LC hlbl hpix hc hcr hδ) Kp x).1 = M := rfl
    rw [recM, eP, eG, ite_eq_right (by rw [h6]; exact hi.ne), h6, h7, h8, h9]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show e = _
    rw [h4]
    refine congrArg (fun y : ℕ => Encodable.encode (i, m', y) + 1) ?_
    unfold patchCell
    refine congrArg Encodable.encode (Prod.ext (Prod.ext rfl h1.symm) (Prod.ext ?_ h3.symm))
    funext s l
    exact ho s l

/-- **`Sat12Disc.GridLow` for the constructed code**, proved (tex 3600–3610) -/
noncomputable def std_gridLow {p₀ : ℝ} (S : Skeleton K p₀) (h : ℕ) {Kp Np Nt : ℕ} (hNt : 0 < Nt)
    (hNp : ∀ a, pix a < Np)
    (u : S.Msg → ℤ × ((stdCode G P hd q LC hlbl hpix hc hcr hδ).Cell × ℕ))
    (hu : ∀ N j ω, ω ∈ S.Ret N j → ∃ a,
      MsgForm (stdCode G P hd q LC hlbl hpix hc hcr hδ) Kp Nt j a (u (S.msg N j ω))) :
    GridLow S h (stdCode G P hd q LC hlbl hpix hc hcr hδ) Kp u := by
  classical
  let R : ℤ × ((stdCode G P hd q LC hlbl hpix hc hcr hδ).Cell × ℕ) → Rst K Nt → Prop := fun x k =>
    x = recM q LC hlbl hpix hc hcr hδ Kp
      (key0 (stdCode G P hd q LC hlbl hpix hc hcr hδ) Kp x)
      (bin 1 (zStd q LC hlbl hpix hc hcr hδ x)) k
  let kc : ℤ × ((stdCode G P hd q LC hlbl hpix hc hcr hδ).Cell × ℕ) → ℕ := fun x =>
    if hk : ∃ k, R x k then (Fintype.equivFin (Rst K Nt) hk.choose : ℕ)
    else Fintype.card (Rst K Nt) + Encodable.encode x
  have hkcv : ∀ x (hk : ∃ k, R x k), kc x = (Fintype.equivFin (Rst K Nt) hk.choose : ℕ) :=
    fun x hk => dite_eq_left hk
  have hkcn : ∀ x (_ : ¬ ∃ k, R x k), kc x = Fintype.card (Rst K Nt) + Encodable.encode x :=
    fun x hk => dite_eq_right hk
  exact
  { Np := Np
    hNp := hNp
    nk := Fintype.card (Rst K Nt)
    kc := kc
    hkc := fun N j ω hω => by
      obtain ⟨a, ha⟩ := hu N j ω hω
      rw [hkcv _ (exists_recM hNt ha)]
      exact Fin.is_lt _
    n := K.d * K.d + K.d * K.d
    z := zStd q LC hlbl hpix hc hcr hδ
    hcode := fun x y h1 h2 h3 => by
      by_cases hx : ∃ k, R x k <;> by_cases hy : ∃ k, R y k
      · rw [hkcv x hx, hkcv y hy] at h2
        have h4 : hx.choose = hy.choose := (Fintype.equivFin (Rst K Nt)).injective (Fin.ext h2)
        have h5 := hx.choose_spec
        have h6 := hy.choose_spec
        rw [h4] at h5
        calc x = _ := h5
          _ = _ := by rw [h1, h3]
          _ = y := h6.symm
      · rw [hkcv x hx, hkcn y hy] at h2
        have := (Fintype.equivFin (Rst K Nt) hx.choose).is_lt
        omega
      · rw [hkcn x hx, hkcv y hy] at h2
        have := (Fintype.equivFin (Rst K Nt) hy.choose).is_lt
        omega
      · rw [hkcn x hx, hkcn y hy] at h2
        exact Encodable.encode_injective (Nat.add_left_cancel h2) }

end Sat15Disc
end RationalBilliards
