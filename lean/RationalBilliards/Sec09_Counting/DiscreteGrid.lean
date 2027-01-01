/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.StagePlaneData
import RationalBilliards.Sec09_Counting.MessageOfPatch

/-!
# The grid of the discrete stage

Definition 9.1(c) (tex 3600–3610), Lemma 9.6 and the next cells (tex 3903–3929), and the chart
norms (tex 3719–3723, 3763–3771, 3795, 3924–3925): `GridFacts` lists the properties of messages and
return matrices that hold for the skeleton, `GridLow` the lower bounds of the frames that the
counting uses.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat12Disc

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 ExperimentCore DiscreteAssembly StratumDisc
  StageIncV3 ChartRestStage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas G Wf p}

section Sel

/-- the entry of the selected patch as (patch, its integer, its cell); `(Kp, m, 0)` when no patch is
hit -/
def selDec (Kp : ℕ) (m : ℤ) (n : ℕ) : ℕ × ℤ × ℕ := (Sat7DiscMsg.firstDec n).getD (Kp, m, 0)

/-- a remainder, `0` or `1` at the entries that occur, by which `selDec` determines the entry -/
def selRem (Kp : ℕ) (m : ℤ) (n : ℕ) : ℕ :=
  if n = Encodable.encode (selDec Kp m n) + 1 then 0 else n + 1

end Sel

/-- the finite part of a message: the matching integer, the patch index of the frames, the coarse
first-row cell, the selected patch, its integer relative to that of the message, a remainder -/
abbrev Key0 (p : ℕ) : Type := ℤ × ℕ × (Fin p → ℤ) × ℕ × ℤ × ℕ

instance (p : ℕ) : DecidableEq (Key0 p) := inferInstance

/-- the finite part of a message -/
def key0 (C : CodeIn P) (Kp : ℕ) (c : ℤ × (C.Cell × ℕ)) : Key0 p :=
  (c.1, c.2.1.1, c.2.1.2.2.2, (selDec Kp c.1 c.2.2).1, (selDec Kp c.1 c.2.2).2.1 - c.1,
    selRem Kp c.1 c.2.2)

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **What is known of the messages and matrices of the skeleton of the discrete builder** (all
proved,
`Sat12Disc.gridFacts_skel24`): premise handed to the prover of the grid inputs -/
structure GridFacts (S : Skeleton K p₀) (C : CodeIn P) (Kp : ℕ) (u : S.Msg → ℤ × (C.Cell × ℕ))
    (cW : ℝ) : Prop where
  hcW : 0 ≤ cW
  /-- the chart norms (tex 3721–3723, 3925), `Sat11Com.GridNorm S K.C` -/
  norm : ∀ (N j l : ℕ) (ω : S.X), ω ∈ S.Ret N j → ω ∈ S.Ret N (j + l) → ∀ v : Fin K.d → ℝ,
    nsq v ≤ K.C ^ 2 * nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ v) ∧
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ v) ≤ (K.C * Real.exp (2 * l)) ^ 2 * nsq v
  /-- continuation and bounded radius (tex 3763–3771, 3795),
  `Sat11Com.GridCont S (K.a₀ * K.ρb) (K.C₀ * K.ρb)` -/
  cont : (∀ N j l ω ω', ω ∈ S.Ret N j ∩ S.Ret N (j + l) → ω' ∈ S.Ret N j ∩ S.Ret N (j + l) →
    S.msg N j ω = S.msg N j ω' → ∀ x : Fin K.d → ℝ,
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ (x - S.y N j ω)) ≤ (K.a₀ * K.ρb) ^ 2 →
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω')) *ᵥ (x - S.y N j ω')) ≤ (K.a₀ * K.ρb) ^ 2 →
    Real.exp l • S.A (S.out N j (j + l) ω) = Real.exp l • S.A (S.out N j (j + l) ω')) ∧
    ∀ N j ω ω', ω ∈ S.Ret N j → ω' ∈ S.Ret N j → S.msg N j ω = S.msg N j ω' →
      nsq (S.y N j ω - S.y N j ω') ≤ (K.C₀ * K.ρb) ^ 2
  /-- the patch index of the message is that of a plaque label -/
  pix : ∀ N j ω, ω ∈ S.Ret N j → ∃ a, (u (S.msg N j ω)).2.1.1 = C.pidx a
  /-- the matching integer changes by `O(1 + l)` (tex 3906, 3929) -/
  step : ∀ N j l ω, ω ∈ S.Ret N j ∩ S.Ret N (j + l) →
    |((u (S.msg N (j + l) ω)).1 : ℝ) - (u (S.msg N j ω)).1| ≤ cW * (1 + l) + 2
  /-- and by at most `2 l + O(1)` ("a fine mesh at the next visit is at least a compact multiple of
  `e^{-2l}` times its present value", tex 3929–3930) -/
  step2 : ∀ N j l ω, 1 ≤ j → ω ∈ S.Ret N j ∩ S.Ret N (j + l) →
    ((u (S.msg N (j + l) ω)).1 : ℝ) - (u (S.msg N j ω)).1 ≤ 2 * l + (cW + 2)
  /-- the cube coordinate is in `[0, 1)` (tex 2943–2945) -/
  row : ∀ N j ω, ω ∈ S.Ret N j → ∀ k, 0 ≤ (u (S.msg N j ω)).2.1.2.2.2 k ∧
    (u (S.msg N j ω)).2.1.2.2.2 k ≤ ⌈1 / C.δ⌉
  /-- the selected patch: its integer and that of the message satisfy `0 ≤ W_j - m < 2` both -/
  sel : ∀ N j ω, ω ∈ S.Ret N j → (u (S.msg N j ω)).2.2 = 0 ∨ ∃ i < Kp, ∃ (m' : ℤ) (c : ℕ),
    (u (S.msg N j ω)).2.2 = Encodable.encode (i, m', c) + 1 ∧ |m' - (u (S.msg N j ω)).1| ≤ 1

/-- **The grid inputs that are left** (the companion of `StageIncV3.ChartGridPin`). -/
structure GridLow (S : Skeleton K p₀) (h : ℕ) (C : CodeIn P) (Kp : ℕ)
    (u : S.Msg → ℤ × (C.Cell × ℕ)) where
  /-- (C) the patch index of the frames takes finitely many values ("finite patches for the
  Grassmannians", tex 2848) -/
  Np : ℕ
  hNp : ∀ a, C.pidx a < Np
  /-- (D) the finite remainder of the fine cells: the position of the cells of the patch relative to
  those of the stage (the cells at the integers `m - 1, m, m + 1` and those of the selected patch
  are
  cells of one plane) -/
  nk : ℕ
  kc : ℤ × (C.Cell × ℕ) → ℕ
  /-- (D) at the messages of retained visits -/
  hkc : ∀ N j ω, ω ∈ S.Ret N j → kc (u (S.msg N j ω)) < nk
  /-- (D) the real coordinates of the fine cells, in units of the mesh of their group (tex 2877,
  3607–3609, 3910) -/
  n : ℕ
  z : ℤ × (C.Cell × ℕ) → Fin n → ℝ
  /-- (D) "the message determines the cells" (tex 3600–3604): the finite part, the remainder and the
  unit cells of the coordinates determine the message -/
  hcode : ∀ c c', key0 C Kp c = key0 C Kp c' → kc c = kc c' → bin 1 (z c) = bin 1 (z c') → c = c'

variable {S : Skeleton K p₀} {h : ℕ} {C : CodeIn P} {Kp : ℕ} {u : S.Msg → ℤ × (C.Cell × ℕ)}
  {cW : ℝ}

/-- the key of a message -/
noncomputable def GridLow.key (L : GridLow S h C Kp u) (c : S.Msg) : Key0 p × ℕ :=
  (key0 C Kp (u c), L.kc (u c))

/-- the number of keys per matching integer -/
noncomputable def GridLow.Nk (L : GridLow S h C Kp u) : ℕ :=
  L.Np * (Fintype.card (Fin p → Fin (⌈1 / C.δ⌉.toNat + 1)) * ((Kp + 1) * (3 * (2 * L.nk))))

/-- the constant of the counts of the next keys -/
noncomputable def GridLow.Ck (L : GridLow S h C Kp u) (cW : ℝ) : ℝ := (2 * cW + 7) * L.Nk

/-- the key of a retained message at a given matching integer lies in a finite set with `Nk`
elements -/
lemma GridLow.key_mem (L : GridLow S h C Kp u) (F : GridFacts S C Kp u cW) {N j : ℕ} {ω : S.X}
    (hω : ω ∈ S.Ret N j) :
    ((key0 C Kp (u (S.msg N j ω))).2, L.kc (u (S.msg N j ω))) ∈
      ((Finset.range L.Np ×ˢ (Finset.univ.image fun f : Fin p → Fin (⌈1 / C.δ⌉.toNat + 1) =>
        fun k => ((f k : ℕ) : ℤ)) ×ˢ Finset.range (Kp + 1) ×ˢ Finset.Icc (-1 : ℤ) 1 ×ˢ
          Finset.range 2) ×ˢ Finset.range L.nk) := by
  classical
  set c := u (S.msg N j ω) with hc
  have h1 : c.2.1.1 < L.Np := by obtain ⟨a, ha⟩ := F.pix N j ω hω; rw [ha]; exact L.hNp a
  have h2 := F.row N j ω hω
  have h3 : (selDec Kp c.1 c.2.2).1 < Kp + 1 ∧ |(selDec Kp c.1 c.2.2).2.1 - c.1| ≤ 1 ∧
      selRem Kp c.1 c.2.2 < 2 := by
    rcases F.sel N j ω hω with h | ⟨i, hi, m', q, h, h'⟩
    · rw [← hc] at h
      rw [h]
      have e : selDec Kp c.1 0 = (Kp, c.1, 0) := by simp [selDec, Sat7DiscMsg.firstDec]
      refine ⟨by rw [e]; omega, by rw [e]; simp, ?_⟩
      unfold selRem; split_ifs <;> omega
    · rw [← hc] at h h'
      have e : selDec Kp c.1 c.2.2 = (i, m', q) := by
        rw [h, selDec, Sat7DiscMsg.firstDec, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
          Encodable.encodek]
        rfl
      refine ⟨by rw [e]; show i < Kp + 1; omega, by rw [e]; exact h', ?_⟩
      unfold selRem
      rw [e, ite_eq_left h]
      omega
  simp only [key0, Finset.mem_product, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
      true_and,
    Finset.mem_Icc]
  refine ⟨⟨h1, ⟨fun k => ⟨(c.2.1.2.2.2 k).toNat, ?_⟩, funext fun k => ?_⟩, h3.1, abs_le.1 h3.2.1,
    h3.2.2⟩, L.hkc N j ω hω⟩
  · exact Nat.lt_succ_of_le (Int.toNat_le_toNat (h2 k).2)
  · exact Int.toNat_of_nonneg (h2 k).1

/-- **the count of the next keys** (tex 3903–3911, 3929): sources with one message have at most
`O(1 + l)` next keys -/
theorem GridLow.card_key_le (L : GridLow S h C Kp u) (F : GridFacts S C Kp u cW) (N j l : ℕ)
    (T : Finset S.X) (hT : ∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l))
    (hm : ∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') :
    ((T.image fun ω => L.key (S.msgOf (S.out N j (j + l) ω))).card : ℝ) ≤ L.Ck cW * (1 + l) := by
  classical
  have hcW := F.hcW
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, h₀⟩
  · simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero, Ck]
    positivity
  have e : ∀ ω ∈ T, S.msgOf (S.out N j (j + l) ω) = S.msg N (j + l) ω := fun ω hω =>
    (S.hmsg_out N j (j + l) ω (hT ω hω)).symm
  set m₀ : ℤ := (u (S.msg N j ω₀)).1
  set B : ℝ := cW * (1 + l) + 2 with hB
  set k : ℤ := ⌈B⌉ with hk
  have hB0 : 0 ≤ B := by positivity
  have hk0 : 0 ≤ k := Int.ceil_nonneg hB0
  set Fin₂ := ((Finset.range L.Np ×ˢ (Finset.univ.image fun f : Fin p → Fin (⌈1 / C.δ⌉.toNat + 1) =>
    fun k => ((f k : ℕ) : ℤ)) ×ˢ Finset.range (Kp + 1) ×ˢ Finset.Icc (-1 : ℤ) 1 ×ˢ
      Finset.range 2) ×ˢ Finset.range L.nk) with hF2
  have hF2c : Fin₂.card ≤ L.Nk := by
    rw [hF2]
    simp only [Finset.card_product, Finset.card_range, Int.card_Icc]
    have h1 : (Finset.univ.image fun f : Fin p → Fin (⌈1 / C.δ⌉.toNat + 1) =>
        fun k => ((f k : ℕ) : ℤ)).card ≤ Fintype.card (Fin p → Fin (⌈1 / C.δ⌉.toNat + 1)) :=
      Finset.card_image_le
    unfold GridLow.Nk
    calc _ ≤ L.Np * (Fintype.card (Fin p → Fin (⌈1 / C.δ⌉.toNat + 1)) *
          ((Kp + 1) * ((1 + 1 - (-1 : ℤ)).toNat * 2))) * L.nk := by gcongr
      _ = _ := by
          rw [show (1 + 1 - (-1 : ℤ)).toNat = 3 from rfl]; ring
  have hsub : (T.image fun ω => L.key (S.msgOf (S.out N j (j + l) ω))) ⊆
      (Finset.Icc (m₀ - k) (m₀ + k) ×ˢ Fin₂).image fun q => ((q.1, q.2.1), q.2.2) := by
    intro y hy
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hy
    have h1 := F.step N j l ω (hT ω hω)
    rw [hm ω hω ω₀ h₀] at h1
    have h2 := (abs_le.1 (h1.trans (Int.le_ceil B)))
    refine Finset.mem_image.2 ⟨((u (S.msg N (j + l) ω)).1,
      ((key0 C Kp (u (S.msg N (j + l) ω))).2, L.kc (u (S.msg N (j + l) ω)))),
      Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, L.key_mem F (hT ω hω).2⟩, ?_⟩
    · have : ((m₀ - k : ℤ) : ℝ) ≤ (u (S.msg N (j + l) ω)).1 := by push_cast; linarith [h2.1]
      exact_mod_cast this
    · have : ((u (S.msg N (j + l) ω)).1 : ℝ) ≤ ((m₀ + k : ℤ) : ℝ) := by push_cast; linarith [h2.2]
      exact_mod_cast this
    · simp only [e ω hω]; rfl
  have h5 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product, Int.card_Icc] at h5
  have h6 : ((m₀ + k + 1 - (m₀ - k)).toNat : ℝ) = 2 * k + 1 := by
    have : ((m₀ + k + 1 - (m₀ - k)).toNat : ℤ) = 2 * k + 1 := by
      rw [Int.toNat_of_nonneg (by linarith)]; ring
    exact_mod_cast this
  have h7 : (k : ℝ) < B + 1 := Int.ceil_lt_add_one _
  have h8 : (2 : ℝ) * k + 1 ≤ (2 * cW + 7) * (1 + l) := by nlinarith
  calc ((T.image fun ω => L.key (S.msgOf (S.out N j (j + l) ω))).card : ℝ)
      ≤ ((m₀ + k + 1 - (m₀ - k)).toNat : ℝ) * (Fin₂.card : ℝ) := by exact_mod_cast h5
    _ ≤ (2 * cW + 7) * (1 + l) * L.Nk := by
        rw [h6]
        have h9 : (Fin₂.card : ℝ) ≤ L.Nk := by exact_mod_cast hF2c
        have h10 : (0 : ℝ) ≤ 2 * k + 1 := by have : (0 : ℝ) ≤ k := by exact_mod_cast hk0
                                             linarith
        exact mul_le_mul h8 h9 (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [GridLow.Ck]; ring

/-- **The chart grid from the facts of the skeleton and the lower bounds** -/
noncomputable def GridLow.toPin (L : GridLow S h C Kp u) (F : GridFacts S C Kp u cW)
    (hu : Function.Injective u) {Rg : ℝ} (hRg : 0 ≤ Rg)
    (hnear_gap : ∀ N j l (T : Finset S.X), h < l →
      (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l)) →
      (∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') →
      (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + l) ω) = S.A (S.out N j (j + l) ω')) →
      ∀ k : Key0 p × ℕ, ∃ ctr : Fin L.n → ℝ, ∀ ω ∈ T,
        (key0 C Kp (u (S.msg N (j + l) ω)), L.kc (u (S.msg N (j + l) ω))) = k →
        ∀ i, |L.z (u (S.msg N (j + l) ω)) i - ctr i| ≤ Rg * Real.exp (4 * l))
    {Cst Bk : ℝ} (hinit : ∀ (_ : DecidableEq S.O) (N l : ℕ) (T : Finset S.X),
      (∀ ω ∈ T, ω ∈ S.Ret N l) → ((T.image fun ω => S.init N l ω).card : ℝ) ≤
        Cst * (1 + l) * Real.exp (Bk * l)) :
    ChartGridPin S h where
  n := L.n
  α := Key0 p × ℕ
  key := L.key
  z := fun c => L.z (u c)
  r := fun _ => 1
  hr := fun _ => one_pos
  hmsg_code := fun c c' h1 h2 => hu (L.hcode _ _ (congrArg Prod.fst h1) (congrArg Prod.snd h1) h2)
  hinv := fun N j l ω _ hω v => (F.norm N j l ω hω.1 hω.2 v).1
  hup := fun N j ω hω v => (F.norm N j h ω hω.1 hω.2 v).2
  Cj := K.C + 1
  hCj := by have := K.hC; linarith
  hjac := fun N j l ω _ hω => by
    have hc : 0 ≤ K.C * Real.exp (2 * l) := mul_nonneg K.hC (Real.exp_pos _).le
    refine (GridAtStage.sqrt_gramDet_le_of_nsq _ hc fun v =>
      (F.norm N j l ω hω.1 hω.2 v).2).trans ?_
    gcongr
    linarith
  hrad := F.cont.2
  hcont := fun N j l ω ω' _ hω hω' hm x h1 h2 => F.cont.1 N j l ω ω' hω hω' hm x h1 h2
  Cks := L.Ck cW
  hkey_rest := fun N j T h1 h2 _ => L.card_key_le F N j h T h1 h2
  Ckl := L.Ck cW
  hkey_gap := fun N j l T _ h1 h2 _ => L.card_key_le F N j l T h1 h2
  Rg := Rg
  hRg := hRg
  hnear_gap := fun N j l T h0 h1 h2 h3 k => by
    obtain ⟨ctr, hctr⟩ := hnear_gap N j l T h0 h1 h2 h3 k
    refine ⟨ctr, fun ω hω hk i => ?_⟩
    rw [← S.hmsg_out N j (j + l) ω (h1 ω hω)] at hk ⊢
    rw [mul_one]
    exact hctr ω hω hk i
  β := S.O
  dβ := Classical.decEq _
  nI := 0
  keyI := id
  zt := fun _ i => i.elim0
  cr := 1
  hcr := one_pos
  hinit_code := fun _ _ _ h _ => h
  Cst := Cst
  Bk := Bk
  hkeyI := fun N l T hT => by
    have h := hinit (Classical.decEq _) N l T hT
    convert h
    rfl
  ctrI := fun i => i.elim0
  Rt := 0
  hRt := le_rfl
  hbox := fun _ _ _ _ i => i.elim0

end Sat12Disc
end RationalBilliards
