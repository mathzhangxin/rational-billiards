/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.SmallGraphs

/-!
# The message code of the discrete stage

The matching rule (tex 2848, 2864–2880, 3600–3609) as a function of the plaque datum: the entries
of the projector of the absolute plane `P = πD` at the mesh of the absolute test, those of `D` at
the second mesh, and a patch index with finitely many values that refines a given one and is
constant on a set of genuine labels ("pulling the conull sets back … before selecting witnesses",
tex 3687–3689).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Disc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageDiscV7 NearTwoMesh Disc38AbsTest
  RelPrefix58 StageTestsV4 Sat7Rel MixedCase ChartRestStage Sat10Len Sat12Disc
open Dynamics Moduli Thm18 StageCodingV3 StageGoodBlocks StageGraphObjs StageChartsV2 StratumCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p) {dK : ℕ} {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-! ## The coordinates -/

/-- the entries of the projector of the range of a matrix -/
lemma projCoord_range {d q : ℕ} (M : Matrix (Fin d) (Fin q) ℝ) (i : Fin (d * d)) :
    projCoord rfl (LinearMap.range M.mulVecLin) i =
      pM M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := rfl

/-- the entries of the projector of the plaque plane `D` -/
noncomputable def prD (a : ℕ × P.𝒜) : Fin (K.d * K.d) → ℝ := projCoord rfl (planeOf G P hd a)

/-- the entries of the projector of the absolute plane `P = πD` -/
noncomputable def prA (a : ℕ × P.𝒜) : Fin (K.d * K.d) → ℝ :=
  projCoord rfl ((planeOf G P hd a).map (absK G hd).mulVecLin)

lemma planeOf_eq_range (a : ℕ × P.𝒜) :
    planeOf G P hd a = LinearMap.range (coneMatK G P hd a).mulVecLin := by
  ext x
  rw [mem_planeOf_iff]
  exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩

lemma planeAbs_eq_range (a : ℕ × P.𝒜) : (planeOf G P hd a).map (absK G hd).mulVecLin =
    LinearMap.range (absK G hd * coneMatK G P hd a).mulVecLin := by
  rw [planeOf_eq_range, Matrix.mulVecLin_mul, LinearMap.range_comp]

lemma measurable_prD : Measurable (prD G P hd) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h : Measurable fun a => pM (coneMatK G P hd a) := measurable_pM.comp
    (measurable_coneMatK G P hd)
  have e : (fun a => prD G P hd a i) = fun a => pM (coneMatK G P hd a)
      (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := funext fun a => by
    rw [prD, planeOf_eq_range, projCoord_range]
  rw [e]
  exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp h)

lemma measurable_prA : Measurable (prA G P hd) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h : Measurable fun a => pM (absK G hd * coneMatK G P hd a) :=
    measurable_pM.comp (meas_mul measurable_const (measurable_coneMatK G P hd))
  have e : (fun a => prA G P hd a i) = fun a => pM (absK G hd * coneMatK G P hd a)
      (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := funext fun a => by
    rw [prA, planeAbs_eq_range, projCoord_range]
  rw [e]
  exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp h)

/-! ## The patch index -/

/-- a finite reading as an index -/
lemma exists_finIdx {α β : Type*} [MeasurableSpace α] [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {f : α → β} (hf : Measurable f) (hfin : (range f).Finite) :
    ∃ (Np : ℕ) (π : α → ℕ), Measurable π ∧ (∀ a, π a < Np) ∧ ∀ a a', π a = π a' → f a = f a' := by
  obtain ⟨e, he⟩ := exists_injective_nat β
  obtain ⟨M, hM⟩ := ((hfin.image e).bddAbove)
  exact ⟨M + 1, fun a => e (f a), (Measurable.of_discrete (f := e)).comp hf,
    fun a => Nat.lt_succ_of_le (hM ⟨f a, ⟨a, rfl⟩, rfl⟩), fun a a' h => he h⟩

/-- **What the patch index records** (C/D; tex 2848, 3063, 3687–3689): `pG` a finite index of the
atlas, `𝒢` the labels that are used, `Rb` the bound of the rows, `ρ` the size of the patches -/
structure PixOK (pG : P.𝒜 → ℕ) (𝒢 : Set (ℕ × P.𝒜)) (Rb ρ : ℝ) (pix : ℕ × P.𝒜 → ℕ) : Prop where
  /-- (D) it refines the index of the atlas -/
  hpG : ∀ a a', pix a = pix a' → pG a.2 = pG a'.2
  /-- (D) labels with the index of a used label are used and lie in the same small patches -/
  hcl : ∀ a a', pix a = pix a' → a ∈ 𝒢 → eucl (labRow G P a) ≤ Rb → a' ∈ 𝒢 ∧
    (∀ i, |prD G P hd a i - prD G P hd a' i| ≤ ρ) ∧ (∀ i, |prA G P hd a i - prA G P hd a' i| ≤ ρ) ∧
    ∀ k, |labRow G P a k - labRow G P a' k| ≤ ρ

/-- the cells of side `ρ` of bounded coordinates are finitely many -/
lemma finite_cells {r : ℕ} {ρ R : ℝ} :
    (cellZ (r := r) ρ '' {v | ∀ k, |v k| ≤ R}).Finite := by
  refine (Set.Finite.pi' fun _ : Fin r => Set.finite_Icc (-(⌈|R| / |ρ|⌉ + 1) : ℤ)
    (⌈|R| / |ρ|⌉ + 1)).subset ?_
  rintro _ ⟨v, hv, rfl⟩ k
  have h : |v k / ρ| ≤ ⌈|R| / |ρ|⌉ := by
    rw [abs_div]
    exact (div_le_div_of_nonneg_right ((hv k).trans (le_abs_self R)) (abs_nonneg ρ)).trans
      (Int.le_ceil _)
  refine ⟨?_, ?_⟩
  · have h1 := (abs_le.1 h).1
    have h2 := Int.lt_floor_add_one (v k / ρ)
    show -(⌈|R| / |ρ|⌉ + 1) ≤ ⌊v k / ρ⌋
    have : ((-(⌈|R| / |ρ|⌉ + 1) : ℤ) : ℝ) ≤ ⌊v k / ρ⌋ := by push_cast; linarith
    exact_mod_cast this
  · have h1 := (abs_le.1 h).2
    have h2 := Int.floor_le (v k / ρ)
    show ⌊v k / ρ⌋ ≤ ⌈|R| / |ρ|⌉ + 1
    have : (⌊v k / ρ⌋ : ℝ) ≤ ((⌈|R| / |ρ|⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

lemma abs_apply_le_eucl {n : ℕ} (v : Fin n → ℝ) (k : Fin n) : |v k| ≤ eucl v := by
  rw [eucl_eq_norm]; exact PiLp.norm_apply_le (WithLp.toLp 2 v) k

/-- **the patch index exists** -/
theorem exists_pix {pG : P.𝒜 → ℕ} (hpG : Measurable pG) (hfin : (range pG).Finite)
    {𝒢 : Set (ℕ × P.𝒜)} (h𝒢 : MeasurableSet 𝒢) (Rb : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (Np : ℕ) (pix : ℕ × P.𝒜 → ℕ), Measurable pix ∧ (∀ a, pix a < Np) ∧
      PixOK G P hd pG 𝒢 Rb ρ pix := by
  classical
  let U : Set (ℕ × P.𝒜) := {a | a ∈ 𝒢 ∧ eucl (labRow G P a) ≤ Rb}
  have hU : MeasurableSet U := h𝒢.inter (measurableSet_le
    (continuous_eucl.measurable.comp (measurable_labRow G P)) measurable_const)
  let cl : ℕ × P.𝒜 → (Fin (K.d * K.d) → ℤ) × (Fin (K.d * K.d) → ℤ) × (Fin G.V.dV → ℤ) := fun a =>
    (cellZ ρ (prD G P hd a), cellZ ρ (prA G P hd a), cellZ ρ (labRow G P a))
  have hcl : Measurable cl := (measurable_cellZ ρ (measurable_prD G P hd)).prodMk
    ((measurable_cellZ ρ (measurable_prA G P hd)).prodMk
      (measurable_cellZ ρ (measurable_labRow G P)))
  let f : ℕ × P.𝒜 → ℕ × ℕ × ((Fin (K.d * K.d) → ℤ) × (Fin (K.d * K.d) → ℤ) × (Fin G.V.dV → ℤ)) :=
    fun a => (pG a.2, if a ∈ U then (1, cl a) else (0, 0))
  have hf : Measurable f := (hpG.comp measurable_snd).prodMk
    (Measurable.ite hU (measurable_const.prodMk hcl) measurable_const)
  have hrf : (range f).Finite := by
    have h1 := finite_cells (r := K.d * K.d) (ρ := ρ) (R := 1)
    have h2 := finite_cells (r := G.V.dV) (ρ := ρ) (R := Rb)
    refine (hfin.prod (((Set.finite_singleton 1).prod (h1.prod (h1.prod h2))).union
      (Set.finite_singleton (0, 0)))).subset ?_
    rintro _ ⟨a, rfl⟩
    refine ⟨⟨a.2, rfl⟩, ?_⟩
    show (if a ∈ U then (1, cl a) else (0, 0)) ∈ _
    split_ifs with h
    · exact Or.inl ⟨rfl, ⟨_, abs_projCoord_le _, rfl⟩, ⟨_, abs_projCoord_le _, rfl⟩,
        ⟨_, fun k => (abs_apply_le_eucl _ k).trans h.2, rfl⟩⟩
    · exact Or.inr rfl
  obtain ⟨Np, pix, h1, h2, h3⟩ := exists_finIdx hf hrf
  refine ⟨Np, pix, h1, h2, ⟨fun a a' h => congrArg Prod.fst (h3 a a' h), fun a a' h ha hb => ?_⟩⟩
  have h4 : (if a ∈ U then (1, cl a) else (0, 0)) = if a' ∈ U then (1, cl a') else (0, 0) :=
    congrArg Prod.snd (h3 a a' h)
  rw [ite_eq_left (show a ∈ U from ⟨ha, hb⟩)] at h4
  by_cases h5 : a' ∈ U
  · rw [ite_eq_left h5] at h4
    have h6 : cl a = cl a' := congrArg Prod.snd h4
    exact ⟨h5.1, abs_sub_le_of_cellZ hρ (congrArg Prod.fst h6),
      abs_sub_le_of_cellZ hρ (congrArg (fun q => q.2.1) h6),
      abs_sub_le_of_cellZ hρ (congrArg (fun q => q.2.2) h6)⟩
  · rw [ite_eq_right h5] at h4
    exact absurd (congrArg Prod.fst h4) one_ne_zero

/-! ## The code -/

/-- **The message code of a discrete stage** (D; tex 2864–2880): `q`: whether `Q ≠ 0`; `lbl`: the
ergodic label of a plaque label, `LC` a Borel code of the labels; `pix` the patch index, `c, cr` the
widths, `δ` the side of the coarse first-row cells -/
noncomputable def stdCode (q : Bool) (LC : GeomAtlas.LabelCode (unitAreaLocus A))
    {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)} (hlbl : Measurable lbl) {pix : ℕ × P.𝒜 → ℕ}
    (hpix : Measurable pix) {c cr δ : ℝ} (hc : 0 < c) (hcr : 0 < cr) (hδ : 0 < δ) : CodeIn P where
  LC := LC
  lblR := lbl
  hlblR := hlbl
  pidx := pix
  hpidx := hpix
  r := K.d * K.d + K.d * K.d
  pc := fun a => Fin.append (prA G P hd a) (if q then 0 else prD G P hd a)
  hpc := measurable_pi_iff.2 fun k => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Fin.append_left]
      exact (measurable_pi_apply i).comp (measurable_prA G P hd)
    · simp only [Fin.append_right]
      cases q
      · exact (measurable_pi_apply i).comp (measurable_prD G P hd)
      · exact measurable_const
  r' := K.d * K.d
  gc := fun a => if q then prD G P hd a else 0
  hgc := by cases q <;> simp [measurable_prD]
  c := c
  hc := hc
  cr := cr
  hcr := hcr
  δ := δ
  hδ := hδ

variable {G P hd}
variable {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)}
    {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)} {hlbl : Measurable lbl} {pix : ℕ × P.𝒜 → ℕ}
    {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr} {hδ : 0 < δ}

lemma std_pc_left (a : ℕ × P.𝒜) (i : Fin (K.d * K.d)) :
    (stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a (Fin.castAdd (K.d * K.d) i) = prA G P hd a i :=
  Fin.append_left _ _ i

lemma std_pc_right (a : ℕ × P.𝒜) (i : Fin (K.d * K.d)) :
    (stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a (Fin.natAdd (K.d * K.d) i) =
      if q then 0 else prD G P hd a i :=
  (Fin.append_right _ _ i).trans (by split_ifs <;> rfl)

lemma std_gc (a : ℕ × P.𝒜) (i : Fin (K.d * K.d)) :
    (stdCode G P hd q LC hlbl hpix hc hcr hδ).gc a i = if q then prD G P hd a i else 0 := by
  show (if q then prD G P hd a else 0) i = _
  split_ifs <;> rfl

/-- the Lipschitz constant of the planes in the entries of the projectors -/
noncomputable def Ldd (K : DiscreteConstants) : ℝ := K.d * K.d

lemma Ldd_nonneg (K : DiscreteConstants) : 0 ≤ Ldd K := by unfold Ldd; positivity

/-- **the plane coordinates are Lipschitz coordinates of `P`** (tex 2848, 2877) -/
lemma std_A {a a' : ℕ × P.𝒜} {s : ℝ}
    (h : ∀ k, |(stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a k -
      (stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a' k| ≤ s) :
    ∀ v ∈ (planeOf G P hd a').map (absK G hd).mulVecLin,
      distTo ((planeOf G P hd a).map (absK G hd).mulVecLin) v ≤ Ldd K * s * eucl v :=
  distTo_le_of_projCoord fun i => by
    have := h (Fin.castAdd _ i)
    rwa [std_pc_left, std_pc_left] at this

/-- **the plane and graph coordinates are Lipschitz coordinates of `D`** (tex 2848, 2877–2880) -/
lemma std_F {a a' : ℕ × P.𝒜} {s s' : ℝ} (hs : 0 ≤ s) (_ : 0 ≤ s')
    (h : ∀ k, |(stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a k -
      (stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a' k| ≤ s)
    (h' : ∀ k, |(stdCode G P hd q LC hlbl hpix hc hcr hδ).gc a k -
      (stdCode G P hd q LC hlbl hpix hc hcr hδ).gc a' k| ≤ s') :
    ∀ v ∈ planeOf G P hd a', distTo (planeOf G P hd a) v ≤ Ldd K * (s + κQ q * s') * eucl v := by
  have hL := Ldd_nonneg K
  intro v hv
  cases q
  · have h1 := distTo_le_of_projCoord (E := planeOf G P hd a) (F := planeOf G P hd a')
      (s := s) (fun i => by
        have := h (Fin.natAdd _ i)
        rw [std_pc_right, std_pc_right] at this
        simpa [prD] using this) v hv
    simpa [κQ, Ldd] using h1
  · have h1 := distTo_le_of_projCoord (E := planeOf G P hd a) (F := planeOf G P hd a')
      (s := s') (fun i => by
        have := h' i
        rw [std_gc, std_gc] at this
        simpa [prD] using this) v hv
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg v))
    refine mul_le_mul_of_nonneg_left ?_ hL
    simp only [κQ, ite_true, one_mul]
    linarith

/-- the coordinates of the fine cells of a message: the middle of the cells of both planes, in units
of their sides (tex 2877, 3607–3609, 3910) -/
noncomputable def zStd (q : Bool) (LC : GeomAtlas.LabelCode (unitAreaLocus A))
    (hlbl : Measurable lbl) (hpix : Measurable pix) (hc : 0 < c) (hcr : 0 < cr) (hδ : 0 < δ)
    (x : ℤ × ((stdCode G P hd q LC hlbl hpix hc hcr hδ).Cell × ℕ)) :
    Fin (K.d * K.d + K.d * K.d) → ℝ :=
  Fin.append
    (fun i => ((if q then x.2.1.2.2.1 i else x.2.1.2.1 (Fin.natAdd (K.d * K.d) i) : ℤ) : ℝ) + 1 / 2)
    (fun i => ((x.2.1.2.1 (Fin.castAdd (K.d * K.d) i) : ℤ) : ℝ) + 1 / 2)

/-- **the fine cells of the constructed code are cells of the two planes** (`Sat12Disc.PlaneCode`),
proved; `Ret` the retained sources, `x N j ω` the message, whose cells are those of the source at
the integer `mt` -/
noncomputable def stdCode_planeCode {Ret : ℕ → ℕ → Set (unitAreaLocus A)}
    {x : ℕ → ℕ → unitAreaLocus A → ℤ × ((stdCode G P hd q LC hlbl hpix hc hcr hδ).Cell × ℕ)}
    (hx : ∀ N j ω, ω ∈ Ret N j →
      (x N j ω).2.1.2.1 = cellZ (c * Real.exp (-((x N j ω).1 : ℝ)))
        ((stdCode G P hd q LC hlbl hpix hc hcr hδ).pc (PlaqueAtlasT.earlyPt P j ω).1) ∧
      (x N j ω).2.1.2.2.1 = cellZ (cr * Real.exp (-(j : ℝ)))
        ((stdCode G P hd q LC hlbl hpix hc hcr hδ).gc (PlaqueAtlasT.earlyPt P j ω).1)) :
    PlaneCode hd (stdCode G P hd q LC hlbl hpix hc hcr hδ) q Ret (fun N j ω => (x N j ω).1)
      (fun N j ω => zStd q LC hlbl hpix hc hcr hδ (x N j ω)) where
  Lp := Ldd K
  hLp := Ldd_nonneg K
  hF := fun N j ω ω' _ _ _ s s' hs hs' h h' => std_F hs hs' h h'
  hA := fun N j ω ω' _ _ _ s _ h => std_A h
  Cz := 1
  hCz := le_rfl
  e₁ := Fin.castAdd _
  e₂ := Fin.natAdd _
  hcov := fun i => Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun i => Or.inr ⟨i, rfl⟩) i
  hz₁ := fun N j ω hω i => by
    obtain ⟨h1, h2⟩ := hx N j ω hω
    have hp := sideF_pos (stdCode G P hd q LC hlbl hpix hc hcr hδ) q (x N j ω).1 j
    have key := abs_mid_sub_le hp (prD G P hd (PlaqueAtlasT.earlyPt P j ω).1 i)
    rw [one_mul, zStd, Fin.append_left]
    have e : (if q then (x N j ω).2.1.2.2.1 i else (x N j ω).2.1.2.1 (Fin.natAdd (K.d * K.d) i) :
      ℤ) =
        ⌊prD G P hd (PlaqueAtlasT.earlyPt P j ω).1 i /
          sideF (stdCode G P hd q LC hlbl hpix hc hcr hδ) q (x N j ω).1 j⌋ := by
      cases q
      · have h3 := congrFun h1 (Fin.natAdd (K.d * K.d) i)
        unfold cellZ at h3
        rw [std_pc_right] at h3
        exact h3
      · have h3 := congrFun h2 i
        unfold cellZ at h3
        rw [std_gc] at h3
        exact h3
    rw [e]
    exact key
  hz₂ := fun N j ω hω i => by
    obtain ⟨h1, h2⟩ := hx N j ω hω
    have hp := sideA_pos (stdCode G P hd q LC hlbl hpix hc hcr hδ) (x N j ω).1
    have key := abs_mid_sub_le hp (prA G P hd (PlaqueAtlasT.earlyPt P j ω).1 i)
    rw [one_mul, zStd, Fin.append_right]
    have h3 := congrFun h1 (Fin.castAdd (K.d * K.d) i)
    unfold cellZ at h3
    rw [std_pc_left] at h3
    rw [h3]
    exact key

end Sat15Disc
end RationalBilliards
