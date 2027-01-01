/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.IntegralPeriodMaps

/-!
# The marked points of a period manifold

Paper, tex 757–764, 985–990, 2184–2187.  A *marked point* is a point `x` of `X` with the germ at
`x` of an integral period map, that is, with a marking of `H¹(S, Σ; ℤ)`.  The set `Fr d X` of the
marked points has the topology of the étalé space (sections: `y ↦ (y, [f]_y)`).

* `Fr.mk_eq`, `Fr.eventually_mk`: equality and neighbourhoods;
* `Fr.t2`, `Fr.sc`: `Fr d X` is Hausdorff and second countable;
* `Fr.act`, `Fr.continuous_act`: the lifted action of `SL(2, ℝ)`, `h (x, [f]) = (h x, [h f h⁻¹])`;
  it is
  an action of `SL(2, ℝ)` itself, so "a full rotation by `2π` returns the original marking" (tex
  989–990);
* the action of `GL_d(ℤ)` by change of the marking, with `Fr.exists_smul`, `Fr.free`: free and
  transitive on the marked points over one point of `X`.
-/

open Set Filter Topology Matrix
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat19Com

open Dynamics

/-- `GL_d(ℤ)` is countable -/
theorem countable_GZ (d : ℕ) : Countable (GZ d) := by
  have : Countable (Matrix (Fin d) (Fin d) ℤ) := inferInstanceAs (Countable (Fin d → Fin d → ℤ))
  exact Function.Injective.countable (f := fun S : GZ d => S.val) fun S T h => Units.ext h

section Fr

variable (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X]

/-- two pairs (integral period map, point) are one marked point when the points are equal and the
germs of the maps are -/
def frSetoid : Setoid {q : (X → PeriodSpace d) × X // IsPer q.1 q.2} where
  r q q' := q.1.2 = q'.1.2 ∧ q.1.1 =ᶠ[𝓝 q.1.2] q'.1.1
  iseqv :=
    { refl := fun _ => ⟨rfl, EventuallyEq.rfl⟩
      symm := fun {q q'} h => ⟨h.1.symm, by rw [← h.1]; exact h.2.symm⟩
      trans := fun {q q' q''} h h' => ⟨h.1.trans h'.1, h.2.trans (by rw [h.1]; exact h'.2)⟩ }

/-- **the marked points of `X`** -/
def Fr : Type := Quotient (frSetoid d X)

variable {d X}

namespace Fr

/-- the marked point `(x, [f])` -/
def mk (f : X → PeriodSpace d) (x : X) (h : IsPer f x) : Fr d X := Quotient.mk _ ⟨(f, x), h⟩

lemma ind {P : Fr d X → Prop} (h : ∀ f x hf, P (mk f x hf)) (p : Fr d X) : P p :=
  Quotient.ind (fun q => h q.1.1 q.1.2 q.2) p

lemma mk_eq {f f' : X → PeriodSpace d} {x x' : X} {h : IsPer f x} {h' : IsPer f' x'} :
    mk f x h = mk f' x' h' ↔ x = x' ∧ f =ᶠ[𝓝 x] f' := by
  constructor
  · intro e; exact Quotient.exact e
  · intro e; exact Quotient.sound e

/-- the point of `X` below a marked point -/
def base (p : Fr d X) : X := Quotient.lift (s := frSetoid d X) (fun q => q.1.2) (fun _ _ h => h.1) p

/-- the developed periods of a marked point -/
def dv (p : Fr d X) : PeriodSpace d :=
  Quotient.lift (s := frSetoid d X) (fun q => q.1.1 q.1.2) (fun q q' h => by
    have h1 : q.1.1 q.1.2 = q'.1.1 q.1.2 := h.2.self_of_nhds
    rw [h1, h.1]) p

@[simp] lemma base_mk (f : X → PeriodSpace d) (x : X) (h : IsPer f x) : base (mk f x h) = x := rfl
@[simp] lemma dv_mk (f : X → PeriodSpace d) (x : X) (h : IsPer f x) : dv (mk f x h) = f x := rfl

/-- a set is open when with a marked point it contains the nearby marked points of the same sheet -/
instance : TopologicalSpace (Fr d X) where
  IsOpen O := ∀ f x h, mk f x h ∈ O → ∀ᶠ y in 𝓝 x, ∃ h', mk f y h' ∈ O
  isOpen_univ := fun _ _ h _ => h.eventually.mono fun _ h' => ⟨h', trivial⟩
  isOpen_inter := fun O O' hO hO' f x h hx => by
    filter_upwards [hO f x h hx.1, hO' f x h hx.2] with y h1 h2
    exact ⟨h1.choose, h1.choose_spec, h2.choose_spec⟩
  isOpen_sUnion := fun s hs f x h hx => by
    obtain ⟨O, hO, hx⟩ := hx
    filter_upwards [hs O hO f x h hx] with y h1
    exact ⟨h1.choose, O, hO, h1.choose_spec⟩

/-- **neighbourhoods of a marked point** -/
lemma mem_nhds_mk {f : X → PeriodSpace d} {x : X} {h : IsPer f x} {O : Set (Fr d X)} :
    O ∈ 𝓝 (mk f x h) ↔ ∀ᶠ y in 𝓝 x, ∃ h', mk f y h' ∈ O := by
  constructor
  · intro hO
    obtain ⟨O', hO', ho, hx⟩ := mem_nhds_iff.1 hO
    filter_upwards [ho f x h hx] with y h1 using ⟨h1.choose, hO' h1.choose_spec⟩
  · intro hO
    let N : Set (Fr d X) := {q | ∃ y, (∀ᶠ z in 𝓝 y, ∃ h', mk f z h' ∈ O) ∧ ∃ h', q = mk f y h'}
    refine mem_nhds_iff.2 ⟨N, ?_, ?_, ⟨x, hO, h, rfl⟩⟩
    · rintro q ⟨y, hy, h', rfl⟩
      exact hy.self_of_nhds.choose_spec
    · rintro f' x' h' ⟨y, hy, h1, h2⟩
      obtain ⟨rfl, h3⟩ := mk_eq.1 h2
      filter_upwards [hy.eventually_nhds, h3.eventually_nhds, h'.eventually, h1.eventually]
        with z h4 h5 h6 h7
      exact ⟨h6, z, h4, h7, mk_eq.2 ⟨rfl, h5⟩⟩

lemma eventually_mk {f : X → PeriodSpace d} {x : X} {h : IsPer f x} {P : Fr d X → Prop} :
    (∀ᶠ p in 𝓝 (mk f x h), P p) ↔ ∀ᶠ y in 𝓝 x, ∃ h', P (mk f y h') := mem_nhds_mk

/-- convergence to a marked point: the points converge, and the marked points lie on the sheet -/
lemma tendsto_mk {T : Type*} {l : Filter T} {F : T → Fr d X} {f : X → PeriodSpace d} {x : X}
    {h : IsPer f x} (h1 : Tendsto (fun t => base (F t)) l (𝓝 x))
    (h2 : ∀ᶠ t in l, ∃ h', F t = mk f (base (F t)) h') : Tendsto F l (𝓝 (mk f x h)) := by
  intro O hO
  rw [mem_map]
  filter_upwards [h1.eventually (mem_nhds_mk.1 hO), h2] with t h3 h4
  obtain ⟨h5, h6⟩ := h3
  obtain ⟨h7, h8⟩ := h4
  show F t ∈ O
  rw [h8]; exact h6

lemma continuous_base : Continuous (base : Fr d X → X) := by
  refine continuous_iff_continuousAt.2 (ind fun f x h O hO => ?_)
  rw [mem_map, mem_nhds_mk]
  filter_upwards [hO, h.eventually] with y h1 h2 using ⟨h2, h1⟩

/-- `GL_d(ℤ)` acts by change of the marking -/
noncomputable instance : MulAction (GZ d) (Fr d X) where
  smul S p := Quotient.map' (s₁ := frSetoid d X) (s₂ := frSetoid d X)
    (fun q => ⟨(fun y => pm (gl d S) (q.1.1 y), q.1.2), q.2.smulZ S⟩)
    (fun _ _ h => ⟨h.1, h.2.mono fun _ h' => congrArg (pm (gl d S)) h'⟩) p
  one_smul := ind fun f _ _ => mk_eq.2 ⟨rfl, Eventually.of_forall fun y => pm_one (f y)⟩
  mul_smul S T := ind fun f _ _ => mk_eq.2 ⟨rfl, Eventually.of_forall fun y => pm_mul S T (f y)⟩

lemma smul_mk (S : GZ d) (f : X → PeriodSpace d) (x : X) (h : IsPer f x) :
    S • mk f x h = mk (fun y => pm (gl d S) (f y)) x (h.smulZ S) := rfl

lemma base_smul (S : GZ d) (p : Fr d X) : base (S • p) = base p :=
  ind (P := fun p => base (S • p) = base p) (fun _ _ _ => rfl) p

lemma dv_smul (S : GZ d) (p : Fr d X) : dv (S • p) = pm (gl d S) (dv p) :=
  ind (P := fun p => dv (S • p) = pm (gl d S) (dv p)) (fun _ _ _ => rfl) p

lemma continuous_smulZ (S : GZ d) : Continuous fun p : Fr d X => S • p := by
  refine continuous_iff_continuousAt.2 (ind fun f x h => ?_)
  refine tendsto_mk ?_ ?_
  · simp only [base_smul]; exact continuous_base.tendsto (mk f x h)
  · refine eventually_mk.2 (h.eventually.mono fun y h' => ⟨h', h'.smulZ S, rfl⟩)

/-- the action of `GL_d(ℤ)` is free -/
lemma free {S : GZ d} {p : Fr d X} (hS : S • p = p) : S = 1 := by
  induction p using ind with
  | h f x h => exact h.eq_one (mk_eq.1 hS).2

variable [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  (hP : IsIntegralPeriodManifold d X A)

include hP

/-- the action of `GL_d(ℤ)` is transitive on the markings of one point -/
lemma exists_smul {p p' : Fr d X} (h : base p = base p') : ∃ S : GZ d, S • p = p' := by
  induction p using ind with
  | h f x hf =>
  induction p' using ind with
  | h f' x' hf' =>
  obtain rfl : x = x' := h
  obtain ⟨S, hS⟩ := hf.trans hP hf'
  exact ⟨S, mk_eq.2 ⟨rfl, hS.symm⟩⟩

/-- **`Fr d X` is Hausdorff** -/
theorem t2 [T2Space X] : T2Space (Fr d X) := by
  refine t2_iff_nhds.2 fun {p p'} hne => ?_
  by_contra hcon
  have hbt : NeBot (𝓝 p ⊓ 𝓝 p') := hne
  apply hcon
  by_cases hb : base p = base p'
  · obtain ⟨S, rfl⟩ := exists_smul hP hb
    induction p using ind with
    | h f x h =>
    by_contra _
    have h1 : {q | ∃ y h', q = mk f y h'} ∈ 𝓝 (mk f x h) :=
      mem_nhds_mk.2 (h.eventually.mono fun y h' => ⟨h', y, h', rfl⟩)
    have h2 : {q | ∃ y h', q = mk (fun y => pm (gl d S) (f y)) y h'} ∈ 𝓝 (S • mk f x h) :=
      mem_nhds_mk.2 (h.eventually.mono fun y h' => ⟨h'.smulZ S, y, h'.smulZ S, rfl⟩)
    obtain ⟨q, ⟨y, h3, e1⟩, ⟨z, h4, e2⟩⟩ := hbt.nonempty_of_mem (inter_mem_inf h1 h2)
    obtain ⟨rfl, h5⟩ := mk_eq.1 (e1.symm.trans e2)
    have h6 : S = 1 := h3.eq_one h5.symm
    rw [h6, one_smul] at hcon
    exact hcon rfl
  · exfalso
    have h1 : Tendsto base (𝓝 p ⊓ 𝓝 p') (𝓝 (base p)) :=
      (continuous_base.tendsto p).mono_left inf_le_left
    have h2 : Tendsto base (𝓝 p ⊓ 𝓝 p') (𝓝 (base p')) :=
      (continuous_base.tendsto p').mono_left inf_le_right
    exact hb (tendsto_nhds_unique h1 h2)

/-- **`Fr d X` is second countable** (countable atlas, countable `GL_d(ℤ)`) -/
theorem sc [SecondCountableTopology X] : SecondCountableTopology (Fr d X) := by
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : X => (chartAt (PeriodSpace d) x).source)
    fun x => (chartAt (PeriodSpace d) x).open_source.mem_nhds (mem_chart_source _ _)
  have : Countable s := hs.to_subtype
  have := countable_GZ d
  let Y : Type := Σ i : s × GZ d, (chartAt (PeriodSpace d) (i.1 : X)).source
  have hper : ∀ (i : s × GZ d) (y : (chartAt (PeriodSpace d) (i.1 : X)).source),
      IsPer (fun z => pm (gl d i.2) (chartAt (PeriodSpace d) (i.1 : X) z)) (y : X) := fun i y =>
    (isPer_chart (chart_mem_atlas _ _) y.2).smulZ i.2
  let σ : Y → Fr d X := fun q => mk _ q.2 (hper q.1 q.2)
  have hc : Continuous σ := by
    refine continuous_sigma fun i => continuous_iff_continuousAt.2 fun y => ?_
    exact tendsto_mk continuous_subtypeVal.continuousAt
      (Eventually.of_forall fun z => ⟨hper i z, rfl⟩)
  have ho : IsOpenMap σ := by
    refine isOpenMap_sigma.2 fun i => IsOpenMap.of_nhds_le fun y O hO => ?_
    rw [mem_map] at hO
    refine mem_nhds_mk.2 ?_
    have h1 : ∀ᶠ z in 𝓝 (y : X), ∀ hz : z ∈ (chartAt (PeriodSpace d) (i.1 : X)).source,
        σ ⟨i, ⟨z, hz⟩⟩ ∈ O := by
      rw [nhds_subtype_eq_comap] at hO
      obtain ⟨N, hN, hNO⟩ := hO
      exact mem_of_superset hN fun z hz hz' => hNO (a := ⟨z, hz'⟩) hz
    filter_upwards [h1, (chartAt (PeriodSpace d) (i.1 : X)).open_source.mem_nhds y.2] with z h2 h3
    exact ⟨hper i ⟨z, h3⟩, h2 h3⟩
  have hsur : Function.Surjective σ := by
    refine ind fun f x h => ?_
    have hx : x ∈ ⋃ x ∈ s, (chartAt (PeriodSpace d) x).source := by rw [hsU]; trivial
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hx
    obtain ⟨T, hT⟩ := h.chart hP (chart_mem_atlas _ z) hxz
    exact ⟨⟨(⟨z, hz⟩, T), ⟨x, hxz⟩⟩, mk_eq.2 ⟨rfl, hT.symm⟩⟩
  exact IsOpenQuotientMap.secondCountableTopology ⟨hsur, hc, ho⟩

/-- **the lifted action of `SL(2, ℝ)`** (tex 989–990): `h (x, [f]) = (h x, [h f h⁻¹])` -/
noncomputable def act (h : SL(2, ℝ)) (p : Fr d X) : Fr d X :=
  Quotient.map' (s₁ := frSetoid d X) (s₂ := frSetoid d X)
    (fun q => ⟨(ac h q.1.1, h • q.1.2), q.2.act hP h⟩)
    (fun q q' e => by
      have hc : ContinuousSMul SL(2, ℝ) X := hP.continuousSMul_sl2
      refine ⟨congrArg (h • ·) e.1, ?_⟩
      have h1 : Tendsto (fun z : X => h⁻¹ • z) (𝓝 (h • q.1.2)) (𝓝 q.1.2) := by
        have := (continuous_const_smul h⁻¹).tendsto (h • q.1.2)
        rwa [inv_smul_smul] at this
      exact (h1.eventually e.2).mono fun z hz => congrArg (sl h) hz) p

lemma act_mk (h : SL(2, ℝ)) (f : X → PeriodSpace d) (x : X) (hf : IsPer f x) :
    act hP h (mk f x hf) = mk (ac h f) (h • x) (hf.act hP h) := rfl

lemma act_one (p : Fr d X) : act hP 1 p = p :=
  ind (P := fun p => act hP 1 p = p) (fun f x h => mk_eq.2 ⟨one_smul _ x, by rw [ac_one]⟩) p

lemma act_mul (h k : SL(2, ℝ)) (p : Fr d X) : act hP (h * k) p = act hP h (act hP k p) :=
  ind (P := fun p => act hP (h * k) p = act hP h (act hP k p))
    (fun _ _ _ => mk_eq.2 ⟨mul_smul _ _ _, by rw [ac_mul]⟩) p

lemma base_act (h : SL(2, ℝ)) (p : Fr d X) : base (act hP h p) = h • base p :=
  ind (P := fun p => base (act hP h p) = h • base p) (fun _ _ _ => rfl) p

lemma dv_act (h : SL(2, ℝ)) (p : Fr d X) : dv (act hP h p) = sl h (dv p) :=
  ind (P := fun p => dv (act hP h p) = sl h (dv p)) (fun f x _ => ac_smul h f x) p

/-- **the lifted action is jointly continuous** -/
theorem continuous_act : Continuous fun q : SL(2, ℝ) × Fr d X => act hP q.1 q.2 := by
  have hc : ContinuousSMul SL(2, ℝ) X := hP.continuousSMul_sl2
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨h₀, p⟩
  induction p using ind with
  | h f x hf =>
  refine tendsto_mk (h := hf.act hP h₀) ?_ ?_
  · simp only [base_act]
    exact (continuous_fst.smul (continuous_base.comp continuous_snd)).tendsto (h₀, mk f x hf)
  · have h1 : ∀ᶠ q : SL(2, ℝ) × X in 𝓝 (h₀, x), ac q.1 f =ᶠ[𝓝 (q.1 • q.2)] ac h₀ f := by
      have h2 : Tendsto (fun q : SL(2, ℝ) × X => (q.1 * h₀⁻¹, h₀ • q.2)) (𝓝 (h₀, x))
          (𝓝 (1, h₀ • x)) := by
        have : Continuous fun q : SL(2, ℝ) × X => (q.1 * h₀⁻¹, h₀ • q.2) := by fun_prop
        simpa using this.tendsto (h₀, x)
      filter_upwards [h2.eventually ((hf.act hP h₀).ac_near_one hP)] with q hq
      simp only [smul_smul, inv_mul_cancel_right, ← ac_mul] at hq
      exact hq
    rw [nhds_prod_eq] at h1 ⊢
    obtain ⟨P, hP1, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 h1
    refine Filter.eventually_prod_iff.2 ⟨P, hP1, fun q => ∃ y h', Q y ∧ q = mk f y h', ?_, ?_⟩
    · refine eventually_mk.2 ?_
      filter_upwards [hQ, hf.eventually] with y h3 h4 using ⟨h4, y, h4, h3, rfl⟩
    · rintro h hh _ ⟨y, h', hy, rfl⟩
      have h5 := hPQ hh hy
      exact ⟨(h'.act hP h).congr h5.symm, mk_eq.2 ⟨rfl, h5⟩⟩

end Fr

end Fr

end Sat19Com
end RationalBilliards
