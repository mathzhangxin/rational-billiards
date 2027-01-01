/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C25_Components

/-!
# The periods of an L-shaped surface

`D` is an L (`PolySystem.Dims`: three rectangles with opposite sides glued) and `D.trans` its
structure with one double zero (tex 5656–5658).

* `exists_coord_loops`: closed paths along four of the sides, with dual closed forms;
* `per_loop`: the integral of the form of the L along such a path is the side;
* **`period_gam`**: so the periods along the generators `D.gam` of the relative homology, the
  coordinates of the L in `H(2)`, are the two widths and, downwards, the two heights.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Function Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace PolySystem.Dims

open Sec13 Sat12Com Sat13 Sat18 Sat19 PolySystem.Three

variable (D : Dims)

/-- closed paths along four of the sides, with dual forms (tex 756–762) -/
theorem exists_coord_loops : ∃ (γ : Fin 4 → ℝ → D.Sf) (θ : Fin 4 → FF D.Sf), Coord D.zero γ θ ∧
    (∀ j, IsC1Path (D.zero 0) (D.zero 0) (γ j)) ∧
    ∀ j, ∀ ζ ∈ VF D.zero, ∀ᶠ w in 𝓝[Vc D.surf (Is j)] (D.s (Is j) (Ks j)).1,
      ∀ᶠ w' in 𝓝[Vc D.surf (Is j)] (D.s (Is j) (Ks j)).2,
        fP ζ (γ j) = fP ζ fun t => Jm D.geoSys D.zero (Is j) (Sat19.sg w w' t) := by
  choose γ hγ hγ' using fun j => D.one.exists_loop D.trans (D.s_mem (Is j) (Ks j))
  choose θ hθ hθi hθs using fun a => D.exists_form (ad_nx a) (bd_nx a)
  have hadm : ∀ j, Adm D.zero (γ j) := fun j =>
    ⟨(hγ j).smooth, ⟨0, (hγ j).left.symm⟩, ⟨0, (hγ j).right.symm⟩⟩
  have hper : ∀ a j, fP (θ a) (γ j) = D.qf (Ad a) (Bd a) (Is j) (D.s (Is j) (Ks j)).2 -
      D.qf (Ad a) (Bd a) (Is j) (D.s (Is j) (Ks j)).1 := by
    intro a j
    have c1 : Cn D.surf (Is j) (D.s (Is j) (Ks j)).1 := ⟨_, D.s_mem _ _, Or.inl rfl⟩
    have c2 : Cn D.surf (Is j) (D.s (Is j) (Ks j)).2 := ⟨_, D.s_mem _ _, Or.inr rfl⟩
    have n1 := neBot_vc D.geoSys c1
    have n2 := neBot_vc D.geoSys c2
    obtain ⟨w, a1, a2, a3⟩ := ((hγ' j (θ a) (hθ a)).and
      (((D.ev_qf (Ad a) (Bd a) c1).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)).exists
    obtain ⟨w', b1, b2, b3⟩ := (a1.and
      (((D.ev_qf (Ad a) (Bd a) c2).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)).exists
    rw [b1, hθs a _ w a3 w' b3, a2, b2]
  have hdual : Dual D.zero γ θ := by
    refine ⟨hθ, fun a j => ?_⟩
    rw [hper]
    have q := D.qf_side (Ad a) (Bd a)
    fin_cases j
    · refine (q 0).1.trans ?_
      fin_cases a <;> simp [Ad]
    · refine (q 1).1.trans ?_
      fin_cases a <;> simp [Ad]
    · refine (q 0).2.trans ?_
      fin_cases a <;> simp [Bd]
    · refine (q 2).2.trans ?_
      fin_cases a <;> simp [Bd]
  exact ⟨γ, θ, ⟨Nat.one_pos, one_inj, gens_of hadm hdual hθi fun ζ hζ h0 δ hδ =>
    D.one.zero_of_loops D.trans (fun j => D.s_mem (Is j) (Ks j)) D.span hγ' hζ h0 hδ, hdual⟩,
    hγ, hγ'⟩


/-- the form of the L in a rectangle is `dz` -/
lemma hd_piece {i : Fin 3} {z : ℂ} (hz : z ∈ D.surf.piece i) :
    HD (D.geoSys.pieceChart i) (cv D.trans (Jm D.geoSys D.zero i z)) (Jm D.geoSys D.zero i z) := by
  have hzV : z ∈ Vc D.surf i := piece_sub_vc D.geoSys i hz
  have hx : Jm D.geoSys D.zero i z ∈ (D.geoSys.pieceFlat D.zero i).source := by
    rw [jm_eq (subset_closure hz)]
    refine D.geoSys.mem_pieceFlat hz ?_
    rw [← jm_eq (p₀ := D.zero) (subset_closure hz)]; exact D.one.notMem hzV
  exact isPrimAt_iff.1
    ((D.geoSys.flatChart_piece D.zero_spec.1 D.zero_order.1 D.zero_order.2 i).prim _ hx)

lemma convex_piece (i : Fin 3) : Convex ℝ (D.surf.piece i) := by
  change Convex ℝ (Ioo 0 (D.wd i) ×ℂ Ioo 0 (D.hg i))
  intro x hx y hy a b ha hb hab
  have h1 := convex_Ioo (0:ℝ) (D.wd i) hx.1 hy.1 ha hb hab
  have h2 := convex_Ioo (0:ℝ) (D.hg i) hx.2 hy.2 ha hb hab
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- the integral of the form along a segment in a rectangle -/
lemma per_piece {i : Fin 3} {w w' : ℂ} (hw : w ∈ D.surf.piece i) (hw' : w' ∈ D.surf.piece i) :
    fP (cv D.trans) (fun t => Jm D.geoSys D.zero i (Sat19.sg w w' t)) = w' - w := by
  have h := (D.one.good i).prim (isCl_cv D.trans) (f := D.geoSys.pieceChart i) (D.convex_piece i)
    ⟨piece_sub_vc D.geoSys i hw, hw⟩ ⟨piece_sub_vc D.geoSys i hw', hw'⟩ fun z hz => D.hd_piece hz.2
  rw [h, jm_eq (subset_closure hw), jm_eq (subset_closure hw'), D.geoSys.pieceChart_pt hw,
    D.geoSys.pieceChart_pt hw']

/-- the periods of the L along the loops of the sides are the sides -/
theorem per_loop {γ : ℝ → D.Sf} (hγ : IsC1Path (D.zero 0) (D.zero 0) γ) {i : Fin 3} {k : Fin 4}
    (h : ∀ ζ ∈ VF D.zero, ∀ᶠ w in 𝓝[Vc D.surf i] (D.s i k).1,
      ∀ᶠ w' in 𝓝[Vc D.surf i] (D.s i k).2,
        fP ζ γ = fP ζ fun t => Jm D.geoSys D.zero i (Sat19.sg w w' t)) :
    fP (cv D.trans) γ = (D.s i k).2 - (D.s i k).1 := by
  obtain ⟨f, hf, hfp⟩ := isCl_cv D.trans (D.zero 0)
  obtain ⟨g, hg, hgf, -⟩ := exists_ext hf univ_mem
  have hdg : IsCl ((-1 : ℂ) • dm g) := (isCl_dm hg).smul _
  set ζ : FF D.Sf := cv D.trans + (-1 : ℂ) • dm g with hζd
  have hζ : ζ ∈ VF D.zero := by
    refine ⟨(isCl_cv _).add hdg, fun j => ?_⟩
    rw [Subsingleton.elim j 0]
    filter_upwards [hfp, hgf.eventually_nhds] with y h1 h2
    have h3 : dm g y = cv D.trans y := (HD.of_contMDiffAt (hg y)).unique (h1.congr h2)
    rw [hζd]
    ext u
    change cv D.trans y u + (-1 : ℂ) * dm g y u = 0
    rw [h3]; ring
  have key : ∀ {δ : ℝ → D.Sf}, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ →
      fP ζ δ = fP (cv D.trans) δ - (g (δ 1) - g (δ 0)) := fun hδ => by
    rw [hζd, fP_add (isCl_cv _) hdg hδ, fP_smul, fP_dm hg hδ]; ring
  have hP : fP (cv D.trans) γ = fP ζ γ := by rw [key hγ.smooth, hγ.left, hγ.right]; ring
  rw [hP]
  set P := fP ζ γ
  let J := Jm D.geoSys D.zero i
  have c1 : Cn D.surf i (D.s i k).1 := ⟨_, D.s_mem _ _, Or.inl rfl⟩
  have c2 : Cn D.surf i (D.s i k).2 := ⟨_, D.s_mem _ _, Or.inr rfl⟩
  have hsub := piece_sub_vc D.geoSys i
  have lim : ∀ v, Cn D.surf i v → (𝓝[D.surf.piece i] v).NeBot ∧
      Tendsto (fun w => g (J w)) (𝓝[D.surf.piece i] v) (𝓝 (g (D.zero 0))) := fun v hv => by
    refine ⟨mem_closure_iff_nhdsWithin_neBot.1 (hv.mem D.geoSys), ?_⟩
    have h1 : ContinuousWithinAt J (D.surf.piece i) v :=
      ((jm_cont i) v (hv.mem D.geoSys)).mono subset_closure
    have h2 := (hg.continuous.tendsto (J v)).comp h1.tendsto
    have h3 : J v = D.zero 0 := D.one.jm_cn hv
    rwa [h3] at h2
  obtain ⟨n1, t1⟩ := lim _ c1
  obtain ⟨n2, t2⟩ := lim _ c2
  have step : ∀ᶠ w in 𝓝[D.surf.piece i] (D.s i k).1,
      P = ((D.s i k).2 - w) - (g (D.zero 0) - g (J w)) := by
    filter_upwards [(h ζ hζ).filter_mono (nhdsWithin_mono _ hsub), self_mem_nhdsWithin] with w a1 a2
    have a3 : Tendsto (fun w' : ℂ => (w' - w) - (g (J w') - g (J w)))
        (𝓝[D.surf.piece i] (D.s i k).2) (𝓝 (((D.s i k).2 - w) - (g (D.zero 0) - g (J w)))) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const w).sub (t2.sub_const _)
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) a3
    filter_upwards [a1.filter_mono (nhdsWithin_mono _ hsub), self_mem_nhdsWithin] with w' b1 b2
    have b3 := ((D.one.good i).seg (hsub a2) (hsub b2)).smooth
    change P = _
    refine b1.trans ((key b3).trans ?_)
    rw [D.per_piece a2 b2]
    simp only [Sat19.sg_zero, Sat19.sg_one]; rfl
  have b : Tendsto (fun w : ℂ => ((D.s i k).2 - w) - (g (D.zero 0) - g (J w)))
      (𝓝[D.surf.piece i] (D.s i k).1)
      (𝓝 (((D.s i k).2 - (D.s i k).1) - (g (D.zero 0) - g (D.zero 0)))) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).const_sub _).sub (t1.const_sub _)
  rw [sub_self, sub_zero] at b
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' step) b

/-- **the periods of the L** along the generators of its relative homology: the sides `s i k` -/
theorem period_gam (j : Fin 4) : D.trans.pathPeriod (D.gam j) =
    (D.s (Is j) (Ks j)).2 - (D.s (Is j) (Ks j)).1 := by
  obtain ⟨γ, hγ, hγ'⟩ := D.one.exists_loop D.trans (D.s_mem (Is j) (Ks j))
  have hadm : Adm D.zero γ := ⟨hγ.smooth, ⟨0, hγ.left.symm⟩, ⟨0, hγ.right.symm⟩⟩
  have hthe : ∀ a i, ∀ w ∈ Vc D.surf i, ∀ w' ∈ Vc D.surf i,
      fP (D.the a) (fun t => Jm D.geoSys D.zero i (Sat19.sg w w' t)) =
        D.qf (Ad a) (Bd a) i w' - D.qf (Ad a) (Bd a) i w :=
    D.exists_coord'.choose_spec.choose_spec.2
  have hper : ∀ a : Fin 4, fP (D.the a) γ = D.qf (Ad a) (Bd a) (Is j) (D.s (Is j) (Ks j)).2 -
      D.qf (Ad a) (Bd a) (Is j) (D.s (Is j) (Ks j)).1 := by
    intro a
    have c1 : Cn D.surf (Is j) (D.s (Is j) (Ks j)).1 := ⟨_, D.s_mem _ _, Or.inl rfl⟩
    have c2 : Cn D.surf (Is j) (D.s (Is j) (Ks j)).2 := ⟨_, D.s_mem _ _, Or.inr rfl⟩
    have n1 := neBot_vc D.geoSys c1
    have n2 := neBot_vc D.geoSys c2
    obtain ⟨w, a1, a2, a3⟩ := ((hγ' (D.the a) (D.coord_gam.dual.1 a)).and
      (((D.ev_qf (Ad a) (Bd a) c1).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)).exists
    obtain ⟨w', b1, b2, b3⟩ := (a1.and
      (((D.ev_qf (Ad a) (Bd a) c2).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)).exists
    rw [b1, hthe a _ w a3 w' b3, a2, b2]
  have hd : ∀ a : Fin 4, fP (D.the a) γ = if a = j then 1 else 0 := fun a => by
    refine (hper a).trans ?_
    have q := D.qf_side (Ad a) (Bd a)
    fin_cases j
    · refine (q 0).1.trans ?_
      fin_cases a <;> simp [Ad]
    · refine (q 1).1.trans ?_
      fin_cases a <;> simp [Ad]
    · refine (q 0).2.trans ?_
      fin_cases a <;> simp [Bd]
    · refine (q 2).2.trans ?_
      fin_cases a <;> simp [Bd]
  have h1 := (D.coord_gam.expand hadm).2 _ (isCl_cv D.trans)
  rw [D.per_loop hγ hγ'] at h1
  rw [h1]
  refine ((Finset.sum_eq_single (M := ℂ) (s := (Finset.univ : Finset (Fin 4))) j
    (f := fun a => fP (D.the a) γ * fP (cv D.trans) (D.gam a)) (fun a _ ha => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_).symm
  · refine (congrArg (· * fP (cv D.trans) (D.gam a)) ((hd a).trans (ite_eq_right ha))).trans ?_
    exact zero_mul _
  · refine (congrArg (· * fP (cv D.trans) (D.gam j)) ((hd j).trans (ite_eq_left rfl))).trans ?_
    exact one_mul _

end PolySystem.Dims
end RationalBilliards
