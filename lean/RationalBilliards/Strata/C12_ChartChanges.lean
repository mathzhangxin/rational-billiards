/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C07_Space

/-!
# Construction of a stratum, 12: the changes of the period charts are integral matrices

`IsPC γ θ e`: the charts of `Sat19StrSpace.exists_chart`, by the relative periods along `γ`.

* **`IsPC.transition`**: near a common point two such charts differ by a matrix of `GL (Fin d) ℤ`
  (tex 762–772: "changes of coordinates are integral").

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a a' b c : TranslationStructure S₀ p₀ κ}
  {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀} {ε ε' : ℝ}
  {B B' : (Fin d → ℂ) → TranslationStructure S₀ p₀ κ}

/-- near a structure `c ≅ B v₀` every structure is a `B v`, with the periods moved by the
isomorphism -/
lemma Coord.near_family (C : Coord p₀ γ θ) (hB : LinFam a θ ε B) {v₀ : Fin d → ℂ} (hv₀ : ‖v₀‖ < ε)
    {g : S₀ ≃ₜ S₀} (hg : IsAffineHomeo c (B v₀) 1 g) (hgL : Lev p₀ g)
    {b : ℕ → TranslationStructure S₀ p₀ κ} (hb : Conv b c) {W : Set (Fin d → ℂ)} (hW : W ∈ 𝓝 v₀) :
    ∀ᶠ n in atTop, ∃ v ∈ W, ‖v‖ < ε ∧ mkS (b n) = mkS (B v) ∧
      ∀ j, (B v).pathPeriod (γ j) = (b n).pathPeriod fun t => g.symm (γ j t) := by
  have C' := C.map hg
  obtain ⟨ε', B', hB'⟩ := exists_linFam C.inj c C'.dual.1
  obtain ⟨h1, h2⟩ := near_lin C.hm C.inj C'.gens C'.dual hB' (v₀ := 0)
    (by rw [norm_zero]; exact hB'.pos) (hb.congr_right hB'.cv_zero.symm)
  have h3 := h1.const_add v₀
  rw [add_zero] at h3
  filter_upwards [h2, h1.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact hB'.pos)),
    h3.eventually hW, h3.norm.eventually (gt_mem_nhds hv₀)] with n k1 k2 k3 k4
  refine ⟨_, k3, k4, mkS_eq.2 ((k1.isoL C.inj).trans ?_), fun j => ?_⟩
  · refine ⟨g, aff_of_pul (aff_c1 hg).1 (aff_c1 (aff_symm hg)).1 hg.map_marked ?_, hgL⟩
    rw [hB.cv_eq _ k4, hB'.cv_eq _ k2, ← (aff_c1 hg).2, hB.cv_eq _ hv₀, lin_add,
      pul_add, pul_add, pul_add, pul_lin, pul_lin, add_assoc]
  · rw [C.dual.period C.gens hB k4 j, Pi.add_apply, ← add_assoc,
      ← C.dual.period C.gens hB hv₀ j]
    have h4 := period_aff (aff_symm hg) (C.gens.adm j).1
    rw [← h4]; ring

/-- (D) the charts of the space by the relative periods along `γ` -/
def IsPC (γ : Fin d → ℝ → S₀) (θ : Fin d → FF S₀)
    (e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)) : Prop :=
  ∃ (a : TranslationStructure S₀ p₀ κ) (ε ρ : ℝ) (B : (Fin d → ℂ) → TranslationStructure S₀ p₀ κ),
    LinFam a θ ε B ∧ 0 < ρ ∧ ρ ≤ ε ∧ e.source = (fun v => mkS (B v)) '' ball 0 ρ ∧
      ∀ v ∈ ball 0 ρ, e (mkS (B v)) = fun j => (B v).pathPeriod (γ j)

/-- the matrix of an isomorphism and the matrix of its inverse -/
lemma Coord.mt_inv (C : Coord p₀ γ θ) {g : S₀ ≃ₜ S₀} (hg : IsAffineHomeo a b 1 g) :
    Mt γ θ g * Mt γ θ g.symm = 1 ∧ Mt γ θ g.symm * Mt γ θ g = 1 := by
  have h1 := C.mt_comp hg (aff_symm hg)
  have h2 := C.mt_comp (aff_symm hg) hg
  simp only [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply, C.mt_id] at h1 h2
  exact ⟨h2.symm, h1.symm⟩

/-- **the changes of the period charts are integral**: near a common point the coordinates differ by
one matrix of `GL (Fin d) ℤ` -/
theorem IsPC.transition (C : Coord p₀ γ θ) {e e' : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)}
    (he : IsPC γ θ e) (he' : IsPC γ θ e') {x : Sp p₀ κ} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    ∃ M : Matrix.GeneralLinearGroup (Fin d) ℤ, ∀ᶠ y in 𝓝 x,
      ∀ j, e' y j = ∑ i, ((M.val j i : ℤ) : ℂ) * e y i := by
  obtain ⟨a, ε, ρ, B, hB, hρ, hρε, hs, hp⟩ := he
  obtain ⟨a', ε', ρ', B', hB', hρ', hρε', hs', hp'⟩ := he'
  obtain ⟨v, hv, rfl⟩ := hs ▸ hx
  obtain ⟨v', hv', hvv'⟩ := hs' ▸ hx'
  have hvε : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, ‖w‖ < ε := fun w hw =>
    (mem_ball_zero_iff.1 hw).trans_le hρε
  have hvε' : ∀ w ∈ ball (0 : Fin d → ℂ) ρ', ‖w‖ < ε' := fun w hw =>
    (mem_ball_zero_iff.1 hw).trans_le hρε'
  obtain ⟨g, hg, hgL⟩ := mkS_eq.1 hvv'.symm
  obtain ⟨i1, i2⟩ := C.mt_inv hg
  let M : Matrix.GeneralLinearGroup (Fin d) ℤ :=
    ⟨(Mt γ θ g.symm).transpose, (Mt γ θ g).transpose, by rw [← Matrix.transpose_mul, i1,
      Matrix.transpose_one], by rw [← Matrix.transpose_mul, i2, Matrix.transpose_one]⟩
  refine ⟨M, ?_⟩
  -- the statement in the coordinate of `e`
  have key : ∀ᶠ w in 𝓝 v, ∀ j, e' (mkS (B w)) j =
      ∑ i, ((M.val j i : ℤ) : ℂ) * (B w).pathPeriod (γ i) := by
    by_contra hcon
    obtain ⟨w, hw, hn⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw.norm.eventually (gt_mem_nhds (hvε v hv)))
    have hconv : Conv (fun n => B (w (n + N))) (B v) :=
      hB.conv (fun n => hN _ (Nat.le_add_left N n)) (hvε v hv) (hw.comp (tendsto_add_atTop_nat N))
    obtain ⟨n, u, hu, -, h1, h2⟩ := (C.near_family hB' (hvε' v' hv') hg hgL hconv
      (isOpen_ball.mem_nhds hv')).exists
    refine hn (n + N) fun j => ?_
    rw [h1, hp' u hu]
    change (B' u).pathPeriod (γ j) = _
    have hA := (C.gens.adm j).comp (aff_symm hg)
    rw [h2 j, ← fP_cv, (C.expand hA).2 _ (isCl_cv _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C.mt (aff_symm hg), fP_cv]; rfl
  have hev : e (mkS (B v)) = fun j => (B v).pathPeriod (γ j) := hp v hv
  -- transport to the space
  let Q : Set (Fin d → ℂ) := {w | ∀ j, e' (mkS (B w)) j =
    ∑ i, ((M.val j i : ℤ) : ℂ) * (B w).pathPeriod (γ i)}
  obtain ⟨Q', hQ', hQo, hvQ⟩ := _root_.mem_nhds_iff.1 (inter_mem key (isOpen_ball.mem_nhds hv))
  have ho : IsOpen ((fun w => mkS (B w)) '' Q') :=
    isOpen_lin C hB hQo fun w hw => hvε w (hQ' hw).2
  filter_upwards [ho.mem_nhds ⟨v, hvQ, rfl⟩] with y ⟨w, hw, hwy⟩ j
  rw [← hwy, (hQ' hw).1 j, hp w (hQ' hw).2]

/-- every point of the space is in such a chart -/
theorem exists_isPC (C : Coord p₀ γ θ) (x : Sp p₀ κ) :
    ∃ e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ), IsPC γ θ e ∧ x ∈ e.source := by
  obtain ⟨a, rfl⟩ := mkS_surj x
  obtain ⟨e, ε, ρ, B, h1, h2, h3, h4, h5, h6⟩ := exists_chart C a
  exact ⟨e, ⟨a, ε, ρ, B, h1, h2, h3, h4, h6⟩, h5⟩

end Sat19
end RationalBilliards
