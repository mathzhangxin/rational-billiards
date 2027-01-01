# Axioms/ExternalCited.lean (Step B of ClosingPlan): notes

> **Update 23 Dec 2026.** `EMM15.affine_measure_unique` and `EMM15.orbit_closure_affine` are no
> longer axioms of `Axioms/ExternalCited.lean`: they are axioms on the stratum in `Axioms/External.lean`
> (`EMM15.Stratum.*`) and their cover versions below are theorems under the (G) hypothesis
> `SurfaceModel.CoverFacts` (see the README, section "Axioms").  `EFW18X` now requires `[SFinite ρ]`.


File: `lean/RationalBilliards/Axioms/ExternalCited.lean` (new; imports `RationalBilliards.MainResults`;
no existing file edited; not added to the root file `RationalBilliards.lean` — to do by the
coordinator if wanted). Compiles with no errors and no warnings. No `sorry`.

## 1. Axioms added (sources read and checked verbatim on 22 Dec 2026)

| Lean axiom | Source | URL read |
|---|---|---|
| `EMM15.affine_measure_unique` | [EMM15] p. 2, Notational Conventions (+ Def. 1.1) | https://arxiv.org/abs/1305.3015 (v4) |
| `EMM15.orbit_closure_affine` | [EMM15] Thm 2.1, p. 3 (+ Defs 1.1, 1.2) | https://arxiv.org/abs/1305.3015 (v4) |
| `NRW20.saddle_count_bound` | [NRW20] Thm 2.2, p. 4 (= [EM01] Thm 5.1) | https://arxiv.org/abs/1708.06263 (v3) |
| `Vo03.exists_closed_geodesic` | [Vo03] Thm 1.3, p. 2 | https://arxiv.org/abs/math/0307249 (v1) |
| `NRW20.systole_integrable` | [NRW20] Thm 2.3, last sentence, pp. 4–5 | https://arxiv.org/abs/1708.06263 (v3) |
| `Fi17.no_zero_exponents` | [Fi17] Cor. 1.3 (i), p. 4 (arXiv v2 numbering) | https://arxiv.org/abs/1410.2129 (v2) |
| `EFW18.hull_balanced` | [EFW18] Def. 2.2 (p. 6) + Thm 1.2 (1) (p. 3) | https://arxiv.org/abs/1702.02074 (v2) |
| `EFW18.shear_hull` | idem, plus the sentence after Thm 1.2 | https://arxiv.org/abs/1702.02074 (v2) |

### Verbatim source texts
* **[EMM15] p. 2**: "Notational Conventions. In case there is no confusion, we will often drop the
  subscript 1, and denote an affine manifold by N. Also we will always denote the affine
  probability measure supported on N by ν_N. (This measure is unique since it is ergodic for the
  SL(2, R) action on N." Def. 1.1: "An ergodic SL(2, R)-invariant probability measure ν₁ on H₁(α)
  is called affine if the following hold: (i) The support M₁ of ν₁ is an immersed submanifold of
  H₁(α) … (ii) …". Def. 1.2: "We say that any suborbifold M₁ for which there exists a measure ν₁
  such that the pair (M₁, ν₁) satisfies (i) and (ii) an affine invariant submanifold."
* **[EMM15] Thm 2.1 (p. 3)**: "Theorem 2.1. Suppose x ∈ H₁(α). Then, the orbit closure
  \overline{Px} = \overline{SL(2, R)x} is an affine invariant submanifold of H₁(α)."
* **[NRW20] Thm 2.2 (p. 4)**: "Theorem 2.2. [EM01, Theorem 5.1] For any stratum H, any
  configuration C, any compact set B ⊂ R², any x ∈ H, and any α₁ > 1,
  |V_C(x) ∩ B| ≪_{H,B,α₁} ℓ(x)^{−α₁}." With "Let ℓ(x) be the Euclidean length of a shortest saddle
  connection in x" (p. 4) and the convention "f ≪_A g … there is a constant C (depending on A)
  such that for all x, g(x) ≤ C f(x)" (p. 1).
* **[NRW20] Thm 2.3 (pp. 4–5)**: "Theorem 2.3 (See [EM01] Thm. 5.2, Lem. 5.5 and [Vee98], Cor 2.8).
  For any x ∈ L, and for any 1 ≤ α₂ < 2, (2.2) sup_{t>0} π_L(Σ_t)(ℓ(x)^{−α₂}) < ∞. The bound can
  be taken to be uniform as x ranges over compact sets in L. Furthermore, for any locus (L, μ),
  we have ℓ(·)^{−α₂} ∈ L¹(L, μ)." Locus (p. 1): "let L ⊂ H be the closure of a G-orbit in H. By
  recent breakthrough results of Eskin, Mirzakhani and Mohammadi [EM18, EMM15], L is the
  intersection of H with a linear suborbifold, and is the support of a smooth ergodic probability
  measure μ, which we will call the flat measure of L. We will refer to (L, μ) as a locus".
* **[Vo03] Thm 1.3 (p. 2)**: "Theorem 1.3 Let m be the sum of multiplicities of singular points of a
  translation surface M, and S be the area of M. Then there exists a cylinder of periodic
  geodesics of length at most β_m √S, where β_m = 2^{2^{4m}}, and of area at least S/m."
* **[Fi17] Cor. 1.3 (p. 4)**: "Corollary 1.3 Let M be an affine invariant manifold of a stratum of
  flat surfaces. In particular, M could be the whole stratum or a Teichmüller curve. (i) Let
  p(TM) be the subbundle of the Kontsevich-Zorich cocycle corresponding to its tangent space.
  Then no zero exponents can occur in p(TM), or any of its Galois conjugates. (ii) The Zariski
  closure of the monodromy in p(TM) or any of its Galois conjugates is the corresponding full
  symplectic group." (p. 6: "we always work in some finite cover of a stratum where orbifold
  issues do not appear".) **Numbering**: Corollary 1.3 in arXiv v2; the paper cites
  "Corollary 1.7" — published (Duke 2017) numbering not checked.
* **[EFW18] Def. 2.2 (p. 6)**: "Definition 2.2 (Algebraic Hull). The algebraic hull for a cocycle
  V → X over an A-action is the collection of all groups G_x ⊂ GL(V_x) such that G_x is the largest
  group preserving the fibers of all the A-invariant line subbundles of tensor power constructions
  on V." **Thm 1.2 (p. 3)**: "Theorem 1.2. Let M be an affine invariant submanifold. (1) The
  algebraic hulls A_{p(TM)} and A_{TM} are the full group of endomorphisms that respect the
  symplectic form, the tautological plane, and, in the case of TM, the kernel of the map p from
  relative to absolute cohomology." Following sentence: "An endomorphism respects ker(p) if it
  acts as the identity on ker(p); in that case it respects the symplectic form if the induced map
  on the image in H¹ preserves the symplectic form." Setting (§3.1): "an affine invariant
  submanifold M equipped with a Lebesgue class probability measure, invariant and ergodic under
  SL₂(R)".

### Why each is not stronger (also in the docstrings)
* `affine_measure_unique`: two ergodic affine (PaperLib: probability, SL(2,ℝ)-invariant, local
  positive combination of Haar measures on branches) measures with equal support are equal —
  ergodic measures are equal or singular, and both are equivalent to Lebesgue on the full-measure
  single-branch part. Exactly the source's uniqueness.
* `orbit_closure_affine`: Thm 2.1 + Def 1.2, only for the SL(2,ℝ)-orbit closure. **Author to
  check the transport to PaperLib's cover `X`** (as for the existing axioms).
* `saddle_count_bound`: configuration = all saddle connections, B = closed disk, x in the
  unit-area locus; constant depends on (stratum, R, α₁). Body = `NRW20Thm22`.
* `exists_closed_geodesic`: existence part only. Body = `Vo03Thm13`.
* `systole_integrable`: the support of an ergodic affine μ is the orbit closure of μ-a.e. point,
  so (supp μ, μ) is a locus; conclusion = L¹ only, for 1 ≤ α₂ < 2.
* `no_zero_exponents`: the `χ` of any `KZ.Spectrum A μ` are actual exponents of KZ on
  `V/(V∩W) = p(TM)` (field `filtration`: `HasForwardExponent` modulo relative directions, along
  returns; every step has dimension ≥ 1; full-measure set, μ a probability). Conclusion: χ i ≠ 0.
* `hull_balanced`, `shear_hull`: source premises kept (affine, ergodic; `EFW18X` keeps
  invariance/ergodicity/measurability/invariance of the subbundle as premises). Shears and
  `Sp(B)` (extended by the identity on the tautological plane) lie in A_{TM} resp. A_{p(TM)};
  B and 𝓑 are invariant direct summands, so their tensor constructions are summands of those of
  p(TM), TM. **Caveat**: quantifying over `G : Cover` / `I : StratumInputs` is legitimate only
  because the (G) fields `Cover.chart, dev_smul, dev_deck, ρ_K, bframe_*, ae_Ωs` force
  `balCocycle` / `relArel` to be the KZ cocycle in measurable frames (on the full-measure set
  `G.good = Ωs ∩ supp μ`); if any of these (G) fields were false, the axioms could become false
  statements about bogus cocycles. This reading follows ClosingPlan §1.4 and StageRelV7 notes; I
  re-checked `balCocycle` (MarkedCover/CoverStructure.lean:548) and `good` (line 410) but did not re-audit
  `relArel`.

## 2. Lean derivations of the (X) fields
| field | lemma |
|---|---|
| `Thm18.Inputs.huniq` | `EMM15.affineUnique hg hκ x₀ μ hμ herg hsupp` |
| `Thm13.Inputs.h21, h22, hVo` | `EMM15.thm21`, `NRW20.thm22`, `Vo03.thm13` |
| `Thm18.Inputs.hmom` (+ `ℓr, hℓr, pm, hpm, Mm, hMm`) | `ℓr := SurfaceModel.logSysInv` (= −log sys), `hℓr := measurable_logSysInv_smul` (from `Background.upperSemicontinuous_sys`), `pm := 1`, `Mm := ∫⁻ sysInv 1 dμ`, `hMm := NRW20.systole_integrable … 1`, `hmom := NRW20.hmom_of_axiom` (pointwise `exp(ℓr) ≤ sys⁻¹` + `a_k`-invariance) |
| `Thm18.Inputs.EFW` | `EFW18.EFW_of_axiom` |
| `Thm18.Inputs.hinvR` (D) | `Thm18.hinvR_of_affine` (from `hμ`) |
| `StratumInputs.hull` | `Thm18.StratumInputs.hull_of_axiom` (not removed from `StratumInputs`, which is not restated) |
| `KZ.Inputs.nonzero` | `KZ.InputsX` (= `KZ.Inputs` minus `nonzero`) + `KZ.InputsX.toInputs` (not wired into `StratumInputs.kzI`, which is not restated) |

Structures/theorems:
* `Thm13.InputsG S` (`fin`, `h11 : Thm11.AllInputs`, `hcase`); `Thm13.InputsG.toInputs`;
  `theorem_1_3_G : Thm13.InputsG S → S.count_tendstoStatement`;
  `theorem_1_4_G` (Theorem 1.4 from `Thm13.InputsG Q.unfolding`).
* `Thm18.InputsX` (59 fields = the 69 of `Thm18.Inputs` minus `huniq, ℓr, hℓr, pm, hpm, Mm, hMm,
  hmom, EFW, hinvR`; generated from the source text of `Thm18.Inputs`, docstrings kept; `huniq`
  replaced by `EMM15.affineUnique …` in `hgeom, hgeomn, hgeomMix, hgeomRel`; `hCz` now
  `RW.SI.Cz x ≤ C₀ * exp (qm * 𝔐.logSysInv x)`, i.e. ℓr pinned to log sys⁻¹ as ClosingPlan §1.6
  prescribes). `InputsX.toInputs`, `InputsX.conclusion : ν = μ`, `FamilyInputsX`,
  `FamilyInputsX.toFamilyInputs`, `theorem_1_8_X`, `Thm11.InputsX`, `Thm11.InputsX.toInputs`,
  `theorem_1_1_X`, `Thm11.AllInputsX`, `Thm11.AllInputsX.toAllInputs`.
* Remark on `hCz`: pinning ℓr is a change of the input's form, not a strengthening of a cited
  theorem: `hCz` is (E)/(G) and must now hold for ℓr = log sys⁻¹ (C_Z ≤ C₀ sys^{−qm}); this is
  the reading of (2.2) in ClosingPlan §1.6/audit row 35 — author to confirm.

## 3. `#print axioms` (no `sorryAx` anywhere)
* `theorem_1_3_G`, `theorem_1_4_G`: propext, Classical.choice, Quot.sound,
  Background.upperSemicontinuous_sys, EMM15.{P_invariant_SL2_invariant, countable_affine_submanifolds,
  ergodic_P_invariant_affine, exists_height, orbit_closure_affine}, NRW20.{saddle_count_bound,
  systole_circle_moment}, Vo03.exists_closed_geodesic.
* `theorem_1_8_X`, `Thm18.InputsX.conclusion`: propext, Classical.choice, Quot.sound,
  Background.upperSemicontinuous_sys, EFW18.shear_hull, EMM15.{P_invariant_SL2_invariant,
  affine_measure_unique, countable_affine_submanifolds, ergodic_P_invariant_affine, exists_height},
  NRW20.systole_integrable. `theorem_1_1_X`: the same + NRW20.systole_circle_moment.
* `KZ.InputsX.toInputs`: Fi17.no_zero_exponents (+ the three standard ones).

## 4. (X) items NOT added, and why
* **Multiplicative ergodic theorem** (`Oseledets.forward/splitting`; would replace `I.rates`,
  `kzI.spec`, `O`, `O114`, the a-parts of `SimplicityData`): not added. (i) The published sources
  (Oseledets 1968, Ruelle 1979) are not on arXiv and were not read here; (ii) the planned
  `Oseledets.forward` contains a volume clause (growth of `q`-volumes transverse to the slow space)
  which ClosingPlan itself calls "a standard consequence" — not the source's statement, so as an
  axiom it would be stronger than the source text; (iii) the specializations (`rates_of_met`,
  `OseledetsInput.of_met`, `OseledetsRelX.of_met`, `KZ.Spectrum.of_met`) need integrability from
  (G) inputs, ergodicity of `a_1` (Mautner) and Hodge/chart comparisons — substantial work, not
  attempted. Recorded as **unchecked**.
* `kzI.symm`, exponent-`1` part of `kzI.top`: provable (algebra + MET), not done; they stay
  fields of `KZ.InputsX`.
* `SimplicityData.hull` (Theorem 1.9): frame change of `EFW18.hull_balanced`, not done.
* McMullen ×2, Veech/[Le06] (Section 15): cannot be axioms (statements about abstract `STData`;
  ClosingPlan §1.8) — unchanged.
* `I.hull` and `kzI.nonzero` are derivable (lemmas above) but remain fields inside
  `StratumInputs` (restating that structure was out of scope).

## 5. Points for the author
1. Transport of [EMM15 Thm 2.1] to PaperLib's cover `X`.
2. [Fi17] published numbering (paper cites Cor. 1.7; arXiv v2 has Cor. 1.3).
3. EFW18 axioms rely on the (G) fields of `Cover` pinning the cocycle (see caveat above).
4. `hCz` with ℓr = log sys⁻¹.
