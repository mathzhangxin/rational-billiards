# Ledger: what has to be trusted

The theorems of `RationalBilliards/Main.lean` have no hypothesis besides those of the paper. What a reader has to check by hand is therefore only

1. the statements in `Main.lean`;
2. that the **definitions** on which they depend are those of the paper; for the theorems on the space `M` itself (`OrbitClosure`) a few more. The complete list, with the places where care is needed, is [`TRUST.md`](TRUST.md); the table below has the main ones only;
3. that the **12 axioms** say what their sources say, and that the sources are right.

Everything else (508,100 lines) is checked by Lean. "tex N" refers to a line of the earlier manuscript snapshot, which is not included here.
No human has checked any of the three. [`../README.md`](../README.md) has the sentence of the paper and the source of each axiom.
The folder `Checks` has small theorems that test some of the definitions; they are named in the last column.

## 1. The main definitions

| Lean | what it is | tex | test in `Checks` |
|---|---|---|---|
| `Table` (`Sec14_Billiards/Polygon.lean:33`), `IsPolygonalDomain` (`Sec14_Billiards/Polygon.lean:44`) | an open set with a finite set of sides; bounded, connected, the frontier is the union of the sides, two sides meet at most in end points. Every end point of a side is a vertex, on both banks of a slit | 138–145, 345–350 | `FourTables` |
| `Table.reflGroup` (`Sec14_Billiards/Polygon.lean:62`), `Table.IsRational` (`Sec14_Billiards/Polygon.lean:67`), `Table.groupOrder` (`Sec14_Billiards/Polygon.lean:70`) | the group `G_Q`, that it is finite, its order | 142–145 | `FourTables` |
| `Table.billiard` (`Sec14_Billiards/Polygon.lean:78`), `PolySystem.step` (`Sec14_Billiards/Flow.lean:121`), `PolySystem.FamilyStep` (`Sec14_Billiards/Flow.lean:175`), `Table.N` (`Sec14_Billiards/Polygon.lean:88`) | the billiard flow; it stops at an end point of a side; the relation that generates periodic families; `N_Q(R)`, the number of those of primitive length at most `R` | 140–158, 5521–5523 | `FamiliesOfBilliard`: the same number, defined again with notions of Mathlib only |
| `TranslationStructure` (PaperLib), `MarkedSurface` (`Sec01_Theorems/MarkedSurfaces.lean:50`) | a complex structure and a holomorphic form whose divisor is `∑ κ i · p₀ i`; a surface of area one with numbered marked points, at least one, that contain all the zeros | 253–260 | `SurfacesOfPoints`: every surface with marked points is one |
| `Sat18Cnt.Cylinder` (`Sec14_Billiards/Cylinders.lean:174`), `MarkedSurface.N` (`Sec01_Theorems/MarkedSurfaces.lean:77`) | a cylinder is a vector up to sign with a component of the union of the closed geodesics with this vector; `N_X(L)` | 260–266 | `CylindersOfTorus` |
| `Sat19.surfQ` (`Sec01_Theorems/BilliardCounting.lean:104`), `Sat18Cnt.CQ` (`Sec14_Billiards/CountingConstants.lean:134`) | `X_Q`, glued from the copies `g Q`, scaled to area one, marked at the images of the vertices; the constant `C_Q` | 316–330 | `unfolding_identity` ties `X_Q` to `Q` |
| `IsAbelianStratum` (`Strata/AbelianStratum.lean:496`), `SurfaceModel` (`Strata/Moduli.lean:120`) | the class of spaces "finite manifold cover of a component of a stratum with numbered zeros"; a choice of the surfaces of its points. It has instances, one for every marked surface (`Sat19.strataFacts`) | 752–776 | `ActionsDetermined`, `CoverOfComponent`, `StatementsNotEmpty` |
| `StratumPt` (`Sec01_Theorems/MarkedSurfaces.lean:96`), `StratumPt.IsPt` (`Sec01_Theorems/MarkedSurfaces.lean:122`) | such a cover with a point; the surface of the point is the given one | 219–222 | `SurfacesOfPoints` |
| `Sat21.UStr` (`Strata/StratumWithoutNames.lean:49`), `SurfaceModel.Stratum` (`Axioms/External.lean:226`) | the stratum `H₁(κ)` of the paper, zeros without numbers; the stratum with numbered zeros | 219–224 | `CoverOfComponent` |
| `IsAffineInvariantMeasure` (PaperLib), `IsOrbitMeasure` (`Sec13_MarkedPoints/QuotientMap.lean:132`) | invariant and locally Lebesgue on finitely many subspaces in period coordinates; the measure `μ`: this, ergodic, with the orbit closure as support | 223–227 | `ProperOrbitClosure`: a case where the orbit closure is smaller than the stratum |
| `Sat19.IsMuX` (`Sec01_Theorems/CylinderCounting.lean:67`), `Sat18Cnt.ccyl` (`Sec14_Billiards/CylinderVectorCounting.lean:302`) | `μ_X` in the three cases; `π c_cyl(ν) = ∫ N_Y(1) dν` | 268–290 | – |
| `Sat21.Source` (`Sec01_Theorems/SourceOfImmersion.lean:91`), `Sat21.Source.meas` (`Sec01_Theorems/SourceOfImmersion.lean:148`) | a space `N` between `M̃/Γ` and the stratum, for instance `M`; the measure `μ` on it | 227, 749–756 | – |
| `Sat22M.MSp` (`OrbitClosure/Theorems.lean:71`), `Sat22M.IsBranch` (`OrbitClosure/Branches.lean:60`), `Sat22M.OrbitSrc.imm` (`OrbitClosure/Branches.lean:74`) | the space `M` of the paper: a point of the orbit closure in the stratum with a branch at it, that is, the germ of a maximal linear subspace in a period chart that lies in the orbit closure; the immersion forgets the branch. That `M` is connected, has one dimension, and has Lebesgue measure in linear charts is proved (`Sat22M.connectedSpace_M`, `Sat22M.one_dimension`, `Sat22M.orbifold_with_measure`). Not used in `Main.lean` | 227, 749–756 | – |
| `Sat21.Loci` (`Sec01_Theorems/StratumUnlabelledZeros.lean:121`), `IsRegularHeight` (`Strata/Moduli.lean:230`), `Sat21.BackwardMoments` (`Sec01_Theorems/SourceOfImmersion.lean:214`) | the loci of Theorem 1.10; the properties of Lemma 2.1; the hypotheses on `ν` | 461–478, 841–851 | – |
| `KZ.IsCocycleMatrix` (`Sec01_Theorems/SimplicityStatement.lean:33`), `KZ.HasForwardExponent` (`Sec01_Theorems/SimplicityStatement.lean:106`), `SimpleWith` (`Sec01_Theorems/ExponentsOneList.lean:214`) | the cocycle in period charts; growth rates along the returns to the point; the spectrum with a full flag | 493–505, 766–796 | – |
| `CovDat.mc` (`MarkedCover/ConstructionGeometry.lean:109`), `Sat19St.nq` (`Lyapunov/HodgeChartComparison.lean:254`) | the marked cover of the orbit closure; the Hodge norm of a class of `V_a`, for the second form of Theorem 1.11 | 799–807 | – |

## 2. The axioms

| # | axiom | further definitions that its statement uses | read as |
|---|---|---|---|
| 1 | `EMM15.Stratum.exists_height` (`Axioms/External.lean:444`) | `IsStratumHeight` (`Axioms/External.lean:353`), `IsAffineSubmanifoldU` (`Axioms/External.lean:342`), `circleAvg` (`Strata/Moduli.lean:187`) | the source, for the component that the level cover covers |
| 2 | `EM18.Stratum.P_invariant_SL2_invariant` (`Axioms/External.lean:453`) | – | the source, first half; the paper quotes [EM18] in the form of [EMM15, Theorem 1.3] |
| 3 | `EM18.Stratum.ergodic_P_invariant_affine` (`Axioms/External.lean:464`) | `IsAffineMeasure` (`Axioms/External.lean:311`) | on the stratum with numbered zeros, the source has no numbers; "affine" is read on the level cover: image of an ergodic affine measure |
| 4 | `EMM15.Stratum.countable_affine_submanifolds` (`Axioms/External.lean:470`) | `IsAffineSubmanifoldU` (`Axioms/External.lean:342`) | the source |
| 5 | `EMM15.Stratum.orbit_closure_affine` (`Axioms/External.lean:476`) | `IsAffineSubmanifold` (`Axioms/External.lean:323`) | the source, for `SL(2, ℝ)`, on the stratum with numbered zeros |
| 6 | `NRW20.systole_circle_moment` (`Axioms/External.lean:502`) | `circleAvg` (`Strata/Moduli.lean:187`) | the locus is the whole component |
| 7 | `NRW20.saddle_count_bound` (`Axioms/ExternalCited.lean:76`) | `saddleHol` (`Sec14_Billiards/CountingStatements.lean:206`) | for closed disks; it counts vectors, not saddle connections |
| 8 | `Vo03.exists_closed_geodesic` (`Axioms/ExternalCited.lean:90`) | `HasClosedGeodesic` (`Sec14_Billiards/CountingStatements.lean:212`) | weaker than the source: existence only |
| 9 | `Fi17.no_zero_exponents` (`Axioms/ExternalCited.lean:125`) | `KZ.Spectrum` (`Sec03_Simplicity/SimplicityFromInputs.lean:50`) | the exponents are growth rates in period charts; that they are the Lyapunov exponents is the multiplicative ergodic theorem |
| 10 | `EFW18.hull_balanced` (`Axioms/ExternalCited.lean:163`) | `HullSymplectic` (`Sec03_Simplicity/Setup.lean:58`), `Thm18.Cover` (`MarkedCover/CoverStructure.lean:152`), `Thm18.Cover.balCocycle` (`MarkedCover/CoverStructure.lean:739`) | a consequence of the source, for invariant families of polynomials on frames |
| 11 | `EFW18.shear_hull` (`Axioms/ExternalCited.lean:189`) | `EFW18X` (`Sec11_Relative/ContractingSpace.lean:330`), `Thm18.StratumInputs` (`MarkedCover/CoverStructure.lean:980`) | a consequence of the source, for essential spans of frame families |
| 12 | `AEZ16.weak_asymptotic_diagonals` (`Axioms/External.lean:536`) | `Table.diagCount` (`Sec15_LShape/Diagonals.lean:42`), `Table.LShapeCorner` (`Sec15_LShape/Diagonals.lean:47`), `LExceptional` (`Sec15_LShape/Diagonals.lean:56`) | the side ratios are `1/a`, `1/b`; the figure of the source was not seen. `Checks/ExceptionalRatios.lean`: two excluded tables |

The axioms 1 to 11 are assumed for *every* space of the class `IsAbelianStratum`, not only for the strata constructed here. The class describes the space by its properties; that every space with these
properties is a level cover of a component of a stratum was only read. Older notes number the axioms differently, and two axioms had other names (`EMM15.Stratum.…` for numbers 2 and 3).

## 3. Not assumed any more

Statements that were a hypothesis or an axiom at some time and are theorems now: the strata and their finite volume (`Sat19.strataFacts` (`Sec01_Theorems/SurfacesInStrata.lean:116`)), the semicontinuity of the systole
(`Usc.upperSemicontinuous_sys` (`Strata/SystoleSemicontinuous.lean:1545`)), Veech's formula (`Sq.veechFormula` (`Sec15_LShape/VeechFormula.lean:261`)), McMullen's two orbits (`Sq.mcMullenDistinct` (`Sec15_LShape/McMullenClassification.lean:296`)), the multiplicative ergodic theorem (`Sat19Met.met` (`Lyapunov/MultiplicativeErgodic.lean:476`)),
[Fi16a, Theorem 1.3] (`Sat19St.star_flat` (`Hodge/StarFlat.lean:248`)).
