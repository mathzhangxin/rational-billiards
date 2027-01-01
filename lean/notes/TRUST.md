# What a reader of `Main.lean` has to trust

This is the first thing to read after `RationalBilliards/Main.lean`. It lists the definitions that the statements in `Main.lean` reach through types and through the bodies of definitions,
never through proofs. The list was computed by a Lean script on the compiled project (before the files got their folders; files and lines are looked up by name in the present sources) and sorted by hand: **315** definitions and structures (fields of structures, instances and
auxiliary terms not counted). 224 of them belong to the statements proper (section A); 91 serve only to name the space `M̃/Γ` behind `M` in Theorems 1.1, 1.2, 1.10 and the Hodge norm in Theorem 1.11 (section B).
Section B2 has the further definitions for the theorems on the space `M` itself and for some statements outside `Main.lean`; they are not in these numbers.
An AI model has read them; no human has.

Number of definitions that a statement reaches: Theorem 1.8: 28; 1.9: 53; 1.1: 70; 1.10: 82; 1.3: 76; 1.11: 132; 1.4: 169 (with the construction of `X_Q`).

Files are in `lean/RationalBilliards/`, without the ending `.lean`; PL = PaperLib, TC = TauCeti. "tex" refers to a line of the earlier manuscript snapshot, which is not included here.
**(!)** = the meaning differs from the name, or there is a value without meaning; the numbers refer to section C.

## A. The statements proper

| name | file:line | in words | tex |
|---|---|---|---|
| **Forms and surfaces** | | | |
| `OneForm`, `coeff`, `HolomorphicAt`, `MeromorphicAt`, `order` | TC Differential/Basic:83,105,242,248,254 | a complex covector at each point; its function in a chart; analytic; order of vanishing (0 if not meromorphic, `⊤` if zero nearby: neither occurs for a nonzero holomorphic form) | 253 |
| `WeilDivisor`, `ofPoint`, `divisor` | TC WeilDivisor/Basic:57,124; TC Differential/Divisor:99 | finite integer sums of points; sum of the orders (0 if not meromorphic) | 253 |
| `TranslationStructure` | PL AffineStratum:355 | complex structure on a fixed compact connected smooth surface and a holomorphic form ≠ 0 with divisor `Σ κ_i p_i`: every zero is marked; `κ_i = 0` is a regular marked point. (That the `p_i` are distinct is asked in `MarkedSurface` and in `SurfaceModel`, not here.) | 253–257 |
| `complexCovector`, `realCovector`, `pathPeriod` | PL AffineStratum:389,404,420 | `ω(v)`; `(Re, Im) ω(v)`; `∫ ω` along a path | 760 |
| `IsLinearlyDeformedBy`, `IsMarkedDiffeoEquiv`, `IsContinuousFamily` | PL AffineStratum:430,448,500 | `β = B∘α`; isomorphic by a C¹ map fixing each marked point; forms continuous in the parameter | 753 |
| `IsAffineHomeo` | Strata/AbelianStratum:64 | homeomorphism fixing the marked points, C¹ off them, linear part `B` | 753–757 |
| `IsEnergy`, `energyMeas`, `energy`, `flatArea` | Strata/FlatArea:34,201,213,226 | `(i/2) ω∧ω̄` as a measure (chosen; determined by `IsEnergy`), its mass (C5) | 776 |
| `MarkedSurface`, `.N` | Sec01_Theorems/MarkedSurfaces:50,77 | surface of area 1, `m ≥ 1` numbered distinct marked points containing the zeros; `N_X(L)` | 253–265 |
| `pathVelocity`, `IsSaddleConnection` | Strata/Moduli:74,81 | `ω(γ')`; constant velocity `c ≠ 0` on (0,1), ends at marked points (equal ends allowed), none inside | 468, 816 |
| `saddleLengths`, `systole`, `sys`, `usys` **(!)** C4 | Strata/Moduli:91,95,363; Sec01_Theorems/StratumUnlabelledZeros:113 | lengths; their infimum; at a point of the cover; at a point of the stratum | 468 |
| **Cylinders** | | | |
| `IsGeo`, `IsClosedGeo`, `core`, `Pos`, `Cylinder`, `.vec`, `cylCount` | Sec14_Billiards/Cylinders:39,46,53,152,174,178,184 | closed geodesics run once, missing the marked points; union of those with period `v`; one of `±v`; a component of that union; its `v`; number with `‖v‖ ≤ L` in `ℕ∪{∞}` | 259–266 |
| `rep`, `cylN`, `ccyl`, `CQ`, `CylAsymptotics` | Sec14_Billiards/RegularMarkedPoints:37,46; Sec14_Billiards/CylinderVectorCounting:302; Sec14_Billiards/CountingConstants:134; Sec14_Billiards/ZerosMarked:25 | a chosen point over `z` (nothing depends on it); `N_Y(L)`; `∫N_Y(1)dμ/π` in `[0,∞]`; `C_Q` (real; 1.3 gives `c < ∞`); the conclusion of Theorem 1.3 | 287–303, 327 |
| `Saddle`, `.vec`, `sadCount`, `Nsc`, `sadN`, `csc` | Sec14_Billiards/SaddleConnections; Sec01_Theorems/SaddleConnectionCounting; Sec14_Billiards/SaddlesCounting | for Theorem 1.6 and Proposition 14.8: a saddle connection (`IsSaddleConnection`) as one of `±v` together with the open segment, so without orientation and with multiplicity; the number of those of length at most `L`; the same for a surface and for a point of the stratum; `π c_sc(ν) = ∫ N^sc_Y(1) dν` | paper v20 |
| `ends`, `IsDiagonal`, `IsGenDiagonal`, `diagonalCount`, `DQ` | Sec15_LShape/Diagonals:33; Sec14_Billiards/GeneralizedDiagonals; Sec01_Theorems/DiagonalAsymptotics | for Theorem 1.6: the ends of all sides; the trajectory from a vertex in a direction that points into the table to the next vertex; the same with the reversed start; the number of unordered pairs {start, reversed start} of length at most `R`; `π c_sc/(\|G_Q\|² area(Q))` | paper v20 |
| **Strata** | | | |
| `IsAdmissibleAbelianStratum`, `abelianPeriodDim`, `PeriodSpace`, `periodSpaceToComplex` | PL AffineStratum:85,114,124,127 | `g,m ≥ 1`, `Σκ = 2g-2`; `2g+m-1`; pairs of rows; `x+iy` | 760 |
| `IsQuadraticConeScaling`, `IsIntegralPeriodManifold` | PL ConeMeasure:103; PL AffineStratum:149 | area `> 0`, `A(rx) = r²A(x)`; integral chart changes; actions linear in charts | 757–777 |
| `riemannBilinearArea` | PL PeriodCoordinate:717 | `Σ Im(ā_j b_j)` | 776 |
| `IsAbelianStratum` | Strata/AbelianStratum:496 | `X` is a connected finite cover of a component of the stratum with **numbered** zeros: map to surfaces with finite fibres, period charts, path lifting, finite Masur–Veech measure. PaperLib's class with two clauses corrected (its own is empty for g ≥ 2) | 752–777 |
| `SurfaceModel` (with the field `own` **(!)** C2) | Strata/Moduli:120 | a choice of those surfaces | 752 |
| `SurfaceModel.Equiv`, `setoid`, `Stratum`, its topology, σ-algebra and action, `proj` | Strata/Moduli:257; Axioms/External:219,226,237 | same surface; the stratum with numbered zeros: component, area 1, as quotient of the cover | 219–222 |
| `CoverGeom₁` | MarkedCover/IsomorphismsLinear:271 | a finite group whose orbits are the isomorphism classes | 752–756 |
| `StratumPt`, `.pt`, `IsPt`, `Realizes` | Sec01_Theorems/MarkedSurfaces:96,122,165; Sec13_MarkedPoints/TripleCoverStratum:36 | such a cover with a point `x`; its image; "the point is the surface `Z`" (marked points in order). Existence for every `Z`: `exists_point`, no axiom | 219–222 |
| `PermHomeo`, `PIso`, `Partner`, `UEquiv`, `uLocus`, `uSetoid` | Strata/PermutedZeros:30,122; Strata/Moduli:295,298,334; Strata/StratumWithoutNames:36 | a homeomorphism that may permute the marked points of equal order; an isomorphism of this kind; two points of the cover with isomorphic surfaces in this sense | 219–222 |
| `UStr`, `uproj`, `forget`, `uN` | Strata/StratumWithoutNames:49,58; Axioms/External:267; Sec01_Theorems/CylinderCountingUnlabelled:82 | **the stratum `H₁(κ)` of the paper**, zeros without numbers, as quotient of the cover; the map of the cover to it; the map that forgets the numbers; `N_Y(L)` on it | 219–224, 259–266 |
| `unitAreaLocus`, `unitAreaSpecialLinearAct`, `unitAreaAction` | PL ConeMeasure:61,689; Strata/Moduli:206 | `A = 1` and the action there | 220 |
| `SL2.a, u, r, aSL, uSL, rSL` | Sec02_Criterion/SL2:28,31,37; Strata/Moduli:53,56,59 | `diag(eᵗ,e⁻ᵗ)`, `u_s`, rotation | 213–218 |
| **Affine measures** | | | |
| `radialConeMap`, `radialWeightMeasure`, `homogeneousConeMeasure` | PL ConeMeasure:74,515,663 | `(r,y) ↦ ry`; `2m r^{2m-1}dr`, **0 for m = 0**; cone measure. The case `m = 0` is excluded where these are used | 776 |
| `prodMatTwoRealAct`, `complexifiedSubspace` | PL ConeMeasure:243,270 | `B⊗1`; `V⊕V` | 763 |
| `IsAffineInvariantSubmanifold`, `IsAffineInvariantMeasure` | PL AffineStratum:205,269 | cone locally a finite union of `V_j⊕V_j`, `dim V_j = m ≥ 1`; invariant probability measure, there a positive combination of Lebesgue measures | 223–227 |
| `IsOrbitMeasure` | Sec13_MarkedPoints/QuotientMap:132 | affine, ergodic, support = orbit closure; exists and is unique (`orbitMeasure`) | 223–227 |
| `IsOrdinary`, `IsTorusOne`, `IsMuX` | Sec01_Theorems/CylinderCounting:37,41,67 | the three cases of `μ_X`; existence and uniqueness: `measure_muX` | 268–284 |
| `upOrder`, `upGenus` | Sec13_MarkedPoints/CyclicCover:36,39 | `3κ+2`; `3g-2+m` (no truncation: g,m ≥ 1) | 5102–5108 |
| `IsDeckThree`, `IsTripleCover`, `Covers`, `IsQuotMap` | Sec13_MarkedPoints/CyclicCover:91,136; Sec13_MarkedPoints/QuotientMap:43,51 | the triple cover, `π*ω = √3 ω̃`; the quotient map `q` | 5096–5127 |
| `OrbCl`, its action, `base`, `onOrbCl`, `muX` (twice) | Sec13_MarkedPoints/OrbitClosureMeasures:45,48,60,81; Sec13_MarkedPoints/QuotientMap:127; Sec13_MarkedPoints/QuotientAbstract:79 | orbit closure as a space; measure on it; `q_*μ̃` | 5210 |
| `AffineNear`, `LocallyAffine` | Sec13_MarkedPoints/QuotientMap:308,315 | near each point of the support, read in every neighbourhood of every point of the level cover over it, the cone over `μ_X` is a finite sum of multiples of Lebesgue measures on subspaces `V_j⊗ℂ`, all of one dimension `d ≥ 1` | 5222–5225 |
| **Theorem 1.10** | | | |
| `circleAvg`, `IsRegularHeight` | Strata/Moduli:187,230 | `(2π)⁻¹∫ f(a_t r_θ x)dθ`; the properties of Lemma 2.1 (C1) | 839–851 |
| `Loci`, `BackwardMoments` | Sec01_Theorems/StratumUnlabelledZeros:121; Sec01_Theorems/SourceOfImmersion:214 | `∅` and the orbit closures in `UStr`; the hypotheses of 1.10 on a measure on a space that maps to `UStr` | 465–478 |
| **Theorem 1.11** | | | |
| `IsCocycleMatrix`, `relDirections`, `IsTangentSpace` | Sec01_Theorems/SimplicityStatement:33,42,48 | near `x`, `h` reads `M⊗h`; directions that leave the area unchanged = `ker(H¹(S,Σ)→H¹(S))`; one branch `V⊕V` | 760–786 |
| `HasForwardExponent`, `SimpleWith` **(!)** C3 | Sec01_Theorems/SimplicityStatement:106; Sec01_Theorems/ExponentsOneList:214 | rate of `M_k v` modulo `ker`, along all returns; full flag with the given rates `χ` | 499–505 |
| **Billiards** | | | |
| `Table`, `IsPolygonalDomain` | Sec14_Billiards/Polygon:33,44 | open set and list of sides; bounded, connected, frontier = union of the sides, which meet at ends only. **Every end of a listed side stops trajectories**, also inside a straight wall, and on both banks when a slit ends on another slit (decision of the author) | 344–350 |
| `linRefl`, `reflGroup`, `IsRational`, `groupOrder`, `area`, `billiard` | Sec14_Billiards/Polygon:29,62,67,70,73,78 | reflections; `G_Q`; finite; its order (0 if infinite: excluded); area; the flow | 139–145 |
| `State`, `PolySystem` | Sec14_Billiards/Flow:56,64 | piece, position, velocity; pieces with rules for crossing a side | 147 |
| `hitTime`, `hitPoint`, `AvoidsMarked`, `RegularHit`, `step`, `orbit`, `segLength` | Sec14_Billiards/Flow:102,106,110,114,121,130,147 | first exit (an infimum, attained for v ≠ 0 as pieces are bounded); the side hit is unique; stop at a vertex | 139–142 |
| `IsPeriodicWith`, `IsPeriodic`, `period`, `primLength`, `periodicStates` | Sec14_Billiards/Flow:135,139,143,151,155 | the state returns with its velocity; least period; its length | 147 |
| `SameTrajectory`, `Transverse`, `Reversal`, `FamilyStep`, `familySetoid`, `Family`, `familiesUpTo` | Sec14_Billiards/Flow:160,166,171,175,179,185,188 | bands of parallel periodic trajectories, up to time and reversal; "length ≤ R" = **all** members (a middle trajectory may be half as long) | 150–155 |
| `count`, `Table.N` **(!)** C6 | Sec14_Billiards/Flow:194; Sec14_Billiards/Polygon:88 | `N_Q(R)` | 152 |
| `Table.rect`, `lScale`, `LShape`; `lDims`, `Dims` | Sec14_Billiards/Examples:22,27,32; Sec15_LShape/UnfoldingZeroMarked:24; Sec15_LShape/LSurface:30 | rectangle; `Q(a,b)` of area 1; side lengths of an L | 360, 376–382 |
| **The surfaces `X_Q` and L (`unfolding_identity` and `remark_1_5_4` tie them to `Q`)** | | | |
| `WellFormed`, `LeftOriented`, `IsTranslationSurface`, `IsLinked`, `SimpleCorners`, `GeoSys` | Sec14_Billiards/Flow:85,96,200; Sec15_LShape/CohomologyClasses:49; Sec15_LShape/UnbranchedCyclicCovers:32; Strata/PolygonalStructure:31 | connected polygons glued in pairs along sides by translations | 157–162 |
| `Pt, pv, Surf, prj, ofFr`; `Fr, GStep, Vert`; `pol, Out, In, Ang, ang, totAng`; `IsConeChart` | Strata/PolygonalSurface:60,65,76,81,88; Strata/CornerCycles:141,152,185,271; Strata/PolygonBoundary:25,80,84,87; Strata/PolygonalStructure:42; Strata/PolygonalCharts:28 | the glued space, angles, charts `z` with `zⁿ` = flat coordinate | 157 |
| `Space`, `order`, `cht`, `atl`, `ConeAtlas`, `charted`, `dev`, `form`, `translationStructure` (twice), `pt`, `corners` | Strata/PolygonalStructure:96,104,112,129,144; Strata/ConeAtlas:91,108,115,160,258; Strata/PolygonalArea:44,186 | the surface with `ω = d(zⁿ)`; order and charts are chosen by a theorem that determines them | 157 |
| `ht, IsEdge, Cell, cellTable`; `Ln, ba, di, sg, hh, ds, CellQ, CellIx, cel, flip, across`; `cTab, cutSys` | Sec14_Billiards/ConvexCells:27,72,195,491; Sec14_Billiards/DomainCells:27,32,35,38,46,49,55,62,67,323,386; Sec14_Billiards/SlitUnfoldingCells:93,104 | `Q` cut by the lines of its sides into convex cells; copies `gQ` glued. Default branches are never reached (`GeoSys` is proved) | 316 |
| `orientSide`, `OrientPres`, `Pt`, `ends`, `verts`, `XQ`, `xqN`, `xqP`, `xqK`, `xqTS`, `unitScale`, `normQ`, `surfQ` | Sec14_Billiards/Polygon:92,97; Sec14_Billiards/SlitUnfoldingSurface:41,169,519; Sec14_Billiards/PolygonConstant:31,34,37,42,66; Sec14_Billiards/UnfoldingScale:38; Sec01_Theorems/BilliardCounting:93,104 | `X_Q`: marked at the images of all vertices, lengths over `√A` (`normQ` chosen with `ω' = cω`: `normQ_spec`) | 316–322 |
| `nx, wd, hg, s, shd, idx, surf`; `Sf, zero, trans`; `ar, norm, lSurf`; `lX` | Sec15_LShape/LSurface:23,49,52,55,60,98,105; Sec15_LShape/LSurfaceInStratum:108,111,122; Sec01_Theorems/BilliardCounting:303,310,318; Sec01_Theorems/DoubleZeroSurfaces:226 | three rectangles glued to an L, one double zero, area 1 | 367, 5656 |
| `IsUnbranchedCover` | Sec01_Theorems/CoversOfOneSurface:346 | Theorem 15.11: a covering map of degree `d` that respects the marked points and pulls the form back to `√d` times the form | 6060–6062 |

## B. Only for the space `M̃/Γ` behind `M` (Theorems 1.1, 1.2, 1.10) and the Hodge norm (Theorem 1.11, second form)

None of these can make a hypothesis of a theorem false or empty by itself: the marked cover exists for every orbit closure (`Main.exists_cover`). But the clauses on `N` say something about the `M` of the paper only if the object
is the right one. The clauses on the stratum and on the level cover do not use them.

| what | files (lines from–to) | in words | tex |
|---|---|---|---|
| `Cover` (with `VModel`), `IsCompleteCmp`, `OrbitSp`, `ProperMod` | Lyapunov/CocycleInCover:233; MarkedCover/CoverProper:39; MarkedCover/CoverStructure:45–152 | `M̃`: marked points of the orbit closure, deck group `Γ`, developed rows, Borel section `sec`; `M̃/Γ` over the **level cover** (a finite cover of the paper's `M`); properness | 227, 752–812, 2184 |
| `Source`, `.meas` **(!)** C7 | Sec01_Theorems/SourceOfImmersion:91–148 | a space between `M̃/Γ` and `UStr`, with the two maps; the image of `μ` on it | 227, 749–756 |
| `CovDat`, `mc`, `mkData`, `MkData`, `Fr`, `IsPer`, `MtSet`, `IsSh`, `Stab`, `Setting`, `LinModel`, `markedCover`, `VModel₁` and helpers | MarkedCover/Construction:26–132; MarkedCover/ConstructionGeometry:36–119; MarkedCover/CoordinatesAndDeck:32–283; MarkedCover/IntegralPeriodMaps:29–351; MarkedCover/MarkedCover:38–130; MarkedCover/MarkedPoints:40–234; MarkedCover/MarkingData:28–39; MarkedCover/RowTangentModel:122–154; MarkedCover/Sheets:179–373; MarkedCover/SurfaceMarking:32–104 | construction of `M̃`: germs of integral period maps; linear coordinates of `V`, `K`, `Ω` | 766–782, 985–1012 |
| `nq`, `FL`, `FF1`, `rat`, `IsRep`, `Va`, `nu`, `Cx`; `PCh` and closed forms; `IsRelPath`, `formPeriod` | Hodge/ClassesAsForms:155–211; Hodge/HodgeDeterminant:176; Hodge/PathClassCoefficients:161–258; Hodge/SquareIntegrableForms:139; Hodge/StokesSurface:93; Lyapunov/HodgeChartComparison:254; Sec13_MarkedPoints/ClosedForms:29–250; Sec13_MarkedPoints/NearbyPoints:111–158; Strata/AbelianStratum:185–207; Strata/RelativePaths:42–89 | Hodge norm = L² norm of `ϑ/ω` for the holomorphic `ϑ` with `Re ϑ` in the class | 799 |

## B2. The space `M` itself, and statements outside `Main.lean`

These are the definitions that `Sat22M.main`, `Sat22M.space_unique`, `Sat22M.orbifold`, `Sat22M.theorem_1_11_M` (folder `OrbitClosure`), `Paper.remark_1_5_4_stratum`, `Paper.almost_every_surface`,
`Paper.muX_unlabelled` (`Statements/Sec01_…`) and `Paper.theorem_15_11` (`Statements/Sec15`) use beyond sections A and B, computed in the same way; for the last one only `ForgetsRegular` was added by hand.
The last three rows, for the statements of Sections 13 to 15 on `M` and for Lemma 15.14, were added by hand too. The other statements on `M` (connected, one dimension, the measure in charts) and `Paper.hodge_bundle_of_component`
use the definitions of sections A and B and those of this table.

| name | file:line | in words | tex |
|---|---|---|---|
| `sheetF` | OrbitClosure/Branches:54 | for a period map `f` at a surface `x` of the level cover and a linear subspace `V` of the rows: the germ at the point `x` of the stratum of the image of the surfaces with periods in `V ⊗ ℂ`. A germ is a filter: the sets of the stratum that contain this image near the point | 749–751, 768 |
| `IsBranch` | OrbitClosure/Branches:60 | a branch of a set `𝓜` at `z`: such a germ, for some surface over `z` and some integral period map (`IsPer`, section B), with `V` through the point, the germ inside `𝓜`, and `V` maximal with this property. These are the subspaces `V_j` of [EMM15, Definition 1.1]. Two subspaces that an isomorphism of the surface exchanges have the same image and are one branch | 749–751, 1008–1010 |
| `OrbitSrc`, `MSp` | OrbitClosure/Branches:68; OrbitClosure/Theorems:71 | **the space `M` of the paper**: the pairs of a point of the orbit closure in the stratum `UStr` and a branch of the orbit closure at it. No cover of the orbit closure and no measure occurs in the definition | 227, 749–752 |
| `imm`, `br` | OrbitClosure/Branches:74,77 | the immersion, which forgets the branch; the branch | 227 |
| topology, σ-algebra and action of `M` | OrbitClosure/Branches:84,87,142 | the open sets are generated by the sets "all branches that contain the germ of `S`", `S` a set of the stratum; Borel sets; `h · (z, 𝓕) = (h z, h 𝓕)`. That this is a locally compact Hausdorff space is `Sat22M.space` | 749–752 |
| `SimpleAt` | OrbitClosure/Exponents:45 | for Theorem 1.11 on `M`: the condition of `SimpleWith` at one point of the level cover (C3) | 499–505 |
| `IsMasurVeech`, `IsLeb`, `StratumPt.at` | Sec01_Theorems/AlmostEverySurface:44,274; Strata/C26_LebesgueMeasure:184 | the Masur–Veech probability measure of a level cover: affine invariant with full support (unique; its cone is a multiple of Lebesgue measure: `Paper.almost_every_surface`); Lebesgue measure in every period chart; the same cover with another point | 308–310, 370 |
| `AffineNearAt`, `AffineNearOf`, `UAffineNear`, `ULocallyAffine` | Sec13_MarkedPoints/QuotientMap:276,296; Sec01_Theorems/AffineWithoutLabels:43,47 | `AffineNear` of section A for a measure on the stratum without numbers, in the period charts of the level cover | 282, 5222–5225 |
| `ForgetsRegular` | Sec01_Theorems/ForgettingRegularMarks:35 | `F : Z → Y` is an isomorphism of two surfaces of area one that carries form to form, also at the forgotten points; the marked points of `Y` come from marked points of `Z` of the same order, and the other marked points of `Z` are regular | 5656–5658 |
| `IsQuotM`, `UniqueDeckThree` | OrbitClosure/QuotientMapOnM:36; Sec13_MarkedPoints/CyclicCover:116 | Lemma 13.1 on `M̃`: `q : M̃ → H₁(κ)` such that the surface of `n` is the triple cover of the surface `q n`, for one choice of representatives (then for all); there is exactly one group of order three (one generator up to inverse) | 5117–5128 |
| `xiU` | OrbitClosure/CountingFromCirclesOnM:36 | Proposition 14.1 on `M`: the measure `ξ_Y` on the plane, half the sum of the point masses at the vectors of the cylinders with both signs, for a point of the stratum without numbers | 5284–5294 |
| `LinearChart` | OrbitClosure/OrbifoldAtlas:390 | a linear orbifold chart of `M` with its finite group and the constant of the measure, for `Sat22M.orbifold_atlas` | 225–227, 749–777 |
| `TranslationSurface`, `.N`, `Hm`, `IsCoverOfClass` | Sec15_LShape/CyclicCoversOfSurfaces:42,69,76; Sec15_LShape/MonodromyOfCovers:34 | Lemma 15.14: a compact connected translation surface of any area, with finitely many numbered marked points that contain the zeros; `N_Z(L)`; homomorphisms from the fundamental group to `ℤ/p`; `f : W → Z` is the quotient by an action of `ℤ/p` on the connected surface `W`, the lift of a loop `γ` ends at the translate by `χ(γ)` of its start, the marked points of `W` are those over the marked points of `Z`, and the form is the pull-back | 6116–6128 |

## C. Places where the reader must be careful

1. **Heights.** No height is chosen in the statements. Theorem 1.10 holds for every family `f_N` with the properties of Lemma 2.1 (`IsRegularHeight`); that there is one is `Main.exists_heights`, which rests on the
   axiom for [EMM15, Proposition 2.13]. `f_N` takes the value `∞` exactly on `N`.
2. **`own`.** The structure `SurfaceModel` has an optional field `own`: another family of loci and heights for the level cover. No statement of `Main.lean` and no axiom uses it. The proof of Theorem 1.10 uses it, and so do the
   statements `Setting.…` of the folder `Statements`: there the loci are those of the paper (zeros without numbers) if `own` is empty, and the members of the family otherwise.
3. **Exponents.** `HasForwardExponent` speaks of all sequences of returns of the geodesic to its starting point; it would say nothing at a point without returns.
   Almost every point has returns, by recurrence; this was compiled in a review and is not stated in `Main.lean`. The second form of Theorem 1.11, with the Hodge norm, does not speak of returns.
   There every nonzero class has one of the `dim V_a` distinct rates and each rate occurs, so each has multiplicity one.
4. **`systole`** is an infimum and would be 0 without saddle connections; there is always one (`Usc.Sys.saddleLengths_nonempty`). That the infimum is attained is not used and not stated.
5. **Chosen objects** (`energyMeas`, `normQ`, `order`, `cht`, `zero`, `rep`) are determined, up to what matters, by the theorem that gives them.
6. **`Table.N`** counts with `ncard`, which is 0 for an infinite set. The sets are finite. This is stated in Theorems 1.4, 1.8, 1.9, 15.11, in the unfolding identity and in `rectangle_asymptotic`, and it is proved without a cited theorem.
   In the same way `(Z.N L).toNat` would be 0 for an infinite count; Theorem 1.3 says that `Z.N L` is finite.
7. **`Source`** asks for two maps and their composition, and nothing about their fibres. It holds for more spaces than `M`. The `M` of the paper (section B2) is one (`Sat22M.source`, `OrbitClosure/AffineMeasure.lean`); the theorems on `M` itself are `Sat22M.main` and `Sat22M.theorem_1_11_M`.
8. **`M` is determined by more than its immersion.** `Sat22M.space_unique` needs that the map is proper, that its local images are the branches of the orbit closure, and that every branch occurs exactly once. `Sat22M.main` says all of this for `M`.
   That `M` is connected and has one dimension, and that `μ` is a constant multiple of Lebesgue measure in linear charts, are separate theorems (`Sat22M.connectedSpace_M`, `Sat22M.one_dimension`, `Sat22M.orbifold_with_measure`).
   In the last one the constant belongs to the chart. An orbifold atlas with its transition maps is not stated ([`GAPS.md`](GAPS.md)).

The axioms (cited theorems) are trusted beside this list. Their statements use further definitions, most of them through the two axioms from [EFW18]; they are named in [`LEDGER.md`](LEDGER.md), section 2.
PaperLib has an axiom of its own; no theorem of `Main.lean` uses it.
