import CannasHarness.Chapter28RawBookLocalMomentOrbitCoordinates
import CannasHarness.Chapter28RawBookLocalIntegralMomentCone

/-! RAW original compact connected effective Hamiltonian toric manifold.
Every actual original orbit has a true invariant open neighborhood in
which moment equality is exactly original-G orbit equality, and an open
neighborhood in the unchanged global orbit quotient is homeomorphic,
by the literal normalized moment, to a convex cone-ball neighborhood.
No fiber-connectedness, cone chart or local inverse is supplied. These
are local results, NOT global injectivity/convexity or Delzant28.2. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.LocalMomentOrbitRawAudit.Book
open CannasHarness.Smooth
open CannasHarness.Chapter28RawToricSliceComplexSupport
open CannasHarness.Chapter28RawBookLocalIntegralMomentCone
open CannasHarness.Chapter28ActualOriginalOrbitTopology
open CannasHarness.Chapter28OriginalLocalMomentOrbitFibers
open CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates
open CannasHarness.Chapter28ContinuousIntegralMomentSection
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28OriginalIntegralMomentConeGerm
open CannasHarness.Chapter28MomentMatchingOriginalNeighborhood
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
local notation "ID" => 𝓘(ℝ,D)
variable (psi : SmoothAction D G E M) (eta : SymplecticForm E M)
  (mu : M→D→L[ℝ]ℝ) (ht : IsSymplecticToric psi eta mu) (p : M)
local notation "B" => ActualOriginalOrbitSpace psi
local notation "pr" => actualOriginalOrbitProjection psi
local notation "f" => actualOriginalOrbitMoment psi mu (originalToric_moment_invariant psi eta mu ht)


open CannasHarness.Chapter28RawBookLocalMomentOrbitCoordinates
example : ∃V : TopologicalSpace.Opens M,
  Set.range (fun g : G ↦ psi.action g p)⊆(V : Set M) ∧
  (∀g : G,∀x : M,x∈V→psi.action g x∈V) ∧
  (∀x y : M,x∈V→y∈V→(mu x=mu y ↔ ∃g : G,psi.action g x=y)) :=
  exists_raw_book_original_local_single_orbit_fibers psi eta mu ht p
example : ∃(A : Set (D→L[ℝ]ℝ)) (W : TopologicalSpace.Opens B),
  Convex ℝ A ∧ (0 : D→L[ℝ]ℝ)∈A ∧ pr p∈W ∧
  ∃e : W ≃ₜ A,∀q : W,(e q).val=f q.val-mu p :=
  exists_raw_book_original_convex_orbit_chart psi eta mu ht p
example (q : B) : ∃W : Set B,IsOpen W ∧ q∈W ∧ Set.InjOn f W :=
  raw_book_original_orbit_moment_locally_injective psi eta mu ht q
example : Continuous f := actualOriginalOrbitMoment_continuous psi mu
  (originalToric_moment_invariant psi eta mu ht) ht.moment_map.smooth.continuous
example : CompactSpace B := inferInstance
example : T2Space B := inferInstance
example : PreconnectedSpace B := inferInstance
example : IsOpenMap pr := actualOriginalOrbitProjection_open psi
end CannasHarness.LocalMomentOrbitRawAudit.Book

noncomputable section
open Set Filter Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.LocalMomentOrbitRawAudit.Actual
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28RawInvariantOrbitMoserData
open CannasHarness.Chapter28ControlledOrbitMoserFlow
open CannasHarness.Chapter28OrbitRelativeSymplecticComparison
open CannasHarness.Chapter28RawEquivariantOrbitMoserComparison
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalOrbitModelMoment
open CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian
open CannasHarness.Chapter28OriginalComparisonMomentDifferential
open CannasHarness.Chapter28ActualRadialMomentNeighborhood
open CannasHarness.Chapter28NormalizedOrbitMomentMatching
open CannasHarness.Chapter28MomentMatchingOriginalNeighborhood
open CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
open CannasHarness.Chapter28ActualIntegralSliceMomentCone
open CannasHarness.Chapter28ContinuousIntegralMomentSection
open CannasHarness.Chapter28ActualNativePeriodLattice
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Chapter28ActualSliceMomentOrbitFibers
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28ActualKernelConnection
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28CanonicalAnnProductQuotient
open CannasHarness.Chapter28CanonicalModelLeftG
open CannasHarness.Chapter28OriginalIntegralMomentConeGerm
open CannasHarness.Chapter28ActualOriginalOrbitTopology
open CannasHarness.Chapter28OriginalLocalMomentOrbitFibers
open CannasHarness.Chapter28ContinuousOriginalConeMomentSection
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (P : ActualRadialOrbitTube ψ p C)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => TubeQuotient P.tube
local instance actualQuotientCharts : ChartedSpace E Q := tubeChartedSpace P.tube
local instance actualQuotientManifold : IsManifold IE ∞ Q := tube_isManifold P.tube





variable (mu : M→D→L[ℝ]ℝ)


variable [PreconnectedSpace M]
  (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
  (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E)
  (J : ActualHamiltonianOrbitMomentComparison eta hPres S C P mu)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "F0" => P.uniform.factorization
local notation "N" => NativeHermitianModel (actualSliceHermitianData eta S)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×S.W
local notation "hn" => canonicalMomentNondegenerate eta (p := p)
local notation "Uann" => annProductOpen S hn C P.tube
local notation "pi" => annProductProjection S hn C P.tube
local notation "Vsrc" => actualMomentMatchingDomain eta hPres S C P J.comparison.data J.comparison.flow
local notation "Vorig" => actualMomentMatchingOriginalImage eta hPres S C P J.comparison.data J.comparison.flow
local notation "Cone" => actualIntegralMomentCone eta hPres S F0 hEff hHalf
local notation "section0" => actualIntegralMomentSection eta hPres S F0 hEff hHalf




local notation "B" => ActualOriginalOrbitSpace ψ
local notation "pr" => actualOriginalOrbitProjection ψ


open CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
local notation "rad" => actualLocalOrbitChartRadius eta hPres S C P mu hEff hHalf J
local notation "Target" => ActualConvexMomentTarget eta hPres S C P mu hEff hHalf J
example (v w : S.W)
  (hm : actualSliceQuadraticMomentum F0 (originalFormBilinear eta.form p) S.W v=
    actualSliceQuadraticMomentum F0 (originalFormBilinear eta.form p) S.W w) :
  ∃h : ↥(ψ.stabilizer p),(⟨stabilizerRepresentation ψ p h v.val,S.slice_invariant h v⟩ : S.W)=w :=
  actualSliceMoment_fiber_one_full_H_orbit eta hPres S F0 hEff hHalf v w hm
example (m0 : D→L[ℝ]ℝ) (q r : Q) :
  canonicalOrbitModelMoment eta S C P m0 q=canonicalOrbitModelMoment eta S C P m0 r ↔
    ∃a : G,quotientAction P.tube a q=r :=
  actualCanonicalMoment_fiber_iff_G_orbit eta hPres S C P hEff hHalf m0 q r
example (x y : M) (hx : x∈Vorig) (hy : y∈Vorig) :
  mu x=mu y ↔ ∃a : G,ψ.action a x=y :=
  actualOriginalLocalMoment_fiber_iff_G_orbit eta hPres S C P mu hEff hHalf J x y hx hy
example (a : G) (x : M) (hx : x∈Vorig) : mu (ψ.action a x)=mu x :=
  actualOriginalMoment_value_invariant eta hPres S C P mu J a x hx
example : 0<rad := actualLocalOrbitChartRadius_pos eta hPres S C P mu hEff hHalf J
example : Convex ℝ {lambda : D→L[ℝ]ℝ | lambda∈Cone ∧ lambda∈Metric.ball 0 rad} :=
  actualConvexMomentTarget_convex eta hPres S C P mu hEff hHalf J
example : Continuous (actualSmallOriginalMomentSection eta hPres S C P mu hEff hHalf J) :=
  actualSmallOriginalMomentSection_continuous eta hPres S C P mu hEff hHalf J
example (lambda : Target) : mu (actualSmallOriginalMomentSection eta hPres S C P mu hEff hHalf J lambda)=mu p+lambda.val :=
  actualSmallOriginalMomentSection_moment eta hPres S C P mu hEff hHalf J lambda
variable (hMu : Continuous mu) (hInv : ∀a : G,∀x : M,mu (ψ.action a x)=mu x)
local notation "Vsmall" => actualSmallMomentDomain eta hPres S C P mu hEff hHalf J hMu
local notation "W" => actualLocalOrbitChartDomain eta hPres S C P mu hEff hHalf J hMu
example : IsOpen (Vsmall : Set M) := (Vsmall).isOpen
example : Set.range (fun a : G ↦ ψ.action a p)⊆(Vsmall : Set M) :=
  actualSmallMomentDomain_contains_orbit eta hPres S C P mu hEff hHalf J hMu hInv
example (a : G) (x : M) (hx : x∈Vsmall) : ψ.action a x∈Vsmall :=
  actualSmallMomentDomain_invariant eta hPres S C P mu hEff hHalf J hMu hInv a x hx
example : IsOpen (W : Set B) := (W).isOpen
example : pr p∈W := actualLocalOrbitChartDomain_base eta hPres S C P mu hEff hHalf J hMu hInv
example (x : M) : pr x∈W ↔ x∈Vsmall :=
  actualLocalOrbitChartDomain_projection_iff eta hPres S C P mu hEff hHalf J hMu hInv x
example : Continuous (actualLocalOrbitMomentCoordinates eta hPres S C P mu hEff hHalf J hMu hInv) :=
  actualLocalOrbitMomentCoordinates_continuous eta hPres S C P mu hEff hHalf J hMu hInv
example : Continuous (actualLocalOrbitMomentInverse eta hPres S C P mu hEff hHalf J hMu) :=
  actualLocalOrbitMomentInverse_continuous eta hPres S C P mu hEff hHalf J hMu
example (q : W) :
  (actualLocalConvexOrbitHomeomorph eta hPres S C P mu hEff hHalf J hMu hInv q).val=
    actualOriginalOrbitMoment ψ mu hInv q.val-mu p :=
  actualLocalConvexOrbitHomeomorph_formula eta hPres S C P mu hEff hHalf J hMu hInv q
end CannasHarness.LocalMomentOrbitRawAudit.Actual
namespace CannasHarness.LocalMomentOrbitRawAudit.Calibration
open CannasHarness.Chapter28ComplexEqualNormPhase
example : ∃u : Circle,(u : ℂ)*(0 : ℂ)=0 := exists_circle_mul_of_norm_eq 0 0 rfl
example : ∃u : Circle,(u : ℂ)*(1 : ℂ)= -1 := exists_circle_mul_of_norm_eq 1 (-1) (by simp)
example : ∃u : Circle,(u : ℂ)*(1 : ℂ)=Complex.I := exists_circle_mul_of_norm_eq 1 Complex.I (by simp)
example (z : ℂ) : ∃u : Circle,(u : ℂ)*z=z := exists_circle_mul_of_norm_eq z z rfl
example (z w : ℂ) (he : ‖z‖=‖w‖) (hz : z=0) : w=0 := by
  rw [hz,norm_zero] at he
  exact norm_eq_zero.mp he.symm
-- Local one-orbit results do not silently claim global saturation.
example : ¬Set.InjOn (fun x : ℝ ↦ x^2) {x : ℝ | x=1 ∨ x= -1} := by
  intro h
  have he := h (Or.inl rfl) (Or.inr rfl) (by norm_num : (1 : ℝ)^2=(-1)^2)
  norm_num at he
end CannasHarness.LocalMomentOrbitRawAudit.Calibration

-- ALL_NEW_AXIOM_AUDITS: production objects, proofs, instances and fields.
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalOrbitChartRadius_pos
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalOrbitChartRadius_ball_subset
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualConvexMomentTarget_convex
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualConvexTargetToWindow_continuous
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualSmallOriginalMomentSection_continuous
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualSmallOriginalMomentSection_mem
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualSmallOriginalMomentSection_moment
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualSmallMomentDomain_invariant
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualSmallMomentDomain_contains_orbit
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualSmallOriginalMomentSection_mem_domain
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalOrbitChartDomain_projection_iff
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalOrbitChartDomain_base
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalOrbitMomentCoordinates_continuous
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalOrbitMomentInverse_continuous
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalOrbitMomentCoordinates_right_inv
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalOrbitMomentCoordinates_left_inv
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalConvexOrbitHomeomorph_formula
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.actualOriginalOrbitProjection_surjective
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.actualOriginalOrbitProjection_continuous
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.actualOriginalOrbitProjection_eq_iff
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.actualOriginalOrbitProjection_open
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.actualOriginalOrbitMoment_projection
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.actualOriginalOrbitMoment_continuous
#print axioms CannasHarness.Chapter28ActualSliceMomentOrbitFibers.actualHermitian_equal_norm_coordinates_full_H
#print axioms CannasHarness.Chapter28ActualSliceMomentOrbitFibers.actualSlice_equal_coordinate_norms_full_H
#print axioms CannasHarness.Chapter28ActualSliceMomentOrbitFibers.actualSliceQuadraticMomentum_eq_iff_norms
#print axioms CannasHarness.Chapter28ActualSliceMomentOrbitFibers.actualSliceMoment_fiber_one_full_H_orbit
#print axioms CannasHarness.Chapter28ComplexEqualNormPhase.exists_circle_mul_of_norm_eq
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualMomentConeSection_parameter_mem
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualMomentConeAnnParameter_continuous
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualMomentConeModelSection_continuous
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualMomentConeModelSection_mem
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualMomentConeModelSection_moment
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualOriginalConeMomentSection_continuous
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualOriginalConeMomentSection_mem
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualOriginalConeMomentSection_moment
#print axioms CannasHarness.Chapter28OriginalLocalMomentOrbitFibers.actualProductMoment_eq_implies_balanced_fiber
#print axioms CannasHarness.Chapter28OriginalLocalMomentOrbitFibers.actualCanonicalMoment_eq_implies_G_orbit
#print axioms CannasHarness.Chapter28OriginalLocalMomentOrbitFibers.actualCanonicalMoment_fiber_iff_G_orbit
#print axioms CannasHarness.Chapter28OriginalLocalMomentOrbitFibers.actualOriginalMoment_value_invariant
#print axioms CannasHarness.Chapter28OriginalLocalMomentOrbitFibers.actualOriginalLocalMoment_eq_implies_G_orbit
#print axioms CannasHarness.Chapter28OriginalLocalMomentOrbitFibers.actualOriginalLocalMoment_fiber_iff_G_orbit
#print axioms CannasHarness.Chapter28RawBookLocalMomentOrbitCoordinates.exists_raw_book_original_local_single_orbit_fibers
#print axioms CannasHarness.Chapter28RawBookLocalMomentOrbitCoordinates.exists_raw_book_original_convex_orbit_chart
#print axioms CannasHarness.Chapter28RawBookLocalMomentOrbitCoordinates.raw_book_original_orbit_moment_locally_injective
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalOrbitChartRadius
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.ActualConvexMomentTarget
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualConvexTargetToWindow
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualSmallOriginalMomentSection
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualSmallMomentDomain
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalOrbitChartDomain
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalOrbitMomentCoordinates
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalOrbitMomentInverse
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualLocalConvexOrbitHomeomorph
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.actualOriginalOrbitSetoid
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.ActualOriginalOrbitSpace
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.actualOriginalOrbitProjection
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.actualOriginalOrbitMoment
#print axioms CannasHarness.Chapter28ActualSliceMomentOrbitFibers.actualSliceCoordinateNorm
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.ActualMomentConeTarget
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualMomentConeAnnParameter
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualMomentConeModelSection
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualOriginalConeMomentSection
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualQuotientCharts
#print axioms CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates.actualQuotientManifold
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.actualOriginalOrbitSpace_compact
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.actualOriginalOrbitSpace_preconnected
#print axioms CannasHarness.Chapter28ActualOriginalOrbitTopology.actualOriginalOrbitSpace_t2
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualQuotientCharts
#print axioms CannasHarness.Chapter28ContinuousOriginalConeMomentSection.actualQuotientManifold
#print axioms CannasHarness.Chapter28OriginalLocalMomentOrbitFibers.actualQuotientCharts
#print axioms CannasHarness.Chapter28OriginalLocalMomentOrbitFibers.actualQuotientManifold
#print axioms CannasHarness.LocalMomentOrbitRawAudit.Actual.actualQuotientCharts
#print axioms CannasHarness.LocalMomentOrbitRawAudit.Actual.actualQuotientManifold
