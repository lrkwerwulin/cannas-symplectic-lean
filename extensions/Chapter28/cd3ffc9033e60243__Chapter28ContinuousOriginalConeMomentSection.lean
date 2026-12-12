import CannasHarness.Chapter28OriginalLocalMomentOrbitFibers
/-! A genuine CONTINUOUS original-M moment section on the constructed
relative cone neighborhood. Its actual representative has the explicit
square-root fiber VALUE, so arbitrary existential choices cannot hide
loss of continuity. No smoothness at the collapsed boundary is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ContinuousOriginalConeMomentSection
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



abbrev ActualMomentConeTarget := {lambda : D→L[ℝ]ℝ | lambda∈Cone ∧
  lambda∈actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J}
local notation "Target" => ActualMomentConeTarget eta hPres S C P mu hEff hHalf J

theorem actualMomentConeSection_parameter_mem (lambda : Target) : section0 lambda.val∈Uann := by
  obtain ⟨u,_hu,he⟩ := lambda.property.2
  exact he ▸ u.property

/-- Exact explicit fiber value, with only the membership PROOF chosen
from the actual target-window theorem. -/
def actualMomentConeAnnParameter (lambda : Target) : Uann :=
  ⟨section0 lambda.val,actualMomentConeSection_parameter_mem eta hPres S C P mu hEff hHalf J lambda⟩

theorem actualMomentConeAnnParameter_continuous :
    Continuous (actualMomentConeAnnParameter eta hPres S C P mu hEff hHalf J) :=
  ((actualIntegralMomentSection_continuous eta hPres S F0 hEff hHalf).comp continuous_subtype_val).subtype_mk _

def actualMomentConeModelSection (lambda : Target) : Q :=
  pi (1,actualMomentConeAnnParameter eta hPres S C P mu hEff hHalf J lambda)

theorem actualMomentConeModelSection_continuous :
    Continuous (actualMomentConeModelSection eta hPres S C P mu hEff hHalf J) :=
  (annProductProjection_smooth S hn C P.tube).continuous.comp
    (continuous_const.prodMk (actualMomentConeAnnParameter_continuous eta hPres S C P mu hEff hHalf J))

theorem actualMomentConeModelSection_mem (lambda : Target) :
    actualMomentConeModelSection eta hPres S C P mu hEff hHalf J lambda∈Vsrc := by
  obtain ⟨u,hu,he⟩ := lambda.property.2
  have hp : actualMomentConeAnnParameter eta hPres S C P mu hEff hHalf J lambda=u := Subtype.ext he.symm
  change pi (1,actualMomentConeAnnParameter eta hPres S C P mu hEff hHalf J lambda)∈Vsrc
  rw [hp]
  exact hu

theorem actualMomentConeModelSection_moment (lambda : Target) :
    canonicalOrbitModelMoment eta S C P (mu p)
      (actualMomentConeModelSection eta hPres S C P mu hEff hHalf J lambda)=mu p+lambda.val := by
  change mu p+canonicalOrbitMomentCore eta S C P
    (pi (1,actualMomentConeAnnParameter eta hPres S C P mu hEff hHalf J lambda))=mu p+lambda.val
  rw [canonicalOrbitMomentCore_projection eta hPres S C P]
  change mu p+actualProductMomentum F0 (originalFormBilinear eta.form p) S.W (section0 lambda.val)=mu p+lambda.val
  rw [actualIntegralMomentSection_rightInverse eta hPres S F0 hEff hHalf lambda.val lambda.property.1]

/-- Actual original-M section through the proved comparison, not an
abstract point selected separately in each moment fiber. -/
def actualOriginalConeMomentSection (lambda : Target) : M :=
  actualOrbitComparisonMap eta hPres S C P J.comparison.data J.comparison.flow
    (actualMomentConeModelSection eta hPres S C P mu hEff hHalf J lambda)

theorem actualOriginalConeMomentSection_continuous :
    Continuous (actualOriginalConeMomentSection eta hPres S C P mu hEff hHalf J) := by
  have hPhi : Continuous (actualOrbitComparisonMap eta hPres S C P J.comparison.data J.comparison.flow) :=
    continuous_subtype_val.comp
      (actualOrbitComparisonDiffeomorph eta hPres S C P J.comparison.data J.comparison.flow).toHomeomorph.continuous
  exact hPhi.comp (actualMomentConeModelSection_continuous eta hPres S C P mu hEff hHalf J)

theorem actualOriginalConeMomentSection_mem (lambda : Target) :
    actualOriginalConeMomentSection eta hPres S C P mu hEff hHalf J lambda∈Vorig :=
  ⟨actualMomentConeModelSection eta hPres S C P mu hEff hHalf J lambda,
    actualMomentConeModelSection_mem eta hPres S C P mu hEff hHalf J lambda,rfl⟩

theorem actualOriginalConeMomentSection_moment (lambda : Target) :
    mu (actualOriginalConeMomentSection eta hPres S C P mu hEff hHalf J lambda)=mu p+lambda.val :=
  (J.moment_matching _ (actualMomentConeModelSection_mem eta hPres S C P mu hEff hHalf J lambda)).trans
    (actualMomentConeModelSection_moment eta hPres S C P mu hEff hHalf J lambda)

end CannasHarness.Chapter28ContinuousOriginalConeMomentSection
