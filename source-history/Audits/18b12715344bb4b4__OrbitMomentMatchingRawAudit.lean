import CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison

/-! RAW ORIGINAL compact abelian Hamiltonian data construct the actual
same-quotient equivariant symplectic comparison AND the literal native
linear+quadratic moment matching on a genuinely invariant radially
retracting open neighborhood. No connected-open-domain or model/flow/
moment-matching witness is an input. General Delzant28.2 remains separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.OrbitMomentMatchingRawAudit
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




open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualKernelConnection
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
variable (A : ActualInvariantOrbitMoserData eta hPres S C P)
  (F : ActualControlledOrbitMoserFlow eta hPres S C P A)
  (mu : M→D→L[ℝ]ℝ)
  (hMu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D→L[ℝ]ℝ) ∞ mu)
  (hHam : ∀ (a : D) (x : M) (v : E),
    (show E [⋀^Fin 2]→L[ℝ]ℝ from eta.form x) ![actualOriginalGenerator (E := E) (ψ := ψ) a x,v]=
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun y : M ↦ mu y a) x v)
  (hMuInvariant : ∀ (g : G) (x : M),mu (ψ.action g x)=mu x)

-- A true nonempty SAME source neighborhood, not an empty S-carrier claim.
example : (actualMomentMatchingDomain eta hPres S C P A F).Nonempty :=
  ⟨tubeProjection P.tube (1,⟨0,P.tube.normal_zero⟩),
    actualMomentMatchingDomain_contains_orbit eta hPres S C P A F ⟨1,rfl⟩⟩
example : IsOpen (actualMomentMatchingDomain eta hPres S C P A F) :=
  actualMomentMatchingDomain_open eta hPres S C P A F
example : actualMomentMatchingDomain eta hPres S C P A F⊆F.V :=
  actualMomentMatchingDomain_subset eta hPres S C P A F
example : zeroOrbit P.tube⊆actualMomentMatchingDomain eta hPres S C P A F :=
  actualMomentMatchingDomain_contains_orbit eta hPres S C P A F
example (g : G) (q : Q) : quotientAction P.tube g q∈actualMomentMatchingDomain eta hPres S C P A F ↔
    q∈actualMomentMatchingDomain eta hPres S C P A F := actualMomentMatchingDomain_invariant eta hPres S C P A F g q
example (q : Q) (hq : q∈actualMomentMatchingDomain eta hPres S C P A F) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
    radialMap P.tube r q∈actualMomentMatchingDomain eta hPres S C P A F :=
  actualMomentMatchingDomain_radial eta hPres S C P A F q hq r hr
example : ContMDiff ((IE).prod IR) IE ∞ (actualMomentRadialPath P) := actualMomentRadialPath_smooth P
example (q : Q) (hq : q∈actualMomentMatchingDomain eta hPres S C P A F) (t : ℝ) :
    actualMomentRadialPath P (q,t)∈actualMomentMatchingDomain eta hPres S C P A F :=
  actualMomentMatchingDomain_path_stays eta hPres S C P A F q hq t
example (q : Q) : actualMomentRadialPath P (q,0)=q := actualMomentRadialPath_zero P q
example (q : Q) : actualMomentRadialPath P (q,1)∈zeroOrbit P.tube := actualMomentRadialPath_endpoint P q
example (q : Q) (hq : q∈zeroOrbit P.tube) (t : ℝ) : actualMomentRadialPath P (q,t)=q :=
  actualMomentRadialPath_relative P q hq t
example : ContMDiff IE 𝓘(ℝ,D→L[ℝ]ℝ) ∞ (canonicalOrbitModelMoment eta S C P (mu p)) :=
  canonicalOrbitModelMoment_smooth eta hPres S C P (mu p)
example (g : G) (q : Q) : canonicalOrbitModelMoment eta S C P (mu p) (quotientAction P.tube g q)=
    canonicalOrbitModelMoment eta S C P (mu p) q := canonicalOrbitModelMoment_invariant eta hPres S C P (mu p) g q
example (q : Q) (hq : q∈zeroOrbit P.tube) : canonicalOrbitModelMoment eta S C P (mu p) q=mu p :=
  canonicalOrbitModelMoment_zero_orbit eta hPres S C P (mu p) q hq
-- Literal POSITIVE original Hamiltonian convention on the FULL model neighborhood.
example (a : D) (q : Q) (v : E) :
    (show E [⋀^Fin 2]→L[ℝ]ℝ from (orbitModelForm eta hPres S C P).form q)
      ![canonicalOrbitGenerator (E := E) eta S C P a q,v]=
      mfderiv IE IR (fun x : Q ↦ canonicalOrbitModelMoment eta S C P (mu p) x a) q v :=
  canonicalOrbitModelMoment_hamiltonian eta hPres S C P (mu p) a q v
example (a : D) (q : Q) (hq : q∈F.V) (v : E) :
    mfderiv IE IR (fun x : Q ↦ mu (actualOrbitComparisonMap eta hPres S C P A F x) a) q v=
      mfderiv IE IR (fun x : Q ↦ canonicalOrbitMomentCore eta S C P x a) q v :=
  actual_original_model_moment_differential eta hPres S C P A F mu hMu hHam a q hq v
-- Matching is proved on constructed radial core W; not asserted on arbitrary F.V.
example (q : Q) (hq : q∈actualMomentMatchingDomain eta hPres S C P A F) :
    mu (actualOrbitComparisonMap eta hPres S C P A F q)=canonicalOrbitModelMoment eta S C P (mu p) q :=
  actual_original_model_moment_matching eta hPres S C P A F mu hMu hHam (fun g ↦ hMuInvariant g p) q hq
example (a : D) (g : G) (ell : nativeKernelAnnihilator (ψ := ψ) (p := p)) (w : S.W)
    (hs : (ell,w)∈annProductOpen S (canonicalMomentNondegenerate eta (p := p)) C P.tube)
    (hq : annProductProjection S (canonicalMomentNondegenerate eta (p := p)) C P.tube (g,⟨(ell,w),hs⟩)∈
      actualMomentMatchingDomain eta hPres S C P A F) :
    mu (actualOrbitComparisonMap eta hPres S C P A F
      (annProductProjection S (canonicalMomentNondegenerate eta (p := p)) C P.tube (g,⟨(ell,w),hs⟩))) a=
    mu p a+ell.val a+(1/2 : ℝ)*originalFormBilinear eta.form p
      (actualKernelIsotropyDerivative P.uniform.factorization (nativeKernelProjection ψ p a) w.val) w.val :=
  actual_original_moment_linear_quadratic_formula eta hPres S C P A F mu hMu hHam (fun g ↦ hMuInvariant g p) a g ell w hs hq
example (q : Q) (hq : q∈actualMomentMatchingDomain eta hPres S C P A F) :
    Form.pullback (E := E) (F := E) (actualOrbitComparisonMap eta hPres S C P A F) eta.form q=
      (orbitModelForm eta hPres S C P).form q :=
  actual_original_orbit_symplectic_comparison eta hPres S C P A F q
    (actualMomentMatchingDomain_subset eta hPres S C P A F hq)
example : Diffeomorph IE IE Q (tubeOpen P.tube) ∞ := actualOrbitComparisonDiffeomorph eta hPres S C P A F
example (q : Q) : (actualOrbitComparisonDiffeomorph eta hPres S C P A F).symm
    (actualOrbitComparisonDiffeomorph eta hPres S C P A F q)=q :=
  (actualOrbitComparisonDiffeomorph eta hPres S C P A F).left_inv q
example : IsOpen (actualMomentMatchingOriginalImage eta hPres S C P A F) :=
  actualMomentMatchingOriginalImage_open eta hPres S C P A F
example (g : G) (x : M) (hx : x∈actualMomentMatchingOriginalImage eta hPres S C P A F) :
    ψ.action g x∈actualMomentMatchingOriginalImage eta hPres S C P A F :=
  actualMomentMatchingOriginalImage_invariant eta hPres S C P A F g x hx
example : range (fun g : G ↦ ψ.action g p)⊆actualMomentMatchingOriginalImage eta hPres S C P A F :=
  actualMomentMatchingOriginalImage_contains_orbit eta hPres S C P A F
example (K : ActualEquivariantOrbitMoserComparison eta hPres S C P) :
    Nonempty (ActualHamiltonianOrbitMomentComparison eta hPres S C P mu) :=
  actual_hamiltonian_orbit_moment_comparison eta hPres S C P mu hMu hHam hMuInvariant K
-- RAW original theorem: no sigma-compactness of M, no supplied normal form,
-- no source connectedness, no path/flow/matching witness in the inputs.
omit S C P A F in
example : ∃ (S0 : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
    (C0 : ActualStabilizerTransverseChart ψ p
      (mfderiv 𝓘(ℝ,D) IE (fun g : G ↦ ψ.action g p) 1).range (S0.W ⊔ S0.T))
    (P0 : ActualRadialOrbitTube ψ p C0),
    Nonempty (ActualHamiltonianOrbitMomentComparison eta hPres S0 C0 P0 mu) :=
  exists_raw_original_hamiltonian_orbit_moment_comparison eta hPres mu hMu hHam hMuInvariant
end CannasHarness.OrbitMomentMatchingRawAudit

#print axioms CannasHarness.Chapter28ActualProductModelHamiltonian.actualProductHamiltonian_formula
#print axioms CannasHarness.Chapter28ActualProductModelHamiltonian.actualProductHamiltonian_smooth
#print axioms CannasHarness.Chapter28ActualProductModelHamiltonian.actualProductHamiltonian_equation
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualRadialCore_open
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualRadialCore_subset
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualRadialCore_contains_orbit
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualRadialCore_invariant
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualRadialCore_radial
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualMomentRadialPath_smooth
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualMomentRadialPath_zero
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualMomentRadialPath_one
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualMomentRadialPath_endpoint
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualMomentRadialPath_stays
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualMomentRadialPath_relative
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.canonicalAnnRepresentative_projection
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.canonicalOrbitMomentCore_projection
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.canonicalOrbitMomentCore_smooth
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.canonicalOrbitMomentCore_invariant
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.canonicalOrbitModelMoment_smooth
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.canonicalOrbitModelMoment_formula
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.canonicalOrbitModelMoment_invariant
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.canonicalOrbitModelMoment_zero_orbit
#print axioms CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian.canonicalAnnProjection_smooth
#print axioms CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian.canonicalAnnInclusion_smooth
#print axioms CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian.canonicalAnnInclusion_jet
#print axioms CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian.canonicalAnnProjection_generator
#print axioms CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian.canonicalOrbitMomentCore_projection_jet
#print axioms CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian.canonicalOrbitMomentCore_hamiltonian
#print axioms CannasHarness.Chapter28MomentMatchingOriginalNeighborhood.actualMomentMatchingOriginalImage_open
#print axioms CannasHarness.Chapter28MomentMatchingOriginalNeighborhood.actualMomentMatchingOriginalImage_invariant
#print axioms CannasHarness.Chapter28MomentMatchingOriginalNeighborhood.actualMomentMatchingOriginalImage_contains_orbit
#print axioms CannasHarness.Chapter28NativeGlobalTangentCurve.exists_native_global_tangent_curve
#print axioms CannasHarness.Chapter28NativeGroupCurveIsotopy.nativeProductCurveIsotopy_velocity
#print axioms CannasHarness.Chapter28NativeGroupCurveIsotopy.nativeProductCurveIsotopy_coframe
#print axioms CannasHarness.Chapter28NativeInvariantPotentialHamiltonian.nativeScalarZeroForm_inChart
#print axioms CannasHarness.Chapter28NativeInvariantPotentialHamiltonian.nativeScalarZeroForm_exterior
#print axioms CannasHarness.Chapter28NativeInvariantPotentialHamiltonian.native_invariant_oneForm_lie_zero
#print axioms CannasHarness.Chapter28NativeInvariantPotentialHamiltonian.native_invariant_potential_hamiltonian
#print axioms CannasHarness.Chapter28NativeRadialMomentConstancy.native_radial_scalar_constant
#print axioms CannasHarness.Chapter28NativeRadialMomentConstancy.native_radial_scalar_zero
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.canonicalOrbitModelMoment_hamiltonian
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.actualMomentMatchingDomain_open
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.actualMomentMatchingDomain_subset
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.actualMomentMatchingDomain_contains_orbit
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.actualMomentMatchingDomain_invariant
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.actualMomentMatchingDomain_radial
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.actualMomentMatchingDomain_path_stays
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.actualMomentDifference_zero_orbit_value
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.actual_original_model_moment_matching
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.actual_original_moment_linear_quadratic_formula
#print axioms CannasHarness.Chapter28OriginalComparisonMomentDifferential.actualOrbitComparisonMap_smooth
#print axioms CannasHarness.Chapter28OriginalComparisonMomentDifferential.actualOrbitComparison_generator
#print axioms CannasHarness.Chapter28OriginalComparisonMomentDifferential.actual_original_model_moment_differential
#print axioms CannasHarness.Chapter28OriginalComparisonMomentDifferential.actualMomentDifferenceComponent_smooth
#print axioms CannasHarness.Chapter28OriginalComparisonMomentDifferential.actualMomentDifferenceComponent_derivative_zero
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.actual_hamiltonian_orbit_moment_comparison
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.exists_raw_original_hamiltonian_orbit_moment_comparison
#print axioms CannasHarness.Chapter28ActualProductModelHamiltonian.actualProductGenerator
#print axioms CannasHarness.Chapter28ActualProductModelHamiltonian.actualProductHamiltonian
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualRadialCore
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.actualMomentRadialPath
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.canonicalMomentNondegenerate
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.canonicalAnnRepresentative
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.canonicalOrbitMomentCore
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.canonicalOrbitModelMoment
#print axioms CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian.canonicalOrbitGenerator
#print axioms CannasHarness.Chapter28MomentMatchingOriginalNeighborhood.actualMomentMatchingOriginalImage
#print axioms CannasHarness.Chapter28NativeGroupCurveIsotopy.nativeProductCurveIsotopy
#print axioms CannasHarness.Chapter28NativeInvariantPotentialHamiltonian.nativeScalarZeroForm
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.actualMomentMatchingDomain
#print axioms CannasHarness.Chapter28OriginalComparisonMomentDifferential.actualOriginalGenerator
#print axioms CannasHarness.Chapter28OriginalComparisonMomentDifferential.actualMomentDifferenceComponent
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.mk
#print axioms CannasHarness.Chapter28ActualProductModelHamiltonian.productCharts
#print axioms CannasHarness.Chapter28ActualProductModelHamiltonian.productManifold
#print axioms CannasHarness.Chapter28ActualRadialMomentNeighborhood.quotientCharts
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.actualQuotientCharts
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.actualQuotientManifold
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.annCharts
#print axioms CannasHarness.Chapter28CanonicalOrbitModelMoment.oldSourceCharts
#print axioms CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian.actualQuotientCharts
#print axioms CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian.actualQuotientManifold
#print axioms CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian.annCharts
#print axioms CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian.ambientCharts
#print axioms CannasHarness.Chapter28CanonicalOrbitMomentHamiltonian.oldSourceCharts
#print axioms CannasHarness.Chapter28MomentMatchingOriginalNeighborhood.actualQuotientCharts
#print axioms CannasHarness.Chapter28MomentMatchingOriginalNeighborhood.actualQuotientManifold
#print axioms CannasHarness.Chapter28NativeGroupCurveIsotopy.productCharts
#print axioms CannasHarness.Chapter28NativeGroupCurveIsotopy.productManifold
#print axioms CannasHarness.Chapter28NativeRadialMomentConstancy.quotientCharts
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.actualQuotientCharts
#print axioms CannasHarness.Chapter28NormalizedOrbitMomentMatching.actualQuotientManifold
#print axioms CannasHarness.Chapter28OriginalComparisonMomentDifferential.actualQuotientCharts
#print axioms CannasHarness.Chapter28OriginalComparisonMomentDifferential.actualQuotientManifold
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.actualQuotientCharts
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.actualQuotientManifold
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.comparison
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.source_open
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.source_invariant
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.source_contains_zero
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.source_radial
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.path_native_smooth
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.path_stays
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.path_start
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.path_end_zero
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.path_relative
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.model_smooth
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.model_invariant
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.model_zero
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.model_hamiltonian
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.moment_matching
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.original_eta_pullback
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.original_image_open
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.original_image_invariant
#print axioms CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison.ActualHamiltonianOrbitMomentComparison.contains_original_orbit
