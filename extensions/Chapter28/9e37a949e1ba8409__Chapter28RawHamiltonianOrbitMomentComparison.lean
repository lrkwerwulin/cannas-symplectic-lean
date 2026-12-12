import CannasHarness.Chapter28MomentMatchingOriginalNeighborhood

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
namespace CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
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





variable (mu : M→D→L[ℝ]ℝ)

/-- Every comparison/model datum remains genuinely constructed; in
particular actual strong paths and all moment equations are outputs,
not a hypothesis saying the desired normal form already exists. -/
structure ActualHamiltonianOrbitMomentComparison where
  comparison : ActualEquivariantOrbitMoserComparison eta hPres S C P
  source_open : IsOpen (actualMomentMatchingDomain eta hPres S C P comparison.data comparison.flow)
  source_invariant : ∀ (g : G) (q : Q),
    quotientAction P.tube g q∈actualMomentMatchingDomain eta hPres S C P comparison.data comparison.flow ↔
      q∈actualMomentMatchingDomain eta hPres S C P comparison.data comparison.flow
  source_contains_zero : zeroOrbit P.tube⊆actualMomentMatchingDomain eta hPres S C P comparison.data comparison.flow
  source_radial : ∀ q∈actualMomentMatchingDomain eta hPres S C P comparison.data comparison.flow,
    ∀ r∈Icc (0 : ℝ) 1,radialMap P.tube r q∈actualMomentMatchingDomain eta hPres S C P comparison.data comparison.flow
  path_native_smooth : ContMDiff ((IE).prod IR) IE ∞ (actualMomentRadialPath P)
  path_stays : ∀ q∈actualMomentMatchingDomain eta hPres S C P comparison.data comparison.flow,
    ∀ t : ℝ,actualMomentRadialPath P (q,t)∈actualMomentMatchingDomain eta hPres S C P comparison.data comparison.flow
  path_start : ∀ q : Q,actualMomentRadialPath P (q,0)=q
  path_end_zero : ∀ q : Q,actualMomentRadialPath P (q,1)∈zeroOrbit P.tube
  path_relative : ∀ q∈zeroOrbit P.tube,∀ t : ℝ,actualMomentRadialPath P (q,t)=q
  model_smooth : ContMDiff IE 𝓘(ℝ,D→L[ℝ]ℝ) ∞ (canonicalOrbitModelMoment eta S C P (mu p))
  model_invariant : ∀ (g : G) (q : Q),canonicalOrbitModelMoment eta S C P (mu p) (quotientAction P.tube g q)=
    canonicalOrbitModelMoment eta S C P (mu p) q
  model_zero : ∀ q∈zeroOrbit P.tube,canonicalOrbitModelMoment eta S C P (mu p) q=mu p
  model_hamiltonian : ∀ (a : D) (q : Q) (v : E),
    (show E [⋀^Fin 2]→L[ℝ]ℝ from (orbitModelForm eta hPres S C P).form q)
      ![canonicalOrbitGenerator (E := E) eta S C P a q,v]=
        mfderiv IE IR (fun x : Q ↦ canonicalOrbitModelMoment eta S C P (mu p) x a) q v
  moment_matching : ∀ q∈actualMomentMatchingDomain eta hPres S C P comparison.data comparison.flow,
    mu (actualOrbitComparisonMap eta hPres S C P comparison.data comparison.flow q)=canonicalOrbitModelMoment eta S C P (mu p) q
  original_eta_pullback : ∀ q∈actualMomentMatchingDomain eta hPres S C P comparison.data comparison.flow,
    Form.pullback (E := E) (F := E) (actualOrbitComparisonMap eta hPres S C P comparison.data comparison.flow) eta.form q=
      (orbitModelForm eta hPres S C P).form q
  original_image_open : IsOpen (actualMomentMatchingOriginalImage eta hPres S C P comparison.data comparison.flow)
  original_image_invariant : ∀ (g : G) (x : M),x∈actualMomentMatchingOriginalImage eta hPres S C P comparison.data comparison.flow →
    ψ.action g x∈actualMomentMatchingOriginalImage eta hPres S C P comparison.data comparison.flow
  contains_original_orbit : range (fun g : G ↦ ψ.action g p)⊆actualMomentMatchingOriginalImage eta hPres S C P comparison.data comparison.flow

variable (hMu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D→L[ℝ]ℝ) ∞ mu)
  (hHam : ∀ (a : D) (x : M) (v : E),
    (show E [⋀^Fin 2]→L[ℝ]ℝ from eta.form x) ![actualOriginalGenerator (E := E) (ψ := ψ) a x,v]=
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun y : M ↦ mu y a) x v)
  (hMuInvariant : ∀ (g : G) (x : M),mu (ψ.action g x)=mu x)

include hMu hHam hMuInvariant in
/-- Combine the achieved comparison with an ACTUAL original global
moment map. New orbit constants are removed by true radial paths,
not by assuming connectedness or inserting matching into the input. -/
theorem actual_hamiltonian_orbit_moment_comparison
    (K : ActualEquivariantOrbitMoserComparison eta hPres S C P) :
    Nonempty (ActualHamiltonianOrbitMomentComparison eta hPres S C P mu) := by
  let A := K.data
  let F := K.flow
  exact ⟨{
    comparison := K
    source_open := actualMomentMatchingDomain_open eta hPres S C P A F
    source_invariant := actualMomentMatchingDomain_invariant eta hPres S C P A F
    source_contains_zero := actualMomentMatchingDomain_contains_orbit eta hPres S C P A F
    source_radial := actualMomentMatchingDomain_radial eta hPres S C P A F
    path_native_smooth := actualMomentRadialPath_smooth P
    path_stays := actualMomentMatchingDomain_path_stays eta hPres S C P A F
    path_start := actualMomentRadialPath_zero P
    path_end_zero := actualMomentRadialPath_endpoint P
    path_relative := actualMomentRadialPath_relative P
    model_smooth := canonicalOrbitModelMoment_smooth eta hPres S C P (mu p)
    model_invariant := canonicalOrbitModelMoment_invariant eta hPres S C P (mu p)
    model_zero := canonicalOrbitModelMoment_zero_orbit eta hPres S C P (mu p)
    model_hamiltonian := canonicalOrbitModelMoment_hamiltonian eta hPres S C P (mu p)
    moment_matching := actual_original_model_moment_matching eta hPres S C P A F mu hMu hHam (fun g ↦ hMuInvariant g p)
    original_eta_pullback := fun q hq ↦ actual_original_orbit_symplectic_comparison eta hPres S C P A F q
      (actualMomentMatchingDomain_subset eta hPres S C P A F hq)
    original_image_open := actualMomentMatchingOriginalImage_open eta hPres S C P A F
    original_image_invariant := actualMomentMatchingOriginalImage_invariant eta hPres S C P A F
    contains_original_orbit := actualMomentMatchingOriginalImage_contains_orbit eta hPres S C P A F }⟩

omit S C P in
include hMu hHam hMuInvariant in
/-- RAW ORIGINAL compact abelian Hamiltonian manifold data CONSTRUCT
actual canonical split/chart/associated tube, native closed nondegenerate
model, actual equivariant symplectic comparison with smooth inverse,
full linear+quadratic model Hamiltonian equation, and normalized original
moment matching on a genuinely invariant OPEN neighborhood radially
retracting onto the entire original zero orbit. NO model, slice, primitive,
flow, comparison, path, connected domain or matching witness is input.
This is a local theorem; it does NOT assert global Delzant28.2. -/
theorem exists_raw_original_hamiltonian_orbit_moment_comparison :
    ∃ (S0 : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart ψ p
        (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube ψ p C0),
      Nonempty (ActualHamiltonianOrbitMomentComparison eta hPres S0 C0 P0 mu) := by
  let Hmu : D→M→ℝ := fun a x ↦ mu x a
  have hdmu (a : D) : MDifferentiableAt IE IR (Hmu a) p :=
    (((ContinuousLinearMap.apply ℝ ℝ a).contDiff.contMDiff.comp hMu).mdifferentiableAt (x := p) (by simp))
  have hinv (a : D) (g : G) : Hmu a (ψ.action g p)=Hmu a p :=
    congrArg (fun ell : D→L[ℝ]ℝ ↦ ell a) (hMuInvariant g p)
  have hHamPoint (a : D) (v : E) : eta.form p
      ![mfderiv 𝓘(ℝ,D) IE (fun g : G ↦ ψ.action g p) 1 a,v]=mfderiv IE IR (Hmu a) p v := hHam a p v
  obtain ⟨S0,C0,P0,⟨K⟩⟩ := exists_raw_original_equivariant_orbit_moser_comparison eta hPres Hmu hdmu hinv hHamPoint
  exact ⟨S0,C0,P0,actual_hamiltonian_orbit_moment_comparison eta hPres S0 C0 P0 mu hMu hHam hMuInvariant K⟩

end CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
