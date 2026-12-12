import CannasHarness.Chapter28OrbitRelativeSymplecticComparison
/-! The actual complete auxiliary flow is constructed from the genuine
compact extension. A single invariant OPEN initial domain controls the
ORIGINAL Moser equation for the whole buffered clock. Auxiliary global
cutoff invariance is not assumed; actual flow equivariance follows in
a separate theorem by native uniqueness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawEquivariantOrbitMoserComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16BanyagaPencil
open CannasHarness.Smooth.Ch07NativePencilOpen
open CannasHarness.Smooth.Ch07RelativeInverseContraction
open CannasHarness.Smooth.Ch07RelativeMoserFieldSmooth
open CannasHarness.Smooth.Ch07ActualCompactCutoff
open CannasHarness.Smooth.Ch07NativeFieldCutoffExtension
open CannasHarness.Smooth.Ch07ActualCompactMoserField
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28OrbitMoserInvariantPencil
open CannasHarness.Chapter28OrbitEquivariantMoserField
open CannasHarness.Chapter28RawInvariantOrbitMoserData
open CannasHarness.Chapter28ActualTubeCompactControls
open CannasHarness.Chapter28NativeMoserTransportCarrier
open CannasHarness.Smooth.Ch07NoncompactTimeIntegration
open CannasHarness.Chapter28OrbitCompactMoserExtension
open CannasHarness.Chapter28NativeBufferedODEUniqueness
open CannasHarness.Chapter28InvariantFlowInitialDomain
open CannasHarness.Chapter28RadialActionNativeDerivatives
open CannasHarness.Chapter28ControlledOrbitMoserFlow
open CannasHarness.Chapter28ActualOrbitFlowEquivariance
open CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
open CannasHarness.Chapter28BasicDescentRegularity
open CannasHarness.Chapter28OrbitRelativeSymplecticComparison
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


local instance quotientSigmaCompact : SigmaCompactSpace Q := actualTube_sigmaCompact P.tube
local instance quotientHausdorff : T2Space Q := actualTube_t2 P.tube
local instance chartedProd : ChartedSpace (ℝ×E) (ℝ×Q) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ×Q)
  infer_instance
local instance productManifold : IsManifold 𝓘(ℝ,ℝ×E) ∞ (ℝ×Q) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ Q





/-- Actual compact-orbit-relative equivariant Moser comparison. The
common initial domain, actual globally integrated auxiliary isotopy,
its unit-time equivariance and ORIGINAL full-tensor endpoint equation
are all outputs. No equivariant cutoff or normal-form witness is input. -/
structure ActualEquivariantOrbitMoserComparison where
  data : ActualInvariantOrbitMoserData eta hPres S C P
  flow : ActualControlledOrbitMoserFlow eta hPres S C P data
  equivariant : ∀ (a : G) (q : Q),q∈flow.V → ∀ t∈timeInterval,
    flow.phi.atTime t (quotientAction P.tube a q)=quotientAction P.tube a (flow.phi.atTime t q)
  tensor_transport : ∀ t∈timeInterval,∀ q∈flow.V,
    Form.pullback (E := E) (F := E) (flow.phi.atTime t)
      (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) q =
        (orbitModelForm eta hPres S C P).form q
  endpoint_direction : ∀ q∈flow.V,
    Form.pullback (E := E) (F := E) (flow.phi.atTime 1) (orbitOriginalForm eta S C P).form q =
      (orbitModelForm eta hPres S C P).form q
  original_eta_pullback : ∀ q∈flow.V,
    Form.pullback (E := E) (F := E) (actualOrbitComparisonMap eta hPres S C P data flow) eta.form q =
      (orbitModelForm eta hPres S C P).form q
  original_equivariant : ∀ (a : G) (q : Q),q∈flow.V →
    actualOrbitComparisonMap eta hPres S C P data flow (quotientAction P.tube a q)=
      ψ.action a (actualOrbitComparisonMap eta hPres S C P data flow q)
  original_zero_fixed : ∀ q∈zeroOrbit P.tube,
    actualOrbitComparisonMap eta hPres S C P data flow q=originalTubeMap P.tube q
  original_image_open : IsOpen (actualOrbitComparisonMap eta hPres S C P data flow '' flow.V)
  original_image_invariant : ∀ (a : G) (x : M),
    x∈actualOrbitComparisonMap eta hPres S C P data flow '' flow.V →
      ψ.action a x∈actualOrbitComparisonMap eta hPres S C P data flow '' flow.V
  contains_original_orbit : range (fun g : G ↦ ψ.action g p)⊆
    actualOrbitComparisonMap eta hPres S C P data flow '' flow.V

/-- Construct the actual full unit-time equivariant relative Moser
comparison from already constructed canonical orbit data, without
supplying a flow, cutoff or nonlinear symplectic comparison. -/
theorem exists_actual_equivariant_orbit_moser_comparison :
    Nonempty (ActualEquivariantOrbitMoserComparison eta hPres S C P) := by
  obtain ⟨A⟩ := exists_actual_invariant_orbit_moser_data eta hPres S C P
  obtain ⟨F⟩ := exists_actual_controlled_orbit_moser_flow eta hPres S C P A
  exact ⟨{
    data := A,flow := F
    equivariant := fun a q hq t ht ↦ actual_orbit_flow_equivariant_closed_unit eta hPres S C P A F a q hq t ht
    tensor_transport := fun t ht q hq ↦ actual_orbit_pencil_transport eta hPres S C P A F t ht q hq
    endpoint_direction := actual_orbit_endpoint_pullback eta hPres S C P A F
    original_eta_pullback := actual_original_orbit_symplectic_comparison eta hPres S C P A F
    original_equivariant := actual_original_orbit_comparison_equivariant eta hPres S C P A F
    original_zero_fixed := actual_original_orbit_comparison_zero eta hPres S C P A F
    original_image_open := actual_original_orbit_comparison_open_image eta hPres S C P A F
    original_image_invariant := actual_original_orbit_comparison_image_invariant eta hPres S C P A F
    contains_original_orbit := actual_original_orbit_comparison_contains_original_orbit eta hPres S C P A F }⟩

omit S C P in
/-- RAW ORIGINAL surface/manifold and actual compact abelian action
construct a genuine equivariant symplectic orbit-neighborhood comparison.
No slice, canonical form, full-zero match, primitive, compact cutoff,
common time, flow, inverse map or symplectic normal-form witness is
supplied. Moment-map matching is NOT claimed: the Hamiltonian input
here is the explicit ORIGINAL POINT condition, and no global Delzant
classification/gluing follows from this local theorem. -/
theorem exists_raw_original_equivariant_orbit_moser_comparison
    (Hmu : D → M → ℝ)
    (hdmu : ∀ a, MDifferentiableAt IE IR (Hmu a) p)
    (hinv : ∀ a (g : G), Hmu a (ψ.action g p) = Hmu a p)
    (hHam : ∀ (a : D) (v : E), eta.form p
      ![mfderiv 𝓘(ℝ,D) IE (fun g : G ↦ ψ.action g p) 1 a,v] = mfderiv IE IR (Hmu a) p v) :
    ∃ (S0 : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart ψ p
        (mfderiv 𝓘(ℝ,D) IE (fun g : G ↦ ψ.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube ψ p C0),
      Nonempty (ActualEquivariantOrbitMoserComparison eta hPres S0 C0 P0) := by
  obtain ⟨S0,C0,P0,_⟩ := exists_raw_original_invariant_orbit_moser_data eta hPres Hmu hdmu hinv hHam
  exact ⟨S0,C0,P0,exists_actual_equivariant_orbit_moser_comparison eta hPres S0 C0 P0⟩

end CannasHarness.Chapter28RawEquivariantOrbitMoserComparison
