import CannasHarness.Chapter28RawEquivariantOrbitMoserComparison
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
namespace CannasHarness.EquivariantOrbitMoserRawAudit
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





open CannasHarness.Chapter28RawEquivariantOrbitMoserComparison

variable (A : ActualInvariantOrbitMoserData eta hPres S C P)
  (F : ActualControlledOrbitMoserFlow eta hPres S C P A)
example : SigmaCompactSpace Q := actualTube_sigmaCompact P.tube
example : T2Space Q := actualTube_t2 P.tube
example : F.V.Nonempty :=
  ⟨tubeProjection P.tube (1,⟨0,P.tube.normal_zero⟩),F.zero_in_V ⟨1,rfl⟩⟩
example (a : G) (q : Q) : quotientAction P.tube a q∈F.V ↔ q∈F.V := F.invariant_V a q
example (q : Q) (hq : q∈zeroOrbit P.tube) (t : ℝ) : F.phi.atTime t q=q := F.fixed_zero_orbit q hq t
example (a : G) (q : Q) (hq : q∈F.V) (t : ℝ) (ht : t∈timeInterval) :
    F.phi.atTime t (quotientAction P.tube a q)=quotientAction P.tube a (F.phi.atTime t q) :=
  actual_orbit_flow_equivariant_closed_unit eta hPres S C P A F a q hq t ht
example (a : G) (q : Q) (hq : q∈F.V) :
    F.phi.atTime 0 (quotientAction P.tube a q)=quotientAction P.tube a (F.phi.atTime 0 q) :=
  actual_orbit_flow_equivariant_closed_unit eta hPres S C P A F a q hq 0 ⟨le_rfl,zero_le_one⟩
example (a : G) (q : Q) (hq : q∈F.V) :
    F.phi.atTime 1 (quotientAction P.tube a q)=quotientAction P.tube a (F.phi.atTime 1 q) :=
  actual_orbit_flow_equivariant_closed_unit eta hPres S C P A F a q hq 1 ⟨zero_le_one,le_rfl⟩
example (t : ℝ) (ht : t∈timeInterval) (q : Q) (hq : q∈F.V) :
    Form.pullback (E := E) (F := E) (F.phi.atTime t)
      (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) q =
        (orbitModelForm eta hPres S C P).form q := actual_orbit_pencil_transport eta hPres S C P A F t ht q hq
example (q : Q) (hq : q∈F.V) : Form.pullback (E := E) (F := E) (F.phi.atTime 1)
    (orbitOriginalForm eta S C P).form q=(orbitModelForm eta hPres S C P).form q :=
  actual_orbit_endpoint_pullback eta hPres S C P A F q hq
example (q : Q) (hq : q∈F.V) : Form.pullback (E := E) (F := E)
    (actualOrbitComparisonMap eta hPres S C P A F) eta.form q=(orbitModelForm eta hPres S C P).form q :=
  actual_original_orbit_symplectic_comparison eta hPres S C P A F q hq
example (q : Q) (hq : q∈F.V) (u v : E) :
    (Form.pullback (E := E) (F := E) (actualOrbitComparisonMap eta hPres S C P A F) eta.form q) ![u,v]=
      ((orbitModelForm eta hPres S C P).form q) ![u,v] :=
  congrArg (fun B : E [⋀^Fin 2]→L[ℝ]ℝ ↦ B ![u,v])
    (actual_original_orbit_symplectic_comparison eta hPres S C P A F q hq)
example : Diffeomorph IE IE Q (tubeOpen P.tube) ∞ := actualOrbitComparisonDiffeomorph eta hPres S C P A F
example (q : Q) :
    (actualOrbitComparisonDiffeomorph eta hPres S C P A F).symm
      (actualOrbitComparisonDiffeomorph eta hPres S C P A F q)=q :=
  (actualOrbitComparisonDiffeomorph eta hPres S C P A F).left_inv q
example : IsOpen (actualOrbitComparisonMap eta hPres S C P A F '' F.V) :=
  actual_original_orbit_comparison_open_image eta hPres S C P A F
example (a : G) (x : M) (hx : x∈actualOrbitComparisonMap eta hPres S C P A F '' F.V) :
    ψ.action a x∈actualOrbitComparisonMap eta hPres S C P A F '' F.V :=
  actual_original_orbit_comparison_image_invariant eta hPres S C P A F a x hx
example : range (fun g : G ↦ ψ.action g p)⊆actualOrbitComparisonMap eta hPres S C P A F '' F.V :=
  actual_original_orbit_comparison_contains_original_orbit eta hPres S C P A F
example (g : G) : actualOrbitComparisonMap eta hPres S C P A F
    (tubeProjection P.tube (g,⟨0,P.tube.normal_zero⟩))=ψ.action g p :=
  actual_original_orbit_comparison_zero_representative eta hPres S C P A F g
example : Nonempty (ActualEquivariantOrbitMoserComparison eta hPres S C P) :=
  exists_actual_equivariant_orbit_moser_comparison eta hPres S C P
omit S C P A F in
example (Hmu : D → M → ℝ) (hdmu : ∀ a, MDifferentiableAt IE IR (Hmu a) p)
    (hinv : ∀ a (g : G), Hmu a (ψ.action g p) = Hmu a p)
    (hHam : ∀ (a : D) (v : E), eta.form p ![mfderiv 𝓘(ℝ,D) IE (fun g : G ↦ ψ.action g p) 1 a,v] = mfderiv IE IR (Hmu a) p v) :
    ∃ (S0 : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart ψ p (mfderiv 𝓘(ℝ,D) IE (fun g : G ↦ ψ.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube ψ p C0),Nonempty (ActualEquivariantOrbitMoserComparison eta hPres S0 C0 P0) :=
  exists_raw_original_equivariant_orbit_moser_comparison eta hPres Hmu hdmu hinv hHam
end CannasHarness.EquivariantOrbitMoserRawAudit

#print axioms CannasHarness.Chapter28ActualOrbitFlowEquivariance.actual_orbit_flow_equivariant
#print axioms CannasHarness.Chapter28ActualOrbitFlowEquivariance.actual_orbit_flow_equivariant_closed_unit
#print axioms CannasHarness.Chapter28ActualTubeCompactControls.compactParameterCore_open
#print axioms CannasHarness.Chapter28ActualTubeCompactControls.actualTube_sigmaCompact
#print axioms CannasHarness.Chapter28ActualTubeCompactControls.actualTube_t2
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.exists_actual_controlled_orbit_moser_flow
#print axioms CannasHarness.Chapter28InvariantFlowInitialDomain.exists_invariant_common_initial_domain
#print axioms CannasHarness.Chapter28NativeBufferedODEUniqueness.native_buffered_lift_curve
#print axioms CannasHarness.Chapter28NativeBufferedODEUniqueness.native_buffered_trajectory_unique
#print axioms CannasHarness.Chapter28NativeMoserTransportCarrier.native_pencil_transport
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.exists_actual_orbit_compact_extension
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actual_orbit_pencil_transport
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actual_orbit_endpoint_pullback
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actualOrbitComparisonDiffeomorph_val
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actual_original_orbit_symplectic_comparison
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actual_original_orbit_comparison_equivariant
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actual_original_orbit_comparison_zero
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actual_original_orbit_comparison_zero_representative
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actual_original_orbit_comparison_open_image
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actual_original_orbit_comparison_image_invariant
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actual_original_orbit_comparison_contains_original_orbit
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.exists_actual_equivariant_orbit_moser_comparison
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.exists_raw_original_equivariant_orbit_moser_comparison
#print axioms CannasHarness.Chapter28ActualTubeCompactControls.compactParameterCore
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.mk
#print axioms CannasHarness.Chapter28NativeBufferedODEUniqueness.bufferedOpenClock
#print axioms CannasHarness.Chapter28NativeMoserTransportCarrier.emptyNativeSubmanifold
#print axioms CannasHarness.Chapter28NativeMoserTransportCarrier.nativeTransportCarrier
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.bufferedClock
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.ActualOrbitCompactExtension.mk
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actualOrbitComparisonMap
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actualOrbitComparisonDiffeomorph
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.ActualEquivariantOrbitMoserComparison.mk
#print axioms CannasHarness.Chapter28ActualOrbitFlowEquivariance.actualQuotientCharts
#print axioms CannasHarness.Chapter28ActualOrbitFlowEquivariance.actualQuotientManifold
#print axioms CannasHarness.Chapter28ActualOrbitFlowEquivariance.quotientSigmaCompact
#print axioms CannasHarness.Chapter28ActualOrbitFlowEquivariance.quotientHausdorff
#print axioms CannasHarness.Chapter28ActualOrbitFlowEquivariance.chartedProd
#print axioms CannasHarness.Chapter28ActualOrbitFlowEquivariance.productManifold
#print axioms CannasHarness.Chapter28ActualTubeCompactControls.quotientCharts
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.actualQuotientCharts
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.actualQuotientManifold
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.quotientSigmaCompact
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.quotientHausdorff
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.chartedProd
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.productManifold
#print axioms CannasHarness.Chapter28InvariantFlowInitialDomain.quotientCharts
#print axioms CannasHarness.Chapter28InvariantFlowInitialDomain.quotientManifold
#print axioms CannasHarness.Chapter28NativeBufferedODEUniqueness.chartedProd
#print axioms CannasHarness.Chapter28NativeBufferedODEUniqueness.productManifold
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.actualQuotientCharts
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.actualQuotientManifold
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.quotientSigmaCompact
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.quotientHausdorff
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.chartedProd
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.productManifold
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actualQuotientCharts
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.actualQuotientManifold
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.quotientSigmaCompact
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.quotientHausdorff
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.chartedProd
#print axioms CannasHarness.Chapter28OrbitRelativeSymplecticComparison.productManifold
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.actualQuotientCharts
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.actualQuotientManifold
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.quotientSigmaCompact
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.quotientHausdorff
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.chartedProd
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.productManifold
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.extension
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.phi
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.cutoff_equation
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.fixed_zero_orbit
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.V
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.open_V
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.zero_in_V
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.invariant_V
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.V_in_U
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.all_transformed_stays
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.original_nondegenerate
#print axioms CannasHarness.Chapter28ControlledOrbitMoserFlow.ActualControlledOrbitMoserFlow.original_equation
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.ActualOrbitCompactExtension.carrier
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.ActualOrbitCompactExtension.original_domain
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.ActualOrbitCompactExtension.actual_primitive
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.ActualOrbitCompactExtension.buffered_agreement
#print axioms CannasHarness.Chapter28OrbitCompactMoserExtension.ActualOrbitCompactExtension.fixed_zero_orbit
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.ActualEquivariantOrbitMoserComparison.data
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.ActualEquivariantOrbitMoserComparison.flow
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.ActualEquivariantOrbitMoserComparison.equivariant
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.ActualEquivariantOrbitMoserComparison.tensor_transport
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.ActualEquivariantOrbitMoserComparison.endpoint_direction
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.ActualEquivariantOrbitMoserComparison.original_eta_pullback
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.ActualEquivariantOrbitMoserComparison.original_equivariant
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.ActualEquivariantOrbitMoserComparison.original_zero_fixed
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.ActualEquivariantOrbitMoserComparison.original_image_open
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.ActualEquivariantOrbitMoserComparison.original_image_invariant
#print axioms CannasHarness.Chapter28RawEquivariantOrbitMoserComparison.ActualEquivariantOrbitMoserComparison.contains_original_orbit
