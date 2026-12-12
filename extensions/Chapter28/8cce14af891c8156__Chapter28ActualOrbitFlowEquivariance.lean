import CannasHarness.Chapter28ControlledOrbitMoserFlow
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
namespace CannasHarness.Chapter28ActualOrbitFlowEquivariance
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



/-- Two ACTUAL native integral curves coincide by uniqueness on the
buffered OPEN clock. The auxiliary compact cutoff need not be invariant:
ALL transformed trajectories lie where it equals the true invariant
Moser field. This is actual flow equivariance on ONE invariant initial
domain, not an equivariant-flow witness among the assumptions. -/
theorem actual_orbit_flow_equivariant
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A)
    (a : G) (q : Q) (hq : q∈F.V) (t : ℝ) (ht : t∈bufferedOpenClock) :
    F.phi.atTime t (quotientAction P.tube a q)=quotientAction P.tube a (F.phi.atTime t q) := by
  let W := F.extension.carrier.field
  let gamma : ℝ→Q := fun s ↦ F.phi.atTime s (quotientAction P.tube a q)
  let delta : ℝ→Q := fun s ↦ quotientAction P.tube a (F.phi.atTime s q)
  have hCurve : ContMDiff IR IE ∞ (fun s : ℝ ↦ F.phi.atTime s q) :=
    F.phi.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hGamma : ContMDiff IR IE ∞ gamma :=
    F.phi.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hAction : ContMDiff IE IE ∞ (quotientAction P.tube a) :=
    (nativeQuotientActionDiffeomorph P.tube a).contMDiff_toFun
  have hDelta : ContMDiff IR IE ∞ delta := hAction.comp hCurve
  have hGammaEq (s : ℝ) (hs : s∈bufferedOpenClock) :
      mfderiv IR IE gamma s (1 : ℝ)=W s (gamma s) :=
    F.cutoff_equation s ⟨by linarith [hs.1],by linarith [hs.2]⟩ _
  have hDeltaEq (s : ℝ) (hs : s∈bufferedOpenClock) :
      mfderiv IR IE delta s (1 : ℝ)=W s (delta s) := by
    let y := F.phi.atTime s q
    have hclock : s∈bufferedClock := ⟨hs.1.le,hs.2.le⟩
    have hB := F.all_transformed_stays q hq s hclock a
    have hND := F.original_nondegenerate q hq s hclock
    have hNDA := F.extension.carrier.original_nondegenerate (s,quotientAction P.tube a y) hB
    have hCov := orbitMoserField_equivariant eta hPres S C P a s y hND hNDA
    have hAgree := F.extension.carrier.agreement (s,quotientAction P.tube a y) hB
    have hActual : W s (quotientAction P.tube a y)=orbitMoserField eta hPres S C P s (quotientAction P.tube a y) :=
      hAgree.trans (congrArg (fun beta : Form E Q 1 ↦ moserField (orbitModelForm eta hPres S C P)
        (orbitOriginalForm eta S C P) beta s (quotientAction P.tube a y)) F.extension.actual_primitive)
    have hD := mfderiv_comp s (hAction.mdifferentiableAt (x := y) (by simp))
      (hCurve.mdifferentiableAt (x := s) (by simp))
    have hVal := congrArg (fun L : ℝ→L[ℝ]E ↦ L (1 : ℝ)) hD
    change mfderiv IR IE delta s (1 : ℝ)=
      nativeActionDifferential P.tube a y (mfderiv IR IE (fun r : ℝ ↦ F.phi.atTime r q) s (1 : ℝ)) at hVal
    exact hVal.trans ((congrArg (nativeActionDifferential P.tube a y)
      (F.original_equation q hq s hs)).trans (hCov.trans hActual.symm))
  have hStart : gamma 0=delta 0 := by
    change F.phi.atTime 0 (quotientAction P.tube a q)=quotientAction P.tube a (F.phi.atTime 0 q)
    rw [F.phi.starts,F.phi.starts]
  exact native_buffered_trajectory_unique W F.extension.carrier.native_zero_suspension_smooth
    gamma delta hGamma hDelta hGammaEq hDeltaEq hStart ht

/-- In particular the actual full G-equivariance includes BOTH original
unit endpoints, not merely interior times or a germ at zero. -/
theorem actual_orbit_flow_equivariant_closed_unit
    (A : ActualInvariantOrbitMoserData eta hPres S C P)
    (F : ActualControlledOrbitMoserFlow eta hPres S C P A)
    (a : G) (q : Q) (hq : q∈F.V) (t : ℝ) (ht : t∈timeInterval) :
    F.phi.atTime t (quotientAction P.tube a q)=quotientAction P.tube a (F.phi.atTime t q) :=
  actual_orbit_flow_equivariant eta hPres S C P A F a q hq t
    ⟨by linarith [ht.1],by linarith [ht.2]⟩

end CannasHarness.Chapter28ActualOrbitFlowEquivariance
