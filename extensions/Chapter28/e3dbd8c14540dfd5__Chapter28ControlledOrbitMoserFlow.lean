import CannasHarness.Chapter28OrbitCompactMoserExtension
import CannasHarness.Chapter28NativeBufferedODEUniqueness
import CannasHarness.Chapter28InvariantFlowInitialDomain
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
namespace CannasHarness.Chapter28ControlledOrbitMoserFlow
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


/-- Actual shared invariant initial domain and complete native isotopy.
The full original zero orbit is fixed for all real flow times; the
unmodified native ODE and all transformed-trajectory control hold on
one buffered clock, with NO flow-equivalence witness as input. -/
structure ActualControlledOrbitMoserFlow (A : ActualInvariantOrbitMoserData eta hPres S C P) where
  extension : ActualOrbitCompactExtension eta hPres S C P A
  phi : Isotopy E Q
  cutoff_equation : ∀ t∈Ioo (-1 : ℝ) 2,∀ q : Q,
    mfderiv IR IE (fun s : ℝ ↦ phi.atTime s q) t (1 : ℝ)=extension.carrier.field t (phi.atTime t q)
  fixed_zero_orbit : ∀ q∈zeroOrbit P.tube,∀ t : ℝ,phi.atTime t q=q
  V : Set Q
  open_V : IsOpen V
  zero_in_V : zeroOrbit P.tube⊆V
  invariant_V : ∀ (a : G) (q : Q),quotientAction P.tube a q∈V ↔ q∈V
  V_in_U : V⊆A.U
  all_transformed_stays : ∀ q∈V,∀ t∈bufferedClock,∀ a : G,
    (t,quotientAction P.tube a (phi.atTime t q))∈extension.carrier.agreementSet
  original_nondegenerate : ∀ q∈V,∀ t∈bufferedClock,
    pointNondegenerate (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t)
      (phi.atTime t q)
  original_equation : ∀ q∈V,∀ t∈bufferedOpenClock,
    mfderiv IR IE (fun s : ℝ ↦ phi.atTime s q) t (1 : ℝ)=
      orbitMoserField eta hPres S C P t (phi.atTime t q)

/-- Genuine native integration and uniform compact-clock/original-G
shrinking produce EVERY datum. No invariant cutoff, flow, common time
or invariant initial neighborhood is supplied. -/
theorem exists_actual_controlled_orbit_moser_flow
    (A : ActualInvariantOrbitMoserData eta hPres S C P) :
    Nonempty (ActualControlledOrbitMoserFlow eta hPres S C P A) := by
  obtain ⟨D0⟩ := exists_actual_orbit_compact_extension eta hPres S C P A
  let K := D0.carrier
  obtain ⟨phi,hEq,hFixed⟩ := exists_spatially_compact_time_isotopy K.field
    K.native_zero_suspension_smooth K.supportSet K.compact_supportSet K.spatial_zero K.time_zero
  have hFix (q : Q) (hq : q∈zeroOrbit P.tube) (t : ℝ) : phi.atTime t q=q :=
    hFixed q (D0.fixed_zero_orbit q hq) t
  obtain ⟨V,hV,hZV,hInv,hAll⟩ := exists_invariant_common_initial_domain P.tube phi K.agreementSet
    K.open_agreementSet D0.buffered_agreement hFix
  have hBase (q : Q) (hq : q∈V) (t : ℝ) (ht : t∈bufferedClock) :
      (t,phi.atTime t q)∈K.agreementSet := by
    have h := hAll q hq t ht (1 : G)
    rw [quotientAction_one] at h
    exact h
  have hVU : V⊆A.U := by
    intro q hq
    have h := K.image_in_neighborhood (0,phi.atTime 0 q) (hBase q hq 0 (by constructor <;> norm_num))
    rw [phi.starts] at h
    exact D0.original_domain ▸ h
  exact ⟨{
    extension := D0,phi := phi,cutoff_equation := hEq,fixed_zero_orbit := hFix
    V := V,open_V := hV,zero_in_V := hZV,invariant_V := hInv,V_in_U := hVU
    all_transformed_stays := hAll
    original_nondegenerate := fun q hq t ht ↦ K.original_nondegenerate _ (hBase q hq t ht)
    original_equation := by
      intro q hq t ht
      have hclock : t∈Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have hAgree := K.agreement _ (hBase q hq t ⟨ht.1.le,ht.2.le⟩)
      exact (hEq t hclock q).trans (hAgree.trans
        (congrArg (fun beta : Form E Q 1 ↦ moserField (orbitModelForm eta hPres S C P)
          (orbitOriginalForm eta S C P) beta t (phi.atTime t q)) D0.actual_primitive)) }⟩

end CannasHarness.Chapter28ControlledOrbitMoserFlow
