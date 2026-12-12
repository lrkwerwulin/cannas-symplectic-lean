import CannasHarness.Chapter28RawInvariantOrbitMoserData

/-! Raw native original Hamiltonian orbit data CONSTRUCT the canonical
model, actual relative primitive, invariant buffered pencil neighborhood,
and native equivariant inverse field. No nonlinear flow or full orbit
normal-form theorem is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.OrbitMoserRawAudit
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16BanyagaPencil
open CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
open CannasHarness.Smooth.Ch07NativePencilOpen
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28RadialActionNativeDerivatives
open CannasHarness.Chapter28ActualRelativeCandidateInvariance
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28SameCanonicalNormalChart
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28OrbitMoserInvariantPencil
open CannasHarness.Chapter28OrbitEquivariantMoserField
open CannasHarness.Chapter28CanonicalModelLeftG
open CannasHarness.Chapter28OriginalTubeSymplecticPullback
open CannasHarness.Chapter28RawInvariantOrbitMoserData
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


example : IsCompact (zeroOrbit P.tube) := actualZeroOrbit_compact P.tube
example : ∀ (a : G) (q : Q), q ∈ zeroOrbit P.tube → quotientAction P.tube a q ∈ zeroOrbit P.tube :=
  actualZeroOrbit_invariant P.tube
example : Function.Bijective (mfderiv IE IE (CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.originalTubeMap P.tube)
    (tubeProjection P.tube (1,⟨0,P.tube.normal_zero⟩)) : E →L[ℝ] E) := originalTubeMap_native_bijective P.tube _
example : SymplecticForm E Q := originalQuotientSymplecticForm P.tube eta
example (a : G) : Form.pullback (E := E) (F := E) (quotientAction P.tube a)
    (orbitModelForm eta hPres S C P).form = (orbitModelForm eta hPres S C P).form :=
  orbitModelForm_left_G eta hPres S C P a
example (q : Q) (hq : q ∈ zeroOrbit P.tube) :
    (orbitModelForm eta hPres S C P).form q = Form.pullback (E := E) (F := E)
      (CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison.originalTubeMap P.tube) eta.form q :=
  orbitForms_whole_zero eta hPres S C P q hq
example (q : Q) : (orbitRelativePrimitive eta hPres S C P).exteriorDerivative q =
    ((orbitOriginalForm eta S C P).form - (orbitModelForm eta hPres S C P).form) q :=
  orbitRelativePrimitive_exterior eta hPres S C P q
example (q : Q) (hq : q ∈ zeroOrbit P.tube) : orbitRelativePrimitive eta hPres S C P q = 0 :=
  orbitRelativePrimitive_whole_zero eta hPres S C P q hq
example (a : G) (q : Q) : oneFormPullback (nativeActionDifferential P.tube a q)
    (orbitRelativePrimitive eta hPres S C P (quotientAction P.tube a q)) = orbitRelativePrimitive eta hPres S C P q :=
  orbitRelativePrimitive_invariant eta hPres S C P a q
example (t : ℝ) : ActualActionInvariantTwo P
    (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) :=
  orbitPencil_invariant eta hPres S C P t
example : ∃ U : Set Q, IsOpen U ∧ zeroOrbit P.tube ⊆ U ∧
    (∀ (a : G) (q : Q), quotientAction P.tube a q ∈ U ↔ q ∈ U) ∧
    ∀ t ∈ Icc (-1 : ℝ) 2, ∀ q ∈ U,
      pointNondegenerate (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) q :=
  exists_actual_invariant_orbit_pencil_window eta hPres S C P
example : IsOpen (orbitMoserDomain eta hPres S C P) := orbitMoserDomain_open eta hPres S C P
example : ContMDiffOn ((IR).prod IE) (IE).tangent ∞
    (fun z : ℝ×Q ↦ (⟨z.2,orbitMoserField eta hPres S C P z.1 z.2⟩ : TangentBundle IE Q))
    (orbitMoserDomain eta hPres S C P) := orbitMoserField_section_smoothOn eta hPres S C P
example (q : Q) (hq : q ∈ zeroOrbit P.tube) (t : ℝ) : orbitMoserField eta hPres S C P t q = 0 :=
  orbitMoserField_whole_zero eta hPres S C P q hq t
example (a : G) (t : ℝ) (q : Q)
    (hnd : pointNondegenerate (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) q)
    (hndA : pointNondegenerate (pencil (orbitModelForm eta hPres S C P) (orbitOriginalForm eta S C P) t) (quotientAction P.tube a q)) :
    nativeActionDifferential P.tube a q (orbitMoserField eta hPres S C P t q) =
      orbitMoserField eta hPres S C P t (quotientAction P.tube a q) :=
  orbitMoserField_equivariant eta hPres S C P a t q hnd hndA
example : Nonempty (ActualInvariantOrbitMoserData eta hPres S C P) :=
  exists_actual_invariant_orbit_moser_data eta hPres S C P
omit S C P in
example (Hmu : D → M → ℝ) (hdmu : ∀ a, MDifferentiableAt IE IR (Hmu a) p)
    (hinv : ∀ a (g : G), Hmu a (ψ.action g p) = Hmu a p)
    (hHam : ∀ (a : D) (v : E), eta.form p ![mfderiv 𝓘(ℝ,D) IE (fun g : G ↦ ψ.action g p) 1 a,v] = mfderiv IE IR (Hmu a) p v) :
    ∃ (S0 : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart ψ p (mfderiv 𝓘(ℝ,D) IE (fun g : G ↦ ψ.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube ψ p C0), Nonempty (ActualInvariantOrbitMoserData eta hPres S0 C0 P0) :=
  exists_raw_original_invariant_orbit_moser_data eta hPres Hmu hdmu hinv hHam
end CannasHarness.OrbitMoserRawAudit

#print axioms CannasHarness.Chapter28ActualCouplingLeftG.actualProductCouplingPrimitive_left_G
#print axioms CannasHarness.Chapter28ActualCouplingLeftG.actualProductCouplingTwoForm_left_G
#print axioms CannasHarness.Chapter28CanonicalModelLeftG.annProjection_left_G
#print axioms CannasHarness.Chapter28CanonicalModelLeftG.canonicalAssociatedSymplecticForm_left_G
#print axioms CannasHarness.Chapter28NativeOpenProductLeftMap.nativeOpenProductLeftMap_smooth
#print axioms CannasHarness.Chapter28NativeOpenProductLeftMap.nativeOpenProductLeftMap_native_jet
#print axioms CannasHarness.Chapter28NativeOpenProductLeftMap.nativeOpenProductLeftMap_ambient_jet
#print axioms CannasHarness.Chapter28NativeOpenProductLeftMap.nativeOpenProductLeftMap_restricted_invariance
#print axioms CannasHarness.Chapter28NativeProductLeftInvariance.nativeProductLeftMap_smooth
#print axioms CannasHarness.Chapter28NativeProductLeftInvariance.nativeProductLeftMap_native_jet
#print axioms CannasHarness.Chapter28NativeProductLeftInvariance.nativeLeftCoframe_left_translation
#print axioms CannasHarness.Chapter28NativeProductLeftInvariance.nativeProductLeftPotential_left_invariant
#print axioms CannasHarness.Chapter28NativeProductLeftInvariance.nativeParameterLiouville_left_invariant
#print axioms CannasHarness.Chapter28OrbitEquivariantMoserField.orbitMoserDomain_open
#print axioms CannasHarness.Chapter28OrbitEquivariantMoserField.orbitMoserField_section_smoothOn
#print axioms CannasHarness.Chapter28OrbitEquivariantMoserField.orbitMoserField_whole_zero
#print axioms CannasHarness.Chapter28OrbitEquivariantMoserField.orbitMoserField_contraction
#print axioms CannasHarness.Chapter28OrbitEquivariantMoserField.orbitMoserField_equivariant
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.originalPointPreservation
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitModelForm_left_G
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitModelForm_invariant
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitOriginalForm_invariant
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitForms_whole_zero
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitDifference_smooth
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitDifference_exterior_zero
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitDifference_invariant
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitDifference_whole_zero
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitDifference_zero_retraction
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitRelativePrimitive_smoothOn
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitRelativePrimitive_exterior
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitRelativePrimitive_whole_zero
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitRelativePrimitive_invariant
#print axioms CannasHarness.Chapter28OrbitMoserInvariantPencil.actualZeroOrbit_compact
#print axioms CannasHarness.Chapter28OrbitMoserInvariantPencil.actualZeroOrbit_invariant
#print axioms CannasHarness.Chapter28OrbitMoserInvariantPencil.orbitPencil_invariant
#print axioms CannasHarness.Chapter28OrbitMoserInvariantPencil.exists_actual_invariant_orbit_pencil_window
#print axioms CannasHarness.Chapter28OriginalTubeSymplecticPullback.nativeOpenInclusion_jet
#print axioms CannasHarness.Chapter28OriginalTubeSymplecticPullback.native_pullback_nondegenerate
#print axioms CannasHarness.Chapter28OriginalTubeSymplecticPullback.originalTubeMap_native_jet
#print axioms CannasHarness.Chapter28OriginalTubeSymplecticPullback.originalTubeMap_native_bijective
#print axioms CannasHarness.Chapter28OriginalTubeSymplecticPullback.originalQuotientSymplecticForm_actual
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.exists_actual_invariant_orbit_moser_data
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.exists_raw_original_invariant_orbit_moser_data
#print axioms CannasHarness.Chapter28NativeOpenProductLeftMap.nativeOpenProductLeftMap
#print axioms CannasHarness.Chapter28NativeProductLeftInvariance.nativeProductLeftMap
#print axioms CannasHarness.Chapter28OrbitEquivariantMoserField.orbitMoserField
#print axioms CannasHarness.Chapter28OrbitEquivariantMoserField.orbitMoserDomain
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitModelForm
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitOriginalForm
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitDifference
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.orbitRelativePrimitive
#print axioms CannasHarness.Chapter28OriginalTubeSymplecticPullback.originalQuotientSymplecticForm
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.mk
#print axioms CannasHarness.Chapter28ActualCouplingLeftG.productCharts
#print axioms CannasHarness.Chapter28ActualCouplingLeftG.productManifold
#print axioms CannasHarness.Chapter28CanonicalModelLeftG.ambientCharts
#print axioms CannasHarness.Chapter28CanonicalModelLeftG.smallCharts
#print axioms CannasHarness.Chapter28CanonicalModelLeftG.quotientCharts
#print axioms CannasHarness.Chapter28CanonicalModelLeftG.quotientManifold
#print axioms CannasHarness.Chapter28NativeOpenProductLeftMap.productCharts
#print axioms CannasHarness.Chapter28NativeOpenProductLeftMap.smallCharts
#print axioms CannasHarness.Chapter28NativeProductLeftInvariance.productCharts
#print axioms CannasHarness.Chapter28OrbitEquivariantMoserField.actualQuotientCharts
#print axioms CannasHarness.Chapter28OrbitEquivariantMoserField.actualQuotientManifold
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.quotientCharts
#print axioms CannasHarness.Chapter28OrbitInvariantRelativePrimitive.quotientManifold
#print axioms CannasHarness.Chapter28OrbitMoserInvariantPencil.quotientCharts
#print axioms CannasHarness.Chapter28OrbitMoserInvariantPencil.actualQuotientCharts
#print axioms CannasHarness.Chapter28OrbitMoserInvariantPencil.actualQuotientManifold
#print axioms CannasHarness.Chapter28OriginalTubeSymplecticPullback.quotientCharts
#print axioms CannasHarness.Chapter28OriginalTubeSymplecticPullback.quotientManifold
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.actualQuotientCharts
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.actualQuotientManifold
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.U
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.open_U
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.zero_in_U
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.invariant_U
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.compact_zero
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.pencil_nondegenerate
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.whole_zero_match
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.primitive_smooth
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.primitive_exterior
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.primitive_zero
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.primitive_invariant
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.field_open_domain
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.buffered_domain
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.field_native_smooth
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.field_contraction
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.field_zero
#print axioms CannasHarness.Chapter28RawInvariantOrbitMoserData.ActualInvariantOrbitMoserData.field_equivariant
