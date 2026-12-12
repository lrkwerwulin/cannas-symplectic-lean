import CannasHarness.Chapter28RawBookLocalIntegralMomentCone
import CannasHarness.Chapter28RawBookNativeIntegralPeriods
import CannasHarness.Chapter28ActualIntegralSliceMomentCone
import CannasHarness.Chapter28RawBookNativeStabilizerProduct
import CannasHarness.Chapter28RawBookFullHCharacters

/-! RAW original toric geometry gives an actual open invariant
original-M orbit neighborhood whose genuine local moment-image germ is
the affine native integral cone. No cone, neighborhood-image, inverse,
period basis or nonlinear comparison is an input. Global28.2 separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.LocalMomentConeGermRawAudit.Book
open CannasHarness.Chapter28RawBookLocalIntegralMomentCone
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
open CannasHarness.Chapter28NativeToricSliceDimension
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28RawToricSliceComplexSupport
open CannasHarness.Chapter28RawBookFullHCharacters
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28ActualNativeAngularWeights
open CannasHarness.Chapter28ActualCharacterNativeFullRank
open CannasHarness.Chapter28ActualFullStabilizerProductTorus
open CannasHarness.Chapter28NativeInfinitesimalFaithfulness
open CannasHarness.Chapter28RawBookNativeStabilizerProduct
open CannasHarness.Chapter28ActualNativeStabilizerExponential
open CannasHarness.Chapter28ActualNativeOneParameterSmooth
open CannasHarness.Chapter28ActualNativePeriodLattice
open CannasHarness.Chapter28ActualPrimitivePeriodCircles
open CannasHarness.Chapter28ActualIntegralSliceMomentCone
open CannasHarness.Chapter28RawBookNativeIntegralPeriods
open CannasHarness.Chapter28OriginalIntegralMomentConeGerm
open CannasHarness.Chapter28MomentMatchingOriginalNeighborhood
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (psi : SmoothAction D G E M) (eta : SymplecticForm E M)
  (mu : M→D→L[ℝ]ℝ) (ht : IsSymplecticToric psi eta mu) (p : M)



example :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
    ∃ (S0 : ActualCanonicalOrbitFiber psi p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart psi p
        (mfderiv ID IE (fun g : G ↦ psi.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube psi p C0)
      (_J0 : ActualHamiltonianOrbitMomentComparison eta (originalToric_pointPreservation psi eta mu ht) S0 C0 P0 mu),
      (let hPres := originalToric_pointPreservation psi eta mu ht
       let F0 := P0.uniform.factorization
       let N := NativeHermitianModel (actualSliceHermitianData eta S0)
       let BR := actualNativePeriodRealBasis eta hPres S0 F0 ht.effective ht.half_dimension
       let L := actualNativePeriodLattice eta hPres S0 F0 ht.effective ht.half_dimension
       Nonempty (Module.Basis (Fin (Module.finrank ℂ N)) ℤ L) ∧
       ∃V : TopologicalSpace.Opens M,
         Set.range (fun g : G ↦ psi.action g p)⊆(V : Set M) ∧
         (∀(g : G)(x : M),x∈V→psi.action g x∈V) ∧
         ∃U : TopologicalSpace.Opens (D→L[ℝ]ℝ),(0 : D→L[ℝ]ℝ)∈U ∧
           {lambda | mu p+lambda∈mu '' (V : Set M)} ∩ (U : Set (D→L[ℝ]ℝ))=
             {lambda : D→L[ℝ]ℝ | ∀i : Fin (Module.finrank ℂ N),lambda (BR i).val≤0} ∩
               (U : Set (D→L[ℝ]ℝ))) := exists_raw_book_local_integral_moment_cone psi eta mu ht p
end CannasHarness.LocalMomentConeGermRawAudit.Book

namespace CannasHarness.LocalMomentConeGermRawAudit.Actual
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
open CannasHarness.Chapter28OriginalIntegralMomentConeGerm
open CannasHarness.Chapter28CanonicalNormalFiberTransport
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


example : Continuous (actualSquareRootHermitian eta hPres S F0 hEff hHalf) :=
  actualSquareRootHermitian_continuous eta hPres S F0 hEff hHalf
example : actualSquareRootHermitian eta hPres S F0 hEff hHalf 0=0 :=
  actualSquareRootHermitian_zero eta hPres S F0 hEff hHalf
example : Continuous section0 := actualIntegralMomentSection_continuous eta hPres S F0 hEff hHalf
example : section0 0=(0 : Fiber) := actualIntegralMomentSection_zero eta hPres S F0 hEff hHalf
example (lambda : D→L[ℝ]ℝ) (hC : lambda∈Cone) :
    actualProductMomentum F0 (originalFormBilinear eta.form p) S.W (section0 lambda)=lambda :=
  actualIntegralMomentSection_rightInverse eta hPres S F0 hEff hHalf lambda hC
example (s : Fiber) : actualProductMomentum F0 (originalFormBilinear eta.form p) S.W s∈Cone :=
  actualProductMomentum_mem_integralCone eta hPres S F0 hEff hHalf s
example : IsClosed Cone := actualIntegralMomentCone_closed eta hPres S F0 hEff hHalf
example : Convex ℝ Cone := actualIntegralMomentCone_convex eta hPres S F0 hEff hHalf
example : IsOpen (actualModelComparisonFiberWindow eta hPres S C P mu J : Set Fiber) :=
  (actualModelComparisonFiberWindow eta hPres S C P mu J).isOpen
example : (0 : Fiber)∈actualModelComparisonFiberWindow eta hPres S C P mu J :=
  actualModelComparisonFiberWindow_zero eta hPres S C P mu J
example : IsOpen (actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J : Set (D→L[ℝ]ℝ)) :=
  (actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J).isOpen
example : (0 : D→L[ℝ]ℝ)∈actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J :=
  actualLocalConeTargetWindow_zero eta hPres S C P mu hEff hHalf J
example (lambda : D→L[ℝ]ℝ)
    (hU : lambda∈actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J) (hC : lambda∈Cone) :
    ∃q : Q,q∈Vsrc ∧ canonicalOrbitModelMoment eta S C P (mu p) q=mu p+lambda :=
  actualSmallCone_model_realization eta hPres S C P mu hEff hHalf J lambda hU hC
example (m0 : D→L[ℝ]ℝ) (q : Q) : canonicalOrbitModelMoment eta S C P m0 q-m0∈Cone :=
  actualCanonicalMomentDifference_memCone eta hPres S C P hEff hHalf m0 q
example (x : M) (hx : x∈Vorig) : mu x-mu p∈Cone :=
  actualOriginalMomentImage_memCone eta hPres S C P mu hEff hHalf J x hx
example (lambda : D→L[ℝ]ℝ)
    (hU : lambda∈actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J) (hC : lambda∈Cone) :
    ∃x : M,x∈Vorig ∧ mu x=mu p+lambda :=
  actualSmallCone_original_realization eta hPres S C P mu hEff hHalf J lambda hU hC
example : ∃U : TopologicalSpace.Opens (D→L[ℝ]ℝ),(0 : D→L[ℝ]ℝ)∈U ∧
    {lambda | mu p+lambda∈mu '' Vorig} ∩ (U : Set (D→L[ℝ]ℝ))=Cone ∩ (U : Set (D→L[ℝ]ℝ)) :=
  actualOriginalMomentImage_cone_germ eta hPres S C P mu hEff hHalf J
-- An independent literal use of the constructed target window.
example (lambda : D→L[ℝ]ℝ)
    (hU : lambda∈actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J) :
    mu p+lambda∈mu '' Vorig ↔ lambda∈Cone := by
  constructor
  · rintro ⟨x,hx,hMu⟩
    have hC := actualOriginalMomentImage_memCone eta hPres S C P mu hEff hHalf J x hx
    have he : mu x-mu p=lambda := by rw [hMu];abel
    rw [he] at hC
    exact hC
  · intro hC
    obtain ⟨x,hx,hMu⟩ := actualSmallCone_original_realization eta hPres S C P mu hEff hHalf J lambda hU hC
    exact ⟨x,hx,hMu⟩
example : IsOpen Vorig := J.original_image_open
example : Set.range (fun g : G ↦ ψ.action g p)⊆Vorig := J.contains_original_orbit
example (g : G) (x : M) (hx : x∈Vorig) : ψ.action g x∈Vorig := J.original_image_invariant g x hx
example : p∈Vorig := J.contains_original_orbit ⟨1,ψ.one p⟩
example : mu p∈mu '' Vorig := ⟨p,J.contains_original_orbit ⟨1,ψ.one p⟩,rfl⟩
end CannasHarness.LocalMomentConeGermRawAudit.Actual

namespace CannasHarness.LocalMomentConeGermRawAudit.Calibration
-- The continuous root section is not being mislabeled a smooth inverse.
def rootMagnitude (r : ℝ) : ℝ := Real.sqrt (-r/Real.pi)
example : Continuous rootMagnitude := Real.continuous_sqrt.comp (continuous_id.neg.div_const Real.pi)
example : rootMagnitude 0=0 := by simp [rootMagnitude]
example : rootMagnitude (-Real.pi)=1 := by
  simp [rootMagnitude,Real.pi_ne_zero]
example : rootMagnitude Real.pi=0 := by
  have h : -Real.pi/Real.pi=(-1 : ℝ) := by field_simp [Real.pi_ne_zero]
  rw [rootMagnitude,h]
  exact Real.sqrt_eq_zero_of_nonpos (by norm_num)
example (r : ℝ) (hr : r≤0) : -Real.pi*(rootMagnitude r)^2=r := by
  rw [rootMagnitude,Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hr) Real.pi_pos.le)]
  field_simp [Real.pi_ne_zero]
example : -Real.pi*(rootMagnitude Real.pi)^2≠Real.pi := by
  have h : rootMagnitude Real.pi=0 := by
    have hd : -Real.pi/Real.pi=(-1 : ℝ) := by field_simp [Real.pi_ne_zero]
    rw [rootMagnitude,hd]
    exact Real.sqrt_eq_zero_of_nonpos (by norm_num)
  rw [h,pow_two,mul_zero,mul_zero]
  exact ne_of_lt Real.pi_pos
end CannasHarness.LocalMomentConeGermRawAudit.Calibration

-- ALL_NEW_AXIOM_AUDITS: production objects, proofs, instances and fields.
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualSquareRootHermitian_continuous
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualSquareRootHermitian_zero
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualSquareRootHermitian_coefficient
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualSquareRootHermitian_momentum
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualMomentAnnihilatorSection_continuous
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualMomentAnnihilatorSection_zero
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualIntegralMomentSection_continuous
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualIntegralMomentSection_zero
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualIntegralMomentSection_rightInverse
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualProductMomentum_mem_integralCone
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualIntegralMomentCone_closed
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualIntegralMomentCone_convex
#print axioms CannasHarness.Chapter28OriginalIntegralMomentConeGerm.actualModelComparisonFiberWindow_zero
#print axioms CannasHarness.Chapter28OriginalIntegralMomentConeGerm.actualLocalConeTargetWindow_zero
#print axioms CannasHarness.Chapter28OriginalIntegralMomentConeGerm.actualSmallCone_model_realization
#print axioms CannasHarness.Chapter28OriginalIntegralMomentConeGerm.actualCanonicalMomentDifference_memCone
#print axioms CannasHarness.Chapter28OriginalIntegralMomentConeGerm.actualOriginalMomentImage_memCone
#print axioms CannasHarness.Chapter28OriginalIntegralMomentConeGerm.actualSmallCone_original_realization
#print axioms CannasHarness.Chapter28OriginalIntegralMomentConeGerm.actualOriginalMomentImage_cone_germ
#print axioms CannasHarness.Chapter28RawBookLocalIntegralMomentCone.exists_raw_book_local_integral_moment_cone
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualIntegralMomentCone
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualSquareRootHermitian
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualMomentAnnihilatorSection
#print axioms CannasHarness.Chapter28ContinuousIntegralMomentSection.actualIntegralMomentSection
#print axioms CannasHarness.Chapter28OriginalIntegralMomentConeGerm.actualModelComparisonFiberWindow
#print axioms CannasHarness.Chapter28OriginalIntegralMomentConeGerm.actualLocalConeTargetWindow
#print axioms CannasHarness.Chapter28OriginalIntegralMomentConeGerm.actualQuotientCharts
#print axioms CannasHarness.Chapter28OriginalIntegralMomentConeGerm.actualQuotientManifold
#print axioms CannasHarness.LocalMomentConeGermRawAudit.Actual.actualQuotientCharts
#print axioms CannasHarness.LocalMomentConeGermRawAudit.Actual.actualQuotientManifold
#print axioms CannasHarness.LocalMomentConeGermRawAudit.Calibration.rootMagnitude
