import CannasHarness.Chapter28ContinuousIntegralMomentSection
import CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
/-! The ACTUAL original-M moment image near an arbitrary toric orbit
has the stated affine integral cone GERM. Constructed continuous square
roots control the TRUE original comparison domain; unbounded quadratic
range is never substituted for a neighborhood-image theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28OriginalIntegralMomentConeGerm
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

/-- Pull the ACTUAL comparison source back to identity representatives,
then view that actual open subset of Uann as an open subset of Fiber. -/
def actualModelComparisonFiberWindow : TopologicalSpace.Opens Fiber := by
  let V : Set Uann := (fun u : Uann ↦ pi (1,u)) ⁻¹' Vsrc
  have hj : Continuous (fun u : Uann ↦ pi (1,u)) :=
    (annProductProjection_smooth S hn C P.tube).continuous.comp (continuous_const.prodMk continuous_id)
  exact ⟨Subtype.val '' V,(Uann).isOpen.isOpenMap_subtype_val V
    (hj.isOpen_preimage Vsrc J.source_open)⟩

omit [PreconnectedSpace M] in
theorem actualModelComparisonFiberWindow_zero :
    (0 : Fiber)∈actualModelComparisonFiberWindow eta hPres S C P mu J := by
  have h0 : (0 : Fiber)∈Uann := by
    change canonicalNormalFiberEquiv S hn 0∈P.tube.normalDomain
    rw [map_zero]
    exact P.tube.normal_zero
  let u0 : Uann := ⟨0,h0⟩
  have hs : annProductSourceHomeomorph S hn C P.tube (1,u0)=
      ((1 : G),⟨0,P.tube.normal_zero⟩) := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change canonicalNormalFiberEquiv S hn 0=0
      exact map_zero _
  have hZero : pi (1,u0)∈zeroOrbit P.tube :=
    ⟨1,(congrArg (tubeProjection P.tube) hs).symm⟩
  exact ⟨u0,J.source_contains_zero hZero,rfl⟩

/-- A TRUE open target neighborhood, obtained from continuity at0 of
the explicit right inverse and the actual comparison fiber window. -/
def actualLocalConeTargetWindow : TopologicalSpace.Opens (D→L[ℝ]ℝ) :=
  ⟨section0 ⁻¹' actualModelComparisonFiberWindow eta hPres S C P mu J,
    (actualIntegralMomentSection_continuous eta hPres S F0 hEff hHalf).isOpen_preimage _
      (actualModelComparisonFiberWindow eta hPres S C P mu J).isOpen⟩

theorem actualLocalConeTargetWindow_zero :
    (0 : D→L[ℝ]ℝ)∈actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J := by
  change section0 0∈actualModelComparisonFiberWindow eta hPres S C P mu J
  rw [actualIntegralMomentSection_zero]
  exact actualModelComparisonFiberWindow_zero eta hPres S C P mu J

/-- Actual smaller SOURCE points for each sufficiently small cone
covector; both membership and exact FULL moment matching are proved. -/
theorem actualSmallCone_model_realization (lambda : D→L[ℝ]ℝ)
    (hSmall : lambda∈actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J)
    (hCone : lambda∈Cone) :
    ∃q : Q,q∈Vsrc ∧ canonicalOrbitModelMoment eta S C P (mu p) q=mu p+lambda := by
  obtain ⟨u,hu,he⟩ := hSmall
  refine ⟨pi (1,u),hu,?_⟩
  change mu p+canonicalOrbitMomentCore eta S C P (pi (1,u))=mu p+lambda
  rw [canonicalOrbitMomentCore_projection eta hPres S C P (1,u)]
  change mu p+actualProductMomentum F0 (originalFormBilinear eta.form p) S.W u.val=mu p+lambda
  rw [he,actualIntegralMomentSection_rightInverse eta hPres S F0 hEff hHalf lambda hCone]

/-- Entire actual canonical comparison image lies in the cone, without
any unproved converse or improper domain enlargement. -/
theorem actualCanonicalMomentDifference_memCone (m0 : D→L[ℝ]ℝ) (q : Q) :
    canonicalOrbitModelMoment eta S C P m0 q-m0∈Cone := by
  have he : canonicalOrbitModelMoment eta S C P m0 q-m0=canonicalOrbitMomentCore eta S C P q := by
    change (m0+canonicalOrbitMomentCore eta S C P q)-m0=canonicalOrbitMomentCore eta S C P q
    abel
  rw [he]
  obtain ⟨z,rfl⟩ := annProductProjection_surjective S hn C P.tube q
  rw [canonicalOrbitMomentCore_projection eta hPres S C P z]
  exact actualProductMomentum_mem_integralCone eta hPres S F0 hEff hHalf z.2.val

/-- Literal original-M cone containment on the genuine moment-matching
open invariant image, not on the larger old tube. -/
theorem actualOriginalMomentImage_memCone (x : M) (hx : x∈Vorig) : mu x-mu p∈Cone := by
  obtain ⟨q,hq,rfl⟩ := hx
  rw [J.moment_matching q hq]
  exact actualCanonicalMomentDifference_memCone eta hPres S C P hEff hHalf (mu p) q

/-- Every sufficiently small cone increment is ACTUALLY attained by
an original-M point in the TRUE open comparison image. -/
theorem actualSmallCone_original_realization (lambda : D→L[ℝ]ℝ)
    (hSmall : lambda∈actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J)
    (hCone : lambda∈Cone) :
    ∃x : M,x∈Vorig ∧ mu x=mu p+lambda := by
  obtain ⟨q,hq,hMoment⟩ := actualSmallCone_model_realization eta hPres S C P mu hEff hHalf J lambda hSmall hCone
  exact ⟨actualOrbitComparisonMap eta hPres S C P J.comparison.data J.comparison.flow q,
    ⟨q,hq,rfl⟩,(J.moment_matching q hq).trans hMoment⟩

/-- The actual original-M LOCAL MOMENT-IMAGE GERM equals the affine
native integral cone: a genuine open target neighborhood is constructed,
not a full-W image or a supplied normal-form/cone hypothesis. -/
theorem actualOriginalMomentImage_cone_germ :
    ∃U : TopologicalSpace.Opens (D→L[ℝ]ℝ),(0 : D→L[ℝ]ℝ)∈U ∧
      {lambda | mu p+lambda∈mu '' Vorig} ∩ (U : Set (D→L[ℝ]ℝ))=
        Cone ∩ (U : Set (D→L[ℝ]ℝ)) := by
  refine ⟨actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J,
    actualLocalConeTargetWindow_zero eta hPres S C P mu hEff hHalf J,?_⟩
  ext lambda
  constructor
  · rintro ⟨⟨x,hx,hMu⟩,hU⟩
    refine ⟨?_,hU⟩
    have hC := actualOriginalMomentImage_memCone eta hPres S C P mu hEff hHalf J x hx
    have he : mu x-mu p=lambda := by rw [hMu];abel
    rw [he] at hC
    exact hC
  · rintro ⟨hCone,hU⟩
    obtain ⟨x,hx,hMu⟩ := actualSmallCone_original_realization eta hPres S C P mu hEff hHalf J lambda hU hCone
    exact ⟨⟨x,hx,hMu⟩,hU⟩

end CannasHarness.Chapter28OriginalIntegralMomentConeGerm
