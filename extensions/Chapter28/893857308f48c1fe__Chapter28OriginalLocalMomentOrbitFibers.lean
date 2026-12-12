import CannasHarness.Chapter28ActualSliceMomentOrbitFibers
import CannasHarness.Chapter28OriginalIntegralMomentConeGerm
/-! ACTUAL singular model fibers, then ORIGINAL-M local fibers, are
exactly full-G orbits. The original invariant neighborhood is the true
moment-matching image, not the entire manifold or a global μ-preimage. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28OriginalLocalMomentOrbitFibers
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


include hPres hEff hHalf in
theorem actualProductMoment_eq_implies_balanced_fiber (s t : Fiber)
    (hMoment : actualProductMomentum F0 (originalFormBilinear eta.form p) S.W s=
      actualProductMomentum F0 (originalFormBilinear eta.form p) S.W t) :
    ∃h : ↥(ψ.stabilizer p),actualBalancedFiberMap S.W S.slice_invariant h s=t := by
  have hQ : actualSliceQuadraticMomentum F0 (originalFormBilinear eta.form p) S.W s.2=
      actualSliceQuadraticMomentum F0 (originalFormBilinear eta.form p) S.W t.2 := by
    apply ContinuousLinearMap.ext
    intro b
    have he := congrArg (fun L : D→L[ℝ]ℝ ↦ L b.val) hMoment
    change s.1.val b.val+actualSliceQuadraticMomentum F0 (originalFormBilinear eta.form p) S.W s.2
      (nativeKernelProjection ψ p b.val)=t.1.val b.val+
        actualSliceQuadraticMomentum F0 (originalFormBilinear eta.form p) S.W t.2
          (nativeKernelProjection ψ p b.val) at he
    rw [s.1.property b,t.1.property b,nativeKernelProjection_on,zero_add,zero_add] at he
    exact he
  have hEll : s.1=t.1 := by
    apply Subtype.ext
    have he : s.1.val+(actualSliceQuadraticMomentum F0 (originalFormBilinear eta.form p) S.W s.2).comp
        (nativeKernelProjection ψ p)=t.1.val+
        (actualSliceQuadraticMomentum F0 (originalFormBilinear eta.form p) S.W t.2).comp
          (nativeKernelProjection ψ p) := hMoment
    rw [hQ] at he
    exact add_right_cancel he
  obtain ⟨h,hw⟩ := actualSliceMoment_fiber_one_full_H_orbit eta hPres S F0 hEff hHalf s.2 t.2 hQ
  exact ⟨h,Prod.ext hEll hw⟩

include hPres hEff hHalf in
/-- Entire actual associated MODEL moment fibers, including the singular
zero coordinates, are exactly actual original-G orbits. -/
theorem actualCanonicalMoment_eq_implies_G_orbit (m0 : D→L[ℝ]ℝ) (q r : Q)
    (hMoment : canonicalOrbitModelMoment eta S C P m0 q=canonicalOrbitModelMoment eta S C P m0 r) :
    ∃a : G,quotientAction P.tube a q=r := by
  obtain ⟨x,rfl⟩ := annProductProjection_surjective S hn C P.tube q
  obtain ⟨y,rfl⟩ := annProductProjection_surjective S hn C P.tube r
  have hm : actualProductMomentum F0 (originalFormBilinear eta.form p) S.W x.2.val=
      actualProductMomentum F0 (originalFormBilinear eta.form p) S.W y.2.val := by
    change m0+canonicalOrbitMomentCore eta S C P (pi x)=m0+canonicalOrbitMomentCore eta S C P (pi y) at hMoment
    rw [canonicalOrbitMomentCore_projection eta hPres S C P x,
      canonicalOrbitMomentCore_projection eta hPres S C P y] at hMoment
    exact add_left_cancel hMoment
  obtain ⟨h,hh⟩ := actualProductMoment_eq_implies_balanced_fiber eta hPres S C P hEff hHalf x.2.val y.2.val hm
  let a : G := y.1*h.val*x.1⁻¹
  let z : G×Uann := (a*x.1,x.2)
  have hy : y=annBalancedMap S hn C P.tube h z := by
    apply Prod.ext
    · change y.1=(a*x.1)*h.val⁻¹
      simp [a,mul_assoc]
    · apply Subtype.ext
      exact hh.symm
  refine ⟨a,?_⟩
  have he := annProjection_left_G (originalFormBilinear eta.form) S hn C P.tube a x
  exact he.trans ((annProductProjection_fiber S hn C P.tube z y).mpr ⟨h,hy⟩)

include hPres hEff hHalf in
theorem actualCanonicalMoment_fiber_iff_G_orbit (m0 : D→L[ℝ]ℝ) (q r : Q) :
    canonicalOrbitModelMoment eta S C P m0 q=canonicalOrbitModelMoment eta S C P m0 r ↔
      ∃a : G,quotientAction P.tube a q=r := by
  constructor
  · exact actualCanonicalMoment_eq_implies_G_orbit eta hPres S C P hEff hHalf m0 q r
  · rintro ⟨a,ha⟩
    rw [← ha]
    exact (canonicalOrbitModelMoment_invariant eta hPres S C P m0 a q).symm

omit [PreconnectedSpace M] in
/-- Actual moment invariance on the TRUE original image, derived using
the actual comparison and original action, not assumed as new data. -/
theorem actualOriginalMoment_value_invariant (a : G) (x : M) (hx : x∈Vorig) :
    mu (ψ.action a x)=mu x := by
  obtain ⟨q,hq,rfl⟩ := hx
  have hqa : quotientAction P.tube a q∈Vsrc := (J.source_invariant a q).mpr hq
  have he := actual_original_orbit_comparison_equivariant eta hPres S C P
    J.comparison.data J.comparison.flow a q
    (actualMomentMatchingDomain_subset eta hPres S C P J.comparison.data J.comparison.flow hq)
  rw [← he,J.moment_matching _ hqa,J.moment_matching _ hq]
  exact J.model_invariant a q

include hEff hHalf in
/-- ORIGINAL-M local moment fibers are one full original-G orbit on
one actual open invariant neighborhood. No global fiber connectedness
or saturation under all of μ is assumed or claimed. -/
theorem actualOriginalLocalMoment_eq_implies_G_orbit (x y : M) (hx : x∈Vorig) (hy : y∈Vorig)
    (hMoment : mu x=mu y) : ∃a : G,ψ.action a x=y := by
  obtain ⟨q,hq,rfl⟩ := hx
  obtain ⟨r,hr,rfl⟩ := hy
  have hm : canonicalOrbitModelMoment eta S C P (mu p) q=canonicalOrbitModelMoment eta S C P (mu p) r :=
    (J.moment_matching q hq).symm.trans (hMoment.trans (J.moment_matching r hr))
  obtain ⟨a,ha⟩ := actualCanonicalMoment_eq_implies_G_orbit eta hPres S C P hEff hHalf (mu p) q r hm
  refine ⟨a,?_⟩
  have he := actual_original_orbit_comparison_equivariant eta hPres S C P
    J.comparison.data J.comparison.flow a q
    (actualMomentMatchingDomain_subset eta hPres S C P J.comparison.data J.comparison.flow hq)
  exact he.symm.trans (congrArg (actualOrbitComparisonMap eta hPres S C P J.comparison.data J.comparison.flow) ha)

include hEff hHalf in
theorem actualOriginalLocalMoment_fiber_iff_G_orbit (x y : M) (hx : x∈Vorig) (hy : y∈Vorig) :
    mu x=mu y ↔ ∃a : G,ψ.action a x=y := by
  constructor
  · exact actualOriginalLocalMoment_eq_implies_G_orbit eta hPres S C P mu hEff hHalf J x y hx hy
  · rintro ⟨a,ha⟩
    rw [← ha]
    exact (actualOriginalMoment_value_invariant eta hPres S C P mu J a x hx).symm

end CannasHarness.Chapter28OriginalLocalMomentOrbitFibers
