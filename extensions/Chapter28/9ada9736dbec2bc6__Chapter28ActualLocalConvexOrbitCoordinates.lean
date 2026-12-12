import CannasHarness.Chapter28ContinuousOriginalConeMomentSection
import CannasHarness.Chapter28ActualOriginalOrbitTopology

/-! Genuine LOCAL ORBIT-SPACE COORDINATES in the native ORIGINAL-G
orbit quotient and its quotient topology. Construct the small invariant
original domain and an actual homeomorphism onto the CONVEX cone∩ball.
Its forward map is the literal descended normalized original moment. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates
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
open CannasHarness.Chapter28OriginalIntegralMomentConeGerm
open CannasHarness.Chapter28ActualOriginalOrbitTopology
open CannasHarness.Chapter28OriginalLocalMomentOrbitFibers
open CannasHarness.Chapter28ContinuousOriginalConeMomentSection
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




local notation "B" => ActualOriginalOrbitSpace ψ
local notation "pr" => actualOriginalOrbitProjection ψ

def actualLocalOrbitChartRadius : ℝ := Classical.choose
  (Metric.mem_nhds_iff.mp ((actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J).isOpen.mem_nhds
    (actualLocalConeTargetWindow_zero eta hPres S C P mu hEff hHalf J)))
local notation "rad" => actualLocalOrbitChartRadius eta hPres S C P mu hEff hHalf J

theorem actualLocalOrbitChartRadius_pos : 0<rad := (Classical.choose_spec
  (Metric.mem_nhds_iff.mp ((actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J).isOpen.mem_nhds
    (actualLocalConeTargetWindow_zero eta hPres S C P mu hEff hHalf J)))).1

theorem actualLocalOrbitChartRadius_ball_subset : Metric.ball (0 : D→L[ℝ]ℝ) rad⊆
    actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J := (Classical.choose_spec
  (Metric.mem_nhds_iff.mp ((actualLocalConeTargetWindow eta hPres S C P mu hEff hHalf J).isOpen.mem_nhds
    (actualLocalConeTargetWindow_zero eta hPres S C P mu hEff hHalf J)))).2

abbrev ActualConvexMomentTarget := {lambda : D→L[ℝ]ℝ | lambda∈Cone ∧ lambda∈Metric.ball 0 rad}
local notation "Target" => ActualConvexMomentTarget eta hPres S C P mu hEff hHalf J

theorem actualConvexMomentTarget_convex : Convex ℝ {lambda : D→L[ℝ]ℝ | lambda∈Cone ∧ lambda∈Metric.ball 0 rad} :=
  (actualIntegralMomentCone_convex eta hPres S F0 hEff hHalf).inter (convex_ball 0 rad)

/-- Explicit continuous inclusion into the achieved valid cone window. -/
def actualConvexTargetToWindow (lambda : Target) : ActualMomentConeTarget eta hPres S C P mu hEff hHalf J :=
  ⟨lambda.val,lambda.property.1,actualLocalOrbitChartRadius_ball_subset eta hPres S C P mu hEff hHalf J lambda.property.2⟩

theorem actualConvexTargetToWindow_continuous :
    Continuous (actualConvexTargetToWindow eta hPres S C P mu hEff hHalf J) := continuous_subtype_val.subtype_mk _

def actualSmallOriginalMomentSection (lambda : Target) : M :=
  actualOriginalConeMomentSection eta hPres S C P mu hEff hHalf J
    (actualConvexTargetToWindow eta hPres S C P mu hEff hHalf J lambda)

theorem actualSmallOriginalMomentSection_continuous :
    Continuous (actualSmallOriginalMomentSection eta hPres S C P mu hEff hHalf J) :=
  (actualOriginalConeMomentSection_continuous eta hPres S C P mu hEff hHalf J).comp
    (actualConvexTargetToWindow_continuous eta hPres S C P mu hEff hHalf J)

theorem actualSmallOriginalMomentSection_mem (lambda : Target) :
    actualSmallOriginalMomentSection eta hPres S C P mu hEff hHalf J lambda∈Vorig :=
  actualOriginalConeMomentSection_mem eta hPres S C P mu hEff hHalf J _

theorem actualSmallOriginalMomentSection_moment (lambda : Target) :
    mu (actualSmallOriginalMomentSection eta hPres S C P mu hEff hHalf J lambda)=mu p+lambda.val :=
  actualOriginalConeMomentSection_moment eta hPres S C P mu hEff hHalf J _

variable (hMu : Continuous mu) (hInv : ∀a : G,∀x : M,mu (ψ.action a x)=mu x)

/-- G-invariant OPEN original domain, not a global moment preimage:
we INTERSECT the genuine local comparison image with a small moment ball. -/
def actualSmallMomentDomain : TopologicalSpace.Opens M :=
  ⟨Vorig ∩ (fun x : M ↦ mu x-mu p) ⁻¹' Metric.ball 0 rad,
    J.original_image_open.inter ((hMu.sub continuous_const).isOpen_preimage _ Metric.isOpen_ball)⟩
local notation "Vsmall" => actualSmallMomentDomain eta hPres S C P mu hEff hHalf J hMu

include hInv in
theorem actualSmallMomentDomain_invariant (a : G) (x : M) (hx : x∈Vsmall) : ψ.action a x∈Vsmall := by
  refine ⟨J.original_image_invariant a x hx.1,?_⟩
  change mu (ψ.action a x)-mu p∈Metric.ball 0 rad
  rw [hInv]
  exact hx.2

include hInv in
theorem actualSmallMomentDomain_contains_orbit : Set.range (fun a : G ↦ ψ.action a p)⊆(Vsmall : Set M) := by
  rintro _ ⟨a,rfl⟩
  refine ⟨J.contains_original_orbit ⟨a,rfl⟩,?_⟩
  change mu (ψ.action a p)-mu p∈Metric.ball 0 rad
  rw [hInv,sub_self]
  exact Metric.mem_ball_self (actualLocalOrbitChartRadius_pos eta hPres S C P mu hEff hHalf J)

theorem actualSmallOriginalMomentSection_mem_domain (lambda : Target) :
    actualSmallOriginalMomentSection eta hPres S C P mu hEff hHalf J lambda∈Vsmall := by
  refine ⟨actualSmallOriginalMomentSection_mem eta hPres S C P mu hEff hHalf J lambda,?_⟩
  change mu (actualSmallOriginalMomentSection eta hPres S C P mu hEff hHalf J lambda)-mu p∈Metric.ball 0 rad
  rw [actualSmallOriginalMomentSection_moment eta hPres S C P mu hEff hHalf J lambda]
  have he : mu p+lambda.val-mu p=lambda.val := by abel
  rw [he]
  exact lambda.property.2

/-- An actual OPEN subset of the genuine global original orbit quotient. -/
def actualLocalOrbitChartDomain : TopologicalSpace.Opens B :=
  ⟨pr '' (Vsmall : Set M),(actualOriginalOrbitProjection_open ψ) _ (Vsmall).isOpen⟩
local notation "W" => actualLocalOrbitChartDomain eta hPres S C P mu hEff hHalf J hMu

include hInv in
theorem actualLocalOrbitChartDomain_projection_iff (x : M) : pr x∈W ↔ x∈Vsmall := by
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨a,ha⟩ := (actualOriginalOrbitProjection_eq_iff ψ y x).mp he
    rw [← ha]
    exact actualSmallMomentDomain_invariant eta hPres S C P mu hEff hHalf J hMu hInv a y hy
  · intro hx
    exact ⟨x,hx,rfl⟩

include hInv in
theorem actualLocalOrbitChartDomain_base : pr p∈W :=
  ⟨p,actualSmallMomentDomain_contains_orbit eta hPres S C P mu hEff hHalf J hMu hInv ⟨1,ψ.one p⟩,rfl⟩

/-- Literal descended ORIGINAL moment coordinates. Well-definedness and
cone/ball membership are proved using actual representatives. -/
def actualLocalOrbitMomentCoordinates (q : W) : Target :=
  ⟨actualOriginalOrbitMoment ψ mu hInv q.val-mu p,by
    obtain ⟨x,hx⟩ := actualOriginalOrbitProjection_surjective ψ q.val
    have hxW : pr x∈W := hx.symm ▸ q.property
    have hxV := (actualLocalOrbitChartDomain_projection_iff eta hPres S C P mu hEff hHalf J hMu hInv x).mp hxW
    rw [← hx,actualOriginalOrbitMoment_projection]
    exact ⟨actualOriginalMomentImage_memCone eta hPres S C P mu hEff hHalf J x hxV.1,hxV.2⟩⟩

theorem actualLocalOrbitMomentCoordinates_continuous :
    Continuous (actualLocalOrbitMomentCoordinates eta hPres S C P mu hEff hHalf J hMu hInv) :=
  (((actualOriginalOrbitMoment_continuous ψ mu hInv hMu).comp continuous_subtype_val).sub continuous_const).subtype_mk _

/-- Actual inverse from the continuous original-M section and genuine
native original orbit projection, not a supplied quotient inverse. -/
def actualLocalOrbitMomentInverse (lambda : Target) : W :=
  ⟨pr (actualSmallOriginalMomentSection eta hPres S C P mu hEff hHalf J lambda),
    ⟨_,actualSmallOriginalMomentSection_mem_domain eta hPres S C P mu hEff hHalf J hMu lambda,rfl⟩⟩

theorem actualLocalOrbitMomentInverse_continuous :
    Continuous (actualLocalOrbitMomentInverse eta hPres S C P mu hEff hHalf J hMu) :=
  ((actualOriginalOrbitProjection_continuous ψ).comp
    (actualSmallOriginalMomentSection_continuous eta hPres S C P mu hEff hHalf J)).subtype_mk _

theorem actualLocalOrbitMomentCoordinates_right_inv (lambda : Target) :
    actualLocalOrbitMomentCoordinates eta hPres S C P mu hEff hHalf J hMu hInv
      (actualLocalOrbitMomentInverse eta hPres S C P mu hEff hHalf J hMu lambda)=lambda := by
  apply Subtype.ext
  change actualOriginalOrbitMoment ψ mu hInv
    (pr (actualSmallOriginalMomentSection eta hPres S C P mu hEff hHalf J lambda))-mu p=lambda.val
  rw [actualOriginalOrbitMoment_projection,actualSmallOriginalMomentSection_moment eta hPres S C P mu hEff hHalf J lambda]
  abel

theorem actualLocalOrbitMomentCoordinates_left_inv (q : W) :
    actualLocalOrbitMomentInverse eta hPres S C P mu hEff hHalf J hMu
      (actualLocalOrbitMomentCoordinates eta hPres S C P mu hEff hHalf J hMu hInv q)=q := by
  obtain ⟨x,hx⟩ := actualOriginalOrbitProjection_surjective ψ q.val
  have hxW : pr x∈W := hx.symm ▸ q.property
  have hxV := (actualLocalOrbitChartDomain_projection_iff eta hPres S C P mu hEff hHalf J hMu hInv x).mp hxW
  let lambda := actualLocalOrbitMomentCoordinates eta hPres S C P mu hEff hHalf J hMu hInv q
  let y := actualSmallOriginalMomentSection eta hPres S C P mu hEff hHalf J lambda
  have hy : y∈Vorig := actualSmallOriginalMomentSection_mem eta hPres S C P mu hEff hHalf J lambda
  have hm : mu y=mu x := by
    rw [actualSmallOriginalMomentSection_moment eta hPres S C P mu hEff hHalf J lambda]
    change mu p+(actualOriginalOrbitMoment ψ mu hInv q.val-mu p)=mu x
    rw [← hx,actualOriginalOrbitMoment_projection]
    abel
  have horbit := actualOriginalLocalMoment_eq_implies_G_orbit eta hPres S C P mu hEff hHalf J y x hy hxV.1 hm
  apply Subtype.ext
  change pr y=q.val
  exact ((actualOriginalOrbitProjection_eq_iff ψ y x).mpr horbit).trans hx

/-- TRUE local quotient chart, with actual quotient topology and an
actual convex cone∩ball target. Not a global moment/orbit equivalence. -/
def actualLocalConvexOrbitHomeomorph : W ≃ₜ Target where
  toFun := actualLocalOrbitMomentCoordinates eta hPres S C P mu hEff hHalf J hMu hInv
  invFun := actualLocalOrbitMomentInverse eta hPres S C P mu hEff hHalf J hMu
  left_inv := actualLocalOrbitMomentCoordinates_left_inv eta hPres S C P mu hEff hHalf J hMu hInv
  right_inv := actualLocalOrbitMomentCoordinates_right_inv eta hPres S C P mu hEff hHalf J hMu hInv
  continuous_toFun := actualLocalOrbitMomentCoordinates_continuous eta hPres S C P mu hEff hHalf J hMu hInv
  continuous_invFun := actualLocalOrbitMomentInverse_continuous eta hPres S C P mu hEff hHalf J hMu

theorem actualLocalConvexOrbitHomeomorph_formula (q : W) :
    (actualLocalConvexOrbitHomeomorph eta hPres S C P mu hEff hHalf J hMu hInv q).val=
      actualOriginalOrbitMoment ψ mu hInv q.val-mu p := rfl

end CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates
