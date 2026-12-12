import CannasHarness.Chapter28OpenProductFiberTransport
import CannasHarness.Chapter28RawSameCanonicalFiberTransport
import CannasHarness.Chapter28ActualClosedBasicReduction

/-! The actual ann(K)-product open source and native projection to the
UNCHANGED same-canonical associated quotient. Actual source transport,
projection smoothness and native split rank are derived. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28OpenLinearFiberTransport
open CannasHarness.Chapter28OpenProductFiberTransport
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} {B : LinearMap.BilinForm ℝ E}
  (S : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (T : ActualTopologicalAssociatedTube ψ p C)
local notation "N" => (S.W ⊔ S.T : Submodule ℝ E)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×S.W
local notation "X" => D×Fiber
local notation "Y" => D×N
local notation "IX" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- True smaller open model fiber, pulled back from the actual tube
normal domain through the constructed SAME canonical normal isomorphism. -/
def annProductOpen : TopologicalSpace.Opens Fiber :=
  ⟨{s | canonicalNormalFiberEquiv S hn s ∈ T.normalDomain},
    T.normal_open.preimage (canonicalNormalFiberEquiv S hn).continuous⟩

/-- Genuine original-G product equivalence of the actual smaller domains. -/
def annProductSourceHomeomorph :
    (G×annProductOpen S hn C T) ≃ₜ G×normalOpen T := by
  have h := linearProductHomeomorph (V := Fiber) (W := N) (G := G)
    (canonicalNormalFiberEquiv S hn) (normalOpen T)
  exact h

/-- Literal original ambient ann-product representative. -/
def annProductInclusion (z : G×annProductOpen S hn C T) : G×Fiber := (z.1,z.2.val)

/-- Actual representative-to-old-quotient projection in ann coordinates.
The exact full-H fiber relation is established separately downstream. -/
def annProductProjection (z : G×annProductOpen S hn C T) : TubeQuotient T :=
  tubeProjection T (annProductSourceHomeomorph S hn C T z)

/-- Actual transported native tangent isomorphism, identity on original G. -/
def annProductTangent : X ≃L[ℝ] Y :=
  (ContinuousLinearEquiv.refl ℝ D).prodCongr (canonicalNormalFiberEquiv S hn)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Native forward smoothness, not merely source homeomorphism. -/
theorem annProductSource_smooth :
    ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ∞
      (annProductSourceHomeomorph S hn C T) :=
by
  have h := linearProductHomeomorph_smooth (D := D) (V := Fiber) (W := N) (G := G)
    (canonicalNormalFiberEquiv S hn) (normalOpen T)
  exact h

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem annProductSource_inverse_smooth :
    ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) ∞
      (annProductSourceHomeomorph S hn C T).symm :=
by
  have h := linearProductHomeomorph_inverse_smooth (D := D) (V := Fiber) (W := N) (G := G)
    (canonicalNormalFiberEquiv S hn) (normalOpen T)
  exact h

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Exact original native full source differential. -/
theorem annProductSource_native_jet (z : G×annProductOpen S hn C T) :
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,N))
      (annProductSourceHomeomorph S hn C T) z : X →L[ℝ] Y) =
        (annProductTangent S hn).toContinuousLinearMap :=
by
  have h := linearProductHomeomorph_jet (D := D) (V := Fiber) (W := N) (G := G)
    (canonicalNormalFiberEquiv S hn) (normalOpen T)
  exact h z

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Genuine native C-infinity of the actual ann-product quotient map. -/
theorem annProductProjection_smooth :
    letI := tubeChartedSpace T
    ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) 𝓘(ℝ,E) ∞ (annProductProjection S hn C T) := by
  letI := tubeChartedSpace T
  exact (tubeProjection_smooth T).comp (annProductSource_smooth S hn C T)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Actual representative surjectivity, not a supplied quotient map. -/
theorem annProductProjection_surjective : Function.Surjective (annProductProjection S hn C T) := by
  intro q
  obtain ⟨z,rfl⟩ := Quotient.exists_rep q
  refine ⟨(annProductSourceHomeomorph S hn C T).symm z,?_⟩
  change tubeProjection T ((annProductSourceHomeomorph S hn C T)
    ((annProductSourceHomeomorph S hn C T).symm z)) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Actual ann-projection differential is the old native projection
composed with the exactly constructed full tangent equivalence. -/
theorem annProductProjection_native_jet (z : G×annProductOpen S hn C T) (v : X) :
    letI := tubeChartedSpace T
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) 𝓘(ℝ,E) (annProductProjection S hn C T) z : X →L[ℝ] E) v =
      projectionDifferential T (annProductSourceHomeomorph S hn C T z) (annProductTangent S hn v) := by
  letI := tubeChartedSpace T
  have h := mfderiv_comp z ((tubeProjection_smooth T).mdifferentiableAt (by simp))
    ((annProductSource_smooth S hn C T).mdifferentiableAt (by simp))
  have hv := congrArg (fun A : X →L[ℝ] E ↦ A v) h
  have hJ := congrArg (fun A : X →L[ℝ] Y ↦ A v) (annProductSource_native_jet S hn C T z)
  change (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) 𝓘(ℝ,E) (annProductProjection S hn C T) z : X →L[ℝ] E) v =
    projectionDifferential T (annProductSourceHomeomorph S hn C T z)
      (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,N))
        (annProductSourceHomeomorph S hn C T) z v) at hv
  exact hv.trans (congrArg (projectionDifferential T (annProductSourceHomeomorph S hn C T z)) hJ)

omit [IsTopologicalGroup G] [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Split-surjective old native projection supplies surjectivity in the
NEW ann-product coordinates through the actual inverse tangent map. -/
theorem annProductProjection_native_surjective (R : UniformOrbitProduct T)
    (z : G×annProductOpen S hn C T) :
    letI := tubeChartedSpace T
    Function.Surjective (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) 𝓘(ℝ,E)
      (annProductProjection S hn C T) z : X →L[ℝ] E) := by
  letI := tubeChartedSpace T
  intro u
  obtain ⟨w,hw⟩ := tubeProjection_native_surjective T R (annProductSourceHomeomorph S hn C T z) u
  refine ⟨(annProductTangent S hn).symm w,?_⟩
  have h := annProductProjection_native_jet S hn C T z ((annProductTangent S hn).symm w)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.trans hw

end CannasHarness.Chapter28CanonicalAnnProductProjection
