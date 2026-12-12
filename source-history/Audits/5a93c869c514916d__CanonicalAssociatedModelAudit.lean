import CannasHarness.Chapter28RawCanonicalAssociatedModel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28ActualBalancedKernelRange
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalAnnProductQuotient
open CannasHarness.Chapter28CanonicalAnnKernelCurves
open CannasHarness.Chapter28CanonicalAnnKernelMatch
open CannasHarness.Chapter28CanonicalTransportedCouplingSource
open CannasHarness.Chapter28CanonicalTransportedCouplingSymmetry
open CannasHarness.Chapter28CanonicalCouplingBasic
open CannasHarness.Chapter28CanonicalAssociatedSymplecticModel
open CannasHarness.Chapter28CanonicalAnnSymplecticPullback
open CannasHarness.Chapter28RawCanonicalAssociatedModel

section Original
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} {B : LinearMap.BilinForm ℝ E}
  (S : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (T : ActualTopologicalAssociatedTube ψ p C)
local notation "N" => (S.W ⊔ S.T : Submodule ℝ E)
local notation "Fiber" => (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W
local notation "X" => D×Fiber
local notation "Y" => D×N
local instance oldSourceCharts : ChartedSpace Y (G×normalOpen T) := associatedSourceChartedSpace T
local instance smallCharts : ChartedSpace X (G×annProductOpen S hn C T) :=
  inferInstanceAs (ChartedSpace (ModelProd D Fiber) (G×annProductOpen S hn C T))
variable (F : ActualOrbitLocalFactorization ψ p) (R : UniformOrbitProduct T)
  (omega : M → LinearMap.BilinForm ℝ E) (hBp : omega p = B) (ha : B.IsAlt)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)

-- Genuine zero-containing domain, not a supplied source neighborhood.
example : (0 : Fiber) ∈ annProductOpen S hn C T := by
  change canonicalNormalFiberEquiv S hn 0 ∈ T.normalDomain
  rw [map_zero]
  exact T.normal_zero

example (h : ↥(ψ.stabilizer p)) (s : Fiber) :
    actualBalancedFiberMap S.W S.slice_invariant h s ∈ annProductOpen S hn C T ↔ s ∈ annProductOpen S hn C T :=
  annProductOpen_full_H S hn C T h s

example : Function.Surjective (annProductProjection S hn C T) :=
  annProductProjection_surjective S hn C T

example : letI := tubeChartedSpace T
    ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) 𝓘(ℝ,E) ∞ (annProductProjection S hn C T) :=
  annProductProjection_smooth S hn C T

example (z : G×annProductOpen S hn C T) : letI := tubeChartedSpace T
    Function.Surjective (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) 𝓘(ℝ,E)
      (annProductProjection S hn C T) z : X →L[ℝ] E) :=
  annProductProjection_native_surjective S hn C T R z

example (x y : G×annProductOpen S hn C T) :
    annProductProjection S hn C T x = annProductProjection S hn C T y ↔
      ∃ h : ↥(ψ.stabilizer p), y = annBalancedMap S hn C T h x :=
  annProductProjection_fiber S hn C T x y

example (x y : G×annProductOpen S hn C T) :
    (annProductRelation S hn C T) x y ↔
      ∃ h : ↥(ψ.stabilizer p), y = annBalancedMap S hn C T h x :=
  annProductRelation_actual S hn C T x y

example : Nonempty (AnnProductQuotient S hn C T ≃ₜ TubeQuotient T) :=
  ⟨annProductQuotientHomeomorph S hn C T⟩

example (b : nativeOrbitKernel (ψ := ψ) (p := p)) (z : G×annProductOpen S hn C T) :
    annProjectionDifferential S hn C T z
      (CannasHarness.Chapter28ActualBalancedKernelTangent.actualBalancedKernelTangent
        F S.W S.slice_invariant b (annProductInclusion S hn C T z)) = 0 :=
  annProjectionDifferential_balanced_zero F S hn C T b z

example (z : G×annProductOpen S hn C T) :
    (actualBalancedKernelLinear F S.W S.slice_invariant (annProductInclusion S hn C T z)).range =
      (annProjectionDifferential S hn C T z).ker :=
  actualBalanced_range_eq_annProjection_kernel F S hn C T R z

example (z : G×annProductOpen S hn C T) (u : X) :
    (∀ v : X, actualProductCouplingTwoForm S.W F B (annProductInclusion S hn C T z) ![u,v] = 0) ↔
      annProjectionDifferential S hn C T z u = 0 :=
  canonicalAnnCoupling_radical_iff F S hn C T omega hBp ha homega R z u

example (z : G×normalOpen T) (u : Y) :
    (∀ v : Y, canonicalOldCouplingTwoForm S hn C T F z ![u,v] = 0) ↔ projectionDifferential T z u = 0 :=
  canonicalOldCoupling_radical_iff S hn C T F omega hBp ha homega R z u

example : NativeBasicTwo T (canonicalOldCouplingTwoForm S hn C T F) :=
  canonicalOldCoupling_basic S hn C T F omega hBp ha homega R

example : Form.IsSmooth (canonicalOldCouplingTwoForm S hn C T F) ∧
    Form.IsClosed (canonicalOldCouplingTwoForm S hn C T F) :=
  canonicalOldCouplingTwoForm_smooth_closed S hn C T F

example (h : ↥(ψ.stabilizer p)) : Form.pullback (E := Y) (F := Y) (CannasHarness.Chapter28ActualRelativeLiftBasic.nativeAssociatedMap T h)
    (canonicalOldCouplingTwoForm S hn C T F) = canonicalOldCouplingTwoForm S hn C T F :=
  canonicalOldCouplingTwoForm_full_H S hn C T F omega hBp homega h

example : letI := tubeChartedSpace T
    letI := tube_isManifold T
    Nonempty (SymplecticForm E (TubeQuotient T)) :=
  ⟨canonicalAssociatedSymplecticForm S hn C T F omega hBp ha homega R⟩

example : letI := tubeChartedSpace T
    letI := tube_isManifold T
    Form.pullback (E := X) (F := E) (annProductProjection S hn C T)
      (canonicalAssociatedSymplecticForm S hn C T F omega hBp ha homega R).form =
        fun z ↦ actualProductCouplingTwoForm S.W F B (annProductInclusion S hn C T z) :=
  canonicalAssociatedSymplecticForm_ann_pullback S hn C T F omega hBp ha homega R

example (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hBeta : letI := tubeChartedSpace T
      Form.pullback (E := X) (F := E) (annProductProjection S hn C T) beta =
        fun z ↦ actualProductCouplingTwoForm S.W F B (annProductInclusion S hn C T z)) :
    letI := tubeChartedSpace T
    letI := tube_isManifold T
    beta = (canonicalAssociatedSymplecticForm S hn C T F omega hBp ha homega R).form :=
  canonicalAssociatedSymplecticForm_ann_unique S hn C T F omega hBp ha homega R beta hBeta

-- Crucial strict entry: no S, C, T, R, source tensor, H atlas, basicness,
-- quotient-kernel equality or model equivalence appears among its INPUTS.
example (ψ0 : SmoothAction D G E M) (p0 : M)
    (omega0 : M → LinearMap.BilinForm ℝ E) (ha0 : (omega0 p0).IsAlt) (hn0 : (omega0 p0).Nondegenerate)
    (homega0 : ∀ (g : G) (u v : E), omega0 (ψ0.action g p0)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ0.action g) p0 u)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ0.action g) p0 v) = omega0 p0 u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p0)
    (hinv : ∀ a (g : G), Hμ a (ψ0.action g p0) = Hμ a p0)
    (hHam : ∀ (a : D) (v : E), omega0 p0 (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ0.action g p0) 1 a) v =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p0 v) :
    ∃ (S0 : ActualCanonicalOrbitFiber ψ0 p0 (omega0 p0))
      (C0 : ActualStabilizerTransverseChart ψ0 p0
        (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ0.action g p0) 1).range (S0.W ⊔ S0.T))
      (T0 : ActualTopologicalAssociatedTube ψ0 p0 C0) (R0 : UniformOrbitProduct T0),
      letI := tubeChartedSpace T0
      letI := tube_isManifold T0
      ∃ Ω : SymplecticForm E (TubeQuotient T0),
        Form.pullback (E := D×((nativeKernelAnnihilator (ψ := ψ0) (p := p0))×S0.W))
          (F := E) (annProductProjection S0 hn0 C0 T0) Ω.form =
            fun z ↦ actualProductCouplingTwoForm S0.W R0.factorization (omega0 p0) (annProductInclusion S0 hn0 C0 T0 z) :=
  exists_raw_canonical_associated_symplectic_model ψ0 p0 omega0 ha0 hn0 homega0 Hμ hdμ hinv hHam
end Original
#print axioms CannasHarness.Chapter28CanonicalAnnKernelCurves.annKernelCurve_inclusion
#print axioms CannasHarness.Chapter28CanonicalAnnKernelCurves.annProductInclusion_injective
#print axioms CannasHarness.Chapter28CanonicalAnnKernelCurves.annKernelCurve_zero
#print axioms CannasHarness.Chapter28CanonicalAnnKernelCurves.annKernelCurve_smoothAt
#print axioms CannasHarness.Chapter28CanonicalAnnKernelCurves.annKernelCurve_native_jet
#print axioms CannasHarness.Chapter28CanonicalAnnKernelCurves.annProjectionDifferential_balanced_zero
#print axioms CannasHarness.Chapter28CanonicalAnnKernelMatch.finite_submodules_eq_of_le_finrank
#print axioms CannasHarness.Chapter28CanonicalAnnKernelMatch.annProjectionDifferential_kernel_finrank
#print axioms CannasHarness.Chapter28CanonicalAnnKernelMatch.actualBalanced_range_le_annProjection_kernel
#print axioms CannasHarness.Chapter28CanonicalAnnKernelMatch.actualBalanced_range_eq_annProjection_kernel
#print axioms CannasHarness.Chapter28CanonicalAnnKernelMatch.canonicalAnnCoupling_radical_iff
#print axioms CannasHarness.Chapter28CanonicalAnnProductProjection.annProductSource_smooth
#print axioms CannasHarness.Chapter28CanonicalAnnProductProjection.annProductSource_inverse_smooth
#print axioms CannasHarness.Chapter28CanonicalAnnProductProjection.annProductSource_native_jet
#print axioms CannasHarness.Chapter28CanonicalAnnProductProjection.annProductProjection_smooth
#print axioms CannasHarness.Chapter28CanonicalAnnProductProjection.annProductProjection_surjective
#print axioms CannasHarness.Chapter28CanonicalAnnProductProjection.annProductProjection_native_jet
#print axioms CannasHarness.Chapter28CanonicalAnnProductProjection.annProductProjection_native_surjective
#print axioms CannasHarness.Chapter28CanonicalAnnProductQuotient.annFiber_transport_full_H
#print axioms CannasHarness.Chapter28CanonicalAnnProductQuotient.annProductOpen_full_H
#print axioms CannasHarness.Chapter28CanonicalAnnProductQuotient.annBalancedMap_inclusion
#print axioms CannasHarness.Chapter28CanonicalAnnProductQuotient.annBalancedMap_transport
#print axioms CannasHarness.Chapter28CanonicalAnnProductQuotient.annBalancedMap_projection
#print axioms CannasHarness.Chapter28CanonicalAnnProductQuotient.annProductProjection_fiber
#print axioms CannasHarness.Chapter28CanonicalAnnProductQuotient.annProductRelation_actual
#print axioms CannasHarness.Chapter28CanonicalAnnProductQuotient.annProductQuotientHomeomorph_representative
#print axioms CannasHarness.Chapter28CanonicalAnnSymplecticPullback.annAmbientInverse_source
#print axioms CannasHarness.Chapter28CanonicalAnnSymplecticPullback.canonicalTransportedCoupling_source_pullback
#print axioms CannasHarness.Chapter28CanonicalAnnSymplecticPullback.canonicalAssociatedSymplecticForm_ann_pullback
#print axioms CannasHarness.Chapter28CanonicalAnnSymplecticPullback.canonicalAssociatedSymplecticForm_ann_unique
#print axioms CannasHarness.Chapter28CanonicalAssociatedSymplecticModel.canonicalOldCoupling_smoothOn_univ
#print axioms CannasHarness.Chapter28CanonicalAssociatedSymplecticModel.canonicalAssociatedSymplecticForm_pullback
#print axioms CannasHarness.Chapter28CanonicalCouplingBasic.tensorTwo_radical_precomp_iff
#print axioms CannasHarness.Chapter28CanonicalCouplingBasic.annProjection_inverse_frame
#print axioms CannasHarness.Chapter28CanonicalCouplingBasic.canonicalOldCoupling_radical_iff
#print axioms CannasHarness.Chapter28CanonicalCouplingBasic.canonicalOldCoupling_basic
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.annAmbientInverse_smooth
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.annAmbientInverse_native_jet
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.canonicalOldCouplingPrimitive_smooth
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.canonicalOldCouplingTwoForm_smooth_closed
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.canonicalOldCouplingTwoForm_formula
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSymmetry.annAmbientInverse_full_H
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSymmetry.nativeAssociatedMap_self_smooth
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSymmetry.canonicalOldCouplingPrimitive_full_H
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSymmetry.canonicalOldCouplingTwoForm_full_H
#print axioms CannasHarness.Chapter28NativePullbackSmooth.native_pullback_smooth
#print axioms CannasHarness.Chapter28NativePullbackSmooth.native_pullback_closed
#print axioms CannasHarness.Chapter28OpenLinearFiberTransport.nativeOpen_val_jet
#print axioms CannasHarness.Chapter28OpenLinearFiberTransport.linearOpenHomeomorph_smooth
#print axioms CannasHarness.Chapter28OpenLinearFiberTransport.linearOpenHomeomorph_inverse_smooth
#print axioms CannasHarness.Chapter28OpenLinearFiberTransport.linearOpenHomeomorph_jet
#print axioms CannasHarness.Chapter28OpenProductFiberTransport.linearProductHomeomorph_smooth
#print axioms CannasHarness.Chapter28OpenProductFiberTransport.linearProductHomeomorph_inverse_smooth
#print axioms CannasHarness.Chapter28OpenProductFiberTransport.linearProductHomeomorph_jet
#print axioms CannasHarness.Chapter28OpenProductInclusion.openProductInclusion_smooth
#print axioms CannasHarness.Chapter28OpenProductInclusion.openProductInclusion_jet
#print axioms CannasHarness.Chapter28OpenProductInclusion.linearProductHomeomorph_inverse_jet
#print axioms CannasHarness.Chapter28RawCanonicalAssociatedModel.exists_raw_canonical_associated_symplectic_model
#print axioms CannasHarness.Chapter28CanonicalAnnKernelCurves.annProjectionDifferential
#print axioms CannasHarness.Chapter28CanonicalAnnKernelCurves.annKernelCurve
#print axioms CannasHarness.Chapter28CanonicalAnnProductProjection.annProductOpen
#print axioms CannasHarness.Chapter28CanonicalAnnProductProjection.annProductSourceHomeomorph
#print axioms CannasHarness.Chapter28CanonicalAnnProductProjection.annProductInclusion
#print axioms CannasHarness.Chapter28CanonicalAnnProductProjection.annProductProjection
#print axioms CannasHarness.Chapter28CanonicalAnnProductProjection.annProductTangent
#print axioms CannasHarness.Chapter28CanonicalAnnProductQuotient.annBalancedMap
#print axioms CannasHarness.Chapter28CanonicalAnnProductQuotient.annProductRelation
#print axioms CannasHarness.Chapter28CanonicalAnnProductQuotient.annProductQuotientHomeomorph
#print axioms CannasHarness.Chapter28CanonicalAssociatedSymplecticModel.canonicalAssociatedSymplecticForm
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.annAmbientInverse
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.canonicalOldCouplingPrimitive
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.canonicalOldCouplingTwoForm
#print axioms CannasHarness.Chapter28OpenLinearFiberTransport.linearPreimageOpen
#print axioms CannasHarness.Chapter28OpenLinearFiberTransport.linearOpenHomeomorph
#print axioms CannasHarness.Chapter28OpenProductFiberTransport.linearProductHomeomorph
#print axioms CannasHarness.Chapter28OpenProductFiberTransport.linearProductTangent
#print axioms CannasHarness.Chapter28OpenProductInclusion.openProductInclusion
#print axioms CannasHarness.Chapter28CanonicalAnnKernelCurves.ambientCharts
#print axioms CannasHarness.Chapter28CanonicalAnnSymplecticPullback.smallCharts
#print axioms CannasHarness.Chapter28CanonicalAnnSymplecticPullback.oldSourceCharts
#print axioms CannasHarness.Chapter28CanonicalAssociatedSymplecticModel.oldSourceCharts
#print axioms CannasHarness.Chapter28CanonicalCouplingBasic.oldSourceCharts
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.ambientCharts
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.smallCharts
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.oldSourceCharts
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.ambientManifold
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSource.oldSourceManifold
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSymmetry.ambientCharts
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSymmetry.oldSourceCharts
#print axioms CannasHarness.Chapter28CanonicalTransportedCouplingSymmetry.oldSourceManifold
#print axioms CannasHarness.Chapter28RawCanonicalAssociatedModel.annSourceCharts
