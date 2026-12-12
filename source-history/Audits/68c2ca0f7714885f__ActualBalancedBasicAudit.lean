import CannasHarness.Chapter28RawActualBalancedBasicCoupling
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualCouplingTwoFormSymmetry
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeUnitInverseCurve
open CannasHarness.Chapter28ActualKernelSliceCurve
open CannasHarness.Chapter28ActualBalancedKernelTangent
open CannasHarness.Chapter28ActualCouplingPrimitiveHorizontal
open CannasHarness.Chapter28ActualBalancedChartCylinder
open CannasHarness.Chapter28ActualClosedCouplingHorizontal
open CannasHarness.Chapter28RawActualBalancedBasicCoupling

section GenuineOriginalGroup
variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
--1. Actual multiplication jet, no finite-dimensionality or abelian hypothesis.
example (a b : D) :
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) (fun z : G×G ↦ z.1*z.2) (1,1) : (D×D) →L[ℝ] D) (a,b) = a+b :=
  native_multiplication_unit_jet (D := D) (G := G) a b
--2. Actual inverse curve, not an assumed linear inversion formula.
example (c : ℝ → G) (h0 : c 0 = 1) (hD : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) c 0) (g : G) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (fun t ↦ g*(c t)⁻¹) 0 (1 : ℝ) =
      -nativeLeftTangent (D := D) g (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) c 0 (1 : ℝ)) :=
  native_translated_inverse_curve_jet (D := D) (G := G) c h0 hD g
end GenuineOriginalGroup

section NativeActualCurve
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  (ψ : SmoothAction D G E M) (p : M) (F : ActualOrbitLocalFactorization ψ p)
  (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "X" => D×Fiber
local instance (priority := 100) nativeCurveCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
--3. A true real open window and joint operator-derived slice regularity are outputs.
example (b : nativeOrbitKernel (ψ := ψ) (p := p)) (w : W) :
    IsOpen (actualKernelCurveTimeWindow F b) ∧ (0 : ℝ) ∈ actualKernelCurveTimeWindow F b ∧
      ContDiffOn ℝ ∞ (actualKernelSliceCurve F W hW b w) (actualKernelCurveTimeWindow F b) :=
  ⟨actualKernelCurveTimeWindow_open F b,actualKernelCurveTimeWindow_zero F b,
    actualKernelSliceCurve_smoothOn F W hW b w⟩
--4. Native W derivative is the actual differentiated operator, not supplied matching.
example (b : nativeOrbitKernel (ψ := ψ) (p := p)) (w : W) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,W) (actualKernelSliceCurve F W hW b w) 0 (1 : ℝ) =
      actualInfinitesimalSlice F W hW b w := actualKernelSliceCurve_native_jet F W hW b w
--5. True balanced H-orbit source curve, with its actual starting point and native smoothness.
example (b : nativeOrbitKernel (ψ := ψ) (p := p)) (z : G×Fiber) :
    actualBalancedKernelCurve F W hW b z 0 = z ∧
      ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,X) ∞ (actualBalancedKernelCurve F W hW b z) 0 :=
  ⟨actualBalancedKernelCurve_zero F W hW b z,actualBalancedKernelCurve_smoothAt F W hW b z⟩
--6. Literal original tangent tuple, including the inverse-action minus sign and zero covector slot.
example (b : nativeOrbitKernel (ψ := ψ) (p := p)) (z : G×Fiber) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,X) (actualBalancedKernelCurve F W hW b z) 0 (1 : ℝ) =
      (-nativeLeftTangent (D := D) z.1 b.val,(0,actualInfinitesimalSlice F W hW b z.2.2)) :=
  actualBalancedKernelCurve_native_jet F W hW b z
end NativeActualCurve

section ActualClosedSource
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  (ψ : SmoothAction D G E M) (p : M) (F : ActualOrbitLocalFactorization ψ p)
  (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "X" => D×Fiber
local instance (priority := 100) actualClosedCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
omit [IsMulCommutative G] in
--7. Exact primitive cancellation on the actual balanced tangent, no supplied horizontality.
example (B : LinearMap.BilinForm ℝ E) (ha : B.IsAlt)
    (b : nativeOrbitKernel (ψ := ψ) (p := p)) (z : G×Fiber) :
    actualProductCouplingPrimitive W F B z ![actualBalancedKernelTangent F W hW b z] = 0 :=
  actualProductCouplingPrimitive_vertical F W hW B ha b z
omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
--8. Native joint cylinder regularity on the true open time/chart region, not a continuity substitute.
example (b : nativeOrbitKernel (ψ := ψ) (p := p)) (z : G×Fiber) :
    IsOpen (actualBalancedChartCylinderDomain F W b z) ∧
      ContMDiffOn 𝓘(ℝ,ℝ×X) 𝓘(ℝ,X) ∞ (actualBalancedChartCylinder F W hW b z)
        (actualBalancedChartCylinderDomain F W b z) :=
  ⟨actualBalancedChartCylinderDomain_open F W b z,actualBalancedChartCylinder_smoothOn F W hW b z⟩
omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
--9. The actual native time jet of the genuine cylinder equals the genuine orbit-curve tangent.
example (b : nativeOrbitKernel (ψ := ψ) (p := p)) (z : G×Fiber)
    (y : X) (hy : y ∈ (chartAt X z).target) :
    (mfderiv 𝓘(ℝ,ℝ×X) 𝓘(ℝ,X) (actualBalancedChartCylinder F W hW b z) (0,y) : (ℝ×X) →L[ℝ] X) (1,0) =
      actualBalancedKernelTangent F W hW b ((chartAt X z).symm y) :=
  actualBalancedChartCylinder_time F W hW b z y hy
--10. Full Omega horizontality, all source points and ambient tangents, not only along a section.
example (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (b : nativeOrbitKernel (ψ := ψ) (p := p)) (z : G×Fiber) (v : X) :
    actualProductCouplingTwoForm W F (omega p) z ![actualBalancedKernelTangent F W hW b z,v] = 0 :=
  actualProductCouplingTwoForm_vertical F W hW omega ha homega b z v
--11. Actual full-H curve and actual native derivative appear literally in the tested endpoint.
example (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (b : nativeOrbitKernel (ψ := ψ) (p := p)) (z : G×Fiber) (v : X) :
    actualBalancedKernelCurve F W hW b z 0 = z ∧
      actualProductCouplingTwoForm W F (omega p) z
        ![mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,X) (actualBalancedKernelCurve F W hW b z) 0 (1 : ℝ),v] = 0 :=
  actualProductCouplingTwoForm_actual_H_curve F W hW omega ha homega b z v
end ActualClosedSource

section RawHamiltonian
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
--12. Original data ONLY. Native F, W, curves, tuple, closed form, full-H invariance and nullness are outputs.
example
    (ψ : SmoothAction D G E M) (p : M)
    (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt IE 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), omega p (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv IE 𝓘(ℝ,ℝ) (Hμ a) p v) :
    ∃ (F : ActualOrbitLocalFactorization ψ p) (S : ActualCanonicalOrbitFiber ψ p (omega p)),
      letI := nativeProductChartedSpace (D := D) (G := G)
        (S := (nativeKernelAnnihilator (ψ := ψ) (p := p)) × S.W)
      Form.IsSmooth (actualProductCouplingTwoForm S.W F (omega p)) ∧
      Form.IsClosed (actualProductCouplingTwoForm S.W F (omega p)) ∧
      (∀ h : ↥(ψ.stabilizer p),
        Form.pullback (actualBalancedSourceMap S.W S.slice_invariant h)
          (actualProductCouplingTwoForm S.W F (omega p)) = actualProductCouplingTwoForm S.W F (omega p)) ∧
      (∀ (b : nativeOrbitKernel (ψ := ψ) (p := p))
          (z : G×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W)),
        actualBalancedKernelCurve F S.W S.slice_invariant b z 0 = z ∧
        ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W)) ∞
          (actualBalancedKernelCurve F S.W S.slice_invariant b z) 0 ∧
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W))
          (actualBalancedKernelCurve F S.W S.slice_invariant b z) 0 (1 : ℝ) =
            actualBalancedKernelTangent F S.W S.slice_invariant b z ∧
        (∀ v : D×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W),
          actualProductCouplingTwoForm S.W F (omega p) z
            ![actualBalancedKernelTangent F S.W S.slice_invariant b z,v] = 0)) :=
  exists_raw_actual_balanced_basic_coupling ψ p omega ha hn homega Hμ hdμ hinv hHam
end RawHamiltonian

#print axioms CannasHarness.Chapter28ActualBalancedChartCylinder.actualInverseChart_parameter
#print axioms CannasHarness.Chapter28ActualBalancedChartCylinder.actualBalancedChartCylinderDomain_open
#print axioms CannasHarness.Chapter28ActualBalancedChartCylinder.actualBalancedChartCylinder_smoothOn
#print axioms CannasHarness.Chapter28ActualBalancedChartCylinder.actualBalancedChartCylinder_time
#print axioms CannasHarness.Chapter28ActualBalancedChartCylinder.actualBalancedChartCylinder_spatial
#print axioms CannasHarness.Chapter28ActualBalancedKernelTangent.actualBalancedKernelCurve_zero
#print axioms CannasHarness.Chapter28ActualBalancedKernelTangent.actualBalancedKernelCurve_smoothAt
#print axioms CannasHarness.Chapter28ActualBalancedKernelTangent.actualBalancedKernelCurve_native_jet
#print axioms CannasHarness.Chapter28ActualClosedCouplingHorizontal.actualProductCouplingTwoForm_vertical
#print axioms CannasHarness.Chapter28ActualClosedCouplingHorizontal.actualProductCouplingTwoForm_actual_H_curve
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.actualBalancedPrimitiveCylinder_smoothOn
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.actualBalancedPrimitiveCylinder_horizontal
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.actualBalancedPrimitiveCylinder_vertical_zero
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.actualBalancedPrimitiveCylinder_horizontal_deriv_zero
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.actualBalancedPrimitiveCylinder_vertical_exterior_zero
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.actualBalancedPrimitiveCylinder_exterior_zero
#print axioms CannasHarness.Chapter28ActualCouplingPrimitiveHorizontal.actualProductSliceLiouville_vertical
#print axioms CannasHarness.Chapter28ActualCouplingPrimitiveHorizontal.actualProductCouplingPrimitive_vertical
#print axioms CannasHarness.Chapter28ActualCouplingPrimitiveHorizontal.actualProductCouplingPrimitive_actual_H_curve
#print axioms CannasHarness.Chapter28ActualKernelSliceCurve.actualKernelCurveTimeWindow_open
#print axioms CannasHarness.Chapter28ActualKernelSliceCurve.actualKernelCurveTimeWindow_zero
#print axioms CannasHarness.Chapter28ActualKernelSliceCurve.actualKernelCurve_smoothOn_window
#print axioms CannasHarness.Chapter28ActualKernelSliceCurve.actualSliceFamily_smoothOn
#print axioms CannasHarness.Chapter28ActualKernelSliceCurve.actualKernelSliceCurve_smoothOn
#print axioms CannasHarness.Chapter28ActualKernelSliceCurve.actualKernelSliceCurve_native_jet
#print axioms CannasHarness.Chapter28NativeUnitInverseCurve.native_multiplication_unit_jet
#print axioms CannasHarness.Chapter28NativeUnitInverseCurve.native_inverse_curve_jet
#print axioms CannasHarness.Chapter28NativeUnitInverseCurve.native_translated_inverse_curve_jet
#print axioms CannasHarness.Chapter28RawActualBalancedBasicCoupling.exists_raw_actual_balanced_basic_coupling
#print axioms CannasHarness.Chapter28ActualBalancedChartCylinder.actualBalancedChartCylinder
#print axioms CannasHarness.Chapter28ActualBalancedChartCylinder.actualBalancedChartCylinderDomain
#print axioms CannasHarness.Chapter28ActualBalancedKernelTangent.actualBalancedKernelCurve
#print axioms CannasHarness.Chapter28ActualBalancedKernelTangent.actualBalancedKernelTangent
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.actualBalancedPrimitiveCylinder
#print axioms CannasHarness.Chapter28ActualKernelSliceCurve.actualKernelCurveTimeWindow
#print axioms CannasHarness.Chapter28ActualKernelSliceCurve.actualKernelSliceCurve
#print axioms CannasHarness.Chapter28ActualBalancedChartCylinder.productCharts
#print axioms CannasHarness.Chapter28ActualBalancedChartCylinder.productManifold
#print axioms CannasHarness.Chapter28ActualBalancedKernelTangent.productCharts
#print axioms CannasHarness.Chapter28ActualClosedCouplingHorizontal.productCharts
#print axioms CannasHarness.Chapter28ActualClosedCouplingHorizontal.productManifold
#print axioms CannasHarness.Chapter28ActualClosedCouplingHorizontal.cylinderTensorNorm
#print axioms CannasHarness.Chapter28ActualClosedCouplingHorizontal.cylinderTensorSpace
#print axioms CannasHarness.Chapter28ActualClosedCouplingHorizontal.spatialTensorNorm
#print axioms CannasHarness.Chapter28ActualClosedCouplingHorizontal.spatialTensorSpace
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.productCharts
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.productManifold
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.cylinderTensorNorm
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.cylinderTensorSpace
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.spatialTensorNorm
#print axioms CannasHarness.Chapter28ActualCouplingCylinderBasic.spatialTensorSpace
#print axioms CannasHarness.Chapter28ActualCouplingPrimitiveHorizontal.productCharts
