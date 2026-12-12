import CannasHarness.Chapter28CanonicalAnnProductProjection
import CannasHarness.Chapter28OpenProductInclusion
import CannasHarness.Chapter28NativePullbackSmooth
import CannasHarness.Chapter28ActualProductCouplingTwoForm

/-! Actual source coupling in the SAME canonical normal coordinates,
constructed by native pullback of the achieved signed primitive, then d.
It is genuinely smooth/closed, with exact full tangent pullback formula.
Basicness, quotient kernel and downstairs symplectic form stay downstream. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalTransportedCouplingSource
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28OpenProductFiberTransport
open CannasHarness.Chapter28OpenProductInclusion
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28NativePullbackSmooth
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
local notation "Fiber" => (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W
local notation "X" => D×Fiber
local notation "Y" => D×N
local notation "IX" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local instance ambientCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local instance smallCharts : ChartedSpace X (G×annProductOpen S hn C T) :=
  inferInstanceAs (ChartedSpace (ModelProd D Fiber) (G×annProductOpen S hn C T))
local instance oldSourceCharts : ChartedSpace Y (G×normalOpen T) := associatedSourceChartedSpace T
local instance ambientManifold : IsManifold IX ∞ (G×Fiber) := by
  have h : IsManifold ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) ∞ (G×Fiber) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod
local instance oldSourceManifold : IsManifold IY ∞ (G×normalOpen T) := by
  have h : IsManifold ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ∞ (G×normalOpen T) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod

/-- Actual source-to-original-ann-product map through the true inverse
fiber transport. No arbitrary extension of an inverse chart is used. -/
def annAmbientInverse (z : G×normalOpen T) : G×Fiber :=
  annProductInclusion S hn C T ((annProductSourceHomeomorph S hn C T).symm z)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Genuine native smoothness of the actual inverse source map. -/
theorem annAmbientInverse_smooth : ContMDiff IY IX ∞ (annAmbientInverse S hn C T) := by
  have hI := openProductInclusion_smooth (D := D) (V := Fiber) (G := G) (annProductOpen S hn C T)
  have hP := annProductSource_inverse_smooth S hn C T
  have h := hI.comp hP
  convert! h using 1 <;> exact modelWithCornersSelf_prod

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Exact full native derivative is the actual inverse tangent map. -/
theorem annAmbientInverse_native_jet (z : G×normalOpen T) :
    (mfderiv IY IX (annAmbientInverse S hn C T) z : Y →L[ℝ] X) =
      (annProductTangent S hn).symm.toContinuousLinearMap := by
  have hI := openProductInclusion_smooth (D := D) (V := Fiber) (G := G) (annProductOpen S hn C T)
  have hP := annProductSource_inverse_smooth S hn C T
  have h := mfderiv_comp z (hI.mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))
  have hInvFn := linearProductHomeomorph_inverse_jet (D := D) (V := Fiber) (W := N) (G := G)
    (canonicalNormalFiberEquiv S hn) (normalOpen T)
  have hInv := hInvFn z
  have hId := openProductInclusion_jet (D := D) (V := Fiber) (G := G)
    (annProductOpen S hn C T) ((annProductSourceHomeomorph S hn C T).symm z)
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun A : Y →L[ℝ] X ↦ A v) h
  have hi := congrArg (fun A : X →L[ℝ] X ↦ A
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber))
      (annProductSourceHomeomorph S hn C T).symm z v)) hId
  have hBack := congrArg (fun A : Y →L[ℝ] X ↦ A v) hInv
  have hResult := hv.trans (hi.trans hBack)
  convert! hResult using 1

variable (F : ActualOrbitLocalFactorization ψ p)

/-- Actual native transported primitive, not a supplied source form. -/
def canonicalOldCouplingPrimitive : Form Y (G×normalOpen T) 1 :=
  Form.pullback (E := Y) (F := X) (annAmbientInverse S hn C T)
    (actualProductCouplingPrimitive S.W F B)

/-- Actual transported source coupling is the literal d of that primitive. -/
def canonicalOldCouplingTwoForm : Form Y (G×normalOpen T) 2 :=
  Form.exteriorDerivative (canonicalOldCouplingPrimitive S hn C T F)

/-- All-chart C-infinity of the actually constructed source primitive. -/
theorem canonicalOldCouplingPrimitive_smooth :
    Form.IsSmooth (canonicalOldCouplingPrimitive S hn C T F) :=
  native_pullback_smooth (annAmbientInverse S hn C T) (annAmbientInverse_smooth S hn C T)
    (actualProductCouplingPrimitive S.W F B) (actualProductCouplingPrimitive_smooth S.W F B S.slice_invariant)

/-- Actual native smoothness AND all-chart closedness of this source form. -/
theorem canonicalOldCouplingTwoForm_smooth_closed :
    Form.IsSmooth (canonicalOldCouplingTwoForm S hn C T F) ∧
      Form.IsClosed (canonicalOldCouplingTwoForm S hn C T F) :=
  ⟨exteriorDerivative_isSmooth _ (canonicalOldCouplingPrimitive_smooth S hn C T F),
    exteriorDerivative_isClosed _ (canonicalOldCouplingPrimitive_smooth S hn C T F)⟩

/-- Exact full source pullback, on all tangent directions, with the
constructed native inverse transport rather than an assumed comparison. -/
theorem canonicalOldCouplingTwoForm_formula (z : G×normalOpen T) :
    canonicalOldCouplingTwoForm S hn C T F z =
      (actualProductCouplingTwoForm S.W F B (annAmbientInverse S hn C T z)).compContinuousLinearMap
        (annProductTangent S hn).symm.toContinuousLinearMap := by
  have h := exteriorDerivative_pullback_onOpen (annAmbientInverse S hn C T) isOpen_univ
    (annAmbientInverse_smooth S hn C T).contMDiffOn (actualProductCouplingPrimitive S.W F B)
    (actualProductCouplingPrimitive_smooth S.W F B S.slice_invariant) z (mem_univ _)
  exact h.trans (congrArg (fun A : Y →L[ℝ] X ↦
    (actualProductCouplingTwoForm S.W F B (annAmbientInverse S hn C T z)).compContinuousLinearMap A)
    (annAmbientInverse_native_jet S hn C T z))

end CannasHarness.Chapter28CanonicalTransportedCouplingSource
