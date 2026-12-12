import CannasHarness.Chapter28NativeOpenProductLeftMap

/-! Genuine LEFT original-G invariance of the actually constructed
coupling primitive and two-form; not the earlier balanced-H claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualCouplingLeftG
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28NativeParameterLiouville
open CannasHarness.Chapter28NativeProductLeftInvariance
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (F : ActualOrbitLocalFactorization ψ p) (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
local notation "Fiber" => (nativeKernelAnnihilator (ψ := ψ) (p := p))×W
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local instance productCharts : ChartedSpace X (G×Fiber) := nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local instance productManifold : IsManifold IX ∞ (G×Fiber) := by
  have h : IsManifold ((𝓘(ℝ,D)).prod 𝓘(ℝ,Fiber)) ∞ (G×Fiber) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod

omit [IsTopologicalGroup G] [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- All actual left-G elements preserve the literal signed primitive.
Neither membership in H nor original tensor invariance is an input. -/
theorem actualProductCouplingPrimitive_left_G (B : LinearMap.BilinForm ℝ E) (a : G) :
    Form.pullback (E := X) (F := X) (nativeProductLeftMap (S := Fiber) a)
      (actualProductCouplingPrimitive W F B) = actualProductCouplingPrimitive W F B := by
  have hK := nativeParameterLiouville_left_invariant (D := D) (S := Fiber) (E := E) (G := G)
    (nativeBilinContinuous B) (actualProductSliceProjection (ψ := ψ) (p := p) W) a
  have hA := nativeProductLeftPotential_left_invariant (D := D) (S := Fiber) (G := G)
    (actualProductMomentum F B W) a
  change Form.pullback (nativeProductLeftMap (S := Fiber) a) (actualProductSliceLiouville (ψ := ψ) (p := p) W B) =
    actualProductSliceLiouville (ψ := ψ) (p := p) W B at hK
  change Form.pullback (nativeProductLeftMap (S := Fiber) a) (actualProductCouplingPotential F W B) =
    actualProductCouplingPotential F W B at hA
  funext z
  apply ContinuousAlternatingMap.ext
  intro vs
  change Form.pullback (nativeProductLeftMap (S := Fiber) a) (actualProductSliceLiouville (ψ := ψ) (p := p) W B) z vs -
    Form.pullback (nativeProductLeftMap (S := Fiber) a) (actualProductCouplingPotential F W B) z vs =
      actualProductSliceLiouville (ψ := ψ) (p := p) W B z vs - actualProductCouplingPotential F W B z vs
  rw [hK,hA]

include hW in
/-- Genuine actual left-G invariance of the CONSTRUCTED full coupling
2-form, by native exterior naturality of its actual primitive. -/
theorem actualProductCouplingTwoForm_left_G (B : LinearMap.BilinForm ℝ E) (a : G) :
    Form.pullback (E := X) (F := X) (nativeProductLeftMap (S := Fiber) a)
      (actualProductCouplingTwoForm W F B) = actualProductCouplingTwoForm W F B := by
  have hP := actualProductCouplingPrimitive_left_G F W B a
  funext z
  have hNat := exteriorDerivative_pullback_onOpen (E := X) (F := X) (M := G×Fiber) (N := G×Fiber)
    (nativeProductLeftMap (S := Fiber) a) isOpen_univ (nativeProductLeftMap_smooth a).contMDiffOn
    (actualProductCouplingPrimitive W F B) (actualProductCouplingPrimitive_smooth W F B hW) z (mem_univ z)
  rw [hP] at hNat
  exact hNat.symm

end CannasHarness.Chapter28ActualCouplingLeftG
