import CannasHarness.Chapter28CanonicalTransportedCouplingSource
import CannasHarness.Chapter28CanonicalAnnProductQuotient
import CannasHarness.Chapter28ActualCouplingTwoFormSymmetry

/-! Actual full-H invariance of the CONSTRUCTED source coupling after
correct canonical fiber transport. It is derived from actual map
conjugacy and native exterior naturality, not assumed as basicness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalTransportedCouplingSymmetry
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28ActualCouplingTwoFormSymmetry
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualRelativeLiftBasic
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28BasicDescentRegularity
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalAnnProductQuotient
open CannasHarness.Chapter28CanonicalTransportedCouplingSource
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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
local notation "IX" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local instance ambientCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local instance oldSourceCharts : ChartedSpace Y (G×normalOpen T) := associatedSourceChartedSpace T
local instance oldSourceManifold : IsManifold IY ∞ (G×normalOpen T) := by
  have h : IsManifold ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ∞ (G×normalOpen T) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod

omit [IsMulCommutative G] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Literal source conjugacy includes the ambient inclusion, not only
agreement of quotient classes. -/
theorem annAmbientInverse_full_H (h : ↥(ψ.stabilizer p)) (z : G×normalOpen T) :
    annAmbientInverse S hn C T (nativeAssociatedMap T h z) =
      actualBalancedSourceMap S.W S.slice_invariant h (annAmbientInverse S hn C T z) := by
  let e := annProductSourceHomeomorph S hn C T
  have hConj := annBalancedMap_transport S hn C T h (e.symm z)
  have hForward : e (annBalancedMap S hn C T h (e.symm z)) = nativeAssociatedMap T h z :=
    hConj.trans (congrArg (nativeAssociatedMap T h) (e.apply_symm_apply z))
  have hInverse : e.symm (nativeAssociatedMap T h z) = annBalancedMap S hn C T h (e.symm z) :=
    (congrArg e.symm hForward).symm.trans (e.symm_apply_apply _)
  exact (congrArg (annProductInclusion S hn C T) hInverse).trans
    (annBalancedMap_inclusion S hn C T h (e.symm z))

omit [IsMulCommutative G] [IsTopologicalGroup G] [CompactSpace G]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Native original fixed-H map smoothness in the same self-model tag. -/
theorem nativeAssociatedMap_self_smooth (h : ↥(ψ.stabilizer p)) :
    ContMDiff IY IY ∞ (nativeAssociatedMap T h) := by
  have hh := nativeAssociatedMap_smooth T h
  convert! hh using 1 <;> exact modelWithCornersSelf_prod

variable (F : ActualOrbitLocalFactorization ψ p)

/-- ACTUAL transported primitive is invariant under every full-H map;
no invariant-source-form witness is supplied. -/
theorem canonicalOldCouplingPrimitive_full_H
    (omega : M → LinearMap.BilinForm ℝ E) (hBp : omega p = B)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (h : ↥(ψ.stabilizer p)) :
    Form.pullback (E := Y) (F := Y) (nativeAssociatedMap T h)
      (canonicalOldCouplingPrimitive S hn C T F) = canonicalOldCouplingPrimitive S hn C T F := by
  have hA := nativeAssociatedMap_self_smooth S C T h
  have hPhi := annAmbientInverse_smooth S hn C T
  have hB := actualBalancedSourceMap_smooth S.W S.slice_invariant h
  have hBeta := actualProductCouplingPrimitive_full_H S.W S.slice_invariant F omega homega h
  rw [hBp] at hBeta
  have hConj : annAmbientInverse S hn C T ∘ nativeAssociatedMap T h =
      actualBalancedSourceMap S.W S.slice_invariant h ∘ annAmbientInverse S hn C T :=
    funext (annAmbientInverse_full_H S hn C T h)
  funext z
  have h1 := tensor_pullback_comp_at (E := Y) (F := Y) (V := X)
    (nativeAssociatedMap T h) (annAmbientInverse S hn C T) (actualProductCouplingPrimitive S.W F B) z
    (hA.mdifferentiableAt (by simp)) (hPhi.mdifferentiableAt (by simp))
  have h2 := tensor_pullback_comp_at (E := Y) (F := X) (V := X)
    (annAmbientInverse S hn C T) (actualBalancedSourceMap S.W S.slice_invariant h)
    (actualProductCouplingPrimitive S.W F B) z
    (hPhi.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))
  rw [hBeta] at h2
  exact h1.trans ((congrArg (fun f : G×normalOpen T → G×Fiber ↦
    Form.pullback (E := Y) (F := X) f (actualProductCouplingPrimitive S.W F B) z) hConj).trans h2.symm)

/-- Genuine actual full-H invariance of d of the constructed transported
primitive, by native exterior naturality. -/
theorem canonicalOldCouplingTwoForm_full_H
    (omega : M → LinearMap.BilinForm ℝ E) (hBp : omega p = B)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
    (h : ↥(ψ.stabilizer p)) :
    Form.pullback (E := Y) (F := Y) (nativeAssociatedMap T h)
      (canonicalOldCouplingTwoForm S hn C T F) = canonicalOldCouplingTwoForm S hn C T F := by
  have hP := canonicalOldCouplingPrimitive_full_H S hn C T F omega hBp homega h
  funext z
  have hNat := exteriorDerivative_pullback_onOpen (nativeAssociatedMap T h) isOpen_univ
    (nativeAssociatedMap_self_smooth S C T h).contMDiffOn (canonicalOldCouplingPrimitive S hn C T F)
    (canonicalOldCouplingPrimitive_smooth S hn C T F) z (mem_univ _)
  rw [hP] at hNat
  exact hNat.symm

end CannasHarness.Chapter28CanonicalTransportedCouplingSymmetry
