import CannasHarness.Chapter28NativeRayleighAngularJets
import CannasHarness.Chapter28ActualHermitianUnitarySlice
import CannasHarness.Chapter28ActualIsotropyKernelDerivative
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Native C∞ family on the original stabilizer kernel. The temporary
analytic projection merely extracts the already invariant actual W;
its value disappears from the exact ambient derivative receipt. No
Lie atlas on H or faithful-infinitesimal representation is presumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualHermitianKernelFamily
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
  (F : ActualOrbitLocalFactorization ψ p)
local notation "N" => NativeHermitianModel (actualSliceHermitianData eta S)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "rhoN" => actualHermitianSliceUnitaryRepresentation eta hPres S

def actualHermitianSliceInclude : N→L[ℝ]E :=
  S.W.subtypeL.comp (nativeHermitianModelRealContinuousEquiv (actualSliceHermitianData eta S)).toContinuousLinearMap

/-- Constructed analytic extraction, not a claim that the old kernel
projection was orthogonal or that any integer lattice has been chosen. -/
def actualHermitianSliceExtract : E→L[ℝ]N := by
  letI : CompleteSpace S.W := FiniteDimensional.complete ℝ S.W
  exact (nativeHermitianModelRealContinuousEquiv (actualSliceHermitianData eta S)).symm.toContinuousLinearMap.comp
    S.W.orthogonalProjectionOnto

theorem actualHermitianSliceExtract_include (v : N) :
    actualHermitianSliceExtract eta S (actualHermitianSliceInclude eta S v)=v := by
  change (nativeHermitianModelRealContinuousEquiv (actualSliceHermitianData eta S)).symm
    (S.W.orthogonalProjectionOnto v.down.val)=v
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

/-- Actual original native family, transported to the true Hermitian
model with its proved real topology, not to an arbitrary new action. -/
def actualHermitianKernelOperators (b : K) : N→L[ℝ]N :=
  (actualHermitianSliceExtract eta S).comp
    ((actualKernelIsotropyOperators F b).comp (actualHermitianSliceInclude eta S))

theorem actualHermitianKernelOperators_family (b : K) (v : N) :
    actualHermitianKernelOperators eta S F b v=rhoN (actualKernelStabilizerPatch F b) v := by
  change actualHermitianSliceExtract eta S
    (actualKernelIsotropyOperators F b (actualHermitianSliceInclude eta S v))=_
  have he : actualKernelIsotropyOperators F b (actualHermitianSliceInclude eta S v)=
      actualHermitianSliceInclude eta S (rhoN (actualKernelStabilizerPatch F b) v) :=
    (actualHermitianSliceUnitaryRepresentation_native eta hPres S (actualKernelStabilizerPatch F b) v).symm
  rw [he,actualHermitianSliceExtract_include]

/-- Actual native operator-norm C∞ on the true open K-parameter window. -/
theorem actualHermitianKernelOperators_smoothOn :
    ContDiffOn ℝ ∞ (actualHermitianKernelOperators eta S F) (actualKernelPatchWindow F) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  exact (actualHermitianSliceExtract eta S).contDiff.comp_contDiffOn
    ((actualKernelIsotropyOperators_smoothOn F).clm_apply contDiffOn_const)

theorem actualHermitianKernelOperators_smoothAt :
    ContDiffAt ℝ ∞ (actualHermitianKernelOperators eta S F) 0 :=
  ((actualHermitianKernelOperators_smoothOn eta S F) 0 (actualKernelPatchWindow_zero F)).contDiffAt
    ((actualKernelPatchWindow_open F).mem_nhds (actualKernelPatchWindow_zero F))

def actualHermitianKernelDerivative : K→L[ℝ](N→L[ℝ]N) :=
  fderiv ℝ (actualHermitianKernelOperators eta S F) 0

theorem actualHermitianKernelDerivative_hasFDerivAt :
    HasFDerivAt (actualHermitianKernelOperators eta S F) (actualHermitianKernelDerivative eta S F) 0 :=
  ((actualHermitianKernelOperators_smoothAt eta S F).differentiableAt (by simp)).hasFDerivAt

include hPres in
/-- EXACT original ambient derivative comparison. The temporary
extraction/projection has disappeared; this is the unchanged original
native isotropy derivative of the literal b∈ker(dOrbit_1). -/
theorem actualHermitianKernelDerivative_native (b : K) (v : N) :
    actualHermitianSliceInclude eta S (actualHermitianKernelDerivative eta S F b v)=
      actualKernelIsotropyDerivative F b v.down.val := by
  have hM := (ContinuousLinearMap.apply ℝ N v).hasFDerivAt.comp 0
    (actualHermitianKernelDerivative_hasFDerivAt eta S F)
  have hL := (actualHermitianSliceInclude eta S).hasFDerivAt.comp 0 hM
  have hR := actualKernelIsotropyDerivative_apply_hasFDerivAt F v.down.val
  have hEq : (fun x ↦ actualHermitianSliceInclude eta S (actualHermitianKernelOperators eta S F x v))=
      (fun x ↦ actualKernelIsotropyOperators F x v.down.val) := by
    funext x
    rw [actualHermitianKernelOperators_family eta hPres S F]
    exact actualHermitianSliceUnitaryRepresentation_native eta hPres S (actualKernelStabilizerPatch F x) v
  have hj := hL.fderiv
  change fderiv ℝ (fun x ↦ actualHermitianSliceInclude eta S (actualHermitianKernelOperators eta S F x v)) 0=_ at hj
  rw [hEq,hR.fderiv] at hj
  exact (congrArg (fun L : K→L[ℝ]E ↦ L b) hj).symm

end CannasHarness.Chapter28ActualHermitianKernelFamily
