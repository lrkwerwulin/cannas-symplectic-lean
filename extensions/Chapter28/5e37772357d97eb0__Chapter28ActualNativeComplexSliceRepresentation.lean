import CannasHarness.Chapter28ActualInvariantSliceComplex
import CannasHarness.Chapter28NativeComplexModuleFromJ
import CannasHarness.Chapter28NativeToricSliceDimension

/-! GENUINE complex scalar action and faithful complex-linear FULL-H
representation on the original slice, with complex dimension equal to
the native stabilizer-kernel dimension in the toric case. No complex
module, spectral decomposition, character list or lattice basis is input.
The arbitrary original norm is NOT asserted to be complex-homogeneous. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeComplexSliceRepresentation
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28ActualEffectiveCanonicalSlice
open CannasHarness.Chapter28ActualInvariantSliceComplex
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeToricSliceDimension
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

@[implicit_reducible]
def actualSliceComplexModule : Module ℂ S.W :=
  nativeJComplexModule (actualSliceCompatibleJ eta S).toLinearMap (actualSliceCompatibleJ_square eta S)

/-- The original native derivative is complex-linear for the ACTUALLY
constructed J, not for a supplied character/coordinate model. -/
def actualNativeComplexSliceRepresentation :
    letI : Module ℂ S.W := actualSliceComplexModule eta S
    ↥(ψ.stabilizer p)→*(S.W≃ₗ[ℂ]S.W) := by
  letI : Module ℂ S.W := actualSliceComplexModule eta S
  exact {
    toFun h := nativeComplexLinearEquivOfCommutes (actualSliceCompatibleJ eta S).toLinearMap
      (actualSliceCompatibleJ_square eta S) (actualCanonicalSliceRepresentation eta S h).toLinearEquiv
      (actualSliceCompatibleJ_full_H eta hPres S h)
    map_one' := by
      apply LinearEquiv.ext
      intro w
      exact DFunLike.congr_fun (map_one (actualCanonicalSliceRepresentation eta S)) w
    map_mul' h k := by
      apply LinearEquiv.ext
      intro w
      exact DFunLike.congr_fun (map_mul (actualCanonicalSliceRepresentation eta S) h k) w }

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
/-- Exact native ORIGINAL derivative value after constructing complex scalars. -/
theorem actualNativeComplexSliceRepresentation_actual
    (h : ↥(ψ.stabilizer p)) (w : S.W) :
    letI : Module ℂ S.W := actualSliceComplexModule eta S
    (actualNativeComplexSliceRepresentation eta hPres S h w).val=
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action h.val) p w.val := rfl

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
/-- The constructed action of the genuine imaginary unit is EXACTLY J. -/
theorem actualSliceComplex_I_smul (w : S.W) :
    letI : Module ℂ S.W := actualSliceComplexModule eta S
    Complex.I•w=actualSliceCompatibleJ eta S w :=
  nativeJComplex_I_smul (actualSliceCompatibleJ eta S).toLinearMap (actualSliceCompatibleJ_square eta S) w

omit [FiniteDimensional ℝ D] in
include hPres in
/-- Full-H complex representation is faithful by ORIGINAL effective
connected geometry; no faithful character list or stabilizer torus
comparison is assumed. -/
theorem actual_effective_complexSliceRepresentation_injective [PreconnectedSpace M]
    (hEff : ∀ g : G,(∀ q : M,ψ.action g q=q)→g=1) :
    letI : Module ℂ S.W := actualSliceComplexModule eta S
    Function.Injective (actualNativeComplexSliceRepresentation eta hPres S) := by
  letI : Module ℂ S.W := actualSliceComplexModule eta S
  intro h k he
  apply actual_effective_sliceRepresentation_injective eta hPres S hEff
  apply ContinuousLinearEquiv.ext
  funext w
  exact DFunLike.congr_fun he w

omit [IsMulCommutative G] in
/-- EXACT complex vector-space dimension before decomposing into weights:
its dimension is the actual native stabilizer-kernel rank, derived
rather than assuming k one-dimensional weight lines or a lattice basis. -/
theorem actual_toric_complexSlice_dimension
    (hToric : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    letI : Module ℂ S.W := actualSliceComplexModule eta S
    Module.finrank ℂ S.W=Module.finrank ℝ (actualToricOrbitLinear ψ p).ker := by
  letI : Module ℂ S.W := actualSliceComplexModule eta S
  have hReal := actual_toric_slice_twice_native_kernel eta S hToric
  have hComplex : Module.finrank ℝ S.W=2*Module.finrank ℂ S.W :=
    nativeJComplex_finrank (actualSliceCompatibleJ eta S).toLinearMap (actualSliceCompatibleJ_square eta S)
  omega

end CannasHarness.Chapter28ActualNativeComplexSliceRepresentation
