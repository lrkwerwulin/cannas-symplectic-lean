import CannasHarness.Chapter28ActualNativeAngularWeights
import CannasHarness.Chapter28ActualEffectiveCanonicalSlice

/-! First genuine native inf-kernel bridge: vanishing on actual W forces
vanishing on the ENTIRE original tangent E. This is a differentiated
full-H fixed cotangent factor, not an assumption of inf faithfulness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28CanonicalInfinitesimalKernelPropagation
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28CanonicalOrbitCotangentFiber
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28CanonicalOrbitModelMoment
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28ActualHermitianKernelFamily
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28ActualNativeAngularWeights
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


variable [IsMulCommutative G]
local notation "hcN" => actualHermitianSliceUnitaryRepresentation_orbit_continuous eta hPres S
local notation "eN" => nativeTrueCharacterOrthonormalBasis rhoN hcN


omit [IsMulCommutative G] in
/-- Differentiate the actual fixed-vector equation, not a supplied
zero derivative. Includes every full-H component. -/
theorem actualInfinitesimal_kills_fullH_fixed_vector (v : E)
    (hv : ∀h : ↥(ψ.stabilizer p),stabilizerRepresentation ψ p h v=v) (b : K) :
    actualKernelIsotropyDerivative F b v=0 := by
  have hd := actualKernelIsotropyDerivative_apply_hasFDerivAt F v
  have hEq : (fun x : K ↦ actualKernelIsotropyOperators F x v)=(fun _ : K ↦ v) :=
    funext (fun x ↦ hv (actualKernelStabilizerPatch F x))
  have hj := hd.fderiv
  change fderiv ℝ (fun x : K ↦ actualKernelIsotropyOperators F x v) 0=_ at hj
  rw [hEq,(hasFDerivAt_const v (0 : K)).fderiv] at hj
  exact (congrArg (fun L : K→L[ℝ]E ↦ L b) hj).symm

include hPres in
/-- Genuine differentiated canonical decomposition, including the fixed
orbit AND transverse/cotangent factors; no whole-tangent zero premise. -/
theorem actualInfinitesimal_slice_kernel_forces_whole_native_zero (b : K)
    (hW : ∀w : S.W,actualKernelIsotropyDerivative F b w.val=0) :
    actualKernelIsotropyDerivative F b=0 := by
  let hn := canonicalMomentNondegenerate eta (p := p)
  let C := coordinates S hn
  have hSlice (w : S.W) : C (0,w)=w.val := by
    change canonicalTangentEquiv _ _ _ _ _ _ _ _ (0,w)=w.val
    rw [canonicalTangentEquiv_actual]
    simp
  have hFixed (x : ((mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range ×
      Module.Dual ℝ (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range)) :
      ∀h : ↥(ψ.stabilizer p),stabilizerRepresentation ψ p h (C (x,0))=C (x,0) := by
    intro h
    have he := coordinates_actual_H_equivariant S hn (originalFormBilinear eta.form) rfl
      (originalPointPreservation eta hPres) h (x,0)
    have hz : (⟨stabilizerRepresentation ψ p h (0 : S.W).val,S.slice_invariant h 0⟩ : S.W)=0 := by
      apply Subtype.ext
      exact map_zero (stabilizerRepresentation ψ p h)
    rw [hz] at he
    exact he
  apply ContinuousLinearMap.ext
  intro v
  let x := C.symm v
  have hx : C x=v := C.apply_symm_apply v
  have hSplit : x=(x.1,(0 : S.W))+((0 : _),x.2) := by
    apply Prod.ext <;>simp
  rw [← hx,hSplit,map_add,hSlice,map_add,
    actualInfinitesimal_kills_fullH_fixed_vector F _ (hFixed x.1) b,hW]
  simp

include hPres in
/-- Exact actual angular-Jacobian kernel is now the WHOLE original
infinitesimal kernel. Its triviality is still to be genuinely proved. -/
theorem actualAngularCoordinateJet_kernel_iff_whole_native_zero (b : K) :
    b∈(actualNativeAngularCoordinateJet eta hPres S F).ker ↔ actualKernelIsotropyDerivative F b=0 := by
  rw [actualNativeAngularCoordinateJet_kernel eta hPres S F]
  constructor
  · exact actualInfinitesimal_slice_kernel_forces_whole_native_zero eta hPres S F b
  · intro hA w
    rw [hA]
    rfl

end CannasHarness.Chapter28CanonicalInfinitesimalKernelPropagation
