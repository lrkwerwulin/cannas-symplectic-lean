import CannasHarness.Chapter28NativeInfinitesimalFaithfulness
import CannasHarness.Chapter28ActualHermitianSliceCharacters
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Actual native character Jacobian injection from the genuinely proved
infinitesimal faithfulness, then toric dimension gives true bijection.
The original Im(character) map has an actual local inverse/open real
image. Circle product open/full image is a distinct next topological step. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualCharacterNativeFullRank
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28ActualNativeAngularWeights
open CannasHarness.Chapter28CanonicalInfinitesimalKernelPropagation
open CannasHarness.Chapter28NativeInfinitesimalFaithfulness
open CannasHarness.Chapter28ActualHermitianSliceCharacters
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


/-- Literal imaginary parts of the actual full-H characters in the
constructed original native stabilizer patch, not selected linear data. -/
def actualImaginaryCharacterCoordinates (b : K) : Fin (Module.finrank ℂ N)→ℝ :=
  fun i ↦ (actualNativeOrthonormalCharacter eta hPres S i (actualKernelStabilizerPatch F b) : ℂ).im

theorem actualImaginaryCharacterCoordinates_smoothOn :
    ContDiffOn ℝ ∞ (actualImaginaryCharacterCoordinates eta hPres S F) (actualKernelPatchWindow F) := by
  apply contDiffOn_pi.mpr
  intro i
  exact Complex.imCLM.contDiff.comp_contDiffOn (actualOrthonormalCharacter_smoothOn eta hPres S F i)

theorem actualImaginaryCharacterCoordinates_hasFDerivAt :
    HasFDerivAt (actualImaginaryCharacterCoordinates eta hPres S F)
      (actualNativeAngularCoordinateJet eta hPres S F) 0 := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact Complex.imCLM.hasFDerivAt.comp 0 (actualOrthonormalCharacter_hasFDerivAt eta hPres S F i)

theorem actualImaginaryCharacterCoordinates_zero :
    actualImaginaryCharacterCoordinates eta hPres S F 0=0 := by
  funext i
  change (actualNativeOrthonormalCharacter eta hPres S i (actualKernelStabilizerPatch F 0) : ℂ).im=0
  rw [actualKernelStabilizerPatch_zero,map_one,Circle.coe_one]
  rfl

variable [FiniteDimensional ℝ D] [PreconnectedSpace M]

theorem actualNativeAngularCoordinateJet_injective
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1) :
    Function.Injective (actualNativeAngularCoordinateJet eta hPres S F) := by
  apply (LinearMap.ker_eq_bot).mp
  apply bot_unique
  intro b hb
  rw [Submodule.mem_bot]
  exact actual_native_isotropy_infinitesimal_kernel_trivial F hEff b
    ((actualAngularCoordinateJet_kernel_iff_whole_native_zero eta hPres S F b).mp hb)

theorem actualNativeAngularCoordinateJet_bijective
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    Function.Bijective (actualNativeAngularCoordinateJet eta hPres S F) := by
  have hk : Module.finrank ℝ K=Module.finrank ℂ N :=
    (actualHermitianSlice_toric_dimension eta S hHalf).symm
  have hd : Module.finrank ℝ K=Module.finrank ℝ (Fin (Module.finrank ℂ N)→ℝ) := by
    simpa using hk
  have hi := actualNativeAngularCoordinateJet_injective eta hPres S F hEff
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

/-- Actual derivative isomorphism, obtained AFTER genuine native kernel
proof, not inserted as a premise or guessed from topological dimension. -/
def actualNativeAngularDerivativeEquiv
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    K≃L[ℝ](Fin (Module.finrank ℂ N)→ℝ) :=
  (LinearEquiv.ofBijective (actualNativeAngularCoordinateJet eta hPres S F).toLinearMap
    (actualNativeAngularCoordinateJet_bijective eta hPres S F hEff hHalf)).toContinuousLinearEquiv

/-- Real open local coordinate image from the ACTUAL nonlinear
Im(character) function. This is not yet a full Circle-product image claim. -/
def actualImaginaryCharacterLocalChart
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    OpenPartialHomeomorph K (Fin (Module.finrank ℂ N)→ℝ) := by
  letI : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hs : ContDiffAt ℝ ∞ (actualImaginaryCharacterCoordinates eta hPres S F) 0 :=
    ((actualImaginaryCharacterCoordinates_smoothOn eta hPres S F) 0 (actualKernelPatchWindow_zero F)).contDiffAt
      ((actualKernelPatchWindow_open F).mem_nhds (actualKernelPatchWindow_zero F))
  let A := actualNativeAngularDerivativeEquiv eta hPres S F hEff hHalf
  have hd : HasFDerivAt (actualImaginaryCharacterCoordinates eta hPres S F) (A : K→L[ℝ](Fin (Module.finrank ℂ N)→ℝ)) 0 :=
    actualImaginaryCharacterCoordinates_hasFDerivAt eta hPres S F
  exact hs.toOpenPartialHomeomorph (actualImaginaryCharacterCoordinates eta hPres S F) hd (by simp)

theorem actualImaginaryCharacterLocalChart_formula
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    (actualImaginaryCharacterLocalChart eta hPres S F hEff hHalf : K→Fin (Module.finrank ℂ N)→ℝ)=
      actualImaginaryCharacterCoordinates eta hPres S F := rfl

theorem actualImaginaryCharacterLocalChart_zero_mem
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    (0 : K)∈(actualImaginaryCharacterLocalChart eta hPres S F hEff hHalf).source := by
  unfold actualImaginaryCharacterLocalChart
  exact ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

end CannasHarness.Chapter28ActualCharacterNativeFullRank
