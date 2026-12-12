import CannasHarness.Chapter28ActualCharacterNativeFullRank
import CannasHarness.Chapter28CircleProductOpenImage

/-! Actual full stabilizer is a PRODUCT CIRCLE GROUP, derived only
after genuine native infinitesimal kernel elimination/full rank/local
inverse. Actual positive-real coordinate window is constructed, so no
open image or connected stabilizer is supplied. Integral periods/lattice
calibration and the actual local moment cone remain separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualFullStabilizerProductTorus
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualNativeAngularWeights
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28NativeCharacterCoordinates
open CannasHarness.Chapter28ActualCharacterNativeFullRank
open CannasHarness.Chapter28CircleProductOpenImage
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



/-- Actual entire-H genuine continuous character-coordinate hom. -/
def actualOrthonormalCharacterHom : ↥(ψ.stabilizer p)→ₜ*(Fin (Module.finrank ℂ N)→Circle) :=
  nativeCharacterCoordinateHom rhoN (nativeOrthonormalCharacterDecomposition rhoN hcN)

def actualCharacterRealParts (b : K) : Fin (Module.finrank ℂ N)→ℝ :=
  fun i ↦ (actualNativeOrthonormalCharacter eta hPres S i (actualKernelStabilizerPatch F b) : ℂ).re

def actualPositiveCharacterWindow : Set K := actualKernelPatchWindow F ∩
  (actualCharacterRealParts eta hPres S F) ⁻¹' {x : Fin (Module.finrank ℂ N)→ℝ | ∀i,0<x i}

theorem actualPositiveCharacterWindow_open : IsOpen (actualPositiveCharacterWindow eta hPres S F) := by
  have hSmooth : ContDiffOn ℝ ∞ (actualCharacterRealParts eta hPres S F) (actualKernelPatchWindow F) := by
    apply contDiffOn_pi.mpr
    intro i
    exact Complex.reCLM.contDiff.comp_contDiffOn (actualOrthonormalCharacter_smoothOn eta hPres S F i)
  have hPos : IsOpen {x : Fin (Module.finrank ℂ N)→ℝ | ∀i,0<x i} := by
    have hEq : {x : Fin (Module.finrank ℂ N)→ℝ | ∀i,0<x i}=
        ⋂i : Fin (Module.finrank ℂ N),{x : Fin (Module.finrank ℂ N)→ℝ | 0<x i} := by ext x;simp
    rw [hEq]
    exact isOpen_iInter_of_finite (fun i ↦ isOpen_lt continuous_const (continuous_apply i))
  exact hSmooth.continuousOn.isOpen_inter_preimage (actualKernelPatchWindow_open F) hPos

theorem actualPositiveCharacterWindow_zero : (0 : K)∈actualPositiveCharacterWindow eta hPres S F := by
  refine ⟨actualKernelPatchWindow_zero F,?_⟩
  intro i
  change (0 : ℝ)<(actualNativeOrthonormalCharacter eta hPres S i (actualKernelStabilizerPatch F 0) : ℂ).re
  rw [actualKernelStabilizerPatch_zero,map_one,Circle.coe_one]
  exact zero_lt_one

theorem actualPositiveCharacterWindow_positive (b : K) (hb : b∈actualPositiveCharacterWindow eta hPres S F) :
    nativeCircleProductPositive (actualOrthonormalCharacterHom eta hPres S (actualKernelStabilizerPatch F b)) :=
  hb.2

variable [FiniteDimensional ℝ D] [PreconnectedSpace M]

/-- Actual native real local inverse, shrunk to a CONSTRUCTED positive
real part character window inside the genuine original K patch. -/
def actualPositiveImaginaryCharacterChart
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    OpenPartialHomeomorph K (Fin (Module.finrank ℂ N)→ℝ) :=
  (actualImaginaryCharacterLocalChart eta hPres S F hEff hHalf).restrOpen
    (actualPositiveCharacterWindow eta hPres S F) (actualPositiveCharacterWindow_open eta hPres S F)

theorem actualPositiveImaginaryCharacterChart_zero_mem
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    (0 : K)∈(actualPositiveImaginaryCharacterChart eta hPres S F hEff hHalf).source :=
  ⟨actualImaginaryCharacterLocalChart_zero_mem eta hPres S F hEff hHalf,
    actualPositiveCharacterWindow_zero eta hPres S F⟩

/-- The ACTUAL full-H character map has FULL product-circle image.
No connectedness/openness/full rank is a premise: all are derived from
the original effective toric action and actual native constructions. -/
theorem actualFullStabilizerCharacterHom_surjective
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    Function.Surjective (actualOrthonormalCharacterHom eta hPres S) := by
  obtain ⟨F0⟩ := exists_actual_original_orbit_local_factorization ψ p
  let e := actualPositiveImaginaryCharacterChart eta hPres S F0 hEff hHalf
  have h0 : (0 : K)∈e.source := actualPositiveImaginaryCharacterChart_zero_mem eta hPres S F0 hEff hHalf
  have he0 : e 0=0 := actualImaginaryCharacterCoordinates_zero eta hPres S F0
  have hTarget : (0 : Fin (Module.finrank ℂ N)→ℝ)∈e.target := by
    have h := e.map_source h0
    rw [he0] at h
    exact h
  apply nativeCircleProduct_surjective_of_actual_local_im_chart
    (actualOrthonormalCharacterHom eta hPres S) (actualKernelStabilizerPatch F0) e _ _ hTarget
  · intro b _hb
    rfl
  · intro b hb
    exact actualPositiveCharacterWindow_positive eta hPres S F0 b hb.2

omit [FiniteDimensional ℝ D] in
theorem actualFullStabilizerCharacterHom_injective
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1) :
    Function.Injective (actualOrthonormalCharacterHom eta hPres S) :=
  nativeCharacterCoordinates_injective rhoN (nativeOrthonormalCharacterDecomposition rhoN hcN)
    (actualHermitianSliceUnitaryRepresentation_faithful eta hPres S hEff)

/-- An actual topological GROUP equivalence, not an arbitrary dimension
isomorphism or a supplied stabilizer-torus comparison. -/
def actualFullStabilizerProductMulEquiv
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    ↥(ψ.stabilizer p)≃*(Fin (Module.finrank ℂ N)→Circle) :=
  MulEquiv.ofBijective (actualOrthonormalCharacterHom eta hPres S).toMonoidHom
    ⟨actualFullStabilizerCharacterHom_injective eta hPres S hEff,
      actualFullStabilizerCharacterHom_surjective eta hPres S hEff hHalf⟩

def actualFullStabilizerProductHomeomorph
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    ↥(ψ.stabilizer p)≃ₜ(Fin (Module.finrank ℂ N)→Circle) :=
  ((actualOrthonormalCharacterHom eta hPres S).continuous.isClosedEmbedding
    (actualFullStabilizerCharacterHom_injective eta hPres S hEff)).isEmbedding.toHomeomorphOfSurjective
    (actualFullStabilizerCharacterHom_surjective eta hPres S hEff hHalf)

theorem actualFullStabilizerProductMulEquiv_apply
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) (h : ↥(ψ.stabilizer p)) :
    actualFullStabilizerProductMulEquiv eta hPres S hEff hHalf h=
      actualOrthonormalCharacterHom eta hPres S h := rfl

theorem actualFullStabilizerProductHomeomorph_apply
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) (h : ↥(ψ.stabilizer p)) :
    actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf h=
      actualOrthonormalCharacterHom eta hPres S h := rfl

include eta hPres S in
/-- Connectedness of actual full H is a CONCLUSION of the proved
full product-circle homeomorphism. No finite component was omitted. -/
theorem actual_full_stabilizer_connected
    (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) : ConnectedSpace ↥(ψ.stabilizer p) :=
  (actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf).symm.surjective.connectedSpace
    (actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf).symm.continuous

end CannasHarness.Chapter28ActualFullStabilizerProductTorus
