import CannasHarness.Chapter28ActualNativeStabilizerExponential
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Range
/-! The TRUE period-one kernel lattice of the constructed actual native
one-parameter group. Derive its exact integer parametrization and Z-basis;
no integral basis, lattice rank or primitivity is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualNativePeriodLattice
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
open CannasHarness.Chapter28ActualFullStabilizerProductTorus
open CannasHarness.Chapter28ActualCircleProductPeriods
open CannasHarness.Chapter28ActualNativeStabilizerExponential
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




variable [FiniteDimensional ℝ D] [PreconnectedSpace M]
  (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
  (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E)




local notation "A" => actualNativeAngularDerivativeEquiv eta hPres S F hEff hHalf
local notation "Q" => (Fin (Module.finrank ℂ N)→ℝ)

def actualNativePeriodRealCoordinates : K≃ₗ[ℝ]Q :=
  (A).toLinearEquiv.trans
    (LinearEquiv.smulOfNeZero ℝ Q (2*Real.pi) (ne_of_gt Real.two_pi_pos)).symm

theorem actualNativePeriodRealCoordinates_inverse_angular (x : Q) :
    actualNativeAngularCoordinateJet eta hPres S F
      ((actualNativePeriodRealCoordinates eta hPres S F hEff hHalf).symm x)=(2*Real.pi)•x := by
  change (A) ((A).symm ((2*Real.pi)•x))=(2*Real.pi)•x
  exact (A).apply_symm_apply _

def actualNativePeriodRealBasis : Basis (Fin (Module.finrank ℂ N)) ℝ K :=
  (Pi.basisFun ℝ (Fin (Module.finrank ℂ N))).map
    (actualNativePeriodRealCoordinates eta hPres S F hEff hHalf).symm

def actualNativeStabilizerExponentialAddHom : K→+Additive ↥(ψ.stabilizer p) where
  toFun b := Additive.ofMul (actualNativeStabilizerExponential eta hPres S F hEff hHalf b)
  map_zero' := actualNativeStabilizerExponential_zero eta hPres S F hEff hHalf
  map_add' := actualNativeStabilizerExponential_add eta hPres S F hEff hHalf

/-- Literal unit-time return kernel in the ORIGINAL native tangent K. -/
def actualNativePeriodLattice : AddSubgroup K :=
  (actualNativeStabilizerExponentialAddHom eta hPres S F hEff hHalf).ker

theorem mem_actualNativePeriodLattice_iff (b : K) :
    b∈actualNativePeriodLattice eta hPres S F hEff hHalf ↔
    actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b 1=1 := by
  change actualNativeStabilizerExponential eta hPres S F hEff hHalf b=1 ↔
    actualNativeStabilizerExponential eta hPres S F hEff hHalf ((1 : ℝ)•b)=1
  rw [one_smul]

/-- Explicit integer vectors in the original native tangent, from the
proved actual angular derivative inverse and true 2π normalization. -/
def actualNativeIntegerPeriodEmbedding : (Fin (Module.finrank ℂ N)→ℤ)→+K where
  toFun m := (actualNativePeriodRealCoordinates eta hPres S F hEff hHalf).symm (fun i ↦ (m i : ℝ))
  map_zero' := by
    simp only [Pi.zero_apply,Int.cast_zero]
    exact (actualNativePeriodRealCoordinates eta hPres S F hEff hHalf).symm.map_zero
  map_add' m n := by
    rw [← map_add]
    congr 1
    funext i
    exact Int.cast_add (m i) (n i)

theorem actualNativeIntegerPeriodEmbedding_angular (m : Fin (Module.finrank ℂ N)→ℤ) :
    actualNativeAngularCoordinateJet eta hPres S F
      (actualNativeIntegerPeriodEmbedding eta hPres S F hEff hHalf m)=
      (2*Real.pi)•(fun i ↦ (m i : ℝ)) :=
  actualNativePeriodRealCoordinates_inverse_angular eta hPres S F hEff hHalf _

theorem actualNativeIntegerPeriodEmbedding_injective :
    Function.Injective (actualNativeIntegerPeriodEmbedding eta hPres S F hEff hHalf) := by
  intro m n h
  have he : (fun i ↦ (m i : ℝ))=(fun i ↦ (n i : ℝ)) :=
    (actualNativePeriodRealCoordinates eta hPres S F hEff hHalf).symm.injective h
  funext i
  exact Int.cast_injective (congrFun he i)

theorem actualNativeIntegerPeriodEmbedding_range :
    (actualNativeIntegerPeriodEmbedding eta hPres S F hEff hHalf).range=
      actualNativePeriodLattice eta hPres S F hEff hHalf := by
  ext b
  change (∃m,actualNativeIntegerPeriodEmbedding eta hPres S F hEff hHalf m=b) ↔
    actualNativeStabilizerExponential eta hPres S F hEff hHalf b=1
  rw [actualNativeStabilizerExponential_one_iff]
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨m,fun i ↦ congrFun (actualNativeIntegerPeriodEmbedding_angular eta hPres S F hEff hHalf m) i⟩
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    apply actualNativeAngularCoordinateJet_injective eta hPres S F hEff
    rw [actualNativeIntegerPeriodEmbedding_angular]
    funext i
    exact (hm i).symm

def actualNativeIntegerPeriodIntoLattice :
    (Fin (Module.finrank ℂ N)→ℤ)→+↥(actualNativePeriodLattice eta hPres S F hEff hHalf) :=
  (actualNativeIntegerPeriodEmbedding eta hPres S F hEff hHalf).codRestrict
    (actualNativePeriodLattice eta hPres S F hEff hHalf) (fun m ↦ by
      rw [← actualNativeIntegerPeriodEmbedding_range eta hPres S F hEff hHalf]
      exact ⟨m,rfl⟩)

def actualNativeIntegerPeriodEquiv :
    (Fin (Module.finrank ℂ N)→ℤ)≃+↥(actualNativePeriodLattice eta hPres S F hEff hHalf) :=
  AddEquiv.ofBijective (actualNativeIntegerPeriodIntoLattice eta hPres S F hEff hHalf) ⟨by
    intro m n h
    exact actualNativeIntegerPeriodEmbedding_injective eta hPres S F hEff hHalf (congrArg Subtype.val h),by
    intro b
    have hb : b.val∈(actualNativeIntegerPeriodEmbedding eta hPres S F hEff hHalf).range := by
      rw [actualNativeIntegerPeriodEmbedding_range eta hPres S F hEff hHalf]
      exact b.property
    obtain ⟨m,hm⟩ := hb
    exact ⟨m,Subtype.ext hm⟩⟩

/-- A genuine integral Z-basis of the FULL true unit-period lattice,
not an assumed real basis or a list of possibly nonprimitive weights. -/
def actualNativeIntegralPeriodBasis :
    Basis (Fin (Module.finrank ℂ N)) ℤ (actualNativePeriodLattice eta hPres S F hEff hHalf) :=
  (Pi.basisFun ℤ (Fin (Module.finrank ℂ N))).map
    (actualNativeIntegerPeriodEquiv eta hPres S F hEff hHalf).toIntLinearEquiv

theorem actualNativePeriodRealBasis_angular (i j : Fin (Module.finrank ℂ N)) :
    actualNativeAngularCoordinateJet eta hPres S F
      (actualNativePeriodRealBasis eta hPres S F hEff hHalf i) j=
      if i=j then 2*Real.pi else 0 := by
  have h := congrFun (actualNativePeriodRealCoordinates_inverse_angular eta hPres S F hEff hHalf
    (Pi.basisFun ℝ (Fin (Module.finrank ℂ N)) i)) j
  simpa [actualNativePeriodRealBasis,Pi.basisFun_apply,Pi.single_apply,eq_comm] using h

theorem actualNativeIntegralPeriodBasis_val (i : Fin (Module.finrank ℂ N)) :
    (actualNativeIntegralPeriodBasis eta hPres S F hEff hHalf i).val=
      actualNativePeriodRealBasis eta hPres S F hEff hHalf i := by
  change (actualNativePeriodRealCoordinates eta hPres S F hEff hHalf).symm
      (fun j ↦ (Pi.basisFun ℤ (Fin (Module.finrank ℂ N)) i j : ℝ))=
    (actualNativePeriodRealCoordinates eta hPres S F hEff hHalf).symm
      (Pi.basisFun ℝ (Fin (Module.finrank ℂ N)) i)
  congr 1
  funext j
  simp [Pi.basisFun_apply,Pi.single_apply]

theorem actualNativePeriodRealBasis_mem_lattice (i : Fin (Module.finrank ℂ N)) :
    actualNativePeriodRealBasis eta hPres S F hEff hHalf i∈
      actualNativePeriodLattice eta hPres S F hEff hHalf := by
  rw [← actualNativeIntegralPeriodBasis_val eta hPres S F hEff hHalf i]
  exact (actualNativeIntegralPeriodBasis eta hPres S F hEff hHalf i).property

end CannasHarness.Chapter28ActualNativePeriodLattice
