import CannasHarness.Chapter28RawBookNativeIntegralPeriods
import CannasHarness.Chapter28ActualIntegralSliceMomentCone
import CannasHarness.Chapter28RawBookNativeStabilizerProduct
import CannasHarness.Chapter28RawBookFullHCharacters

/-! Original raw toric input constructs the actual native full-H
period-one integral lattice, standard primitive Circle subgroups, true
original-G C∞ one-parameter groups and tangent/2π calibration. The exact
slice-quadratic covector cone is derived, not assumed. Original-M local
moment-image germ/global polytope and Delzant28.2 remain separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.NativeIntegralPeriodsRawAudit.Book
open CannasHarness.Chapter28RawBookNativeIntegralPeriods
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
open CannasHarness.Chapter28NativeToricSliceDimension
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28RawToricSliceComplexSupport
open CannasHarness.Chapter28RawBookFullHCharacters
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28ActualNativeAngularWeights
open CannasHarness.Chapter28ActualCharacterNativeFullRank
open CannasHarness.Chapter28ActualFullStabilizerProductTorus
open CannasHarness.Chapter28NativeInfinitesimalFaithfulness
open CannasHarness.Chapter28RawBookNativeStabilizerProduct
open CannasHarness.Chapter28ActualNativeStabilizerExponential
open CannasHarness.Chapter28ActualNativeOneParameterSmooth
open CannasHarness.Chapter28ActualNativePeriodLattice
open CannasHarness.Chapter28ActualPrimitivePeriodCircles
open CannasHarness.Chapter28ActualIntegralSliceMomentCone
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (psi : SmoothAction D G E M) (eta : SymplecticForm E M)
  (mu : M→D→L[ℝ]ℝ) (ht : IsSymplecticToric psi eta mu) (p : M)



example :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
    ∃ (S0 : ActualCanonicalOrbitFiber psi p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart psi p
        (mfderiv ID IE (fun g : G ↦ psi.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube psi p C0) (F0 : ActualOrbitLocalFactorization psi p),
      Nonempty (ActualHamiltonianOrbitMomentComparison eta (originalToric_pointPreservation psi eta mu ht) S0 C0 P0 mu) ∧
      (let hPres := originalToric_pointPreservation psi eta mu ht
       let N := NativeHermitianModel (actualSliceHermitianData eta S0)
       let K := nativeOrbitKernel (ψ := psi) (p := p)
       let L := actualNativePeriodLattice eta hPres S0 F0 ht.effective ht.half_dimension
       let BR := actualNativePeriodRealBasis eta hPres S0 F0 ht.effective ht.half_dimension
       let BZ := actualNativeIntegralPeriodBasis eta hPres S0 F0 ht.effective ht.half_dimension
       Nonempty (Module.Basis (Fin (Module.finrank ℂ N)) ℤ L) ∧
       (∀i,(BZ i).val=BR i) ∧
       (∀b : K,b∈L ↔ actualNativeStabilizerOneParameter eta hPres S0 F0 ht.effective ht.half_dimension b 1=1) ∧
       (∀i,Function.Injective (actualNativePrimitiveCircle eta hPres S0 ht.effective ht.half_dimension i)) ∧
       (∀b : K,ContMDiff IR ID ∞
         (fun t ↦ (actualNativeStabilizerOneParameter eta hPres S0 F0 ht.effective ht.half_dimension b t).val)) ∧
       (∀b : K,mfderiv IR ID
         (fun t ↦ (actualNativeStabilizerOneParameter eta hPres S0 F0 ht.effective ht.half_dimension b t).val) 0 (1 : ℝ)=b.val) ∧
       (∀i t,actualNativeStabilizerOneParameter eta hPres S0 F0 ht.effective ht.half_dimension (BR i) t=
         actualNativePrimitiveCircle eta hPres S0 ht.effective ht.half_dimension i (Circle.exp (2*Real.pi*t))) ∧
       (∀i t,actualNativeStabilizerOneParameter eta hPres S0 F0 ht.effective ht.half_dimension (BR i) t=1 ↔
         ∃m : ℤ,t=(m : ℝ)) ∧
       (∀i j,actualNativeAngularCoordinateJet eta hPres S0 F0 (BR i) j=
         if i=j then 2*Real.pi else 0) ∧
       (Set.range (fun v : N ↦ actualSliceQuadraticMomentum F0
          (originalFormBilinear eta.form p) S0.W v.down)=
         {alpha : K→L[ℝ]ℝ | ∀i,alpha (BR i)≤0})) := exists_raw_book_native_integral_periods psi eta mu ht p
end CannasHarness.NativeIntegralPeriodsRawAudit.Book

namespace CannasHarness.NativeIntegralPeriodsRawAudit.Actual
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
open CannasHarness.Chapter28ActualNativeExponentialGerm
open CannasHarness.Chapter28ActualNativeOneParameterSmooth
open CannasHarness.Chapter28ActualNativePeriodLattice
open CannasHarness.Chapter28ActualPrimitivePeriodCircles
open CannasHarness.Chapter28ActualIntegralSliceMomentCone
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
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





local notation "BR" => actualNativePeriodRealBasis eta hPres S F hEff hHalf
local notation "BZ" => actualNativeIntegralPeriodBasis eta hPres S F hEff hHalf
local notation "Lambda" => actualNativePeriodLattice eta hPres S F hEff hHalf
example : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,D) ∞
    (fun b ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf b).val) :=
  actualNativeStabilizerExponential_native_smooth eta hPres S F hEff hHalf
example : mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D)
    (fun b ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf b).val) 0=(K).subtypeL :=
  actualNativeStabilizerExponential_native_jet eta hPres S F hEff hHalf
example (b c : K) : actualNativeStabilizerExponential eta hPres S F hEff hHalf (b+c)=
    actualNativeStabilizerExponential eta hPres S F hEff hHalf b*
    actualNativeStabilizerExponential eta hPres S F hEff hHalf c :=
  actualNativeStabilizerExponential_add eta hPres S F hEff hHalf b c
example (b : K) : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞
    (fun t ↦ (actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b t).val) :=
  actualNativeStabilizerOneParameter_native_smooth eta hPres S F hEff hHalf b
example (b : K) : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D)
    (fun t ↦ (actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b t).val) 0 (1 : ℝ)=b.val :=
  actualNativeStabilizerOneParameter_native_jet eta hPres S F hEff hHalf b
example (b : K) (t : ℝ) : ψ.action
    (actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b t).val p=p :=
  actualNativeStabilizerOneParameter_fixes eta hPres S F hEff hHalf b t
example (b : K) : b∈Lambda ↔
    actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b 1=1 :=
  mem_actualNativePeriodLattice_iff eta hPres S F hEff hHalf b
example : Module.Basis (Fin (Module.finrank ℂ N)) ℤ Lambda := BZ
example : Module.Basis (Fin (Module.finrank ℂ N)) ℝ K := BR
example (i : Fin (Module.finrank ℂ N)) : (BZ i).val=BR i :=
  actualNativeIntegralPeriodBasis_val eta hPres S F hEff hHalf i
example (i : Fin (Module.finrank ℂ N)) : BR i∈Lambda :=
  actualNativePeriodRealBasis_mem_lattice eta hPres S F hEff hHalf i
example : (actualNativeIntegerPeriodEmbedding eta hPres S F hEff hHalf).range=Lambda :=
  actualNativeIntegerPeriodEmbedding_range eta hPres S F hEff hHalf
example : Function.Injective (actualNativeIntegerPeriodEmbedding eta hPres S F hEff hHalf) :=
  actualNativeIntegerPeriodEmbedding_injective eta hPres S F hEff hHalf
example (i j : Fin (Module.finrank ℂ N)) :
    actualNativeAngularCoordinateJet eta hPres S F (BR i) j=if i=j then 2*Real.pi else 0 :=
  actualNativePeriodRealBasis_angular eta hPres S F hEff hHalf i j
example (i : Fin (Module.finrank ℂ N)) :
    Function.Injective (actualNativePrimitiveCircle eta hPres S hEff hHalf i) :=
  actualNativePrimitiveCircle_injective eta hPres S hEff hHalf i
example (i : Fin (Module.finrank ℂ N)) :
    Continuous (actualNativePrimitiveCircle eta hPres S hEff hHalf i) :=
  (actualNativePrimitiveCircle eta hPres S hEff hHalf i).continuous
example (i j : Fin (Module.finrank ℂ N)) (t : ℝ) :
    actualNativeOrthonormalCharacter eta hPres S j
      (actualNativeStabilizerOneParameter eta hPres S F hEff hHalf (BR i) t)=
      if j=i then Circle.exp (2*Real.pi*t) else 1 :=
  actualNativePeriodBasis_character_phase eta hPres S F hEff hHalf i j t
example (i : Fin (Module.finrank ℂ N)) (t : ℝ) :
    actualNativeStabilizerOneParameter eta hPres S F hEff hHalf (BR i) t=
      actualNativePrimitiveCircle eta hPres S hEff hHalf i (Circle.exp (2*Real.pi*t)) :=
  actualNativePeriodBasis_standardCircle eta hPres S F hEff hHalf i t
example (i : Fin (Module.finrank ℂ N)) (t : ℝ) :
    actualNativeStabilizerOneParameter eta hPres S F hEff hHalf (BR i) t=1 ↔
      ∃m : ℤ,t=(m : ℝ) := actualNativePeriodBasis_unit_time_kernel eta hPres S F hEff hHalf i t
example (i : Fin (Module.finrank ℂ N)) :
    actualNativeStabilizerOneParameter eta hPres S F hEff hHalf (BR i) 1=1 :=
  (actualNativePeriodBasis_unit_time_kernel eta hPres S F hEff hHalf i 1).mpr ⟨1,by norm_num⟩
example (i : Fin (Module.finrank ℂ N)) :
    actualNativeStabilizerOneParameter eta hPres S F hEff hHalf (BR i) (1/2)≠1 := by
  rw [actualNativePeriodBasis_standardCircle]
  intro h
  have he : Circle.exp (2*Real.pi*(1/2))=1 :=
    actualNativePrimitiveCircle_injective eta hPres S hEff hHalf i (h.trans
      (map_one (actualNativePrimitiveCircle eta hPres S hEff hHalf i)).symm)
  have hAngle : 2*Real.pi*(1/2)=Real.pi := by ring
  rw [hAngle] at he
  exact Circle.exp_pi_ne_one he
example (i : Fin (Module.finrank ℂ N)) (v : N) :
    actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W v.down (BR i)=
      -Real.pi*‖(eN).repr v i‖^2 :=
  actualNativePeriodBasis_signed_quadratic eta hPres S F hEff hHalf i v
example : Set.range (actualNativeSliceMomentCoordinates eta hPres S F hEff hHalf)=
    {r : Fin (Module.finrank ℂ N)→ℝ | ∀i,r i≤0} :=
  actualNativeSliceMomentCoordinates_range eta hPres S F hEff hHalf
example : Set.range (fun v : N ↦ actualSliceQuadraticMomentum F
    (originalFormBilinear eta.form p) S.W v.down)=
    {alpha : K→L[ℝ]ℝ | ∀i,alpha (BR i)≤0} :=
  actualNativeSliceQuadraticMomentum_range eta hPres S F hEff hHalf
example (b : Lambda) : ∑i : Fin (Module.finrank ℂ N),(BZ).repr b i • BZ i=b :=
  (BZ).sum_repr b
end CannasHarness.NativeIntegralPeriodsRawAudit.Actual

namespace CannasHarness.NativeIntegralPeriodsRawAudit.Calibration
open CannasHarness.Chapter28ActualCircleProductPeriods
open CannasHarness.Chapter28ActualIntegralSliceMomentCone
example : nativeCircleProductExp (fun _ : Fin 1 ↦ 2*Real.pi)=1 := by
  funext i
  exact Circle.exp_two_pi
example : nativeCircleProductExp (fun _ : Fin 1 ↦ Real.pi)≠1 := by
  intro h
  exact Circle.exp_pi_ne_one (congrFun h 0)
example : nativeCircleProductExp (fun i : Fin 2 ↦ (2*Real.pi)*(if i=0 then 1 else 2))=1 := by
  apply (nativeCircleProductExp_one_iff _).mpr
  refine ⟨(fun i : Fin 2 ↦ if i=0 then 1 else 2),?_⟩
  intro i
  by_cases h : i=0 <;>simp [h]
example : Set.range (nativeNegativeQuadraticCoordinates (n := 0))=Set.univ := by
  rw [nativeNegativeQuadraticCoordinates_range]
  ext r
  simp only [Set.mem_setOf_eq,Set.mem_univ,iff_true]
  intro i
  exact Fin.elim0 i

def unitComplexVector : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
example : nativeNegativeQuadraticCoordinates unitComplexVector 0=-Real.pi := by
  norm_num [nativeNegativeQuadraticCoordinates,unitComplexVector]
example : nativeNegativeQuadraticCoordinates unitComplexVector 0≠0 := by
  rw [show nativeNegativeQuadraticCoordinates unitComplexVector 0=-Real.pi by norm_num [nativeNegativeQuadraticCoordinates,unitComplexVector]]
  exact neg_ne_zero.mpr Real.pi_ne_zero
end CannasHarness.NativeIntegralPeriodsRawAudit.Calibration

-- ALL_NEW_AXIOM_AUDITS: production objects, proofs, instances and fields.
#print axioms CannasHarness.Chapter28ActualCircleProductPeriods.nativeCircleProductExp_continuous
#print axioms CannasHarness.Chapter28ActualCircleProductPeriods.nativeCircleProductExp_zero
#print axioms CannasHarness.Chapter28ActualCircleProductPeriods.nativeCircleProductExp_add
#print axioms CannasHarness.Chapter28ActualCircleProductPeriods.nativeCircleProductExp_one_iff
#print axioms CannasHarness.Chapter28ActualCircleProductPeriods.nativeCircleProductImag_exp
#print axioms CannasHarness.Chapter28ActualCircleProductPeriods.nativeCircleProductImag_exp_smooth
#print axioms CannasHarness.Chapter28ActualCircleProductPeriods.nativeCircleProductImag_exp_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualIntegralSliceMomentCone.nativeNegativeQuadraticCoordinates_range
#print axioms CannasHarness.Chapter28ActualIntegralSliceMomentCone.actualNativeSliceMomentCoordinates_formula
#print axioms CannasHarness.Chapter28ActualIntegralSliceMomentCone.actualNativeSliceMomentCoordinates_range
#print axioms CannasHarness.Chapter28ActualIntegralSliceMomentCone.actualNativeSliceQuadraticMomentum_range
#print axioms CannasHarness.Chapter28ActualNativeExponentialGerm.actualPositiveImaginaryCharacterChart_zero
#print axioms CannasHarness.Chapter28ActualNativeExponentialGerm.actualPositiveImaginaryCharacterChart_zero_target
#print axioms CannasHarness.Chapter28ActualNativeExponentialGerm.actualPositiveImaginaryCharacterChart_inverse_zero
#print axioms CannasHarness.Chapter28ActualNativeExponentialGerm.actualNativeExponentialLocalParameter_spec
#print axioms CannasHarness.Chapter28ActualNativeExponentialGerm.actualNativeStabilizerExponential_eventually_patch
#print axioms CannasHarness.Chapter28ActualNativeExponentialGerm.actualNativeStabilizerExponential_native_smoothAt
#print axioms CannasHarness.Chapter28ActualNativeExponentialGerm.actualNativeStabilizerExponential_native_jet
#print axioms CannasHarness.Chapter28ActualNativeOneParameterSmooth.actualNativeStabilizerExponential_native_smooth
#print axioms CannasHarness.Chapter28ActualNativeOneParameterSmooth.actualNativeStabilizerOneParameter_native_smooth
#print axioms CannasHarness.Chapter28ActualNativeOneParameterSmooth.actualNativeStabilizerOneParameter_zero
#print axioms CannasHarness.Chapter28ActualNativeOneParameterSmooth.actualNativeStabilizerOneParameter_native_jet
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativePeriodRealCoordinates_inverse_angular
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.mem_actualNativePeriodLattice_iff
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativeIntegerPeriodEmbedding_angular
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativeIntegerPeriodEmbedding_injective
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativeIntegerPeriodEmbedding_range
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativePeriodRealBasis_angular
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativeIntegralPeriodBasis_val
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativePeriodRealBasis_mem_lattice
#print axioms CannasHarness.Chapter28ActualNativeStabilizerExponential.actualNativeStabilizerExponential_coordinates
#print axioms CannasHarness.Chapter28ActualNativeStabilizerExponential.actualNativeStabilizerExponential_zero
#print axioms CannasHarness.Chapter28ActualNativeStabilizerExponential.actualNativeStabilizerExponential_add
#print axioms CannasHarness.Chapter28ActualNativeStabilizerExponential.actualNativeStabilizerExponential_continuous
#print axioms CannasHarness.Chapter28ActualNativeStabilizerExponential.actualNativeStabilizerExponential_one_iff
#print axioms CannasHarness.Chapter28ActualNativeStabilizerExponential.actualNativeStabilizerOneParameter_add
#print axioms CannasHarness.Chapter28ActualNativeStabilizerExponential.actualNativeStabilizerOneParameter_coordinates
#print axioms CannasHarness.Chapter28ActualNativeStabilizerExponential.actualNativeStabilizerOneParameter_fixes
#print axioms CannasHarness.Chapter28ActualPrimitivePeriodCircles.nativeCircleCoordinateInsertion_self
#print axioms CannasHarness.Chapter28ActualPrimitivePeriodCircles.actualCharacterProductInverse_agrees
#print axioms CannasHarness.Chapter28ActualPrimitivePeriodCircles.actualNativePrimitiveCircle_coordinates
#print axioms CannasHarness.Chapter28ActualPrimitivePeriodCircles.actualNativePrimitiveCircle_injective
#print axioms CannasHarness.Chapter28ActualPrimitivePeriodCircles.actualNativePeriodBasis_character_phase
#print axioms CannasHarness.Chapter28ActualPrimitivePeriodCircles.actualNativePeriodBasis_standardCircle
#print axioms CannasHarness.Chapter28ActualPrimitivePeriodCircles.actualNativePeriodBasis_unit_time_kernel
#print axioms CannasHarness.Chapter28ActualPrimitivePeriodCircles.actualNativePeriodBasis_signed_quadratic
#print axioms CannasHarness.Chapter28RawBookNativeIntegralPeriods.exists_raw_book_native_integral_periods
#print axioms CannasHarness.Chapter28ActualCircleProductPeriods.nativeCircleProductExp
#print axioms CannasHarness.Chapter28ActualIntegralSliceMomentCone.nativeNegativeQuadraticCoordinates
#print axioms CannasHarness.Chapter28ActualIntegralSliceMomentCone.actualNativeSliceMomentCoordinates
#print axioms CannasHarness.Chapter28ActualNativeExponentialGerm.actualNativeExponentialLocalParameter
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativePeriodRealCoordinates
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativePeriodRealBasis
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativeStabilizerExponentialAddHom
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativePeriodLattice
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativeIntegerPeriodEmbedding
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativeIntegerPeriodIntoLattice
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativeIntegerPeriodEquiv
#print axioms CannasHarness.Chapter28ActualNativePeriodLattice.actualNativeIntegralPeriodBasis
#print axioms CannasHarness.Chapter28ActualNativeStabilizerExponential.actualNativeStabilizerExponential
#print axioms CannasHarness.Chapter28ActualNativeStabilizerExponential.actualNativeStabilizerOneParameter
#print axioms CannasHarness.Chapter28ActualPrimitivePeriodCircles.nativeCircleCoordinateInsertion
#print axioms CannasHarness.Chapter28ActualPrimitivePeriodCircles.actualNativePrimitiveCircle
#print axioms CannasHarness.NativeIntegralPeriodsRawAudit.Calibration.unitComplexVector
