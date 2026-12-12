import CannasHarness.Chapter28RawBookNativeStabilizerProduct
import CannasHarness.Chapter28RawBookFullHCharacters

/-! Original book toric input at an arbitrary original point gives
native infinitesimal faithfulness and full-rank actual character jets,
then actual full-H topological GROUP identification with a circle product.
No stabilizer connectedness, Lie atlas, diagonalization, rank or product
comparison is supplied. Integral lattice calibration and a local moment
cone / global Delzant28.2 remain separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.NativeStabilizerProductRawAudit.Book
open CannasHarness.Chapter28RawBookNativeStabilizerProduct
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
       Function.Bijective (actualNativeAngularCoordinateJet eta hPres S0 F0) ∧
       Function.Bijective (actualOrthonormalCharacterHom eta hPres S0) ∧
       Nonempty (↥(psi.stabilizer p)≃*(Fin (Module.finrank ℂ N)→Circle)) ∧
       Nonempty (↥(psi.stabilizer p)≃ₜ(Fin (Module.finrank ℂ N)→Circle)) ∧
       ConnectedSpace ↥(psi.stabilizer p) ∧
       (∀b : nativeOrbitKernel (ψ := psi) (p := p),actualKernelIsotropyDerivative F0 b=0→b=0) ∧
       Module.finrank ℂ N=Module.finrank ℝ (actualToricOrbitLinear psi p).ker) := exists_raw_book_native_stabilizer_product psi eta mu ht p

-- Raw call has no stabilizer connectedness/diagonalization/rank/atlas input.
example :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
    ∃S0 : ActualCanonicalOrbitFiber psi p (originalFormBilinear eta.form p),
      Function.Bijective (actualOrthonormalCharacterHom eta
        (originalToric_pointPreservation psi eta mu ht) S0) ∧
      ConnectedSpace ↥(psi.stabilizer p) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨S0,_C0,_P0,_F0,_hComp,_hJet,hPhi,_hMul,_hHomeo,hConn,_hInf,_hdim⟩ :=
    exists_raw_book_native_stabilizer_product psi eta mu ht p
  exact ⟨S0,hPhi,hConn⟩
end CannasHarness.NativeStabilizerProductRawAudit.Book

namespace CannasHarness.NativeStabilizerProductRawAudit.Actual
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
open CannasHarness.Chapter28CanonicalInfinitesimalKernelPropagation
open CannasHarness.Chapter28NativeInfinitesimalFaithfulness
open CannasHarness.Chapter28NativeLeftInvariantGroupCurve
open CannasHarness.Chapter28NativeLeftCurveStabilizer
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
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




example (b : K) (hW : ∀w : S.W,actualKernelIsotropyDerivative F b w.val=0) :
    actualKernelIsotropyDerivative F b=0 :=
  actualInfinitesimal_slice_kernel_forces_whole_native_zero eta hPres S F b hW
example (b : K) : b∈(actualNativeAngularCoordinateJet eta hPres S F).ker ↔
    actualKernelIsotropyDerivative F b=0 :=
  actualAngularCoordinateJet_kernel_iff_whole_native_zero eta hPres S F b
example (v : E) (hv : ∀h : ↥(ψ.stabilizer p),stabilizerRepresentation ψ p h v=v) (b : K) :
    actualKernelIsotropyDerivative F b v=0 :=
  actualInfinitesimal_kills_fullH_fixed_vector F v hv b
example : ContDiffOn ℝ ∞ (actualImaginaryCharacterCoordinates eta hPres S F)
    (actualKernelPatchWindow F) := actualImaginaryCharacterCoordinates_smoothOn eta hPres S F
example : HasFDerivAt (actualImaginaryCharacterCoordinates eta hPres S F)
    (actualNativeAngularCoordinateJet eta hPres S F) 0 :=
  actualImaginaryCharacterCoordinates_hasFDerivAt eta hPres S F
example : actualImaginaryCharacterCoordinates eta hPres S F 0=0 :=
  actualImaginaryCharacterCoordinates_zero eta hPres S F
example : IsOpen (actualPositiveCharacterWindow eta hPres S F) :=
  actualPositiveCharacterWindow_open eta hPres S F
example : (0 : K)∈actualPositiveCharacterWindow eta hPres S F :=
  actualPositiveCharacterWindow_zero eta hPres S F
variable [FiniteDimensional ℝ D] [PreconnectedSpace M]
  (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
  (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E)
example (b : K) (hA : actualKernelIsotropyDerivative F b=0) : b=0 :=
  actual_native_isotropy_infinitesimal_kernel_trivial F hEff b hA
example (b : K) (hW : ∀w : S.W,actualKernelIsotropyDerivative F b w.val=0) : b=0 :=
  actual_native_isotropy_infinitesimal_kernel_trivial F hEff b
    (actualInfinitesimal_slice_kernel_forces_whole_native_zero eta hPres S F b hW)
example : Function.Bijective (actualNativeAngularCoordinateJet eta hPres S F) :=
  actualNativeAngularCoordinateJet_bijective eta hPres S F hEff hHalf
example : K≃L[ℝ](Fin (Module.finrank ℂ N)→ℝ) :=
  actualNativeAngularDerivativeEquiv eta hPres S F hEff hHalf
example (b : K) :
    (actualNativeAngularDerivativeEquiv eta hPres S F hEff hHalf).symm
      (actualNativeAngularCoordinateJet eta hPres S F b)=b :=
  (actualNativeAngularDerivativeEquiv eta hPres S F hEff hHalf).symm_apply_apply b
example : OpenPartialHomeomorph K (Fin (Module.finrank ℂ N)→ℝ) :=
  actualPositiveImaginaryCharacterChart eta hPres S F hEff hHalf
example : (0 : K)∈(actualPositiveImaginaryCharacterChart eta hPres S F hEff hHalf).source :=
  actualPositiveImaginaryCharacterChart_zero_mem eta hPres S F hEff hHalf
example : Function.Bijective (actualOrthonormalCharacterHom eta hPres S) :=
  ⟨actualFullStabilizerCharacterHom_injective eta hPres S hEff,
    actualFullStabilizerCharacterHom_surjective eta hPres S hEff hHalf⟩
example (h : ↥(ψ.stabilizer p)) :
    actualFullStabilizerProductMulEquiv eta hPres S hEff hHalf h=
    actualOrthonormalCharacterHom eta hPres S h := rfl
example (h : ↥(ψ.stabilizer p)) :
    actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf h=
    actualOrthonormalCharacterHom eta hPres S h := rfl
example (h1 h2 : ↥(ψ.stabilizer p)) :
    actualFullStabilizerProductMulEquiv eta hPres S hEff hHalf (h1*h2)=
      actualFullStabilizerProductMulEquiv eta hPres S hEff hHalf h1*
      actualFullStabilizerProductMulEquiv eta hPres S hEff hHalf h2 := map_mul _ _ _
example : Continuous (actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf).symm :=
  (actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf).symm.continuous
example : ConnectedSpace ↥(ψ.stabilizer p) :=
  actual_full_stabilizer_connected eta hPres S hEff hHalf
end CannasHarness.NativeStabilizerProductRawAudit.Actual

namespace CannasHarness.NativeStabilizerProductRawAudit.Curve
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeLeftInvariantGroupCurve
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
example (b : D) : (nativeLeftInvariantField (G := G) b).atPoint 1=b :=
  nativeLeftInvariantField_at_unit b
example (b : D) :
    ∃(eps : ℝ)(gamma : ℝ→G),0<eps ∧ gamma 0=1 ∧
      ContMDiffOn IR ID ∞ gamma (Ioo (-eps) eps) ∧
      IsMIntegralCurveOn (I := ID) gamma (nativeLeftInvariantField (G := G) b).atPoint (Ioo (-eps) eps) ∧
      mfderiv IR ID gamma 0 (1 : ℝ)=b := exists_native_leftInvariant_group_curve b
end CannasHarness.NativeStabilizerProductRawAudit.Curve

namespace CannasHarness.NativeStabilizerProductRawAudit.Topology
open CannasHarness.Chapter28CircleProductOpenImage
example : Continuous (nativeCircleProductImag (n := 3)) := nativeCircleProductImag_continuous
example : IsOpen {z : Fin 3→Circle | nativeCircleProductPositive z} := nativeCircleProductPositive_open
-- Actual two opposite points show why positive-real half-circle is essential.
example : ((1 : Circle) : ℂ).im=((-1 : Circle) : ℂ).im := by simp
example : (1 : Circle)≠-1 := by
  intro h
  have hC := congrArg (fun z : Circle ↦ (z : ℂ).re) h
  norm_num at hC
example (z : Circle) (hz : 0<(z : ℂ).re) (hi : (z : ℂ).im=0) : z=1 := by
  apply nativeCircle_positive_im_injective z 1 hz
  · norm_num
  · simpa using hi
-- Finite rank-zero endpoint is genuinely covered, no Positive-dimension input.
example (z : Fin 0→Circle) : nativeCircleProductPositive z := by intro i;exact Fin.elim0 i
example (z w : Fin 3→Circle) (hz : nativeCircleProductPositive z)
    (hw : nativeCircleProductPositive w) (hIm : nativeCircleProductImag z=nativeCircleProductImag w) : z=w := by
  funext i
  exact nativeCircle_positive_im_injective _ _ (hz i) (hw i) (congrFun hIm i)
end CannasHarness.NativeStabilizerProductRawAudit.Topology

-- ALL_NEW_AXIOM_AUDITS: production objects, proofs, instances and fields.
#print axioms CannasHarness.Chapter28ActualCharacterNativeFullRank.actualImaginaryCharacterCoordinates_smoothOn
#print axioms CannasHarness.Chapter28ActualCharacterNativeFullRank.actualImaginaryCharacterCoordinates_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualCharacterNativeFullRank.actualImaginaryCharacterCoordinates_zero
#print axioms CannasHarness.Chapter28ActualCharacterNativeFullRank.actualNativeAngularCoordinateJet_injective
#print axioms CannasHarness.Chapter28ActualCharacterNativeFullRank.actualNativeAngularCoordinateJet_bijective
#print axioms CannasHarness.Chapter28ActualCharacterNativeFullRank.actualImaginaryCharacterLocalChart_formula
#print axioms CannasHarness.Chapter28ActualCharacterNativeFullRank.actualImaginaryCharacterLocalChart_zero_mem
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualPositiveCharacterWindow_open
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualPositiveCharacterWindow_zero
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualPositiveCharacterWindow_positive
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualPositiveImaginaryCharacterChart_zero_mem
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualFullStabilizerCharacterHom_surjective
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualFullStabilizerCharacterHom_injective
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualFullStabilizerProductMulEquiv_apply
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualFullStabilizerProductHomeomorph_apply
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actual_full_stabilizer_connected
#print axioms CannasHarness.Chapter28ActualIsotropyExtensionAtStabilizer.exists_actual_isotropy_extension_at_stabilizer
#print axioms CannasHarness.Chapter28CanonicalInfinitesimalKernelPropagation.actualInfinitesimal_kills_fullH_fixed_vector
#print axioms CannasHarness.Chapter28CanonicalInfinitesimalKernelPropagation.actualInfinitesimal_slice_kernel_forces_whole_native_zero
#print axioms CannasHarness.Chapter28CanonicalInfinitesimalKernelPropagation.actualAngularCoordinateJet_kernel_iff_whole_native_zero
#print axioms CannasHarness.Chapter28CircleProductOpenImage.nativeCircleProductImag_continuous
#print axioms CannasHarness.Chapter28CircleProductOpenImage.nativeCircleProductPositive_open
#print axioms CannasHarness.Chapter28CircleProductOpenImage.nativeCircle_positive_im_injective
#print axioms CannasHarness.Chapter28CircleProductOpenImage.nativeCircleProduct_image_contains_unit_neighborhood
#print axioms CannasHarness.Chapter28CircleProductOpenImage.nativeCircleProduct_surjective_of_actual_local_im_chart
#print axioms CannasHarness.Chapter28NativeInfinitesimalFaithfulness.actual_isotropy_left_curve_hasFDerivAt
#print axioms CannasHarness.Chapter28NativeInfinitesimalFaithfulness.actual_native_isotropy_infinitesimal_kernel_trivial
#print axioms CannasHarness.Chapter28NativeLeftCurveStabilizer.original_orbit_leftInvariant_derivative
#print axioms CannasHarness.Chapter28NativeLeftCurveStabilizer.original_orbit_curve_zero
#print axioms CannasHarness.Chapter28NativeLeftCurveStabilizer.original_leftInvariant_curve_fixes_kernel_point
#print axioms CannasHarness.Chapter28NativeLeftInvariantGroupCurve.nativeLeftInvariantSection_smooth
#print axioms CannasHarness.Chapter28NativeLeftInvariantGroupCurve.nativeLeftInvariantField_at_unit
#print axioms CannasHarness.Chapter28NativeLeftInvariantGroupCurve.exists_native_leftInvariant_group_curve
#print axioms CannasHarness.Chapter28RawBookNativeStabilizerProduct.exists_raw_book_native_stabilizer_product
#print axioms CannasHarness.Chapter28ActualCharacterNativeFullRank.actualImaginaryCharacterCoordinates
#print axioms CannasHarness.Chapter28ActualCharacterNativeFullRank.actualNativeAngularDerivativeEquiv
#print axioms CannasHarness.Chapter28ActualCharacterNativeFullRank.actualImaginaryCharacterLocalChart
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualOrthonormalCharacterHom
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualCharacterRealParts
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualPositiveCharacterWindow
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualPositiveImaginaryCharacterChart
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualFullStabilizerProductMulEquiv
#print axioms CannasHarness.Chapter28ActualFullStabilizerProductTorus.actualFullStabilizerProductHomeomorph
#print axioms CannasHarness.Chapter28CircleProductOpenImage.nativeCircleProductImag
#print axioms CannasHarness.Chapter28CircleProductOpenImage.nativeCircleProductPositive
#print axioms CannasHarness.Chapter28NativeLeftInvariantGroupCurve.nativeLeftInvariantField
