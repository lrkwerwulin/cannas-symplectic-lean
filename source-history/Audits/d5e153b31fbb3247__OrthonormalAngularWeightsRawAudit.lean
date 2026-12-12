import CannasHarness.Chapter28RawBookOrthonormalAngularWeights
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.OrthonormalAngularWeightsRawAudit.Book
open CannasHarness.Chapter28RawBookOrthonormalAngularWeights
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
       let e := actualNativeOrthonormalBasis eta hPres S0
       Orthonormal ℂ e ∧
       (∀(h : ↥(psi.stabilizer p)) (i : Fin (Module.finrank ℂ N)),
         actualHermitianSliceUnitaryRepresentation eta hPres S0 h (e i)=
         (actualNativeOrthonormalCharacter eta hPres S0 i h : ℂ)•e i) ∧
       (∀i : Fin (Module.finrank ℂ N),ContDiffOn ℝ ∞
         (fun b : nativeOrbitKernel (ψ := psi) (p := p) ↦
           (actualNativeOrthonormalCharacter eta hPres S0 i (actualKernelStabilizerPatch F0 b) : ℂ))
         (actualKernelPatchWindow F0)) ∧
       (∀(b : nativeOrbitKernel (ψ := psi) (p := p)) (v : N),
         actualSliceQuadraticMomentum F0 (originalFormBilinear eta.form p) S0.W v.down b=
           -(1/2 : ℝ)*∑i : Fin (Module.finrank ℂ N),actualNativeAngularWeight eta hPres S0 F0 i b*‖e.repr v i‖^2) ∧
       (∀b : nativeOrbitKernel (ψ := psi) (p := p),
         (∀i : Fin (Module.finrank ℂ N),actualNativeAngularWeight eta hPres S0 F0 i b=0) ↔
           ∀w : S0.W,actualKernelIsotropyDerivative F0 b w.val=0) ∧
       Module.finrank ℂ N=Module.finrank ℝ (actualToricOrbitLinear psi p).ker) := exists_raw_book_orthonormal_angular_weights psi eta mu ht p
end CannasHarness.OrthonormalAngularWeightsRawAudit.Book

namespace CannasHarness.OrthonormalAngularWeightsRawAudit.Generic
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28NativeRayleighAngularJets
open CannasHarness.Chapter28NativeSignedWeightQuadratic
variable {H V P : Type*} [Group H] [TopologicalSpace H] [IsMulCommutative H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  (rho : H→*(V≃ₗᵢ[ℂ]V)) (hc : ∀v : V,Continuous (fun h : H ↦ rho h v))
local notation "e" => nativeTrueCharacterOrthonormalBasis rho hc
example : Orthonormal ℂ e := (e).orthonormal
example (i : Fin (Module.finrank ℂ V)) : ‖e i‖=1 := (e).norm_eq_one i
example : V≃ₗᵢ[ℂ]EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) := (e).repr
example (h : H) (i : Fin (Module.finrank ℂ V)) :
    rho h (e i)=(nativeOrthonormalCharacter rho hc i h : ℂ)•e i :=
  nativeTrueCharacterOrthonormalBasis_action rho hc h i
example (chi : NativeAppearingCharacter rho hc) :
    Finset.card {i | nativeOrthonormalAppearingCharacter rho hc i=chi}=
      Module.finrank ℂ (nativeTrueCharacterSpace rho chi.val) := by
  convert! nativeOrthonormalCharacter_multiplicity rho hc chi using 1
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
example (h : H) (v : V) (i : Fin (Module.finrank ℂ V)) :
    (e).repr (rho h v) i=(nativeOrthonormalCharacter rho hc i h : ℂ)*(e).repr v i :=
  nativeOrthonormalCoordinates_action rho hc h v i
variable (R : P→(V→L[ℝ]V)) (A : P→L[ℝ](V→L[ℝ]V))
  (gamma : P→H) (hFamily : ∀x v,R x v=rho (gamma x) v)
  (hD : HasFDerivAt R A 0) (hZero : gamma 0=1)
example (i : Fin (Module.finrank ℂ V)) :
    HasFDerivAt (nativeRayleighCharacterValue rho hc R i) (nativeRayleighCharacterJet rho hc A i) 0 :=
  nativeRayleighCharacterValue_hasFDerivAt rho hc R A hD i
example (i : Fin (Module.finrank ℂ V)) (b : P) :
    (nativeRayleighCharacterJet rho hc A i b).re=0 :=
  nativeRayleighCharacterJet_re_zero rho hc R A gamma hFamily hD hZero i b
example (i : Fin (Module.finrank ℂ V)) (b : P) :
    nativeRayleighCharacterJet rho hc A i b=Complex.I*(nativeAngularWeight rho hc A i b : ℂ) :=
  nativeRayleighCharacterJet_pure_imaginary rho hc R A gamma hFamily hD hZero i b
example (i : Fin (Module.finrank ℂ V)) (b : P) (v : V) :
    inner ℂ (e i) (A b v)=Complex.I*(nativeAngularWeight rho hc A i b : ℂ)*inner ℂ (e i) v :=
  nativeAngularWeight_coordinate_derivative rho hc R A gamma hFamily hD hZero i b v
example (b : P) (v : V) :
    (1/2 : ℝ)*(inner ℂ (A b v) v).im=
      -(1/2 : ℝ)*∑i : Fin (Module.finrank ℂ V),nativeAngularWeight rho hc A i b*‖(e).repr v i‖^2 :=
  nativeAngularWeights_signed_quadratic rho hc R A gamma hFamily hD hZero b v
example (b : P) :
    (∀i : Fin (Module.finrank ℂ V),nativeAngularWeight rho hc A i b=0) ↔ A b=0 :=
  nativeAngularWeights_zero_iff_infinitesimal_zero rho hc R A gamma hFamily hD hZero b
end CannasHarness.OrthonormalAngularWeightsRawAudit.Generic

namespace CannasHarness.OrthonormalAngularWeightsRawAudit.Actual
open CannasHarness.Chapter28ActualNativeAngularWeights
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28CanonicalNativeIsotropyDerivative
open CannasHarness.Chapter28ActualHermitianKernelFamily
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28NativeRayleighAngularJets
open CannasHarness.Chapter28NativeSignedWeightQuadratic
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


example (b : K) (v : N) :
    actualHermitianSliceInclude eta S (actualHermitianKernelDerivative eta S F b v)=
      actualKernelIsotropyDerivative F b v.down.val := actualHermitianKernelDerivative_native eta hPres S F b v
example : ContDiffOn ℝ ∞ (actualHermitianKernelOperators eta S F) (actualKernelPatchWindow F) :=
  actualHermitianKernelOperators_smoothOn eta S F
example (i : Fin (Module.finrank ℂ N)) :
    ContDiffOn ℝ ∞
      (fun b : K ↦ (actualNativeOrthonormalCharacter eta hPres S i (actualKernelStabilizerPatch F b) : ℂ))
      (actualKernelPatchWindow F) := actualOrthonormalCharacter_smoothOn eta hPres S F i
example (i : Fin (Module.finrank ℂ N)) (b : K) :
    nativeRayleighCharacterJet rhoN hcN (actualHermitianKernelDerivative eta S F) i b=
      Complex.I*(actualNativeAngularWeight eta hPres S F i b : ℂ) :=
  actualOrthonormalCharacter_jet_pure_imaginary eta hPres S F i b
example (b : K) (v : N) :
    actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W v.down b=
      -(1/2 : ℝ)*∑i : Fin (Module.finrank ℂ N),actualNativeAngularWeight eta hPres S F i b*‖(eN).repr v i‖^2 :=
  actualNativeAngularWeight_signed_quadratic eta hPres S F b v
example (b : K) :
    (∀i : Fin (Module.finrank ℂ N),actualNativeAngularWeight eta hPres S F i b=0) ↔
      ∀w : S.W,actualKernelIsotropyDerivative F b w.val=0 :=
  actualNativeAngularWeight_zero_iff_native_slice_kernel eta hPres S F b
example (F' : ActualOrbitLocalFactorization ψ p) (i : Fin (Module.finrank ℂ N)) :
    actualNativeAngularWeight eta hPres S F i=actualNativeAngularWeight eta hPres S F' i :=
  actualNativeAngularWeight_independent eta hPres S F F' i
end CannasHarness.OrthonormalAngularWeightsRawAudit.Actual

namespace CannasHarness.OrthonormalAngularWeightsRawAudit.Calibration
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28NativeCharacterCoordinates
open CannasHarness.Chapter28NativeSignedWeightQuadratic
example : ((starRingEnd ℂ) (Complex.I*(1 : ℂ)*(1 : ℂ))*(1 : ℂ)).im= -1 := by
  norm_num [Complex.mul_im]
example : (1/2 : ℝ)*(inner ℂ Complex.I (1 : ℂ)).im= -(1/2 : ℝ) := by
  norm_num [RCLike.inner_apply,Complex.mul_im]
example : ((starRingEnd ℂ) (Complex.I*(2 : ℂ)*(1 : ℂ))*(1 : ℂ)).im= -2 := by
  norm_num [Complex.mul_im]
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
/-- Actual scalar action, used only as a nonvacuous test input. -/
def testCircleScalarIsometry (z : Circle) : V≃ₗᵢ[ℂ]V where
  toFun v := (z : ℂ)•v
  invFun v := ((z⁻¹ : Circle) : ℂ)•v
  left_inv v := by
    change ((z⁻¹ : Circle) : ℂ)•((z : ℂ)•v)=v
    rw [smul_smul,←Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_smul]
  right_inv v := by
    change (z : ℂ)•(((z⁻¹ : Circle) : ℂ)•v)=v
    rw [smul_smul,←Circle.coe_mul,mul_inv_cancel,Circle.coe_one,one_smul]
  map_add' v w := smul_add _ v w
  map_smul' c v := by exact smul_comm (z : ℂ) c v
  norm_map' v := by simp [norm_smul]
def testCircleScalarRep : Circle→*(V≃ₗᵢ[ℂ]V) where
  toFun := testCircleScalarIsometry V
  map_one' := by apply LinearIsometryEquiv.ext;intro v;exact one_smul ℂ v
  map_mul' z w := by apply LinearIsometryEquiv.ext;intro v;exact mul_smul (z : ℂ) (w : ℂ) v

theorem testCircleScalarRep_continuous (v : V) :
    Continuous (fun z : Circle ↦ testCircleScalarRep V z v) :=
  continuous_subtype_val.smul continuous_const


example : ∃ chi : NativeAppearingCharacter
      (testCircleScalarRep (EuclideanSpace ℂ (Fin 2))) (testCircleScalarRep_continuous (EuclideanSpace ℂ (Fin 2))),
    Finset.card {i | nativeOrthonormalAppearingCharacter
      (testCircleScalarRep (EuclideanSpace ℂ (Fin 2))) (testCircleScalarRep_continuous (EuclideanSpace ℂ (Fin 2))) i=chi}=2 := by
  classical
  let V2 := EuclideanSpace ℂ (Fin 2)
  let rho := testCircleScalarRep V2
  let hc := testCircleScalarRep_continuous V2
  let C := nativeCharacterDecomposition rho hc
  let i : Fin (Module.finrank ℂ V2) := ⟨0,by simp [V2]⟩
  let c : Circle→ₜ*Circle := ContinuousMonoidHom.id Circle
  have hC : C.character i=c := by
    apply ContinuousMonoidHom.ext
    intro z
    apply Circle.ext
    apply smul_left_injective ℂ (C.basis.ne_zero i)
    dsimp only
    exact (C.action z i).symm
  let chi : NativeAppearingCharacter rho hc := ⟨c,⟨i,hC⟩⟩
  have hSpace : nativeTrueCharacterSpace rho c=⊤ := by
    apply top_unique
    intro v _hv
    exact (Submodule.mem_iInf _).mpr (fun _z ↦ Module.End.mem_eigenspace_iff.mpr rfl)
  refine ⟨chi,?_⟩
  have hd : Module.finrank ℂ (nativeTrueCharacterSpace rho chi.val)=2 := by
    change Module.finrank ℂ (nativeTrueCharacterSpace rho c)=2
    rw [hSpace,finrank_top]
    simp [V2]
  convert! (nativeOrthonormalCharacter_multiplicity rho hc chi).trans hd using 1
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  dsimp only [rho,hc,V2]
  rfl
end CannasHarness.OrthonormalAngularWeightsRawAudit.Calibration

-- ALL_NEW_AXIOM_AUDITS: production objects, proofs, instances and fields.
#print axioms CannasHarness.Chapter28ActualHermitianKernelFamily.actualHermitianSliceExtract_include
#print axioms CannasHarness.Chapter28ActualHermitianKernelFamily.actualHermitianKernelOperators_family
#print axioms CannasHarness.Chapter28ActualHermitianKernelFamily.actualHermitianKernelOperators_smoothOn
#print axioms CannasHarness.Chapter28ActualHermitianKernelFamily.actualHermitianKernelOperators_smoothAt
#print axioms CannasHarness.Chapter28ActualHermitianKernelFamily.actualHermitianKernelDerivative_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualHermitianKernelFamily.actualHermitianKernelDerivative_native
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualNativeOrthonormalBasis_action
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualOrthonormalCharacter_smoothOn
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualOrthonormalCharacter_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualOrthonormalCharacter_jet_pure_imaginary
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualNativeAngularWeight_signed_quadratic
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualNativeAngularWeight_zero_iff_native_slice_kernel
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualHermitianKernelDerivative_independent
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualNativeAngularWeight_independent
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualNativeCharacterCoordinates_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualNativeAngularCoordinateJet_kernel
#print axioms CannasHarness.Chapter28NativeRayleighAngularJets.nativeRayleighCharacterJet_eval
#print axioms CannasHarness.Chapter28NativeRayleighAngularJets.nativeRayleighCharacterValue_hasFDerivAt
#print axioms CannasHarness.Chapter28NativeRayleighAngularJets.nativeRayleighCharacterValue_smoothOn
#print axioms CannasHarness.Chapter28NativeRayleighAngularJets.nativeRayleighCharacterValue_actual
#print axioms CannasHarness.Chapter28NativeRayleighAngularJets.nativeRayleighCharacterJet_re_zero
#print axioms CannasHarness.Chapter28NativeRayleighAngularJets.nativeRayleighCharacterJet_pure_imaginary
#print axioms CannasHarness.Chapter28NativeRayleighAngularJets.nativeAngularWeight_coordinate_derivative
#print axioms CannasHarness.Chapter28NativeSignedWeightQuadratic.angularScalar_signed_imaginary
#print axioms CannasHarness.Chapter28NativeSignedWeightQuadratic.nativeAngularWeights_original_imaginary
#print axioms CannasHarness.Chapter28NativeSignedWeightQuadratic.nativeAngularWeights_signed_quadratic
#print axioms CannasHarness.Chapter28NativeSignedWeightQuadratic.nativeAngularWeights_zero_iff_infinitesimal_zero
#print axioms CannasHarness.Chapter28RawBookOrthonormalAngularWeights.exists_raw_book_orthonormal_angular_weights
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeTrueCharacterSpace_action
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeTrueCharacterSpaces_orthogonal
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeTrueCharacterSpaces_span
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeAppearingCharacterSpaces_span
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeAppearingCharacterSpaces_orthogonal
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeAppearingCharacterSpaces_internal
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeTrueCharacterOrthonormalBasis_mem
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeTrueCharacterOrthonormalBasis_action
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeOrthonormalCharacter_multiplicity
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeOrthonormalCoordinates_action
#print axioms CannasHarness.Chapter28ActualHermitianKernelFamily.actualHermitianSliceInclude
#print axioms CannasHarness.Chapter28ActualHermitianKernelFamily.actualHermitianSliceExtract
#print axioms CannasHarness.Chapter28ActualHermitianKernelFamily.actualHermitianKernelOperators
#print axioms CannasHarness.Chapter28ActualHermitianKernelFamily.actualHermitianKernelDerivative
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualNativeOrthonormalBasis
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualNativeOrthonormalCharacter
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualNativeAngularWeight
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualNativeAngularCoordinateJet
#print axioms CannasHarness.Chapter28ActualNativeAngularWeights.actualNativeComplexCharacterJet
#print axioms CannasHarness.Chapter28NativeRayleighAngularJets.nativeRayleighCharacterValue
#print axioms CannasHarness.Chapter28NativeRayleighAngularJets.nativeRayleighCharacterJet
#print axioms CannasHarness.Chapter28NativeRayleighAngularJets.nativeAngularWeight
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeTrueCharacterSpace
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.NativeAppearingCharacter
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeTrueCharacterOrthonormalBasis
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeOrthonormalAppearingCharacter
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeOrthonormalCharacter
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeOrthonormalCharacterDecomposition
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeAppearingCharacterFintype
#print axioms CannasHarness.Chapter28TrueCharacterOrthogonalSpaces.nativeAppearingCharacterDecidableEq
#print axioms CannasHarness.OrthonormalAngularWeightsRawAudit.Calibration.testCircleScalarIsometry
#print axioms CannasHarness.OrthonormalAngularWeightsRawAudit.Calibration.testCircleScalarRep
#print axioms CannasHarness.OrthonormalAngularWeightsRawAudit.Calibration.testCircleScalarRep_continuous
