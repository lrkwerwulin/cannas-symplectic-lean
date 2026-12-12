import CannasHarness.Chapter28RawBookFullHCharacters
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! Independent raw/entire-H tests, including genuine positive Hermitian
norm, true full stabilizer character decomposition, finite disconnected
nontrivial sign subgroup, and repeated-character two-dimensional action.
No supplied unitary model/eigenbasis/continuous character in raw entry. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped InnerProductSpace ContDiff Manifold
namespace CannasHarness.HermitianCharactersRawAudit.Book
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
open CannasHarness.Chapter28RawToricSliceComplexSupport
open CannasHarness.Chapter28NativeToricSliceDimension
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28NativeCharacterCoordinates
open CannasHarness.Chapter28ActualHermitianSliceCharacters
open CannasHarness.Chapter28RawBookFullHCharacters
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
      (P0 : ActualRadialOrbitTube psi p C0),
      Nonempty (ActualHamiltonianOrbitMomentComparison eta (originalToric_pointPreservation psi eta mu ht) S0 C0 P0 mu) ∧
      Nonempty (ActualToricSliceComplexSupport S0) ∧
      ∃ Z : NativeCharacterDecomposition (actualHermitianSliceUnitaryRepresentation eta
        (originalToric_pointPreservation psi eta mu ht) S0),
      IsClosedEmbedding (nativeCharacterCoordinateHom _ Z) ∧
      Function.Injective (nativeCharacterCoordinateHom _ Z) ∧
      Module.finrank ℂ (NativeHermitianModel (actualSliceHermitianData eta S0))=
        Module.finrank ℝ (actualToricOrbitLinear psi p).ker :=
  exists_raw_book_fullH_character_coordinates psi eta mu ht p
end CannasHarness.HermitianCharactersRawAudit.Book

namespace CannasHarness.HermitianCharactersRawAudit.Native
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28NativeHermitianUnitaryLift
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (P : NativeCompatibleHermitianData V)
example : NormedAddCommGroup (NativeHermitianModel P) := inferInstance
example : InnerProductSpace ℂ (NativeHermitianModel P) := inferInstance
example : IsScalarTower ℝ ℂ (NativeHermitianModel P) := inferInstance
example : NormedSpace ℝ (NativeHermitianModel P) := inferInstance
example (x y : NativeHermitianModel P) :
    (inner ℂ x y).re=P.B x.down (P.J y.down) := rfl
example (x y : NativeHermitianModel P) :
    (inner ℂ x y).im=P.B x.down y.down := rfl
example (x : NativeHermitianModel P) (hx : x≠0) : 0<(inner ℂ x x).re := by
  exact (re_inner_self_pos (𝕜 := ℂ)).mpr hx
example (x : NativeHermitianModel P) : ‖Complex.I•x‖=‖x‖ := by simp [norm_smul]
example [FiniteDimensional ℝ V] :
    Continuous (fun x : NativeHermitianModel P ↦ x.down) := nativeHermitianModel_down_continuous P
example [FiniteDimensional ℝ V] :
    @Continuous V (NativeHermitianModel P) (inferInstance : TopologicalSpace V)
      (inferInstance : TopologicalSpace (NativeHermitianModel P)) (fun x ↦ ULift.up x) :=
  nativeHermitianModel_up_continuous P
example [FiniteDimensional ℝ V] : NativeHermitianModel P≃L[ℝ]V :=
  nativeHermitianModelRealContinuousEquiv P
end CannasHarness.HermitianCharactersRawAudit.Native

namespace CannasHarness.HermitianCharactersRawAudit.FullGroup
open CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis
open CannasHarness.Chapter28NativeContinuousEigencharacters
open CannasHarness.Chapter28NativeCharacterCoordinates
variable {H V : Type*} [Group H] [IsMulCommutative H] [TopologicalSpace H]
 [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
 (rho : H→*(V≃ₗᵢ[ℂ]V)) (hc : ∀v : V,Continuous (fun h : H ↦ rho h v))
example : ∃b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
    ∀i,b i∈nativeCommonEigenvectors rho := exists_native_common_eigenbasis rho
example : NativeCharacterDecomposition rho := nativeCharacterDecomposition rho hc
example (C : NativeCharacterDecomposition rho) (h : H) (v : V) :
    rho h v=∑i : Fin (Module.finrank ℂ V),(C.basis.repr v i*(C.character i h : ℂ))•C.basis i :=
  nativeCharacter_direct_sum_expansion rho C h v
example (C : NativeCharacterDecomposition rho) :
    Continuous (nativeCharacterCoordinateHom rho C) := (nativeCharacterCoordinateHom rho C).continuous
example (C : NativeCharacterDecomposition rho) (hf : Function.Injective rho) :
    Function.Injective (nativeCharacterCoordinateHom rho C) := nativeCharacterCoordinates_injective rho C hf
example [CompactSpace H] (C : NativeCharacterDecomposition rho) (hf : Function.Injective rho) :
    IsClosedEmbedding (nativeCharacterCoordinateHom rho C) := nativeCharacterCoordinates_closedEmbedding rho C hf
example [CompactSpace H] (C : NativeCharacterDecomposition rho) (hf : Function.Injective rho) :
    H≃ₜSet.range (nativeCharacterCoordinateHom rho C) := nativeCharacterCoordinates_imageHomeomorph rho C hf
example [CompactSpace H] (C : NativeCharacterDecomposition rho) (hf : Function.Injective rho) :
    IsClosed (Set.range (nativeCharacterCoordinateHom rho C)) := nativeCharacterCoordinates_range_closed rho C hf
end CannasHarness.HermitianCharactersRawAudit.FullGroup

namespace CannasHarness.HermitianCharactersRawAudit.Nonvacuous
open CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis
open CannasHarness.Chapter28NativeContinuousEigencharacters
open CannasHarness.Chapter28NativeCharacterCoordinates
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

theorem testCircleScalar_common (v : V) (hv : v≠0) :
    v∈nativeCommonEigenvectors (testCircleScalarRep V) :=
  ⟨hv,fun z ↦ (z : ℂ),fun _z ↦ rfl⟩

theorem testCircleScalar_faithful [Nontrivial V] : Function.Injective (testCircleScalarRep V) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  intro z w he
  apply Circle.ext
  apply smul_left_injective ℂ hv
  dsimp only
  exact DFunLike.congr_fun he v

example (z : Circle) :
    nativeEigencharacter (testCircleScalarRep ℂ) 1
      (testCircleScalar_common ℂ 1 one_ne_zero) (testCircleScalarRep_continuous ℂ 1) z=z := by
  apply Circle.ext
  have he := nativeEigencharacter_action (testCircleScalarRep ℂ) 1
    (testCircleScalar_common ℂ 1 one_ne_zero) (testCircleScalarRep_continuous ℂ 1) z
  change (z : ℂ)*(1 : ℂ)=(_ : ℂ)*(1 : ℂ) at he
  simpa only [mul_one] using he.symm

-- Every nonzero line in scalar action has the SAME actual character;
-- multiplicity two is genuinely present, not erased by reindexing weights.
example : ∃ C : NativeCharacterDecomposition (testCircleScalarRep (EuclideanSpace ℂ (Fin 2))),
    (∀i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))),∀z : Circle,C.character i z=z) ∧
    Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))=2 := by
  let V2 := EuclideanSpace ℂ (Fin 2)
  let C := nativeCharacterDecomposition (testCircleScalarRep V2) (testCircleScalarRep_continuous V2)
  refine ⟨C,?_,by simp⟩
  intro i z
  apply Circle.ext
  apply smul_left_injective ℂ (C.basis.ne_zero i)
  dsimp only
  exact (C.action z i).symm

/-- Literal nontrivial finite disconnected subgroup, not just a finite
order element of the connected Circle. -/
def testSigns : Subgroup Circle where
  carrier := {z | z^2=1}
  one_mem' := by simp
  mul_mem' ha hb := by simp only [Set.mem_setOf_eq] at ha hb ⊢;rw [mul_pow,ha,hb,one_mul]
  inv_mem' ha := by simp only [Set.mem_setOf_eq] at ha ⊢;rw [inv_pow,ha,inv_one]

theorem testSigns_two_values (z : testSigns) : (z.val=1 ∨ z.val= -1) := by
  have hz : (z.val : ℂ)^2=1 := congrArg (fun w : Circle ↦ (w : ℂ)) z.property
  rcases (sq_eq_one_iff).mp hz with h | h
  · exact Or.inl (Circle.ext h)
  · exact Or.inr (Circle.ext h)

local instance testSignsFinite : Finite testSigns := by
  have hs : (testSigns : Set Circle).Finite := by
    apply ((Set.finite_singleton (1 : Circle)).union (Set.finite_singleton (-1 : Circle))).subset
    intro z hz
    exact (testSigns_two_values ⟨z,hz⟩).elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr h)
  exact hs.to_subtype

local instance testSignsCompact : CompactSpace testSigns := Finite.compactSpace

def testSignScalarRep : testSigns→*(ℂ≃ₗᵢ[ℂ]ℂ) :=
  (testCircleScalarRep ℂ).comp testSigns.subtype

theorem testSignScalar_continuous (v : ℂ) : Continuous (fun z : testSigns ↦ testSignScalarRep z v) :=
  (testCircleScalarRep_continuous ℂ v).comp continuous_subtype_val

theorem testSignScalar_faithful : Function.Injective testSignScalarRep :=
  (testCircleScalar_faithful ℂ).comp Subtype.val_injective

example : ∃ C : NativeCharacterDecomposition testSignScalarRep,
    IsClosedEmbedding (nativeCharacterCoordinateHom testSignScalarRep C) := by
  let C := nativeCharacterDecomposition testSignScalarRep testSignScalar_continuous
  exact ⟨C,nativeCharacterCoordinates_closedEmbedding testSignScalarRep C testSignScalar_faithful⟩
example : ∃ z : testSigns, z≠1 ∧ testSignScalarRep z 1= -1 := by
  let z : testSigns := ⟨-1,by change (-1 : Circle)^2=1;simp⟩
  refine ⟨z,?_,?_⟩
  · intro he
    have hc : (-1 : ℂ)=1 := congrArg (fun z : testSigns ↦ (z.val : ℂ)) he
    norm_num at hc
  · change (-1 : ℂ)•(1 : ℂ)= -1
    simp
end CannasHarness.HermitianCharactersRawAudit.Nonvacuous

-- ALL_NEW_AXIOM_AUDITS: production objects, proofs, instances and fields.
#print axioms CannasHarness.Chapter28ActualHermitianSliceCharacters.actualFullStabilizerCharacter_action
#print axioms CannasHarness.Chapter28ActualHermitianSliceCharacters.actualFullStabilizerCharacterHom_injective
#print axioms CannasHarness.Chapter28ActualHermitianSliceCharacters.actualFullStabilizerCharacterHom_closedEmbedding
#print axioms CannasHarness.Chapter28ActualHermitianSliceCharacters.actualHermitianSlice_real_dimension
#print axioms CannasHarness.Chapter28ActualHermitianSliceCharacters.actualHermitianSlice_toric_dimension
#print axioms CannasHarness.Chapter28ActualHermitianUnitarySlice.actualSlice_original_B_preserved
#print axioms CannasHarness.Chapter28ActualHermitianUnitarySlice.actualHermitianSliceUnitaryRepresentation_native
#print axioms CannasHarness.Chapter28ActualHermitianUnitarySlice.actualHermitianSlice_pair_real
#print axioms CannasHarness.Chapter28ActualHermitianUnitarySlice.actualHermitianSlice_pair_imaginary
#print axioms CannasHarness.Chapter28ActualHermitianUnitarySlice.actualHermitianSlice_norm_squared
#print axioms CannasHarness.Chapter28ActualHermitianUnitarySlice.actualHermitianSliceUnitaryRepresentation_orbit_continuous
#print axioms CannasHarness.Chapter28ActualHermitianUnitarySlice.actualHermitianSliceUnitaryRepresentation_faithful
#print axioms CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis.nativeUnitaryOperator_mul
#print axioms CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis.nativeUnitaryOperator_inner_move
#print axioms CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis.nativeUnitarySymmetricOperator_symmetric
#print axioms CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis.nativeUnitaryOperator_commute
#print axioms CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis.nativeUnitarySymmetricOperator_commute
#print axioms CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis.nativeUnitaryOperator_reconstruction
#print axioms CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis.nativeCommonEigenvectors_span
#print axioms CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis.exists_native_common_eigenbasis
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.nativeCharacterCoordinateHom_apply
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.nativeCharacter_direct_sum_expansion
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.nativeCharacterCoordinates_determine_action
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.nativeCharacterCoordinates_injective
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.nativeCharacterCoordinates_closedEmbedding
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.nativeCharacterCoordinates_range_closed
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.nativeCharacterCoordinateSubgroup_carrier
#print axioms CannasHarness.Chapter28NativeContinuousEigencharacters.nativeEigenvalue_action
#print axioms CannasHarness.Chapter28NativeContinuousEigencharacters.nativeEigenvalue_one
#print axioms CannasHarness.Chapter28NativeContinuousEigencharacters.nativeEigenvalue_mul
#print axioms CannasHarness.Chapter28NativeContinuousEigencharacters.nativeEigenvalue_norm
#print axioms CannasHarness.Chapter28NativeContinuousEigencharacters.nativeEigenvalue_continuous
#print axioms CannasHarness.Chapter28NativeContinuousEigencharacters.nativeEigencharacter_value
#print axioms CannasHarness.Chapter28NativeContinuousEigencharacters.nativeEigencharacter_action
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.nativeCompatible_J_preserves
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.nativeCompatible_J_left
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.nativeHermitianPairing_real
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.nativeHermitianPairing_imaginary
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.nativeHermitianPairing_invariant
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModel_inner
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModel_down_continuous
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModel_up_continuous
#print axioms CannasHarness.Chapter28NativeHermitianUnitaryLift.nativeHermitianModelLinearEquiv_actual
#print axioms CannasHarness.Chapter28NativeHermitianUnitaryLift.nativeHermitianModelIsometry_actual
#print axioms CannasHarness.Chapter28NativeHermitianUnitaryLift.nativeHermitianUnitaryRepresentation_actual
#print axioms CannasHarness.Chapter28NativeHermitianUnitaryLift.nativeHermitianUnitaryRepresentation_injective
#print axioms CannasHarness.Chapter28NativeHermitianUnitaryLift.nativeHermitianUnitaryRepresentation_orbit_continuous
#print axioms CannasHarness.Chapter28RawBookFullHCharacters.exists_raw_book_fullH_character_coordinates
#print axioms CannasHarness.Chapter28ActualHermitianSliceCharacters.actualHermitianSliceCharacterDecomposition
#print axioms CannasHarness.Chapter28ActualHermitianSliceCharacters.actualFullStabilizerCharacterHom
#print axioms CannasHarness.Chapter28ActualHermitianUnitarySlice.actualSliceHermitianData
#print axioms CannasHarness.Chapter28ActualHermitianUnitarySlice.actualHermitianSliceUnitaryRepresentation
#print axioms CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis.nativeUnitaryOperator
#print axioms CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis.nativeUnitarySymmetricOperator
#print axioms CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis.nativeCommonEigenvectors
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.NativeCharacterDecomposition
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.NativeCharacterDecomposition.mk
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.nativeCharacterDecomposition
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.nativeCharacterCoordinateHom
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.nativeCharacterCoordinates_imageHomeomorph
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.nativeCharacterCoordinateSubgroup
#print axioms CannasHarness.Chapter28NativeContinuousEigencharacters.nativeEigenvalue
#print axioms CannasHarness.Chapter28NativeContinuousEigencharacters.nativeEigencharacter
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.NativeCompatibleHermitianData
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.NativeCompatibleHermitianData.mk
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.nativeCompatiblePair
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.nativeHermitianPairing
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.nativeHermitianCore
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.NativeHermitianModel
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModelRealEquiv
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModelRealContinuousEquiv
#print axioms CannasHarness.Chapter28NativeHermitianUnitaryLift.nativeHermitianModelLinearEquiv
#print axioms CannasHarness.Chapter28NativeHermitianUnitaryLift.nativeHermitianModelIsometry
#print axioms CannasHarness.Chapter28NativeHermitianUnitaryLift.nativeHermitianUnitaryRepresentation
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModelAddGroup
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModelRealModule
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModelComplexModule
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModelCore
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModelNormedGroup
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModelInner
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModelScalarTower
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModelRealNormedSpace
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModelFiniteReal
#print axioms CannasHarness.Chapter28NativeHermitianModelCopy.nativeHermitianModelFiniteComplex
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.NativeCharacterDecomposition.basis
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.NativeCharacterDecomposition.character
#print axioms CannasHarness.Chapter28NativeCharacterCoordinates.NativeCharacterDecomposition.action
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.NativeCompatibleHermitianData.B
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.NativeCompatibleHermitianData.J
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.NativeCompatibleHermitianData.alternating
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.NativeCompatibleHermitianData.square_neg
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.NativeCompatibleHermitianData.compatible_symmetric
#print axioms CannasHarness.Chapter28NativeHermitianCoreFromCompatible.NativeCompatibleHermitianData.compatible_positive
#print axioms CannasHarness.HermitianCharactersRawAudit.Nonvacuous.testCircleScalarIsometry
#print axioms CannasHarness.HermitianCharactersRawAudit.Nonvacuous.testCircleScalarRep
#print axioms CannasHarness.HermitianCharactersRawAudit.Nonvacuous.testCircleScalarRep_continuous
#print axioms CannasHarness.HermitianCharactersRawAudit.Nonvacuous.testCircleScalar_common
#print axioms CannasHarness.HermitianCharactersRawAudit.Nonvacuous.testCircleScalar_faithful
#print axioms CannasHarness.HermitianCharactersRawAudit.Nonvacuous.testSigns
#print axioms CannasHarness.HermitianCharactersRawAudit.Nonvacuous.testSigns_two_values
#print axioms CannasHarness.HermitianCharactersRawAudit.Nonvacuous.testSignsFinite
#print axioms CannasHarness.HermitianCharactersRawAudit.Nonvacuous.testSignsCompact
#print axioms CannasHarness.HermitianCharactersRawAudit.Nonvacuous.testSignScalarRep
#print axioms CannasHarness.HermitianCharactersRawAudit.Nonvacuous.testSignScalar_continuous
#print axioms CannasHarness.HermitianCharactersRawAudit.Nonvacuous.testSignScalar_faithful
