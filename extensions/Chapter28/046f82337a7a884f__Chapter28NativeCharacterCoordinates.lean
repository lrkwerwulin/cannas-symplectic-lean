import CannasHarness.Chapter28NativeContinuousEigencharacters
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Group.Subgroup.Map

/-! Constructed decomposition into genuine continuous characters,
with ONE index per basis line including repeated weights. The full
faithful compact group embeds as its actual closed subgroup of a torus;
there is NO assumption or claim of connectedness or torus surjectivity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open Set Topology
open scoped InnerProductSpace
namespace CannasHarness.Chapter28NativeCharacterCoordinates
open CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis
open CannasHarness.Chapter28NativeContinuousEigencharacters
variable {H V : Type*} [Group H] [TopologicalSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (rho : H→*(V≃ₗᵢ[ℂ]V))

/-- Actual character lines of the ENTIRE group, with multiplicities
kept: `character i=character j` is permitted for distinct basis indices. -/
structure NativeCharacterDecomposition where
  basis : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V
  character : Fin (Module.finrank ℂ V)→(H→ₜ*Circle)
  action : ∀ (h : H) (i : Fin (Module.finrank ℂ V)),rho h (basis i)=(character i h : ℂ)•basis i

/-- No eigenbasis or characters supplied: construct both from the
actual commuting unitary representation and its orbit continuity. -/
def nativeCharacterDecomposition [IsMulCommutative H] [FiniteDimensional ℂ V]
    (hc : ∀ v : V,Continuous (fun h : H ↦ rho h v)) : NativeCharacterDecomposition rho := by
  classical
  let b := Classical.choose (exists_native_common_eigenbasis rho)
  have hb := Classical.choose_spec (exists_native_common_eigenbasis rho)
  exact { basis := b
          character := fun i ↦ nativeEigencharacter rho (b i) (hb i) (hc (b i))
          action := fun h i ↦ nativeEigencharacter_action rho (b i) (hb i) (hc (b i)) h }

variable (C : NativeCharacterDecomposition rho)

/-- The actual simultaneous character coordinates on FULL H. -/
def nativeCharacterCoordinateHom : H→ₜ*(Fin (Module.finrank ℂ V)→Circle) where
  toFun h i := C.character i h
  map_one' := funext (fun i ↦ map_one (C.character i))
  map_mul' h k := funext (fun i ↦ map_mul (C.character i) h k)
  continuous_toFun := continuous_pi (fun i ↦ (C.character i).continuous)

theorem nativeCharacterCoordinateHom_apply (h : H) (i : Fin (Module.finrank ℂ V)) :
    nativeCharacterCoordinateHom rho C h i=C.character i h := rfl

/-- Literal direct sum expansion in invariant one-dimensional lines,
with repeated characters left intact and no assumed weight simplicity. -/
theorem nativeCharacter_direct_sum_expansion (h : H) (v : V) :
    rho h v=∑ i : Fin (Module.finrank ℂ V),(C.basis.repr v i*(C.character i h : ℂ))•C.basis i := by
  conv_lhs => rw [← C.basis.sum_repr v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [map_smul,C.action,smul_smul]

/-- Equal coordinates imply the very same original linear operator. -/
theorem nativeCharacterCoordinates_determine_action {h k : H}
    (he : nativeCharacterCoordinateHom rho C h=nativeCharacterCoordinateHom rho C k) :
    rho h=rho k := by
  apply LinearIsometryEquiv.ext
  intro v
  have hl : nativeUnitaryOperator rho h=nativeUnitaryOperator rho k := by
    apply C.basis.ext
    intro i
    change rho h (C.basis i)=rho k (C.basis i)
    rw [C.action,C.action]
    have hc : (C.character i h : ℂ)=(C.character i k : ℂ) :=
      congrArg (fun f : Fin (Module.finrank ℂ V)→Circle ↦ (f i : ℂ)) he
    rw [hc]
  exact congrArg (fun L : Module.End ℂ V ↦ L v) hl

/-- Faithfulness, NOT a dimension/lattice assumption, gives injection. -/
theorem nativeCharacterCoordinates_injective (hf : Function.Injective rho) :
    Function.Injective (nativeCharacterCoordinateHom rho C) := by
  intro h k he
  exact hf (nativeCharacterCoordinates_determine_action rho C he)

/-- ACTUAL closed embedding of the whole compact group, with finite
and disconnected groups fully retained. No full-torus assertion. -/
theorem nativeCharacterCoordinates_closedEmbedding [CompactSpace H]
    (hf : Function.Injective rho) : IsClosedEmbedding (nativeCharacterCoordinateHom rho C) :=
  (nativeCharacterCoordinateHom rho C).continuous.isClosedEmbedding
    (nativeCharacterCoordinates_injective rho C hf)

/-- Genuine homeomorphism onto the ACTUAL image, not onto a guessed torus. -/
def nativeCharacterCoordinates_imageHomeomorph [CompactSpace H]
    (hf : Function.Injective rho) :
    H≃ₜSet.range (nativeCharacterCoordinateHom rho C) :=
  (nativeCharacterCoordinates_closedEmbedding rho C hf).isEmbedding.toHomeomorph

theorem nativeCharacterCoordinates_range_closed [CompactSpace H]
    (hf : Function.Injective rho) : IsClosed (Set.range (nativeCharacterCoordinateHom rho C)) :=
  (nativeCharacterCoordinates_closedEmbedding rho C hf).isClosed_range

/-- The image is an actual subgroup of the product circle group. -/
def nativeCharacterCoordinateSubgroup : Subgroup (Fin (Module.finrank ℂ V)→Circle) :=
  (nativeCharacterCoordinateHom rho C).toMonoidHom.range

theorem nativeCharacterCoordinateSubgroup_carrier :
    (nativeCharacterCoordinateSubgroup rho C : Set (Fin (Module.finrank ℂ V)→Circle))=
      Set.range (nativeCharacterCoordinateHom rho C) := rfl

end CannasHarness.Chapter28NativeCharacterCoordinates
