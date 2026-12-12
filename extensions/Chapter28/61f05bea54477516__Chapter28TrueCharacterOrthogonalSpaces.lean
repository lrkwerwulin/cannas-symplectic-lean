import CannasHarness.Chapter28NativeCharacterCoordinates
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Genuine orthogonal decomposition indexed by TRUE continuous full-H
characters, not an assumed weight list. Repeated characters form one
whole eigenspace and remain with their EXACT complex multiplicity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Submodule
open scoped InnerProductSpace ComplexConjugate
namespace CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis
open CannasHarness.Chapter28NativeCharacterCoordinates
variable {H V : Type*} [Group H] [TopologicalSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (rho : H→*(V≃ₗᵢ[ℂ]V))

/-- The ACTUAL entire-H character eigenspace, not a chosen basis span. -/
def nativeTrueCharacterSpace (chi : H→ₜ*Circle) : Submodule ℂ V :=
  ⨅h : H,Module.End.eigenspace (nativeUnitaryOperator rho h) (chi h : ℂ)

theorem nativeTrueCharacterSpace_action (chi : H→ₜ*Circle)
    (v : nativeTrueCharacterSpace rho chi) (h : H) :
    rho h v.val=(chi h : ℂ)•v.val :=
  Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp v.property h)

/-- Distinct true characters have orthogonal entire eigenspaces.
Nothing excludes a repeated character's higher-dimensional space. -/
theorem nativeTrueCharacterSpaces_orthogonal :
    OrthogonalFamily ℂ (fun chi : H→ₜ*Circle ↦ nativeTrueCharacterSpace rho chi)
      (fun chi ↦ (nativeTrueCharacterSpace rho chi).subtypeₗᵢ) := by
  intro chi psi hne u v
  change inner ℂ u.val v.val=0
  by_contra hn
  have hchar (h : H) : chi h=psi h := by
    have he := (rho h).inner_map_map u.val v.val
    rw [nativeTrueCharacterSpace_action rho chi u h,nativeTrueCharacterSpace_action rho psi v h,
      inner_smul_left,inner_smul_right] at he
    have hs : (starRingEnd ℂ) (chi h : ℂ)*(psi h : ℂ)=1 := by
      apply mul_right_cancel₀ hn
      simpa only [one_mul,mul_assoc] using he
    have hg : (chi h)⁻¹*psi h=1 := by
      apply Circle.ext
      change ((chi h)⁻¹ : ℂ)*(psi h : ℂ)=1
      rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
      exact hs
    exact inv_mul_eq_one.mp hg
  exact hne (ContinuousMonoidHom.ext hchar)

variable [FiniteDimensional ℂ V] [IsMulCommutative H]
  (hc : ∀v : V,Continuous (fun h : H ↦ rho h v))

include hc in
/-- Spanning follows from the ACTUALLY constructed previous common
basis/characters; no character decomposition is supplied as an input. -/
theorem nativeTrueCharacterSpaces_span :
    (⨆chi : H→ₜ*Circle,nativeTrueCharacterSpace rho chi)=⊤ := by
  let C := nativeCharacterDecomposition rho hc
  apply top_unique
  rw [← C.basis.span_eq]
  apply Submodule.span_le.mpr
  rintro v ⟨i,rfl⟩
  apply Submodule.mem_iSup_of_mem (C.character i)
  exact (Submodule.mem_iInf _).mpr (fun h ↦ Module.End.mem_eigenspace_iff.mpr (C.action h i))


/-- Exactly the FINITE actual character image of the constructed basis.
A character is listed ONCE here, but its whole eigenspace is retained. -/
def NativeAppearingCharacter := Set.range (nativeCharacterDecomposition rho hc).character

local instance nativeAppearingCharacterFintype : Fintype (NativeAppearingCharacter rho hc) :=
  (Set.finite_range (nativeCharacterDecomposition rho hc).character).fintype
local instance nativeAppearingCharacterDecidableEq : DecidableEq (NativeAppearingCharacter rho hc) :=
  Classical.decEq _

include hc in
theorem nativeAppearingCharacterSpaces_span :
    (⨆chi : NativeAppearingCharacter rho hc,nativeTrueCharacterSpace rho chi.val)=⊤ := by
  let C := nativeCharacterDecomposition rho hc
  apply top_unique
  rw [← C.basis.span_eq]
  apply Submodule.span_le.mpr
  rintro v ⟨i,rfl⟩
  apply Submodule.mem_iSup_of_mem (⟨C.character i,⟨i,rfl⟩⟩ : NativeAppearingCharacter rho hc)
  exact (Submodule.mem_iInf _).mpr (fun h ↦ Module.End.mem_eigenspace_iff.mpr (C.action h i))

theorem nativeAppearingCharacterSpaces_orthogonal :
    OrthogonalFamily ℂ
      (fun chi : NativeAppearingCharacter rho hc ↦ nativeTrueCharacterSpace rho chi.val)
      (fun chi ↦ (nativeTrueCharacterSpace rho chi.val).subtypeₗᵢ) := by
  intro chi psi hne u v
  exact nativeTrueCharacterSpaces_orthogonal rho
    (fun h ↦ hne (Subtype.ext h)) u v

/-- Genuine orthogonal INTERNAL direct sum of whole character spaces,
including exact repeated-weight multiplicity and all H components. -/
theorem nativeAppearingCharacterSpaces_internal :
    DirectSum.IsInternal (fun chi : NativeAppearingCharacter rho hc ↦ nativeTrueCharacterSpace rho chi.val) := by
  classical
  rw [OrthogonalFamily.isInternal_iff]
  · rw [nativeAppearingCharacterSpaces_span rho hc,top_orthogonal_eq_bot]
  · exact nativeAppearingCharacterSpaces_orthogonal rho hc

/-- Orthonormalization takes place INSIDE each true character space. -/
def nativeTrueCharacterOrthonormalBasis :
    OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V := by
  classical
  exact (nativeAppearingCharacterSpaces_internal rho hc).subordinateOrthonormalBasis rfl
    (nativeAppearingCharacterSpaces_orthogonal rho hc)

/-- Each actual ON line retains its complete genuine continuous
character; repeated characters are NOT collapsed to a single line. -/
def nativeOrthonormalAppearingCharacter (i : Fin (Module.finrank ℂ V)) :
    NativeAppearingCharacter rho hc := by
  classical
  exact (nativeAppearingCharacterSpaces_internal rho hc).subordinateOrthonormalBasisIndex rfl i
    (nativeAppearingCharacterSpaces_orthogonal rho hc)

def nativeOrthonormalCharacter (i : Fin (Module.finrank ℂ V)) : H→ₜ*Circle :=
  (nativeOrthonormalAppearingCharacter rho hc i).val

theorem nativeTrueCharacterOrthonormalBasis_mem (i : Fin (Module.finrank ℂ V)) :
    nativeTrueCharacterOrthonormalBasis rho hc i∈
      nativeTrueCharacterSpace rho (nativeOrthonormalCharacter rho hc i) := by
  classical
  exact (nativeAppearingCharacterSpaces_internal rho hc).subordinateOrthonormalBasis_subordinate rfl i
    (nativeAppearingCharacterSpaces_orthogonal rho hc)

theorem nativeTrueCharacterOrthonormalBasis_action (h : H) (i : Fin (Module.finrank ℂ V)) :
    rho h (nativeTrueCharacterOrthonormalBasis rho hc i)=
      (nativeOrthonormalCharacter rho hc i h : ℂ)•nativeTrueCharacterOrthonormalBasis rho hc i :=
  nativeTrueCharacterSpace_action rho _ ⟨_,nativeTrueCharacterOrthonormalBasis_mem rho hc i⟩ h

/-- EXACT multiplicity: a repeated weight of dimension r produces r
orthonormal lines. This is not a simplicity/distinctness assumption. -/
theorem nativeOrthonormalCharacter_multiplicity (chi : NativeAppearingCharacter rho hc) :
    Finset.card {i | nativeOrthonormalAppearingCharacter rho hc i=chi}=
      Module.finrank ℂ (nativeTrueCharacterSpace rho chi.val) := by
  classical
  exact (nativeAppearingCharacterSpaces_internal rho hc).card_filter_subordinateOrthonormalBasisIndex_eq rfl
    (nativeAppearingCharacterSpaces_orthogonal rho hc) chi

/-- The new ON coordinates still intertwine the SAME full-H action. -/
def nativeOrthonormalCharacterDecomposition : NativeCharacterDecomposition rho where
  basis := (nativeTrueCharacterOrthonormalBasis rho hc).toBasis
  character := nativeOrthonormalCharacter rho hc
  action := nativeTrueCharacterOrthonormalBasis_action rho hc

/-- Exact diagonal coordinate formula: the new coordinates are a TRUE
linear isometry, unlike the earlier arbitrary common-line basis. -/
theorem nativeOrthonormalCoordinates_action (h : H) (v : V)
    (i : Fin (Module.finrank ℂ V)) :
    (nativeTrueCharacterOrthonormalBasis rho hc).repr (rho h v) i=
      (nativeOrthonormalCharacter rho hc i h : ℂ)*(nativeTrueCharacterOrthonormalBasis rho hc).repr v i := by
  let e := nativeTrueCharacterOrthonormalBasis rho hc
  have he := nativeUnitaryOperator_inner_move rho h⁻¹ (e i) v
  change inner ℂ (rho h⁻¹ (e i)) v=inner ℂ (e i) (rho (h⁻¹)⁻¹ v) at he
  rw [inv_inv] at he
  change inner ℂ (rho h⁻¹ (nativeTrueCharacterOrthonormalBasis rho hc i)) v=_ at he
  rw [nativeTrueCharacterOrthonormalBasis_action,inner_smul_left] at he
  have hConj : (starRingEnd ℂ) (nativeOrthonormalCharacter rho hc i h⁻¹ : ℂ)=
      (nativeOrthonormalCharacter rho hc i h : ℂ) := by
    rw [map_inv,Circle.coe_inv_eq_conj,Complex.conj_conj]
  rw [hConj] at he
  simpa only [OrthonormalBasis.repr_apply_apply] using he.symm

end CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
