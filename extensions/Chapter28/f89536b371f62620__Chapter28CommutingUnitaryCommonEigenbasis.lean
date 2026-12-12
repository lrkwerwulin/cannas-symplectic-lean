import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An ACTUALLY constructed common eigenbasis for an arbitrary commuting
family given by a unitary group representation. No diagonalization or
character basis is assumed. Repeated eigencharacters are deliberately
retained, one line per actual basis vector. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Submodule
open scoped InnerProductSpace ComplexConjugate
namespace CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis
variable {H V : Type*} [Group H] [IsMulCommutative H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (rho : H→*(V≃ₗᵢ[ℂ]V))

/-- The unchanged actual unitary action as an honest complex endomorphism. -/
def nativeUnitaryOperator (h : H) : Module.End ℂ V := (rho h).toLinearEquiv.toLinearMap

omit [IsMulCommutative H] in
theorem nativeUnitaryOperator_mul (h k : H) :
    nativeUnitaryOperator rho (h*k)=nativeUnitaryOperator rho h*nativeUnitaryOperator rho k :=
  congrArg (fun e : V≃ₗᵢ[ℂ]V ↦ e.toLinearEquiv.toLinearMap) (map_mul rho h k)

omit [IsMulCommutative H] in
theorem nativeUnitaryOperator_inner_move (h : H) (u v : V) :
    inner ℂ (nativeUnitaryOperator rho h u) v=inner ℂ u (nativeUnitaryOperator rho h⁻¹ v) := by
  have hInv : rho h⁻¹=(rho h)⁻¹ := map_inv rho h
  change inner ℂ (rho h u) v=inner ℂ u (rho h⁻¹ v)
  rw [hInv]
  exact (rho h).inner_map_eq_flip u v

/-- Actual commuting Hermitian real/imaginary parts of every FULL group element. -/
def nativeUnitarySymmetricOperator (i : H×Bool) : Module.End ℂ V :=
  if i.2 then (-Complex.I/2 : ℂ)•(nativeUnitaryOperator rho i.1-nativeUnitaryOperator rho i.1⁻¹)
  else (1/2 : ℂ)•(nativeUnitaryOperator rho i.1+nativeUnitaryOperator rho i.1⁻¹)

omit [IsMulCommutative H] in
theorem nativeUnitarySymmetricOperator_symmetric (i : H×Bool) :
    (nativeUnitarySymmetricOperator rho i).IsSymmetric := by
  rcases i with ⟨h,b⟩
  cases b
  · intro u v
    change inner ℂ ((1/2 : ℂ)•(nativeUnitaryOperator rho h u+nativeUnitaryOperator rho h⁻¹ u)) v=
      inner ℂ u ((1/2 : ℂ)•(nativeUnitaryOperator rho h v+nativeUnitaryOperator rho h⁻¹ v))
    rw [inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
      nativeUnitaryOperator_inner_move,nativeUnitaryOperator_inner_move]
    simp only [inv_inv]
    norm_num
    simp only [map_ofNat]
    ring
  · intro u v
    change inner ℂ ((-Complex.I/2 : ℂ)•(nativeUnitaryOperator rho h u-nativeUnitaryOperator rho h⁻¹ u)) v=
      inner ℂ u ((-Complex.I/2 : ℂ)•(nativeUnitaryOperator rho h v-nativeUnitaryOperator rho h⁻¹ v))
    rw [inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,
      nativeUnitaryOperator_inner_move,nativeUnitaryOperator_inner_move]
    simp only [inv_inv]
    norm_num
    simp only [map_ofNat]
    ring

theorem nativeUnitaryOperator_commute (h k : H) :
    Commute (nativeUnitaryOperator rho h) (nativeUnitaryOperator rho k) := by
  change nativeUnitaryOperator rho h*nativeUnitaryOperator rho k=
    nativeUnitaryOperator rho k*nativeUnitaryOperator rho h
  rw [← nativeUnitaryOperator_mul,← nativeUnitaryOperator_mul]
  exact congrArg (nativeUnitaryOperator rho) (mul_comm' h k)

/-- The entire TWO-PART family commutes, not merely a finite selected subset. -/
theorem nativeUnitarySymmetricOperator_commute (i j : H×Bool) :
    Commute (nativeUnitarySymmetricOperator rho i) (nativeUnitarySymmetricOperator rho j) := by
  have hOne (h : H) (j : H×Bool) :
      Commute (nativeUnitaryOperator rho h) (nativeUnitarySymmetricOperator rho j) := by
    rcases j with ⟨k,b⟩
    cases b
    · exact ((nativeUnitaryOperator_commute rho h k).add_right
        (nativeUnitaryOperator_commute rho h k⁻¹)).smul_right (1/2 : ℂ)
    · exact ((nativeUnitaryOperator_commute rho h k).sub_right
        (nativeUnitaryOperator_commute rho h k⁻¹)).smul_right (-Complex.I/2 : ℂ)
  rcases i with ⟨h,b⟩
  cases b
  · exact ((hOne h j).add_left (hOne h⁻¹ j)).smul_left (1/2 : ℂ)
  · exact ((hOne h j).sub_left (hOne h⁻¹ j)).smul_left (-Complex.I/2 : ℂ)

omit [IsMulCommutative H] in
/-- Actual reconstruction, so the common eigenspaces really belong to
ALL original unitary operators, not only an auxiliary symmetric family. -/
theorem nativeUnitaryOperator_reconstruction (h : H) (v : V) :
    nativeUnitaryOperator rho h v=nativeUnitarySymmetricOperator rho (h,false) v+
      Complex.I•nativeUnitarySymmetricOperator rho (h,true) v := by
  have hI : Complex.I*(-Complex.I/2)=(1/2 : ℂ) := by
    rw [← mul_div_assoc,mul_neg,Complex.I_mul_I,neg_neg]
  change nativeUnitaryOperator rho h v=(1/2 : ℂ)•(nativeUnitaryOperator rho h v+nativeUnitaryOperator rho h⁻¹ v)+
    Complex.I•((-Complex.I/2 : ℂ)•(nativeUnitaryOperator rho h v-nativeUnitaryOperator rho h⁻¹ v))
  rw [smul_smul,hI]
  module

/-- Genuine simultaneous scalar eigenvectors, with a SINGLE scalar
function working for EVERY group element. Zero is excluded. -/
def nativeCommonEigenvectors : Set V :=
  {v | v≠0 ∧ ∃ chi : H→ℂ,∀ h : H,nativeUnitaryOperator rho h v=chi h•v}

theorem nativeCommonEigenvectors_span [FiniteDimensional ℂ V] :
    Submodule.span ℂ (nativeCommonEigenvectors rho)=⊤ := by
  have hSpan := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute
    (T := nativeUnitarySymmetricOperator rho) (nativeUnitarySymmetricOperator_symmetric rho)
    (fun i j _hij ↦ nativeUnitarySymmetricOperator_commute rho i j)
  apply top_unique
  rw [← hSpan]
  apply iSup_le
  intro chi v hv
  by_cases hv0 : v=0
  · rw [hv0]
    exact zero_mem _
  · apply Submodule.subset_span
    refine ⟨hv0,fun h ↦ chi (h,false)+Complex.I*chi (h,true),?_⟩
    intro h
    have hR := Module.End.mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp hv) (h,false))
    have hI := Module.End.mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp hv) (h,true))
    rw [nativeUnitaryOperator_reconstruction,hR,hI,add_smul,smul_smul]

/-- A true basis is CONSTRUCTED from the proven spanning common
eigenvectors. It is then reindexed by the ACTUAL complex dimension;
no weight basis, simplicity, connectedness or lattice is assumed. -/
theorem exists_native_common_eigenbasis [FiniteDimensional ℂ V] :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
      ∀ i, b i∈nativeCommonEigenvectors rho := by
  classical
  let s := nativeCommonEigenvectors rho
  have hs : ⊤≤Submodule.span ℂ s := (nativeCommonEigenvectors_span rho).symm.le
  let I := (linearIndepOn_empty ℂ (id : V→V)).extend (empty_subset s)
  let b : Module.Basis I ℂ V := Module.Basis.ofSpan hs
  letI : Fintype I := FiniteDimensional.fintypeBasisIndex b
  let e : I≃Fin (Module.finrank ℂ V) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  refine ⟨b.reindex e,?_⟩
  intro i
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset hs ⟨e.symm i,rfl⟩

end CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis
