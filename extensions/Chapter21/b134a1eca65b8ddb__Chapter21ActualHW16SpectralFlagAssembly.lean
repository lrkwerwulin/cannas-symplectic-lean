import CannasHarness.Chapter21ActualHW16OrthogonalSpectralFlag

/-! Every orthogonal spectral flag reconstructs a Hermitian matrix with exactly
the prescribed real spectrum and multiplicities. The components are recovered
as literal eigenspaces, and the reconstruction is injective. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "V" => ι → ℂ
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

namespace Hw16OrthogonalSpectralFlag

variable {ls : ι → ℝ}

def assemble (Q : Hw16OrthogonalSpectralFlag ls) : H :=
  ∑ r : Set.range ls, r.val • Q.projector r

theorem assemble_coe (Q : Hw16OrthogonalSpectralFlag ls) :
    (Q.assemble : M) = ∑ r : Set.range ls, ((r.val : ℝ):ℂ) • (Q.projector r : M) := by
  change (selfAdjoint.submodule ℝ M).subtype (∑ r : Set.range ls, r.val • Q.projector r) = _
  rw [map_sum]
  rfl

theorem projector_mul_assemble (Q : Hw16OrthogonalSpectralFlag ls) (r : Set.range ls) :
    (Q.projector r : M) * (Q.assemble : M) = ((r.val:ℝ):ℂ) • (Q.projector r : M) := by
  rw [Q.assemble_coe,Matrix.mul_sum,Finset.sum_eq_single r]
  · rw [Matrix.mul_smul,Q.idempotent]
  · intro s _ hs
    rw [Matrix.mul_smul,Q.orthogonal _ _ hs.symm,smul_zero]
  · simp

theorem assemble_mul_projector (Q : Hw16OrthogonalSpectralFlag ls) (r : Set.range ls) :
    (Q.assemble : M) * (Q.projector r : M) = ((r.val:ℝ):ℂ) • (Q.projector r : M) := by
  rw [Q.assemble_coe,Matrix.sum_mul,Finset.sum_eq_single r]
  · rw [Matrix.smul_mul,Q.idempotent]
  · intro s _ hs
    rw [Matrix.smul_mul,Q.orthogonal _ _ hs,smul_zero]
  · simp

private theorem projector_mulVec_eigen (Q : Hw16OrthogonalSpectralFlag ls) (r : Set.range ls)
    {z : ℂ} {x : V} (hx : (Q.assemble : M) *ᵥ x = z • x) :
    (((r.val:ℝ):ℂ) - z) • ((Q.projector r : M) *ᵥ x) = 0 := by
  rw [sub_smul,sub_eq_zero]
  calc
    ((r.val:ℝ):ℂ) • ((Q.projector r : M) *ᵥ x) =
        (((r.val:ℝ):ℂ) • (Q.projector r : M)) *ᵥ x := (Matrix.smul_mulVec _ _ _).symm
    _ = (Q.projector r : M) *ᵥ ((Q.assemble : M) *ᵥ x) := by
      rw [Matrix.mulVec_mulVec,Q.projector_mul_assemble]
    _ = z • ((Q.projector r : M) *ᵥ x) := by rw [hx,Matrix.mulVec_smul]

theorem projector_mulVec_eigen_ne (Q : Hw16OrthogonalSpectralFlag ls) (r : Set.range ls)
    {z : ℂ} {x : V} (hx : x ∈ hw16ActualEigenspace (Q.assemble : M) z)
    (hr : ((r.val:ℝ):ℂ) ≠ z) : (Q.projector r : M) *ᵥ x = 0 :=
  (smul_eq_zero.mp (Q.projector_mulVec_eigen r
    ((hw16ActualEigenspace_mem_iff _ _ _).mp hx))).resolve_left (sub_ne_zero.mpr hr)

theorem assemble_eigenspace (Q : Hw16OrthogonalSpectralFlag ls) (r : Set.range ls) :
    hw16ActualEigenspace (Q.assemble : M) ((r.val:ℝ):ℂ) = Q.subspace r := by
  ext x
  rw [subspace_mem_iff,hw16ActualEigenspace_mem_iff]
  constructor
  · intro hx
    have hsum := Q.projected_vectors_sum x
    rw [Finset.sum_eq_single r] at hsum
    · exact hsum
    · intro s _ hs
      exact Q.projector_mulVec_eigen_ne s ((hw16ActualEigenspace_mem_iff _ _ _).mpr hx)
        (fun he => hs (Subtype.ext (Complex.ofReal_injective he)))
    · simp
  · intro hx
    rw [← hx,Matrix.mulVec_mulVec,Q.assemble_mul_projector,Matrix.smul_mulVec]

theorem assemble_eigenspace_outside (Q : Hw16OrthogonalSpectralFlag ls) (z : ℂ)
    (hz : ∀ r : Set.range ls, ((r.val:ℝ):ℂ) ≠ z) :
    hw16ActualEigenspace (Q.assemble : M) z = ⊥ := by
  ext x
  rw [Submodule.mem_bot]
  constructor
  · intro hx
    calc
      x = ∑ r : Set.range ls, (Q.projector r : M) *ᵥ x := (Q.projected_vectors_sum x).symm
      _ = 0 := Finset.sum_eq_zero (fun r _ => Q.projector_mulVec_eigen_ne r hx (hz r))
  · rintro rfl
    exact Submodule.zero_mem _

theorem assemble_mem_fixedSpectrum (Q : Hw16OrthogonalSpectralFlag ls) :
    Q.assemble ∈ hw16HermitianFixedSpectrum ls := by
  classical
  intro z
  by_cases h : ∃ r : Set.range ls, ((r.val:ℝ):ℂ) = z
  · obtain ⟨r,rfl⟩ := h
    change Module.finrank ℂ (hw16ActualEigenspace (Q.assemble : M) ((r.val:ℝ):ℂ)) = _
    rw [Q.assemble_eigenspace,Q.subspace_finrank]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i => Complex.ofReal_inj.symm)
  · have h' (r : Set.range ls) : ((r.val:ℝ):ℂ) ≠ z := fun hr => h ⟨r,hr⟩
    letI : IsEmpty {i : ι // (ls i : ℂ) = z} := ⟨fun i => h ⟨⟨ls i,⟨i,rfl⟩⟩,i.property⟩⟩
    change Module.finrank ℂ (hw16ActualEigenspace (Q.assemble : M) z) =
      Nat.card {i : ι // (ls i : ℂ) = z}
    rw [Q.assemble_eigenspace_outside z h']
    simp

theorem assemble_injective :
    Function.Injective (assemble (ls:=ls)) := by
  classical
  intro Q W hQW
  apply ext_projector
  intro r
  apply Subtype.ext
  apply Matrix.mulVec_injective
  funext x
  have hmem (s : Set.range ls) :
      (Q.projector s : M) *ᵥ x ∈ hw16ActualEigenspace (W.assemble : M) ((s.val:ℝ):ℂ) := by
    rw [← hQW,Q.assemble_eigenspace]
    exact ⟨x,rfl⟩
  calc
    (Q.projector r : M) *ᵥ x =
        ∑ s : Set.range ls, (W.projector r : M) *ᵥ ((Q.projector s : M) *ᵥ x) := by
      symm
      rw [Finset.sum_eq_single r]
      · rw [← W.subspace_mem_iff,← W.assemble_eigenspace]
        exact hmem r
      · intro s _ hs
        exact W.projector_mulVec_eigen_ne r (hmem s)
          (fun he => hs (Subtype.ext (Complex.ofReal_injective he).symm))
      · simp
    _ = (W.projector r : M) *ᵥ (∑ s : Set.range ls, (Q.projector s : M) *ᵥ x) :=
      (map_sum (W.projector r : M).mulVecLin _ _).symm
    _ = (W.projector r : M) *ᵥ x := by rw [Q.projected_vectors_sum]

end Hw16OrthogonalSpectralFlag

#print axioms Hw16OrthogonalSpectralFlag.projector_mul_assemble
#print axioms Hw16OrthogonalSpectralFlag.assemble_eigenspace
#print axioms Hw16OrthogonalSpectralFlag.assemble_eigenspace_outside
#print axioms Hw16OrthogonalSpectralFlag.assemble_mem_fixedSpectrum
#print axioms Hw16OrthogonalSpectralFlag.assemble_injective
end CannasHarness.Smooth.Ch21HW16
