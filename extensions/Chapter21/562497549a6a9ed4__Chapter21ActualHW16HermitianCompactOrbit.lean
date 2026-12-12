import CannasHarness.Chapter21ActualHW16HermitianConjugationGenerator

/-! Actual compactness and a native local lifting reduction for the
Hermitian unitary orbit. Compactness does not supply its smooth structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

theorem hw16ActualUnitary_entry_norm_le_one (A : U) (i j : ι) : ‖(A:M) i j‖ ≤ 1 := by
  have hb : ‖(A:M) i j‖ ^ 2 ≤ ∑ k, ‖(A:M) i k‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖(A:M) i k‖) (Finset.mem_univ j)
  have hA : (A:M)*(A:M)ᴴ = 1 := (Unitary.mem_iff.mp A.property).2
  have hM : ((A:M)*(A:M)ᴴ) i i = (∑ k : ι, ‖(A:M) i k‖ ^ 2 : ℝ) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,← starRingEnd_apply,RCLike.mul_conj]
    norm_cast
  rw [hA,Matrix.one_apply_eq] at hM
  have hR : (∑ k : ι, ‖(A:M) i k‖ ^ 2) = (1 : ℝ) := by exact_mod_cast hM.symm
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp (hb.trans hR.le)

theorem hw16ActualUnitaryGroup_compact :
    IsCompact ((Matrix.unitaryGroup ι ℂ : Set M)) := by
  have hC : IsClosed ((Matrix.unitaryGroup ι ℂ : Set M)) := by
    change IsClosed {A : M | A ∈ Matrix.unitaryGroup ι ℂ}
    simp only [Matrix.mem_unitaryGroup_iff]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have hB : IsCompact ((Metric.closedBall (0 : ℂ) 1).matrix : Set M) :=
    (isCompact_closedBall (0 : ℂ) 1).matrix
  refine hB.of_isClosed_subset hC ?_
  intro A hA i j
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hw16ActualUnitary_entry_norm_le_one ⟨A,hA⟩ i j

theorem hw16ActualUnitaryOrbitMap_continuous (ξ : H) :
    Continuous (fun A : U => A • ξ) := by
  have hc : Continuous (fun A : U => (A:M)) := continuous_subtype_val
  exact ((hc.mul continuous_const).mul (continuous_star.comp hc)).subtype_mk _

theorem hw16ActualHermitianOrbit_compact (ξ : H) :
    IsCompact (MulAction.orbit U ξ) := by
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (hw16ActualUnitaryGroup_compact (ι := ι))
  exact isCompact_range (hw16ActualUnitaryOrbitMap_continuous ξ)

theorem hw16ActualHermitianOrbit_closed (ξ : H) : IsClosed (MulAction.orbit U ξ) :=
  (hw16ActualHermitianOrbit_compact ξ).isClosed

private theorem hw16UnitaryRightMul_continuous (B : U) : Continuous (fun A : U => A * B) :=
  (continuous_subtype_val.mul continuous_const).subtype_mk _

/-- Any identity neighbourhood in the actual compact acting group supplies
representatives of every orbit point in some ambient neighbourhood of ξ.
This does not assert the existence of a continuous or smooth chosen lift. -/
theorem hw16ActualHermitianOrbit_representatives_near_identity (ξ : H) {V : Set U}
    (hV : IsOpen V) (h1 : 1 ∈ V) :
    ∃ W : Set H, IsOpen W ∧ ξ ∈ W ∧
      W ∩ MulAction.orbit U ξ ⊆ (fun A : U => A • ξ) '' V := by
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (hw16ActualUnitaryGroup_compact (ι := ι))
  let f : U → H := fun A => A • ξ
  let S : Set U := ⋃ K : {g : U // g • ξ = ξ}, (fun A : U => A * (K:U)⁻¹) ⁻¹' V
  have hS : IsOpen S := isOpen_iUnion fun K => hV.preimage (hw16UnitaryRightMul_continuous (K:U)⁻¹)
  have hS_m (A : U) : A ∈ S ↔ ∃ B ∈ V, f A = f B := by
    constructor
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨K,hK⟩
      refine ⟨A*(K:U)⁻¹,hK,?_⟩
      have hK' : ((K:U)⁻¹) • ξ = ξ := inv_smul_eq_iff.mpr K.property.symm
      change A • ξ = (A * (K:U)⁻¹) • ξ
      rw [mul_smul,hK']
    · rintro ⟨B,hB,hf⟩
      have hK : (B⁻¹ * A) • ξ = ξ := by
        rw [mul_smul,inv_smul_eq_iff]
        exact hf
      refine Set.mem_iUnion.mpr ⟨⟨B⁻¹*A,hK⟩,?_⟩
      change A * (B⁻¹ * A)⁻¹ ∈ V
      simpa only [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel,one_mul] using hB
  let W : Set H := (f '' Sᶜ)ᶜ
  have hW : IsOpen W := ((hw16ActualUnitaryOrbitMap_continuous ξ).isClosedMap Sᶜ hS.isClosed_compl).isOpen_compl
  refine ⟨W,hW,?_,?_⟩
  · rintro ⟨A,hA,he⟩
    exact hA ((hS_m A).2 ⟨1,h1,he.trans (one_smul U ξ).symm⟩)
  · intro v hv
    rcases hv.2 with ⟨A,hA⟩
    have hh : A ∈ S := by
      by_contra h
      exact hv.1 ⟨A,h,hA⟩
    rcases (hS_m A).1 hh with ⟨B,hB,he⟩
    exact ⟨B,hB,he.symm.trans hA⟩

#print axioms hw16ActualUnitaryGroup_compact
#print axioms hw16ActualHermitianOrbit_compact
#print axioms hw16ActualHermitianOrbit_closed
#print axioms hw16ActualHermitianOrbit_representatives_near_identity
end CannasHarness.Smooth.Ch21HW16
