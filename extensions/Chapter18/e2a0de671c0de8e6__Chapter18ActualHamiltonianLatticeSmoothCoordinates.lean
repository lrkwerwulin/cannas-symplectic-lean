import CannasHarness.Chapter18ActualHamiltonianPeriodQuotientDiffeomorph
import CannasHarness.Chapter18ActualDiscretePeriodRealClassification

/-! Apply the all-rank lattice classification to the literal periods
of the native Hamiltonian action. The new real coordinates compose
with the original quotient slice atlas, with the precise orbit
equivalence relation in those coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8600000
noncomputable section
open Set Function Topology ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice
variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

theorem periodProj_inRealLatticeCoordinates_localDiffeomorph {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) {k l : ℕ} (A : Y ≃ₗ[ℝ] box k l) :
    letI := H.periodQuotientCharted hc D hdim hreg p
    IsLocalDiffeomorph 𝓘(ℝ,box k l) IY ∞ (H.periodProj hc p ∘ A.symm) := by
  letI := H.periodQuotientCharted hc D hdim hreg p
  let e := A.symm.toContinuousLinearEquiv.toDiffeomorph
  have hπ := H.periodProj_isLocalDiffeomorph hc D hdim hreg p
  intro x
  exact IsLocalDiffeomorphAt.comp (I := 𝓘(ℝ,box k l)) (J := IY) (K := IY)
    (P := H.periodQuotient hc p) (n := ∞) (e.isLocalDiffeomorph x) (hπ (A.symm x))

/-- At every actual base point of the regular level, the stabilizer
is precisely integral in the first block and zero in the second.
The same coordinates parametrize the genuine native quotient locally
diffeomorphically and detect equality of original Hamiltonian orbits. -/
theorem actual_period_lattice_native_coordinates {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    ∃ k l : ℕ, k+l=n ∧ ∃ A : Y ≃ₗ[ℝ] box k l,
      RealPeriodCoordinates (H.periodGroup hc p) A ∧
      (∀ s t : box k l, H.flowOrbit hc p (A.symm s) = H.flowOrbit hc p (A.symm t) ↔
        IsIntegerBlock (s-t)) ∧
      letI := H.periodQuotientCharted hc D hdim hreg p
      IsLocalDiffeomorph 𝓘(ℝ,box k l) IY ∞ (H.periodProj hc p ∘ A.symm) := by
  letI := H.periodGroup_discrete hc D hdim hreg p
  obtain ⟨k,l,hkl,A,hA⟩ :=
    exists_real_period_lattice_coordinates Y (H.periodGroup hc p) (H.periodGroup_closed hc D p)
  have hY : Module.finrank ℝ Y = n := by simp
  refine ⟨k,l,hkl.trans hY,A,hA,?_,H.periodProj_inRealLatticeCoordinates_localDiffeomorph hc D hdim hreg p A⟩
  intro s t
  rw [H.flowOrbit_eq_iff_period_diff hc D hdim hreg p,(hA (A.symm s - A.symm t)),
    map_sub,A.apply_symm_apply,A.apply_symm_apply]
  rfl

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.periodProj_inRealLatticeCoordinates_localDiffeomorph
#print axioms ActualJointHamiltonianData.actual_period_lattice_native_coordinates
end CannasHarness.Smooth.Ch18JointRegular
