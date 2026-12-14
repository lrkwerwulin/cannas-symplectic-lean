import CannasHarness.Chapter18ActualHamiltonianLatticeSmoothCoordinates
import CannasHarness.Chapter18NativeQuotientStandardTorusComparison

/-! The native smooth fundamental period quotient of the actual
Hamiltonian flows is the literal standard real-vector and Circle
product. Its canonical diffeomorphism to the original level component
then gives the full geometric type, without an assumed torus atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9400000
noncomputable section
open Set Function Topology ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice Ch30BookCircle CannasHarness.Chapter29StandardCircleProductManifold
variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

/-- The standard smooth product and the actual previously constructed
period quotient have the same native smooth structure. -/
theorem actual_period_quotient_standardTorusProduct {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    letI := H.periodQuotientCharted hc D hdim hreg p
    ∃ k l : ℕ, k+l=n ∧ ∃ A : Y ≃ₗ[ℝ] box k l,
      letI := standardCircleProductChartedSpace (Fin k)
      ∃ e : H.periodQuotient hc p ≃ₘ^∞⟮IY,nativePeriodTorusModel k l⟯ NativePeriodTorusProduct k l,
        ∀ t : Y, e (H.periodProj hc p t) = nativePeriodTorusParameter (A t) := by
  letI := H.periodQuotientCharted hc D hdim hreg p
  obtain ⟨k,l,hkl,A,hA,_,hL⟩ := H.actual_period_lattice_native_coordinates hc D hdim hreg p
  letI := standardCircleProductChartedSpace (Fin k)
  let π := H.periodProj hc p
  let q : box k l → H.periodQuotient hc p := π ∘ A.symm
  have hsurj : Surjective q := (H.periodProj_openQuotient hc p).surjective.comp A.symm.surjective
  have hrel (x y : box k l) : q x = q y ↔ IsIntegerBlock (x-y) := by
    change (QuotientAddGroup.mk (A.symm x) : H.periodQuotient hc p) =
      QuotientAddGroup.mk (A.symm y) ↔ _
    rw [QuotientAddGroup.eq_iff_sub_mem,hA, map_sub,A.apply_symm_apply,A.apply_symm_apply]
  obtain ⟨e,he⟩ := nativeQuotient_standardTorus_diffeomorphism q hsurj hL hrel
  refine ⟨k,l,hkl,A,e,?_⟩
  intro t
  simpa only [q,Function.comp_apply,A.symm_apply_apply] using he (A t)

/-- Original Lemma 18.11: the actual connected common regular
level component is homogeneous under the complete Hamiltonian action
and diffeomorphic to ℝ^(n−k) × (standard Circle)^k. The actual real
orbit parameter in these product coordinates is given explicitly. -/
theorem actual_original_lemma18_11_homogeneous_standardTorusProduct {c : Y}
    (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    letI := D.chartedSpace
    ∃ k l : ℕ, k+l=n ∧ ∃ A : Y ≃ₗ[ℝ] box k l,
      letI := standardCircleProductChartedSpace (Fin k)
      ∃ e : H.actualComponentOpen hc D hdim hreg p ≃ₘ^∞⟮IY,nativePeriodTorusModel k l⟯
          NativePeriodTorusProduct k l,
        Surjective (H.flowOrbitInComponent hc D hdim hreg p) ∧
        ∀ t : Y, e (H.flowOrbitInComponent hc D hdim hreg p t) =
          ((A t).2,fun i => actualBookCircleExp ((A t).1 i)) := by
  letI := D.chartedSpace
  letI := H.periodQuotientCharted hc D hdim hreg p
  obtain ⟨k,l,hkl,A,e,he⟩ := H.actual_period_quotient_standardTorusProduct hc D hdim hreg p
  letI := standardCircleProductChartedSpace (Fin k)
  let o := H.periodQuotientDiffeomorph hc D hdim hreg p
  let π := H.periodProj hc p
  let g := H.flowOrbitInComponent hc D hdim hreg p
  have hg (t : Y) : g t = o (π t) := (Subtype.ext
    (H.periodQuotientDiffeomorph_mk hc D hdim hreg p t)).symm
  refine ⟨k,l,hkl,A,o.symm.trans e,?_,?_⟩
  · have hEq : g = o ∘ π := funext hg
    change Surjective g
    rw [hEq]
    exact o.surjective.comp (H.periodProj_openQuotient hc p).surjective
  · intro t
    change e (o.symm (g t)) = _
    rw [hg,o.symm_apply_apply]
    exact he t

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.actual_period_quotient_standardTorusProduct
#print axioms ActualJointHamiltonianData.actual_original_lemma18_11_homogeneous_standardTorusProduct
end CannasHarness.Smooth.Ch18JointRegular
