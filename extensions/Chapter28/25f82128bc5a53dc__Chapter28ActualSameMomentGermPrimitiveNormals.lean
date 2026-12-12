import CannasHarness.Chapter28PositiveIntegralBasisTransition
import CannasHarness.Chapter28ActualMarkedPeriodDualTests
import CannasHarness.Chapter28ActualStabilizerRationalPeriodBasis

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology LinearMap Module
namespace CannasHarness.Chapter28ActualSameMomentGermPrimitiveNormals
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28PositiveIntegralBasisTransition
open CannasHarness.Chapter28ActualMarkedPeriodDualTests
open CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer
open CannasHarness.Chapter28ActualStabilizerRationalPeriodBasis
variable {n : ℕ} {I J : Type}

/-- In the same prescribed full ambient integral marking, equality of
the original positive normal cones determines the integral basis
vectors themselves, not only the span and rays. -/
theorem actualSameMarkedCone_reindex_integral_normals
    (P : Submodule ℝ (Fin n→ℝ)) (b : Basis I ℤ (stockProperPeriodSubmodule P))
    (d : Basis J ℤ (stockProperPeriodSubmodule P))
    (h : actualMarkedMomentCone (fun i : I=>stockIntegralPeriodCast (b i : Fin n→ℤ)) =
      actualMarkedMomentCone (fun j : J=>stockIntegralPeriodCast (d j : Fin n→ℤ))) :
    ∃ e : J≃I,∀ j,d j=b (e j) := by
  classical
  have hB (i:I) (j:J) : 0≤b.repr (d j) i := by
    apply actualPeriodCone_mem_iff_nonneg_integer_coordinates P b (d j) _ i
    intro ξ hξ
    rw [h] at hξ
    exact hξ j
  have hD (j:J) (i:I) : 0≤d.repr (b i) j := by
    apply actualPeriodCone_mem_iff_nonneg_integer_coordinates P d (b i) _ j
    intro ξ hξ
    rw [←h] at hξ
    exact hξ i
  letI : Module.Finite ℤ (stockProperPeriodSubmodule P) := Module.Finite.of_injective
    (stockProperPeriodSubmodule P).subtype Subtype.val_injective
  letI : Finite I := Module.Finite.finite_basis b
  letI : Finite J := Module.Finite.finite_basis d
  letI : Fintype I := Fintype.ofFinite _
  letI : Fintype J := Fintype.ofFinite _
  exact positiveIntegralBasis_exact_reindex b d hB hD

/-- Two original closed connected stabilizers with legitimate normal
period bases for the SAME local moment image have identical ambient
subgroup and exactly the same primitive period vectors, up to a
genuine relabeling. Their real-span condition is proved, not added. -/
theorem actualSameMarkedMomentGerm_matches_primitive_normals
    (H H' : Subgroup (Fin n→Circle))
    (hH : IsClosed (H : Set (Fin n→Circle))) (hH' : IsClosed (H' : Set (Fin n→Circle)))
    (hc : IsConnected (H : Set (Fin n→Circle))) (hc' : IsConnected (H' : Set (Fin n→Circle)))
    (b : Basis I ℤ (stockProperPeriodSubmodule (fullRealLineSpace (actualTorusClosedLift H))))
    (d : Basis J ℤ (stockProperPeriodSubmodule (fullRealLineSpace (actualTorusClosedLift H'))))
    (Δ : Set ((Fin n→ℝ)→L[ℝ]ℝ)) (q : (Fin n→ℝ)→L[ℝ]ℝ)
    {U U' : Set ((Fin n→ℝ)→L[ℝ]ℝ)} (hU : U∈𝓝 0) (hU' : U'∈𝓝 0)
    (hP : ∀ ξ∈U,q+ξ∈Δ ↔ ξ∈actualMarkedMomentCone (fun i:I=>stockIntegralPeriodCast (b i : Fin n→ℤ)))
    (hP' : ∀ ξ∈U',q+ξ∈Δ ↔ ξ∈actualMarkedMomentCone (fun j:J=>stockIntegralPeriodCast (d j : Fin n→ℤ))) :
    H=H' ∧ ∃ e : J≃I, ∀ j,(d j : Fin n→ℤ)=(b (e j) : Fin n→ℤ) := by
  have h := actualMarkedMomentGerm_determines_connected_stabilizer H H' hH hH' hc hc'
    (fun i : I=>stockIntegralPeriodCast (b i : Fin n→ℤ))
    (fun j : J=>stockIntegralPeriodCast (d j : Fin n→ℤ))
    (actualClosedStabilizer_prescribed_period_basis_spans H hH b).symm
    (actualClosedStabilizer_prescribed_period_basis_spans H' hH' d).symm Δ q hU hU' hP hP'
  refine ⟨h,?_⟩
  subst H'
  have hG : (fun ξ=> ξ∈actualMarkedMomentCone (fun i:I=>stockIntegralPeriodCast (b i : Fin n→ℤ))) =ᶠ[𝓝 0]
      (fun ξ=> ξ∈actualMarkedMomentCone (fun j:J=>stockIntegralPeriodCast (d j : Fin n→ℤ))) := by
    filter_upwards [hU,hU'] with ξ hξ hξ'
    exact propext ((hP ξ hξ).symm.trans (hP' ξ hξ'))
  have hCone := actualMarkedMomentCone_eq_of_germ _ _ hG
  obtain ⟨e,he⟩ := actualSameMarkedCone_reindex_integral_normals _ b d hCone
  exact ⟨e,fun j=>congrArg Subtype.val (he j)⟩

end CannasHarness.Chapter28ActualSameMomentGermPrimitiveNormals
