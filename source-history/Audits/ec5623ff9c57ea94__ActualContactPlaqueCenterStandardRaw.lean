import CannasHarness.Chapter10ActualContactPlaqueCenterStandard

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Metric
open scoped Manifold ContDiff
namespace CannasHarness.Smooth
open Ch10ActualOriginalContactReebChart Ch10ActualContactReebFlow
open Ch10ActualContactReebFlowbox Ch10ActualContactPlaqueCenterStandard
open Ch10ActualStandardContactPfaff Ch30ActualCircleCoupling
theorem ActualContactPlaqueCenterStandardRaw {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (DarbouxModel n×ℝ) M]
  {H : ContactStructure (DarbouxModel n×ℝ) M} {p : M}
  {A : ActualOriginalContactReebChart H p}
  {P : ActualContactReebFlowGerm A} (Q : ActualOriginalReebFlowbox P)
  {d : ℝ} (hd : 0<d)
  (hR : ball (0 : ActualReebPlaque A) d×ˢIoo (-d) d⊆Q.chart.source) :
  ∃ L : ActualReebPlaque A≃L[ℝ]DarbouxModel n,
    actualNormalizedContactPlaqueOne P L 0=0 ∧
    (∀ u v : DarbouxModel n, extDeriv (actualNormalizedContactPlaqueOne P L) 0 ![u,v] =
      ∑ i : Fin n, (u.1 i*v.2 i-v.1 i*u.2 i)) ∧
    ContDiffOn ℝ ∞ (actualNormalizedContactPlaqueOne P L) (L.symm ⁻¹' ball 0 d) ∧
    actualNativeLeftNondegenerate (extDeriv (actualStandardContactPlaqueOne n) 0) := by
  obtain ⟨L,h0,hEq,hSmooth,hNd⟩ := exists_actual_contact_plaque_center_standard Q hd hR
  refine ⟨L,h0,?_,hSmooth,hNd⟩
  intro u v
  rw [hEq,actual_standard_contact_plaque_exterior]
  rfl
#print axioms ActualContactPlaqueCenterStandardRaw
end CannasHarness.Smooth

