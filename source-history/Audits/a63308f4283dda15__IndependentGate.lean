import CannasHarness.Chapter30ActualPrincipalAngleSeam

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawAudit

variable {G F H Z B : Type*}
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [TopologicalSpace B] [ChartedSpace H B]

theorem raw_exact_missing_original_chart_section_is_interior_rotated_slice
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=H) φ π)
    (j : ActualBookCircleMarking G) (b : B) :
    ∃ (U : Opens B) (V W : Opens Z)
      (d : Diffeomorph (ModelWithCorners.prod 𝓘(ℝ,H) 𝓘(ℝ,ℝ)) 𝓘(ℝ,F)
        (U×actualBookOpenTurn) V ∞)
      (r : Diffeomorph (ModelWithCorners.prod 𝓘(ℝ,H) 𝓘(ℝ,ℝ)) 𝓘(ℝ,F)
        (U×actualBookOpenTurn) W ∞),
      b∈U ∧
      (∀ q : U×actualBookOpenTurn, π (d q:Z)=(q.1:B) ∧ π (r q:Z)=(q.1:B)) ∧
      {z : Z | π z∈U ∧ z∉V} =
        (fun q : U×actualBookOpenTurn => (r q:Z)) '' {q | (q.2:ℝ)=1/2} :=
  actual_principal_original_seam_is_rotated_slice φ π hπ j b

#print axioms raw_exact_missing_original_chart_section_is_interior_rotated_slice
end CannasHarness.Smooth.Ch30BookCircle.RawAudit
