import CannasHarness.Chapter09ZeroDimensionalCounterexamples
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.NearbyZeroRawAudit
open Ch09ZeroDimensionalCounterexamples

theorem raw_actual_compact_nonempty_point : CompactSpace Point ∧ Nonempty Point:=
  ⟨inferInstance,inferInstance⟩

theorem raw_actual_model_dimension_zero : Module.finrank ℝ Point=0 := by
  simp [Module.finrank_zero_of_subsingleton]

theorem raw_actual_H1_not_assumed : Subsingleton (DeRhamCohomology Point Point univ 1):=point_H1

theorem raw_literal_96_refuted : ¬nearbySymplectomorphismsFixedPointsStatement
  pointSymplectic pointUniformity tangentPointUniformity:=historical_9_6_false

theorem raw_literal_97_refuted : ¬nearbyLagrangianIntersectionsStatement
  pointIdentitySubmanifold pointSymplectic pointUniformity tangentPointUniformity:=historical_9_7_false

#print axioms raw_actual_compact_nonempty_point
#print axioms raw_actual_model_dimension_zero
#print axioms raw_actual_H1_not_assumed
#print axioms raw_literal_96_refuted
#print axioms raw_literal_97_refuted
end CannasHarness.Smooth.NearbyZeroRawAudit
