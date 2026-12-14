import CannasHarness.Chapter16ActualNativeProjectiveHypersurfacePivotRegularity

/-! The literally named chart pair, true zero, and same native tangent,
with exact degree-k rescaling. Nothing about arbitrary collections. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped Manifold Topology ContDiff
open CannasHarness.Ch16RegularProjectiveHypersurface
  CannasHarness.Ch16ProjectiveLinearHyperplane
  CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
  CannasHarness.Chapter24ActualOrdinaryProjectivePivots
local notation "V" => OrdinaryProjectiveModel
local notation "Q" => ActualOrdinaryProjective
local notation "C" => ordinaryStdChart

@[reducible] local instance (d : ℕ) : ChartedSpace (V d) (Q d) :=
  actualOrdinaryProjectiveChartedSpace d

theorem raw_actual_projective_degree_power_at_overlap {d k : ℕ}
    (P : ActualHomogeneousPolynomial (d+1) k) (i j : Fin (d+1)) (p : Q d)
    (hi : p ∈ (C i).source) (hj : p ∈ (C j).source) :
    actualHomogeneousDehomogenize P j (C j p) =
      (((ordinaryProjectiveNormalizedRep i (C i p)).val j)⁻¹)^k *
        actualHomogeneousDehomogenize P i (C i p) := by
  have h := actualHomogeneousDehomogenize_transition P i j (C i p)
    (homogeneousPivotTransition_mem i j p hi hj)
  rwa [homogeneousPivotTransition_forward i j p hi] at h

theorem raw_actual_projective_regularity_independent_of_pivot {d k : ℕ}
    (P : ActualHomogeneousPolynomial (d+1) k) (i j : Fin (d+1)) (p : Q d)
    (hi : p ∈ (C i).source) (hj : p ∈ (C j).source) (hp : p ∈ actualHomogeneousProjectiveZero P) :
    (∃ a : Fin d, fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) (Pi.single a (1 : ℂ)) ≠ 0) ↔
    (∃ b : Fin d, fderiv ℂ (actualHomogeneousDehomogenize P j) (C j p) (Pi.single b (1 : ℂ)) ≠ 0) :=
  actualHomogeneousDehomogenize_exists_partial_iff P i j p hi hj hp

theorem raw_actual_projective_native_derivative_transition {d k : ℕ}
    (P : ActualHomogeneousPolynomial (d+1) k) (i j : Fin (d+1)) (p : Q d)
    (hi : p ∈ (C i).source) (hj : p ∈ (C j).source) (hp : p ∈ actualHomogeneousProjectiveZero P)
    (u : TangentSpace (𝓘(ℂ,V d)) p) :
    (show ℂ from
      mfderiv (𝓘(ℂ,V d)) (𝓘(ℂ,ℂ)) (actualHomogeneousDehomogenize P j ∘ (C j : Q d → V d)) p u) =
      (((ordinaryProjectiveNormalizedRep i (C i p)).val j)⁻¹)^k *
        (show ℂ from
          mfderiv (𝓘(ℂ,V d)) (𝓘(ℂ,ℂ)) (actualHomogeneousDehomogenize P i ∘ (C i : Q d → V d)) p u) := by
  rw [actualNativeProjectiveDehomCovector_mfderiv P j p hj,
    actualNativeProjectiveDehomCovector_mfderiv P i p hi]
  exact DFunLike.congr_fun (actualNativeProjectiveDehomCovector_transition P i j p hi hj hp) u

#print axioms raw_actual_projective_degree_power_at_overlap
#print axioms raw_actual_projective_regularity_independent_of_pivot
#print axioms raw_actual_projective_native_derivative_transition
