import CannasHarness.Chapter05ActualCollisionTimeSmooth
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasCollisionRaw
open CannasHarness.Smooth
open Ch05OriginalArcSmoothInverse Ch05OriginalChiCircle Ch05LocalBoundaryDefining
open Ch05NonGrazingCollision Ch05ActualCollisionTimeSmooth Ch05InwardChordHomeomorph
open Ch05CanonicalInwardNormal Ch05ActualAnnulusPhase Ch05CompactRayExit
variable (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
variable (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
variable (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
variable (hId : BookOneTurnIdentification χ)

include hχ hb hu hp hId in
theorem raw_actual_boundary_defining (a : ℝ) :
    ∃ W : Set ℂ, IsOpen W ∧ χ a ∈ W ∧ ∃ ρ : ℂ → ℝ,
      ContDiffOn ℝ ∞ ρ W ∧ ρ (χ a) = 0 ∧
      HasFDerivAt ρ (innerSL ℝ (Complex.I * deriv χ a)) (χ a) ∧
      ∀ z, z ∈ W → (z ∈ frontier K ↔ ρ z = 0) :=
  exists_actual_boundary_defining_function K χ hχ hu hb hp hId a

-- No convexity, geometric normal, or one-turn premise for raw scalar derivative.
include hχ in
theorem raw_true_covector_of_constructed_equation (a : ℝ) (E : OpenPartialHomeomorph ℝ ℝ)
    (ha : a ∈ E.source) (hE : ∀ t, E t = projectedParameter χ a t)
    (hsm : ContDiffOn ℝ ∞ E.symm E.target) :
    HasFDerivAt (arcDefining χ a E) (innerSL ℝ (Complex.I * deriv χ a)) (χ a) :=
  arcDefining_hasFDerivAt χ hχ a E ha hE hsm

include hK hs hχ hb hu in
theorem raw_strict_normal_of_actual_next_collision (s : InwardPhase K) :
    inner ℝ (inwardNormal K χ hb (interiorPoint K hK.isClosed hs χ hb hu)
      ⟨exitPoint K hK hs s, (exit_spec K hK hs s).endpoint⟩) s.1.2 < 0 :=
  actual_exit_normal_strict K hK hs χ hχ hb hu s

include hχ hb hu in
theorem raw_nongrazing_without_identification (s : InwardPhase K) (a : ℝ)
    (ha : χ a = exitPoint K hK hs s) : inner ℝ (Complex.I * deriv χ a) s.1.2 ≠ 0 :=
  actual_exit_arcNormal_ne_zero K hK hs χ hχ hb hu s a ha

-- This test constructs its defining equation and its NONZERO derivative;
-- no defining equation, transverse derivative, or collision-time selector is input.
include hχ hb hu hp hId in
theorem raw_constructed_equation_actual_time_derivative (s : InwardPhase K) (a : ℝ)
    (ha : χ a = exitPoint K hK hs s) :
    ∃ W : Set ℂ, IsOpen W ∧ exitPoint K hK hs s ∈ W ∧ ∃ ρ : ℂ → ℝ,
      ContDiffOn ℝ ∞ ρ W ∧
      (∀ z, z ∈ W → (z ∈ frontier K ↔ ρ z = 0)) ∧
      HasDerivAt (fun t => ρ (ray s.1.1 s.1.2 t))
        (inner ℝ (Complex.I * deriv χ a) s.1.2) (exitDuration K hK hs s) ∧
      inner ℝ (Complex.I * deriv χ a) s.1.2 ≠ 0 := by
  obtain ⟨W, hW, hWa, ρ, hsm, _, hd, hchar⟩ :=
    exists_actual_boundary_defining_function K χ hχ hu hb hp hId a
  exact ⟨W, hW, ha ▸ hWa, ρ, hsm, hchar,
    actual_exit_equation_derivative K hK hs χ hχ hb hu s a ha ρ hd⟩

-- Parameters are native Banach spaces. Actual phase is supplied, but its
-- exit time, differentiability, transverse collision, and inverse are NOT.
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
include hχ hb hu hp hId in
theorem raw_actual_time_smooth_at (s : P → InwardPhase K) (x : P)
    (hpos : ContDiffAt ℝ ∞ (fun y => (s y).1.1) x)
    (hvel : ContDiffAt ℝ ∞ (fun y => (s y).1.2) x) :
    ContDiffAt ℝ ∞ (fun y => exitDuration K hK hs (s y)) x :=
  actual_exitDuration_contDiffAt K hK hs χ hχ hb hu hp hId s x hpos hvel

include hχ hb hu hp hId in
theorem raw_actual_point_smooth_at (s : P → InwardPhase K) (x : P)
    (hpos : ContDiffAt ℝ ∞ (fun y => (s y).1.1) x)
    (hvel : ContDiffAt ℝ ∞ (fun y => (s y).1.2) x) :
    ContDiffAt ℝ ∞ (fun y => exitPoint K hK hs (s y)) x :=
  actual_exitPoint_contDiffAt K hK hs χ hχ hb hu hp hId s x hpos hvel

include hχ hb hu hp hId in
theorem raw_globally_actual_time_smooth (s : P → InwardPhase K)
    (hpos : ContDiff ℝ ∞ (fun y => (s y).1.1))
    (hvel : ContDiff ℝ ∞ (fun y => (s y).1.2)) :
    ContDiff ℝ ∞ (fun y => exitDuration K hK hs (s y)) :=
  actual_exitDuration_contDiff K hK hs χ hχ hb hu hp hId s hpos hvel

include hχ hb hu hp hId in
theorem raw_globally_actual_point_smooth (s : P → InwardPhase K)
    (hpos : ContDiff ℝ ∞ (fun y => (s y).1.1))
    (hvel : ContDiff ℝ ∞ (fun y => (s y).1.2)) :
    ContDiff ℝ ∞ (fun y => exitPoint K hK hs (s y)) :=
  actual_exitPoint_contDiff K hK hs χ hχ hb hu hp hId s hpos hvel

-- Real 2-dimensional parameters are a concrete literal coordinate specialization.
include hχ hb hu hp hId in
theorem raw_real_two_parameter_actual_time (s : ℝ × ℝ → InwardPhase K) (z : ℝ × ℝ)
    (hpos : ContDiffAt ℝ ∞ (fun y => (s y).1.1) z)
    (hvel : ContDiffAt ℝ ∞ (fun y => (s y).1.2) z) :
    ContDiffAt ℝ ∞ (fun y => exitDuration K hK hs (s y)) z :=
  actual_exitDuration_contDiffAt K hK hs χ hχ hb hu hp hId s z hpos hvel

#print axioms raw_actual_boundary_defining
#print axioms raw_true_covector_of_constructed_equation
#print axioms raw_strict_normal_of_actual_next_collision
#print axioms raw_nongrazing_without_identification
#print axioms raw_constructed_equation_actual_time_derivative
#print axioms raw_actual_time_smooth_at
#print axioms raw_actual_point_smooth_at
#print axioms raw_globally_actual_time_smooth
#print axioms raw_globally_actual_point_smooth
#print axioms raw_real_two_parameter_actual_time
end CannasCollisionRaw
