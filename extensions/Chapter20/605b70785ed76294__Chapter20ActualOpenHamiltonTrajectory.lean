import CannasHarness.Chapter20ActualOpenHamiltonVectorCovariance
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
Cannas da Silva §20.3, PDF131 p.123 b004–b005 and PDF132 p.124 b001:
transport an actual supplied trajectory through the genuine cotangent partial
chart on its given real time set. This is not an existence or global atlas claim.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff Topology

noncomputable section

namespace CannasHarness.Chapter20ActualOpenHamiltonTrajectory

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualOpenLegendreOverlap
open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20ActualOpenHamiltonianCovariance
open CannasHarness.Chapter20ActualOpenHamiltonVectorCovariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Native signed Hamilton equation along a supplied restricted time set. -/
def SolvesOn (H : Phase E → ℝ) (S : Set ℝ) (γ : ℝ → Phase E) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt γ (nativeHamiltonVector (fderiv ℝ H (γ t))) S t

/-- Changing the extension of an actual time-set curve does not change its
within-time equation. -/
theorem solvesOn_congr (H : Phase E → ℝ) {S : Set ℝ}
    {γ δ : ℝ → Phase E} (h : EqOn γ δ S) :
    SolvesOn H S γ ↔ SolvesOn H S δ := by
  constructor
  · intro hγ t ht
    have hh := (hγ t ht).congr h.symm (h ht).symm
    rw [h ht] at hh
    exact hh
  · intro hδ t ht
    have hh := (hδ t ht).congr h (h ht)
    rw [← h ht] at hh
    exact hh

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Actual forward and reverse trajectory transport on the literal time set.
For the reverse implication use the inverse derivative at the mapped phase
point and the actual partial inverse identity only on S. -/
theorem actual_hamilton_trajectory_transport [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (hb : FibersBijective c.e.source F) (hnd : FibersRegular c.e.source F)
    (S : Set ℝ) (γ : ℝ → Phase X) (hγ : MapsTo γ S c.cotangentPartial.source) :
    SolvesOn (hamiltonianOn c.e.source F hb) S γ ↔
      SolvesOn (newHamiltonian c F hf hb) S ((c.cotangentPartial : Phase X → Phase Y) ∘ γ) := by
  let K : Phase X → Phase Y := c.cotangentPartial
  let L : Phase Y → Phase X := c.cotangentPartial.symm
  let H := hamiltonianOn c.e.source F hb
  let G := newHamiltonian c F hf hb
  constructor
  · intro h t ht
    have hp := hγ ht
    have hK : HasFDerivAt K (fderiv ℝ K (γ t)) (γ t) :=
      (cotangent_hasFDerivAt_source c hp).differentiableAt.hasFDerivAt
    have hC := hK.comp_hasDerivWithinAt t (h t ht)
    have hW : fderiv ℝ K (γ t) (nativeHamiltonVector (fderiv ℝ H (γ t))) =
        nativeHamiltonVector (fderiv ℝ G (K (γ t))) :=
      actual_signed_hamilton_vector_covariance c F hf hb hnd hp
    change HasDerivWithinAt (K ∘ γ) (fderiv ℝ K (γ t)
      (nativeHamiltonVector (fderiv ℝ H (γ t)))) S t at hC
    rw [hW] at hC
    exact hC
  · intro h t ht
    have hp := hγ ht
    have hq : K (γ t) ∈ c.cotangentPartial.target := c.cotangentPartial.map_source hp
    have hL : HasFDerivAt L (fderiv ℝ L (K (γ t))) (K (γ t)) :=
      (((phaseOverlap c).backward_at hq).differentiableAt (by simp)).hasFDerivAt
    have hC := hL.comp_hasDerivWithinAt t (h t ht)
    change HasDerivWithinAt (L ∘ K ∘ γ) (fderiv ℝ L (K (γ t))
      (nativeHamiltonVector (fderiv ℝ G (K (γ t))))) S t at hC
    have hW : fderiv ℝ K (γ t) (nativeHamiltonVector (fderiv ℝ H (γ t))) =
        nativeHamiltonVector (fderiv ℝ G (K (γ t))) :=
      actual_signed_hamilton_vector_covariance c F hf hb hnd hp
    have hInv : (fderiv ℝ L (K (γ t))).comp (fderiv ℝ K (γ t)) =
        ContinuousLinearMap.id ℝ (Phase X) :=
      (phaseOverlap c).backward_forward hp
    have hVel : fderiv ℝ L (K (γ t)) (nativeHamiltonVector (fderiv ℝ G (K (γ t)))) =
        nativeHamiltonVector (fderiv ℝ H (γ t)) := by
      rw [← hW]
      exact congrArg (fun T : Phase X →L[ℝ] Phase X =>
        T (nativeHamiltonVector (fderiv ℝ H (γ t)))) hInv
    have hGerm : EqOn γ (L ∘ K ∘ γ) S := by
      intro s hs
      exact (c.cotangentPartial.left_inv (hγ hs)).symm
    rw [hVel] at hC
    exact hC.congr hGerm (hGerm ht)

theorem actual_recharted_trajectory_target
    (c : Overlap X Y) (S : Set ℝ) (γ : ℝ → Phase X)
    (hγ : MapsTo γ S c.cotangentPartial.source) :
    MapsTo ((c.cotangentPartial : Phase X → Phase Y) ∘ γ) S c.cotangentPartial.target :=
  fun _ ht => c.cotangentPartial.map_source (hγ ht)

/-- Actual derivative of the supplied configuration path in the other chart,
within the same time set. -/
theorem actual_position_velocity_within
    (c : Overlap X Y) (S : Set ℝ) (q : ℝ → X) (hqU : MapsTo q S c.e.source)
    (hq : DifferentiableOn ℝ q S) (hS : UniqueDiffOn ℝ S) {t : ℝ} (ht : t ∈ S) :
    derivWithin ((c.e : X → Y) ∘ q) S t =
      fderiv ℝ (c.e : X → Y) (q t) (derivWithin q S t) := by
  have hc := ((c.forward_at (hqU ht)).differentiableAt (by simp)).hasFDerivAt
  exact (hc.comp_hasDerivWithinAt t (hq t ht).hasDerivWithinAt).derivWithin (hS t ht)

/-- Actual phase trajectory formed by the Legendre lift of the actual
within-time velocity of the supplied configuration curve. -/
def legendreClockLift (F : X × X → ℝ) (S : Set ℝ) (q : ℝ → X) : ℝ → Phase X :=
  fun t => legendre F (q t,derivWithin q S t)

theorem actual_legendre_clock_lift_source
    (c : Overlap X Y) (F : X × X → ℝ) (S : Set ℝ) (q : ℝ → X)
    (hqU : MapsTo q S c.e.source) :
    MapsTo (legendreClockLift F S q) S c.cotangentPartial.source :=
  fun _ ht => ⟨hqU ht,trivial⟩

theorem actual_recharted_legendre_clock_lift
    (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (S : Set ℝ) (q : ℝ → X) (hqU : MapsTo q S c.e.source)
    (hq : DifferentiableOn ℝ q S) (hS : UniqueDiffOn ℝ S) :
    EqOn (legendreClockLift (recharted c F) S ((c.e : X → Y) ∘ q))
      ((c.cotangentPartial : Phase X → Phase Y) ∘ legendreClockLift F S q) S := by
  intro t ht
  change legendre (recharted c F) (c.e (q t),derivWithin ((c.e : X → Y) ∘ q) S t) =
    c.cotangentPartial (legendre F (q t,derivWithin q S t))
  rw [actual_position_velocity_within c S q hqU hq hS ht]
  exact c.actual_legendre_open_square F hf (z := (q t,derivWithin q S t)) (hqU ht)

/-- In particular, the same solution can be read as the actual Legendre lift
of the recharted position path rather than an abstract pushed vector. -/
theorem actual_legendre_clock_hamilton_trajectory_transport
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (hb : FibersBijective c.e.source F) (hnd : FibersRegular c.e.source F)
    (S : Set ℝ) (q : ℝ → X) (hqU : MapsTo q S c.e.source)
    (hq : DifferentiableOn ℝ q S) (hS : UniqueDiffOn ℝ S) :
    SolvesOn (hamiltonianOn c.e.source F hb) S (legendreClockLift F S q) ↔
      SolvesOn (newHamiltonian c F hf hb) S
        (legendreClockLift (recharted c F) S ((c.e : X → Y) ∘ q)) := by
  refine (actual_hamilton_trajectory_transport c F hf hb hnd S _
    (actual_legendre_clock_lift_source c F S q hqU)).trans ?_
  exact solvesOn_congr _ (actual_recharted_legendre_clock_lift c F hf S q hqU hq hS).symm

#print axioms solvesOn_congr
#print axioms actual_hamilton_trajectory_transport
#print axioms actual_recharted_trajectory_target
#print axioms actual_position_velocity_within
#print axioms actual_recharted_legendre_clock_lift
#print axioms actual_legendre_clock_hamilton_trajectory_transport

end CannasHarness.Chapter20ActualOpenHamiltonTrajectory
