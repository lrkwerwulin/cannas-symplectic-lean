import CannasHarness.Chapter11SphereHopfReeb
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # The actual global Hopf/Reeb flow and its orbit circles
The flow is an isotopy of actual native diffeomorphisms, solves the genuine
Reeb ODE, and its orbits are exactly the unit circles in the J-complex lines.
No local-triviality theorem for a projective quotient is asserted here. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11SphereHopfFlow
open Ch11SpherePhaseRotation Ch11SphereHopfReeb Ch11SphereCoordinateComplex
local instance dimFact (n : ℕ) : Fact (Module.finrank ℝ (ReebSphereAmbient n) = (2*n+1)+1) :=
  ⟨by simp [ReebSphereAmbient]⟩

theorem phase_time_smooth (n : ℕ) (t : ℝ) :
    ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,Model n) ∞ (phase n t) := by
  let A : ReebSphereAmbient n →L[ℝ] ReebSphereAmbient n :=
    Real.cos (2*t) • ContinuousLinearMap.id ℝ (ReebSphereAmbient n) +
      Real.sin (2*t) • complexOperator n
  have hA : ContMDiff 𝓘(ℝ,ReebSphereAmbient n) 𝓘(ℝ,ReebSphereAmbient n) ∞ A := A.contDiff.contMDiff
  have hi : ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,ReebSphereAmbient n) ∞
      (fun p : ReebUnitSphere n => p.val) := contMDiff_coe_sphere
  have ha : ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,ReebSphereAmbient n) ∞
      (fun p : ReebUnitSphere n => rotateVector n t p.val) := hA.comp hi
  exact ha.codRestrict_sphere (n := 2*n+1) (fun p => rotateVector_mem n t p)

def phaseDiffeomorph (n : ℕ) (t : ℝ) : ReebUnitSphere n ≃ₘ⟮𝓘(ℝ,Model n),𝓘(ℝ,Model n)⟯ ReebUnitSphere n where
  toEquiv := {
    toFun := phase n t
    invFun := phase n (-t)
    left_inv := fun p => by rw [phase_add]; simpa using phase_zero n p
    right_inv := fun p => by rw [phase_add]; simpa using phase_zero n p }
  contMDiff_toFun := phase_time_smooth n t
  contMDiff_invFun := phase_time_smooth n (-t)

def hopfIsotopy (n : ℕ) : Isotopy (Model n) (ReebUnitSphere n) where
  atTime := phaseDiffeomorph n
  starts := phase_zero n
  smooth := phase_smooth n

/-- The actual all-time isotopy is the autonomous Reeb flow, not merely a
periodic smooth family with an unproved ODE. -/
theorem hopfIsotopy_isFlow (n : ℕ) : IsFlowOf (hopfIsotopy n) (hopfField n) := by
  intro p t
  have hm : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Model n) (fun s : ℝ => phase n s p) t :=
    (orbit_smooth n p).mdifferentiableAt (by simp)
  have hd := hm.hasMFDerivAt
  have he : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Model n) (fun s : ℝ => phase n s p) t =
      (1 : ℝ →L[ℝ] ℝ).smulRight ((hopfField n).atPoint (phase n t p)) := by
    apply ContinuousLinearMap.ext
    intro r
    let D := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Model n) (fun s : ℝ => phase n s p) t
    have hr : D r = r • D (1 : ℝ) := by
      have h := D.map_smul r (1 : ℝ)
      simpa only [smul_eq_mul,mul_one] using h
    change D r = r • (hopfField n).atPoint (phase n t p)
    rw [hr]
    exact congrArg (fun v => r • v) (orbit_velocity n p t)
  rw [he] at hd
  exact hd

/-- The concrete unit circle in the actual J-complex line through p. -/
def hopfCircle (n : ℕ) (p : ReebUnitSphere n) : Set (ReebUnitSphere n) :=
  {q | ∃ a b : ℝ, a^2+b^2=1 ∧ q.val = a • p.val + b • complexOperator n p.val}

/-- Exact orbit-circle equality in every odd dimension. The speed2 changes
the parametrization/period, not the underlying Hopf circle. -/
theorem orbit_range_eq_hopfCircle (n : ℕ) (p : ReebUnitSphere n) :
    Set.range (fun t : ℝ => phase n t p) = hopfCircle n p := by
  ext q
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨Real.cos (2*t),Real.sin (2*t),?_,rfl⟩
    nlinarith only [Real.sin_sq_add_cos_sq (2*t)]
  · rintro ⟨a,b,hab,hq⟩
    let z : ℂ := ⟨a,b⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def]
      change Real.sqrt (a*a+b*b) = 1
      rw [show a*a+b*b=1 by nlinarith only [hab]]
      exact Real.sqrt_one
    have hn : z ≠ 0 := by
      intro h
      rw [h,norm_zero] at hz
      exact zero_ne_one hz
    have hc : Real.cos z.arg = a := by simpa only [hz,div_one] using Complex.cos_arg hn
    have hs : Real.sin z.arg = b := by simpa only [hz,div_one] using Complex.sin_arg z
    refine ⟨z.arg/2,?_⟩
    apply Subtype.ext
    change rotateVector n (z.arg/2) p.val = q.val
    rw [rotateVector,show (2:ℝ)*(z.arg/2)=z.arg by ring,hc,hs]
    exact hq.symm

/-- A parameter-explicit all-time global Reeb flow, with the precise
period and actual circle orbit set. -/
theorem standardSphere_hopf_flow (n : ℕ) :
    IsFlowOf (hopfIsotopy n) (hopfField n) ∧
    (∀ p : ReebUnitSphere n, Function.Periodic (fun t => (hopfIsotopy n).atTime t p) Real.pi) ∧
    ∀ p : ReebUnitSphere n, Set.range (fun t : ℝ => (hopfIsotopy n).atTime t p) = hopfCircle n p :=
  ⟨hopfIsotopy_isFlow n,phase_periodic n,orbit_range_eq_hopfCircle n⟩

#print axioms standardSphere_hopf_flow
end CannasHarness.Smooth.Ch11SphereHopfFlow
