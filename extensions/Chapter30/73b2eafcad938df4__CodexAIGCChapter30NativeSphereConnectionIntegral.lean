import CannasHarness.CodexAIGCChapter30NativeSphereExactStokes

/-! On the actual invariant weighted sphere, the numerical signed
angular integral is independent of the chosen genuine normalized
invariant connection, by ordinary de Rham exactness and Stokes. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter Metric Module MeasureTheory
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeConnectionComparison
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeHigherWeight

variable {m : ℕ}

private theorem sphereRegrade_isSmooth {k l : ℕ} (h : k=l)
    (A : Form (SphereModel m) (Sphere m) k) (hA : A.IsSmooth) :
    (regradeForm h A).IsSmooth := by
  subst l
  exact hA

private theorem sphereRegrade_exteriorDerivative {k l : ℕ} (h : k=l)
    (A : Form (SphereModel m) (Sphere m) k) :
    (regradeForm h A).exteriorDerivative =
      regradeForm (congrArg (· + 1) h) A.exteriorDerivative := by
  subst l
  rfl

private theorem sphereRegrade_sub {k l : ℕ} (h : k=l)
    (A B : Form (SphereModel m) (Sphere m) k) :
    regradeForm h (A-B) = regradeForm h A - regradeForm h B := by
  subst l
  rfl

private theorem sphere_connectionAngular_isSmooth (w : Fin (m+1) → ℤ)
    (θ : NativeCircleConnection (sphereAction w)) :
    (connectionAngular θ m).IsSmooth := by
  exact nativeWedgeOne_isSmooth θ.oneForm _ θ.smooth (curvature_formPower_properties θ m).1

/-- Independence under any change of actual normalized invariant
circle connection on the entire sphere, with no free-action hypothesis. -/
theorem sphereAngular_integral_connection_independent (w : Fin (m+1) → ℤ)
    (hw : ∀ i, w i ≠ 0) (θ η : NativeCircleConnection (sphereAction w)) :
    sphereOrientedIntegral (sphereFormRegrade (connectionAngular θ m)) =
      sphereOrientedIntegral (sphereFormRegrade (connectionAngular η m)) := by
  have hdim : Module.finrank ℝ (SphereModel m) = 2*m+1 := by simp [SphereModel]; omega
  obtain ⟨P,hP,hd⟩ := connectionAngular_sub_exact θ η m hdim (sphereAction_generator_ne_zero w hw)
  have e : 2*m = m*2 := by omega
  let T := regradeForm e P
  have hT : T.IsSmooth := sphereRegrade_isSmooth e P hP
  let A := sphereFormRegrade (connectionAngular θ m)
  let B := sphereFormRegrade (connectionAngular η m)
  let A' : SmoothForms (E := SphereModel m) (M := Sphere m) (m*2+1) :=
    ⟨A,sphereRegrade_isSmooth _ _ (sphere_connectionAngular_isSmooth w θ)⟩
  let B' : SmoothForms (E := SphereModel m) (M := Sphere m) (m*2+1) :=
    ⟨B,sphereRegrade_isSmooth _ _ (sphere_connectionAngular_isSmooth w η)⟩
  let I := sphereOrientedIntegralLinear m
  have hAB : T.exteriorDerivative = A-B := by
    unfold T
    rw [sphereRegrade_exteriorDerivative,hd,sphereRegrade_sub]
    rfl
  have h0 := sphereOrientedIntegral_exteriorDerivative_eq_zero T hT
  rw [hAB] at h0
  change I (A'-B') = 0 at h0
  have hsub : I A' - I B' = 0 := (I.map_sub A' B').symm.trans h0
  exact sub_eq_zero.mp hsub

/-- The actual ordinary oriented angular integral of any normalized
invariant connection is the exact signed inverse-weight residue. -/
theorem sphereAngular_ordinaryIntegral_anyConnection (w : Fin (m+1) → ℤ)
    (hw : ∀ i, w i ≠ 0) (θ : NativeCircleConnection (sphereAction w)) :
    sphereOrientedIntegral (sphereFormRegrade (connectionAngular θ m)) =
      (2*Real.pi)^(m+1) / ∏ i, (w i : ℝ) := by
  rw [sphereAngular_integral_connection_independent w hw θ (sphereConnection w hw)]
  exact sphereAngular_ordinaryIntegral w hw

end CannasHarness.Smooth.NativeHigherWeight
