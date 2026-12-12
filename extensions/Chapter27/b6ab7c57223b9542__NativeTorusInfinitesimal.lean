import CannasHarness.NativeFixedPointAngleGenerators

noncomputable section
open ContinuousLinearMap

namespace CannasHarness.NativeTorusInfinitesimal
open NativeUniformMoserNondegeneracy (Form)
open NativeFixedPointAngleGenerators (linear_orbit_derivative)
open NativeFixedPointMoment (infinitesimal_preservation quadratic)
open NativeFixedPointMomentVector (quadraticDual)

variable {E L G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup L] [Group G]
variable (ρ : G →* (E ≃L[ℝ] E)) (q : L →+ Additive G)

def angleOperator (u : L) : E →L[ℝ] E :=
  (ρ (q u).toMul).toContinuousLinearMap

theorem angleOperator_zero :
    angleOperator ρ q 0 = ContinuousLinearMap.id ℝ E := by
  unfold angleOperator
  rw [q.map_zero]
  change (ρ 1).toContinuousLinearMap = _
  rw [ρ.map_one]
  rfl

theorem angleOperator_add_apply (u v : L) (x : E) :
    angleOperator ρ q (u + v) x = angleOperator ρ q u (angleOperator ρ q v x) := by
  unfold angleOperator
  rw [q.map_add]
  change (ρ ((q u).toMul * (q v).toMul)) x = _
  rw [ρ.map_mul]
  rfl

variable [NormedSpace ℝ L]
variable (D : L →L[ℝ] (E →L[ℝ] E))

theorem generator_commutes_with_operator (hD : HasFDerivAt (angleOperator ρ q) D 0) (ξ u : L) (x : E) :
    D ξ (angleOperator ρ q u x) = angleOperator ρ q u (D ξ x) := by
  let r := angleOperator ρ q
  have hl := linear_orbit_derivative r D hD ξ (r u x)
  have h' := linear_orbit_derivative r D hD ξ x
  have hr := (r u).hasFDerivAt.comp_hasDerivAt 0 h'
  have eq : (fun t : ℝ ↦ r (t • ξ) (r u x)) = fun t : ℝ ↦ r u (r (t • ξ) x) := by
    funext t
    exact ((angleOperator_add_apply ρ q (t • ξ) u x).symm.trans
      ((congrArg (fun z => r z x) (add_comm (t • ξ) u)).trans
        (angleOperator_add_apply ρ q u (t • ξ) x)))
  rw [eq] at hl
  exact hl.unique hr

/-- The two generators are actual derivatives of the same angle representation. -/
theorem generators_commute (hD : HasFDerivAt (angleOperator ρ q) D 0) (ξ η : L) :
    Commute (D ξ) (D η) := by
  apply ContinuousLinearMap.ext
  intro x
  let r := angleOperator ρ q
  have h := linear_orbit_derivative r D hD η x
  have hl := (D ξ).hasFDerivAt.comp_hasDerivAt 0 h
  have hr := linear_orbit_derivative r D hD η (D ξ x)
  have eq : (fun t : ℝ ↦ D ξ (r (t • η) x)) = fun t : ℝ ↦ r (t • η) (D ξ x) :=
    funext (fun t => generator_commutes_with_operator ρ q D hD ξ (t • η) x)
  change HasDerivAt (fun t : ℝ ↦ D ξ (r (t • η) x)) (D ξ (D η x)) 0 at hl
  rw [eq] at hl
  exact hl.unique hr

theorem infinitesimal_symplectic (hD : HasFDerivAt (angleOperator ρ q) D 0) (ω : Form E)
    (hω : ∀ u x y, ω (angleOperator ρ q u x) (angleOperator ρ q u y) = ω x y)
    (ξ : L) (x y : E) :
    ω (D ξ x) y + ω x (D ξ y) = 0 :=
  infinitesimal_preservation ω (fun t : ℝ ↦ angleOperator ρ q (t • ξ))
    (by rw [zero_smul, angleOperator_zero]) (D ξ)
    (linear_orbit_derivative (angleOperator ρ q) D hD ξ) (fun t => hω (t • ξ)) x y

/-- The one vector-valued quadratic in the fixed-point formula is invariant
under every element from the same angle cover. -/
theorem quadraticDual_invariant (hD : HasFDerivAt (angleOperator ρ q) D 0) (ω : Form E)
    (hω : ∀ u x y, ω (angleOperator ρ q u x) (angleOperator ρ q u y) = ω x y)
    (u : L) (x : E) :
    quadraticDual ω D.toLinearMap (angleOperator ρ q u x) =
      quadraticDual ω D.toLinearMap x := by
  apply LinearMap.ext
  intro ξ
  change (1/2 : ℝ) * ω (D ξ (angleOperator ρ q u x)) (angleOperator ρ q u x) =
    (1/2 : ℝ) * ω (D ξ x) x
  rw [generator_commutes_with_operator ρ q D hD ξ u x, hω]

end CannasHarness.NativeTorusInfinitesimal
