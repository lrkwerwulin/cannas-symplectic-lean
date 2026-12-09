import CannasHarness.CodexAIGCChapter22SO3Bracket

/-! Cannas da Silva PDF142:b002 comoment identity in the concrete
§22.4 angular momentum model (PDF145:b002,145:b009,146:b001).
This is a direct native Poisson computation, independent of a
differentiable structure on SO(3). -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch22AngularMomentum
open Ch18Gradient
local notation "V" => Coordinates 3
local notation "P" => Phase 3
local notation "W" => canonicalEuclideanSymplectic 3

def angularComponent (a : V) (p : P) : ℝ := angularMomentum p a

theorem angularComponent_hamiltonianVector (a : V) (p : P) :
    hamiltonianVector W (angularComponent a) p = infinitesimal a p := by
  apply (contractionEquiv W p).injective
  unfold hamiltonianVector
  rw [LinearEquiv.apply_symm_apply]
  ext u
  have hu : u = ![u 0] := by funext i; fin_cases i; rfl
  conv_rhs => rw [hu]
  exact angularMomentum_differential a p (u 0)

/-- The printed positive Lie bracket is the literal Poisson bracket
of the two actual component functions on canonical phase space. -/
theorem angularComponent_poisson (a b : V) :
    poissonBracket W (angularComponent a) (angularComponent b) =
      angularComponent (cross a b) := by
  funext p
  unfold poissonBracket
  rw [angularComponent_hamiltonianVector, angularComponent_hamiltonianVector]
  change (canonicalEuclideanForm 3).eval₂ p (infinitesimal a p) (infinitesimal b p) =
    angularMomentum p (cross a b)
  rw [canonicalEuclideanForm_eval, angularMomentum_component]
  simp only [standardFormValue, Fin.sum_univ_three, infinitesimal]
  dsimp [cross]
  ring

/-- The same equation in actual skew-matrix coordinates, with the bracket
given by the ambient matrix commutator through V165. -/
theorem angularComponent_poisson_skew (A B : skew3) :
    poissonBracket W (angularComponent (axisEquiv.symm A)) (angularComponent (axisEquiv.symm B)) =
      angularComponent (axisEquiv.symm (skewBracket A B)) := by
  rw [angularComponent_poisson, skewBracket, LinearEquiv.symm_apply_apply]

#print axioms angularComponent_hamiltonianVector
#print axioms angularComponent_poisson
#print axioms angularComponent_poisson_skew
end CannasHarness.Smooth.Ch22AngularMomentum
