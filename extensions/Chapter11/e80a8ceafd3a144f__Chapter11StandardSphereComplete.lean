import CannasHarness.Chapter11NativeSphereContact
import CannasHarness.Chapter11SphereCoordinateComplex

/-! # Cannas §11.1: the exact standard odd sphere contact form
Print63/PDF71:b012. This proves the original recorded statement for every
n, on the actual stereographic sphere, with its literal coefficient 1/2.
No replacement sphere atlas or contactness premise is used. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch11StandardSphereComplete
open Ch11LinearContactPotential Ch11NativeSphereContact Ch11SphereCoordinateComplex

theorem ambientForm_eq_potential (n : ℕ) :
    reebSphereAmbientForm n = potential (complexOperator n) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro z
  have hz : z = ![z 0] := by
    funext i
    fin_cases i
    rfl
  rw [hz,potential_eval]
  let A : ReebSphereAmbient n →L[ℝ] ℝ := (1 / 2 : ℝ) • ∑ i : Fin (n+1),
      ((p (xIndex n i)) • EuclideanSpace.proj (yIndex n i) -
        (p (yIndex n i)) • EuclideanSpace.proj (xIndex n i))
  change A (z 0) = _
  dsimp only [A]
  simp only [smul_apply,sum_apply,
    sub_apply,smul_eq_mul]
  rw [complexOperator_pair]
  rfl

/-- The actual printed sphere contactness claim, with original statement
and source manifold rather than a conditional or linear proxy. -/
theorem standardSphereContactForm (n : ℕ) : standardSphereContactFormStatement n := by
  letI : Fact (Module.finrank ℝ (ReebSphereAmbient n) = (2*n+1)+1) := ⟨by simp [ReebSphereAmbient]⟩
  have h := contactForm_isContact (n := 2*n+1) (complexOperator n)
    (complexOperator_skew n) (complexOperator_square n)
  change Form.IsContactForm
    (Form.pullback (E := EuclideanSpace ℝ (Fin (2*n+1)))
      (fun q : ReebUnitSphere n => q.val) (reebSphereAmbientForm n))
  rw [ambientForm_eq_potential]
  exact h

#print axioms standardSphereContactForm
end CannasHarness.Smooth.Ch11StandardSphereComplete
