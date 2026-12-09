import CannasHarness.CodexAIGCContact
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.HomotopyGroup

/-! # Periodic Reeb orbits and the first two cases of Theorem 11.3
Cannas da Silva, physical PDF 74:b006, b007 (items 1 and 2).
No claim of the Weinstein theorem is used or proved here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A globally parametrized smooth integral curve of the actual vector
field with a strictly positive period. No choice of a flow is presupposed. -/
def ch11HasPeriodicIntegralCurve (R : SmoothVectorField E M) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → M,
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ ∧ Function.Periodic γ T ∧
    ∀ t, mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1 : ℝ) = R.atPoint (γ t)

end

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The printed Weinstein assertion for a 3-manifold (PDF 74:b006).
This definition records the printed assertion, not a proof or a claim
about noncompact variants of the theorem. -/
def ch11WeinsteinAssertion [IsManifold 𝓘(ℝ,E) ∞ M] : Prop :=
  Module.finrank ℝ E = 3 →
    ∀ α : Form E M 1, α.IsContactForm →
      ∀ R : SmoothVectorField E M, IsReebVectorField α R →
        ch11HasPeriodicIntegralCurve (E := E) (M := M) R

omit [FiniteDimensional ℝ E] in
/-- A Reeb integral curve is necessarily nonconstant, so the period
predicate cannot be witnessed by a constant curve. -/
theorem ch11ReebIntegralCurve_not_constant [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (γ : ℝ → M)
    (hγ : ∀ t, mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1 : ℝ) = R.atPoint (γ t)) :
    ¬ ∃ p : M, γ = fun _ ↦ p := by
  rintro ⟨p,rfl⟩
  have hv := hγ (0 : ℝ)
  rw [mfderiv_const] at hv
  have h := (hR p).1
  rw [← hv] at h
  have ht : (![0] : Fin 1 → TangentSpace 𝓘(ℝ,E) p) = 0 := by
    funext i
    fin_cases i
    rfl
  change α p ![0] = 1 at h
  rw [ht] at h
  change (α p).toAlternatingMap 0 = 1 at h
  rw [AlternatingMap.map_zero] at h
  exact zero_ne_one h

end

abbrev Ch11Sphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Theorem 11.3(1) on the actual Mathlib three-sphere. -/
def ch11WeinsteinSphere3Statement : Prop :=
  ch11WeinsteinAssertion (E := EuclideanSpace ℝ (Fin 3)) (M := Ch11Sphere3)

/-- Theorem 11.3(2): the printed case with nontrivial second based homotopy
group. The genuine Mathlib group is used, not an abstract boolean proxy. -/
def ch11WeinsteinNontrivPiTwoStatement
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] : Prop :=
  (∃ p : M, Nontrivial (π_ 2 M p)) → ch11WeinsteinAssertion (E := E) (M := M)

#print axioms ch11HasPeriodicIntegralCurve
#print axioms ch11WeinsteinAssertion
#print axioms ch11ReebIntegralCurve_not_constant
#print axioms ch11WeinsteinSphere3Statement
#print axioms ch11WeinsteinNontrivPiTwoStatement
end CannasHarness.Smooth
