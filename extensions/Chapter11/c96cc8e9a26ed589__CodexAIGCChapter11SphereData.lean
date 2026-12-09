import CannasHarness.CodexAIGCContact
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Frozen standard sphere data from Lecture 11

The standard sphere definitions and statement below are the exact V421
`StandardSphere` section, separated from unrelated neighborhood dependencies.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators ContDiff Manifold

namespace CannasHarness.Smooth

section StandardSphere

/-- Ambient \(\mathbb{R}^{2(n+1)}\), with all x coordinates followed by all y coordinates. -/
abbrev ReebSphereAmbient (n : ℕ) := EuclideanSpace ℝ (Fin ((2 * n + 1) + 1))

abbrev ReebUnitSphere (n : ℕ) := ↥(Metric.sphere (0 : ReebSphereAmbient n) 1)

private def reebSphereXIndex (n : ℕ) (i : Fin (n + 1)) : Fin ((2 * n + 1) + 1) :=
  ⟨i.val, by omega⟩

private def reebSphereYIndex (n : ℕ) (i : Fin (n + 1)) : Fin ((2 * n + 1) + 1) :=
  ⟨n + 1 + i.val, by omega⟩

/-- The source's ambient form σ = (1/2) ∑ (xᵢ dyᵢ − yᵢ dxᵢ). -/
def reebSphereAmbientForm (n : ℕ) : Form (ReebSphereAmbient n) (ReebSphereAmbient n) 1 :=
  fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ReebSphereAmbient n) ℝ (0 : Fin 1)
    ((1 / 2 : ℝ) • ∑ i : Fin (n + 1),
      ((p (reebSphereXIndex n i)) • EuclideanSpace.proj (reebSphereYIndex n i) -
        (p (reebSphereYIndex n i)) • EuclideanSpace.proj (reebSphereXIndex n i)))

/-- Claim, PDF p. 71, block b012: the pullback of σ along the actual
unit-sphere inclusion is contact. The sphere carries mathlib's
stereographic smooth structure, not an arbitrary charted-space parameter. -/
def standardSphereContactFormStatement (n : ℕ) : Prop :=
  Form.IsContactForm
    (Form.pullback (E := EuclideanSpace ℝ (Fin (2 * n + 1)))
      (fun p : ReebUnitSphere n ↦ p.val) (reebSphereAmbientForm n))

end StandardSphere

/-- Public coordinate projections behind the exact frozen formula. -/
abbrev sphereXIndex (n : ℕ) (i : Fin (n + 1)) := reebSphereXIndex n i
abbrev sphereYIndex (n : ℕ) (i : Fin (n + 1)) := reebSphereYIndex n i

end CannasHarness.Smooth
