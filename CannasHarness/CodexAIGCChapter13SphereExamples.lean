import CannasHarness.CodexAIGCChapter13IntegrableAtlas
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # Spheres and almost complex structures
Cannas da Silva §13.3, physical PDF 84:b007. These are typed statements
on the standard real stereographic spheres, not proofs of the
existence or obstruction results. No truth value is assigned here to
the integrability question for the six-sphere. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped ContDiff Manifold
open Metric

namespace CannasHarness.Smooth.Ch13Sphere

/-- The unit sphere of dimension `n`, equipped below with Mathlib's
real stereographic smooth structure. -/
abbrev UnitSphere (n : ℕ) :=
  sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

abbrev SphereAlmostComplex (n : ℕ) :=
  AlmostComplexStructure (EuclideanSpace ℝ (Fin n)) (UnitSphere n)

/-- The two-sphere admits an almost complex structure induced by an
actual complex atlas compatible with its given real smooth structure. -/
def twoSphereComplexStatement : Prop :=
  ∃ J : SphereAlmostComplex 2, Ch13Atlas.HasInducingComplexAtlas J

/-- The four-sphere admits no almost complex structure. -/
def fourSphereObstructionStatement : Prop :=
  IsEmpty (SphereAlmostComplex 4)

/-- The six-sphere admits an almost complex structure. -/
def sixSphereAlmostComplexStatement : Prop :=
  Nonempty (SphereAlmostComplex 6)

/-- The textbook's integrability question for the six-sphere, without
asserting either an affirmative answer or its negation. -/
def sixSphereComplexQuestion : Prop :=
  ∃ J : SphereAlmostComplex 6, Ch13Atlas.HasInducingComplexAtlas J

/-- The eighth and all higher dimensional spheres admit no almost
complex structure. -/
def higherSphereObstructionStatement : Prop :=
  ∀ n : ℕ, 8 ≤ n → IsEmpty (SphereAlmostComplex n)

#print axioms SphereAlmostComplex
#print axioms twoSphereComplexStatement
#print axioms fourSphereObstructionStatement
#print axioms sixSphereAlmostComplexStatement
#print axioms sixSphereComplexQuestion
#print axioms higherSphereObstructionStatement
end CannasHarness.Smooth.Ch13Sphere
