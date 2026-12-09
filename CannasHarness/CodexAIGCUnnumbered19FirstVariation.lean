import CannasHarness.CodexAIGCVariation

/-!
# Cannas da Silva §19.3: first variation and the necessary Euler–Lagrange equation

PDF pp. 123–124, blocks b016–b018 / b001–b005. Statements in the source's
coordinate trivialization, using the existing action and Euler–Lagrange
predicate. No differentiation under the integral or fundamental lemma
is assumed as a hypothesis, and the proposition-valued schemas below
do not claim proofs of those analytic facts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace CannasHarness.Variation
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The literal coordinate variation with a smooth fixed-endpoint test field. -/
def endpointVariation (γ c : ℝ → A) (ε : ℝ) (t : ℝ) : A :=
  γ t + ε • c t

/-- The test field vanishes at the two endpoints; no support restriction
is imposed in the interior. -/
def IsEndpointVariationField (c : ℝ → A) (a b : ℝ) : Prop :=
  ContDiffOn ℝ ∞ c (Icc a b) ∧ c a = 0 ∧ c b = 0

/-- For small parameter the actual affine variation stays in the coordinate
region and is admissible with the original endpoints. -/
def endpointVariationAdmissibilityStatement (U : Set A) (γ c : ℝ → A) (a b : ℝ) : Prop :=
  a < b → IsOpen U → IsAdmissible U γ a b (γ a) (γ b) →
    IsEndpointVariationField c a b →
    ∀ᶠ ε : ℝ in 𝓝 0, IsAdmissible U (endpointVariation γ c ε) a b (γ a) (γ b)

/-- The first variation, in Fréchet coordinate notation: the derivative
of the existing action is the integral of its position and velocity
partials, and integration by parts gives the integrated E–L expression. -/
def firstVariationStatement (U : Set A) (F : A × A → ℝ) (γ c : ℝ → A) (a b : ℝ) : Prop :=
  a < b → IsOpen U → ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)) →
    IsAdmissible U γ a b (γ a) (γ b) → IsEndpointVariationField c a b →
    let v := fun t ↦ derivWithin γ (Icc a b) t
    let dx := fun t ↦ fderiv ℝ (fun x ↦ F (x, v t)) (γ t)
    let dv := fun t ↦ fderiv ℝ (fun w ↦ F (γ t, w)) (v t)
    let raw := ∫ t in a..b, dx t (c t) + dv t (derivWithin c (Icc a b) t)
    let ibp := ∫ t in a..b, dx t (c t) -
      derivWithin (fun s ↦ dv s (c t)) (Icc a b) t
    HasDerivAt (fun ε ↦ action F (endpointVariation γ c ε) a b) raw 0 ∧ raw = ibp

/-- Fixed-endpoint stationarity of a minimizing curve, with genuine
existence of the parameter derivative (rather than a totalized `deriv`). -/
def minimizingEndpointStationarityStatement (U : Set A) (F : A × A → ℝ)
    (γ : ℝ → A) (a b : ℝ) : Prop :=
  a < b → IsOpen U → ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)) →
    IsMinimizing U F γ a b →
    ∀ c : ℝ → A, IsEndpointVariationField c a b →
      HasDerivAt (fun ε ↦ action F (endpointVariation γ c ε) a b) 0 0

/-- Source's necessary E–L condition for a minimizing fixed-endpoint curve,
in the same coordinates as `EulerLagrangeOn`. -/
def minimizingEulerLagrangeStatement (U : Set A) (F : A × A → ℝ)
    (γ : ℝ → A) (a b : ℝ) : Prop :=
  a < b → IsOpen U → ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)) →
    IsMinimizing U F γ a b → EulerLagrangeOn F γ a b

#print axioms endpointVariationAdmissibilityStatement
#print axioms firstVariationStatement
#print axioms minimizingEndpointStationarityStatement
#print axioms minimizingEulerLagrangeStatement

end CannasHarness.Variation
