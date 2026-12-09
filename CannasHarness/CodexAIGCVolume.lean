import CannasHarness.CodexAIGCMomentMaps
import CannasHarness.CodexAIGCContact
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Liouville measure and Duistermaat–Heckman statements

Cannas da Silva, Lecture 30. The local density of ωⁿ/n! is the
absolute Pfaffian of the coordinate skew matrix, written as the
nonnegative square root of its determinant.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold ENNReal
open Set MeasureTheory

namespace CannasHarness.Smooth

abbrev RealCoordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (RealCoordinates (2 * n)) X]
  [IsManifold 𝓘(ℝ, RealCoordinates (2 * n)) ∞ X] [MeasurableSpace X] [BorelSpace X]

/-- The coordinate density of the symplectic volume form. -/
def liouvilleDensity (w : SymplecticForm (RealCoordinates (2 * n)) X)
    (p : X) (y : RealCoordinates (2 * n)) : ℝ :=
  let a : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun i j ↦
    Form.inChart w.form p y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  Real.sqrt a.det

/-- Definition 30.1. The measure agrees with the symplectic volume
density on every Borel chart subset. -/
structure LiouvilleMeasure (w : SymplecticForm (RealCoordinates (2 * n)) X) where
  measure : Measure X
  local_density : ∀ (p : X) (U : Set (RealCoordinates (2 * n))),
    MeasurableSet U → U ⊆ (chartAt (RealCoordinates (2 * n)) p).target →
      measure ((chartAt (RealCoordinates (2 * n)) p).symm '' U) =
        ∫⁻ y in U, ENNReal.ofReal (liouvilleDensity w p y) ∂volume

/-- Definition 30.2, the pushforward measure. -/
def duistermaatHeckmanMeasure {V : Type*} [MeasurableSpace V]
    {w : SymplecticForm (RealCoordinates (2 * n)) X} (m : LiouvilleMeasure w)
    (μ : X → V) : Measure V :=
  m.measure.map μ

/-- Write the components of a covector in the standard basis. -/
def euclideanDualCoordinates {m : ℕ} (p : RealCoordinates m →L[ℝ] ℝ) :
    RealCoordinates m :=
  WithLp.toLp 2 (fun i : Fin m ↦ p (EuclideanSpace.single i 1))

/-- Theorem 30.3 as printed. Connected regions of regular values
have one polynomial density. A non-effective action can need a
full-dimensionality condition for absolute continuity. -/
def duistermaatHeckmanPolynomialStatement {m : ℕ} {G : Type*}
    [CommGroup G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (RealCoordinates m) G] [LieGroup 𝓘(ℝ, RealCoordinates m) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    (ψ : SmoothAction (RealCoordinates m) G (RealCoordinates (2 * n)) X)
    (w : SymplecticForm (RealCoordinates (2 * n)) X) (η : LiouvilleMeasure w)
    (μ : X → RealCoordinates m →L[ℝ] ℝ) : Prop :=
  let μc := fun p : X ↦ euclideanDualCoordinates (μ p)
  ψ.IsSymplectic w → IsMomentMap ψ w μ → IsProperMap μc →
    ∃ f : RealCoordinates m → ℝ, Measurable f ∧ (∀ y, 0 ≤ f y) ∧
      duistermaatHeckmanMeasure η μc =
        (volume : Measure (RealCoordinates m)).withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
      ∀ U : Set (RealCoordinates m), IsOpen U → IsPreconnected U →
        (∀ p : X, μc p ∈ U →
          Function.Surjective
            (mfderiv 𝓘(ℝ, RealCoordinates (2 * n)) 𝓘(ℝ, RealCoordinates m) μc p)) →
        ∃ P : MvPolynomial (Fin m) ℝ, ∀ y ∈ U, f y = MvPolynomial.eval (fun i ↦ y i) P

section CircleLocalModel

variable {E F Z B G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ, F) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ, ℝ) ∞ G]
  [CompactSpace G] [ConnectedSpace G]

local instance cylinderCharts : ChartedSpace (E × ℝ) (Z × ℝ) := by
  change ChartedSpace (ModelProd E ℝ) (Z × ℝ)
  infer_instance

/-- The form π* w − d(x α) on the cylinder. -/
def couplingForm (π : Z → B) (w : SymplecticForm F B) (α : Form E Z 1) :
    Form (E × ℝ) (Z × ℝ) 2 :=
  let α₀ : Form (E × ℝ) (Z × ℝ) 1 :=
    Form.pullback (E := E × ℝ) (fun p : Z × ℝ ↦ p.1) α
  Form.pullback (E := E × ℝ) (fun p : Z × ℝ ↦ π p.1) w.form -
    Form.exteriorDerivative (fun p : Z × ℝ ↦ p.2 • α₀ p)

/-- The normalization of a chosen real connection form for the period-one generator. -/
def IsNormalizedCircleConnection (ψ : SmoothAction ℝ G E Z) (α : Form E Z 1) : Prop :=
  Form.IsSmooth α ∧
    (∀ g : G, Form.pullback (E := E) (ψ.action g) α = α) ∧
    ∀ p : Z, Form.eval₁ α p (ψ.fundamental (1 : ℝ) p) = 1

/-- Lemma 30.5, with compact Z as in the local reduction setting. -/
def couplingFormSymplecticStatement [CompactSpace Z] (ψ : SmoothAction ℝ G E Z)
    (π : Z → B) (w : SymplecticForm F B) (α : Form E Z 1) : Prop :=
  IsPrincipalBundle (F := F) ψ π → IsNormalizedCircleConnection ψ α →
    ∃ ε : ℝ, 0 < ε ∧
      let U : Set (Z × ℝ) := {p | |p.2| < ε}
      let σ := couplingForm π w α
      Form.IsSmoothOn σ U ∧ ∀ p ∈ U, Form.exteriorDerivative σ p = 0 ∧
        ∀ u : TangentSpace 𝓘(ℝ, E × ℝ) p,
          (∀ v : TangentSpace 𝓘(ℝ, E × ℝ) p, Form.eval₂ σ p u v = 0) → u = 0

end CircleLocalModel
end CannasHarness.Smooth
