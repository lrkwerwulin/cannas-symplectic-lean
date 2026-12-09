import CannasHarness.CodexAIGCDolbeault
import CannasHarness.CodexAIGCVolume
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold ENNReal BigOperators
open Set MeasureTheory

namespace CannasHarness.Smooth

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (RealCoordinates n) X]
  [IsManifold 𝓘(ℝ, RealCoordinates n) ∞ X] [MeasurableSpace X] [BorelSpace X]

/-- The square root of the determinant of the metric in the chart at p. -/
def metricDensity (g : RiemannianMetric (RealCoordinates n) X)
    (p : X) (y : RealCoordinates n) : ℝ :=
  let I := 𝓘(ℝ, RealCoordinates n)
  let c := (chartAt (RealCoordinates n) p).symm
  let dc : RealCoordinates n →L[ℝ] RealCoordinates n := mfderiv I I c y
  let a : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    (g (c y)).bilinear (dc (EuclideanSpace.single i 1)) (dc (EuclideanSpace.single j 1))
  Real.sqrt a.det

/-- Riemannian volume and pointwise orthonormal frames for the displayed metric.
The frame need not be continuous. The contractions in the pairings are independent of it. -/
structure HodgeIntegration (g : RiemannianMetric (RealCoordinates n) X) where
  measure : Measure X
  density : ∀ (p : X) (U : Set (RealCoordinates n)),
    MeasurableSet U → U ⊆ (chartAt (RealCoordinates n) p).target →
    measure ((chartAt (RealCoordinates n) p).symm '' U) =
      ∫⁻ y in U, ENNReal.ofReal (metricDensity g p y) ∂volume
  frame : X → Fin n → RealCoordinates n
  orthonormal : ∀ (p : X) (i j : Fin n),
    (g p).bilinear (frame p i) (frame p j) = if i = j then 1 else 0

/-- The real L² inner product on k-forms. Summation over ordered tuples
divides by k! to count each basis k-vector once. -/
def HodgeIntegration.pairing {g : RiemannianMetric (RealCoordinates n) X}
    (m : HodgeIntegration g) {k : ℕ} (α β : Form (RealCoordinates n) X k) : ℝ :=
  ∫ p, (∑ ix : Fin k → Fin n, α p (m.frame p ∘ ix) * β p (m.frame p ∘ ix)) /
    (Nat.factorial k : ℝ) ∂m.measure

/-- The Hermitian L² inner product, conjugate-linear in its second entry. -/
def HodgeIntegration.complexPairing {g : RiemannianMetric (RealCoordinates n) X}
    (m : HodgeIntegration g) {k : ℕ} (α β : ComplexForm (RealCoordinates n) X k) : ℂ :=
  ∫ p, (∑ ix : Fin k → Fin n, α p (m.frame p ∘ ix) * star (β p (m.frame p ∘ ix))) /
    (Nat.factorial k : ℂ) ∂m.measure

/-- The codifferential on smooth forms, characterized by the formal adjoint identity. -/
structure HodgeCodifferential {g : RiemannianMetric (RealCoordinates n) X}
    (m : HodgeIntegration g) where
  apply : ∀ k : ℕ, Form (RealCoordinates n) X (k + 1) → Form (RealCoordinates n) X k
  smooth : ∀ (k : ℕ) (β : Form (RealCoordinates n) X (k + 1)),
    Form.IsSmooth β → Form.IsSmooth (apply k β)
  adjoint : ∀ (k : ℕ) (α : Form (RealCoordinates n) X k) (β : Form (RealCoordinates n) X (k + 1)),
    Form.IsSmooth α → Form.IsSmooth β →
    m.pairing (Form.exteriorDerivative α) β = m.pairing α (apply k β)

/-- The real Laplacian dδ + δd, with the first summand zero in degree zero. -/
def HodgeCodifferential.laplacian {g : RiemannianMetric (RealCoordinates n) X}
    {m : HodgeIntegration g} (δ : HodgeCodifferential m) :
    (k : ℕ) → Form (RealCoordinates n) X k → Form (RealCoordinates n) X k
  | 0, α => δ.apply 0 (Form.exteriorDerivative α)
  | k + 1, α => Form.exteriorDerivative (δ.apply k α) + δ.apply (k + 1) (Form.exteriorDerivative α)

/-- Theorem 17.2. The adjoint is specified by the Riemannian pairing.
The two decomposition conclusions include the orthogonality of the summands. -/
def realHodgeStatement [CompactSpace X] (g : SmoothRiemannianMetric (RealCoordinates n) X)
    (m : HodgeIntegration g.metric) (k : ℕ) : Prop :=
  ∃ (δ : HodgeCodifferential m) (H : Submodule ℝ (Form (RealCoordinates n) X k)),
    (∀ α, α ∈ H ↔ Form.IsSmooth α ∧ δ.laplacian k α = 0) ∧
    FiniteDimensional ℝ H ∧
    (∀ z : DeRhamCohomology (RealCoordinates n) X univ k,
      ∃! α : Form (RealCoordinates n) X k, α ∈ H ∧
        ∃ h : α ∈ deRhamCocycles (RealCoordinates n) X univ k,
          deRhamClass ⟨α, h⟩ = z) ∧
    (∀ α : Form (RealCoordinates n) X k, Form.IsSmooth α →
      ∃ (h : H) (β : Form (RealCoordinates n) X k), Form.IsSmooth β ∧
        α = h.1 + δ.laplacian k β) ∧
    (∀ (h : H) (β : Form (RealCoordinates n) X k), Form.IsSmooth β →
      m.pairing h.1 (δ.laplacian k β) = 0) ∧
    (∀ α : Form (RealCoordinates n) X k, Form.IsSmooth α →
      ∃ (h : H) (e : deRhamBoundaries (RealCoordinates n) X univ k)
        (β : Form (RealCoordinates n) X (k + 1)), Form.IsSmooth β ∧
        α = h.1 + e.1 + δ.apply k β) ∧
    ∀ (h : H) (e : deRhamBoundaries (RealCoordinates n) X univ k)
      (β : Form (RealCoordinates n) X (k + 1)), Form.IsSmooth β →
      m.pairing h.1 e.1 = 0 ∧ m.pairing h.1 (δ.apply k β) = 0 ∧
        m.pairing e.1 (δ.apply k β) = 0

/-- Harmonic complex-valued forms, characterized by d-closedness and
orthogonality to exact forms. This is the kernel of the complexified Laplacian. -/
def IsComplexHarmonic {g : RiemannianMetric (RealCoordinates n) X} (m : HodgeIntegration g)
    {k : ℕ} (α : ComplexForm (RealCoordinates n) X k) : Prop :=
  ComplexForm.IsSmooth α ∧ ComplexForm.exteriorDerivative α = 0 ∧
  ∀ β ∈ complexDeRhamBoundaries (E := RealCoordinates n) (M := X) k,
    m.complexPairing α β = 0

/-- Theorem 17.3, the unique harmonic representative of each Dolbeault class
and the finite dimension of each space of harmonic forms of bidegree (r,s).
The induced decomposition of complex cohomology is encoded in Theorem 17.1. -/
def complexHodgeStatement [CompactSpace X]
    (J : AlmostComplexStructure (RealCoordinates n) X) (w : SymplecticForm (RealCoordinates n) X)
    (g : SmoothRiemannianMetric (RealCoordinates n) X) (m : HodgeIntegration g.metric)
    (r s : ℕ) : Prop :=
  IsKahler J w →
  (∀ (p : X) (u v : RealCoordinates n),
    (g.metric p).bilinear u v = Form.eval₂ w.form p u (J.endomorphism p v)) →
    ∃ H : Submodule ℂ (ComplexForm (RealCoordinates n) X (r + s)),
      (∀ α, α ∈ H ↔ IsComplexHarmonic m α ∧ ComplexForm.HasBidegree J r s α) ∧
      FiniteDimensional ℂ H ∧
      ∀ z : DolbeaultCohomology J r s,
        ∃! α : ComplexForm (RealCoordinates n) X (r + s), α ∈ H ∧
          ∃ h : α ∈ dolbeaultCocycles J r s, (Quotient.mk _ ⟨α, h⟩ : DolbeaultCohomology J r s) = z

/-- The harmonic space of total degree k and its subspace of bidegree (r,k−r). -/
def harmonicComplexForms {g : RiemannianMetric (RealCoordinates n) X} (m : HodgeIntegration g)
    (k : ℕ) : Submodule ℂ (ComplexForm (RealCoordinates n) X k) :=
  Submodule.span ℂ {α | IsComplexHarmonic m α}

def harmonicComplexBidegree {g : RiemannianMetric (RealCoordinates n) X} (m : HodgeIntegration g)
    (J : AlmostComplexStructure (RealCoordinates n) X) (k : ℕ) (r : Fin (k + 1)) :
    Submodule ℂ (ComplexForm (RealCoordinates n) X k) :=
  Submodule.span ℂ {α | IsComplexHarmonic m α ∧
    ∃ h : r.val + (k - r.val) = k,
      ComplexForm.HasBidegree J r.val (k - r.val)
        (cast (congrArg (ComplexForm (RealCoordinates n) X) h.symm) α)}

/-- The isomorphisms through harmonic forms in Theorem 17.3.
The second isomorphism is induced by adding all the bidegree summands. -/
def harmonicComplexDecompositionStatement [CompactSpace X]
    (J : AlmostComplexStructure (RealCoordinates n) X) (w : SymplecticForm (RealCoordinates n) X)
    (g : SmoothRiemannianMetric (RealCoordinates n) X) (m : HodgeIntegration g.metric)
    (k : ℕ) : Prop :=
  IsKahler J w →
  (∀ (p : X) (u v : RealCoordinates n),
    (g.metric p).bilinear u v = Form.eval₂ w.form p u (J.endomorphism p v)) →
    Nonempty (ComplexDeRhamCohomology (E := RealCoordinates n) (M := X) k ≃ₗ[ℂ]
      ↥(harmonicComplexForms m k)) ∧
    ∃ e : (∀ r : Fin (k + 1), ↥(harmonicComplexBidegree m J k r)) ≃ₗ[ℂ] ↥(harmonicComplexForms m k),
      ∀ a, (e a).1 = ∑ r, (a r).1

end CannasHarness.Smooth
