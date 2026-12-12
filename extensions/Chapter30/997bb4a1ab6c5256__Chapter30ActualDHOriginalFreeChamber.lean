import CannasHarness.Chapter30ActualDHOriginalFreeLevelShift

/-! Genuine local-to-global native free-period-one chamber
theorem using original Hamiltonian data at each center. The
level manifolds, quotient types and fixed connections may
vary with the point. No local density or polynomial witness
is a hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 34000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal Polynomial
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch25BasicDescent

variable {n : ℕ} {G : Type} {M : Type*}
  [CommGroup G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] [CompactSpace G] [PreconnectedSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [T2Space M] [LindelofSpace M]
  [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)

universe u v z

/-- Exact original geometric input at one center, with coherent
types and instances for that actual level and its quotient.
These are not polynomial or normal-form witnesses. -/
structure ActualBookOriginalFreeReductionAt
    (ψ : SmoothAction ℝ G V M) (j : ActualBookCircleMarking G)
    (w : SymplecticForm V M) (μ : M→ℝ) (a : ℝ) where
  model : Type u
  [modelNorm : NormedAddCommGroup model]
  [modelScalar : NormedSpace ℝ model]
  [modelFinite : FiniteDimensional ℝ model]
  level : Type z
  [levelTop : TopologicalSpace level]
  [levelChart : ChartedSpace model level]
  [levelManifold : IsManifold 𝓘(ℝ,model) ∞ level]
  quotient : Type v
  [quotientTop : TopologicalSpace quotient]
  [quotientChart : ChartedSpace E quotient]
  [quotientManifold : IsManifold 𝓘(ℝ,E) ∞ quotient]
  [quotientMeasurable : MeasurableSpace quotient]
  [quotientBorel : BorelSpace quotient]
  action : SmoothAction ℝ G model level
  inclusion : ClosedSubmanifold model level V M
  exactLevel : range inclusion.inclusion=μ ⁻¹' {a/j.scale}
  intertwines : ∀ g x, inclusion.inclusion (action.action g x)=ψ.action g (inclusion.inclusion x)
  projection : level→quotient
  principal : IsPrincipalBundle (F:=E) action projection
  reduced : SymplecticForm E quotient
  actualReduced : IsReducedSymplecticForm (EZ:=model) (EQ:=E) inclusion.inclusion projection w reduced
  connection : Form model level 1
  smoothConnection : connection.IsSmooth
  normalizedConnection : ∀ x, Form.eval₁ connection x (action.fundamental (1:ℝ) x)=1
  invariantConnection : ∀ g x (v : model), Form.eval₁ connection (action.action g x)
    ((show model→L[ℝ] model from mfderiv 𝓘(ℝ,model) 𝓘(ℝ,model) (action.action g) x) v)=
      Form.eval₁ connection x v

variable {U : Set ℝ}

/-- The actual original proper Hamiltonian moment map has
one polynomial DH density on a connected open chamber with
specified original free-level closed embeddings, quotient
reductions and normalized invariant connections at all its
centers. None of the local moment bands, reduced affine
families, Liouville measures or polynomials is supplied. -/
theorem actual_book_DH_polynomial_on_original_free_chamber
    (hU : IsOpen U) (hCon : IsPreconnected U)
    (ψ : SmoothAction ℝ G V M) (j : ActualBookCircleMarking G)
    (w : SymplecticForm V M) (hψ : ψ.IsSymplectic w)
    (μ : M→ℝ) (hμ : ContMDiff IV IR ∞ μ) (hProper : IsProperMap μ)
    (hμInv : ∀ g p, μ (ψ.action g p)=μ p)
    (hHam : ∀ (p : M) (v : V), (show V→L[ℝ] ℝ from mfderiv IV IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (levels : ∀ a∈U, Nonempty (ActualBookOriginalFreeReductionAt ψ j w μ a)) :
    let η := (actualBookNativeLiouvilleMeasure (m:=n+1) w).measure
    let μbook : M→ℝ := fun p => j.scale*μ p
    ∃ P : ℝ[X], P.natDegree≤n ∧ BookDHOnWindow (Measure.map μbook η) U P := by
  let η := (actualBookNativeLiouvilleMeasure (m:=n+1) w).measure
  let μbook : M→ℝ := fun p => j.scale*μ p
  have hμb : Measurable μbook := measurable_const.mul hμ.continuous.measurable
  refine actual_book_DH_chamber_of_original_centered_moments η μbook hμb U hU hCon n ?_
  intro a ha
  let L := Classical.choice (levels a ha)
  letI := L.modelNorm
  letI := L.modelScalar
  letI := L.modelFinite
  letI := L.levelTop
  letI := L.levelChart
  letI := L.levelManifold
  letI := L.quotientTop
  letI := L.quotientChart
  letI := L.quotientManifold
  letI := L.quotientMeasurable
  letI := L.quotientBorel
  exact actual_book_DH_centered_polynomial_from_original_free_level ψ L.action j w hψ μ hμ hProper
    a hμInv L.inclusion L.exactLevel L.intertwines hHam L.projection L.principal
    L.reduced L.actualReduced L.connection L.smoothConnection L.normalizedConnection L.invariantConnection

#print axioms actual_book_DH_polynomial_on_original_free_chamber
end CannasHarness.Smooth.Ch30BookCircle
