import CannasHarness.CodexAIGCMomentMaps
import CannasHarness.CodexAIGCHamiltonian
import CannasHarness.CodexAIGCNeighborhoods
import Mathlib.Topology.Constructions

/-!
# Smooth reduction

Cannas da Silva, Lectures 23–24. The zero level has its subspace topology.
The base of the proposed principal bundle is the actual quotient by the
restricted group action, with the quotient topology.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The underlying group action of a smooth action. -/
@[implicit_reducible]
def SmoothAction.toMulAction (ψ : SmoothAction D G E M) : MulAction G M where
  smul := ψ.action
  one_smul := ψ.one
  mul_smul := ψ.mul

/-- The restriction of the action to the zero fiber of its moment map. -/
@[implicit_reducible]
def zeroLevelAction {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ : M → D →L[ℝ] ℝ} (hμ : IsMomentMap ψ w μ) :
    MulAction G {p : M // μ p = 0} where
  smul g p := ⟨ψ.action g p.1, by
    ext X
    rw [hμ.equivariant, p.2]
    rfl⟩
  one_smul p := Subtype.ext (ψ.one p.1)
  mul_smul g h p := Subtype.ext (ψ.mul g h p.1)

/-- Theorem 23.4, stated with the quotient topology and local principal trivializations. -/
def freeCompactQuotientStatement [CompactSpace G] [T2Space G] [T2Space M]
    (ψ : SmoothAction D G E M) : Prop :=
  ψ.IsFree →
  letI : MulAction G M := ψ.toMulAction
  let r := MulAction.orbitRel G M
  let Q := Quotient r
  ∃ (n : ℕ) (charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) Q),
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) Q := charts
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Q ∧
    IsPrincipalBundle (F := EuclideanSpace ℝ (Fin n)) ψ (Quotient.mk r)

/-- Theorem 23.1 (Marsden–Weinstein–Meyer). Freeness is assumed on the zero
level. Its smooth structure and that of the reduced quotient are conclusions. -/
def marsdenWeinsteinMeyerStatement [CompactSpace G] [T2Space G] [T2Space M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) : Prop :=
  ψ.IsSymplectic w → ∀ hμ : IsMomentMap ψ w μ,
  (∀ (p : M), μ p = 0 → ∀ g : G, ψ.action g p = p → g = 1) →
  let Z := {p : M // μ p = 0}
  letI : MulAction G Z := zeroLevelAction hμ
  let r := MulAction.orbitRel G Z
  let Q := Quotient r
  ∃ (n k : ℕ)
    (zCharts : ChartedSpace (EuclideanSpace ℝ (Fin n)) Z)
    (qCharts : ChartedSpace (EuclideanSpace ℝ (Fin k)) Q),
    let EZ := EuclideanSpace ℝ (Fin n)
    let EQ := EuclideanSpace ℝ (Fin k)
    letI : ChartedSpace EZ Z := zCharts
    letI : ChartedSpace EQ Q := qCharts
    ∃ (hz : IsManifold 𝓘(ℝ, EZ) ∞ Z) (hq : IsManifold 𝓘(ℝ, EQ) ∞ Q),
      letI : IsManifold 𝓘(ℝ, EZ) ∞ Z := hz
      letI : IsManifold 𝓘(ℝ, EQ) ∞ Q := hq
      IsClosedSmoothEmbedding (F := EZ) (E := E) (fun p : Z ↦ p.1) ∧
      ∃ ψZ : SmoothAction D G EZ Z,
        (∀ (g : G) (p : Z), ψZ.action g p = g • p) ∧
        IsPrincipalBundle (F := EQ) ψZ (Quotient.mk r) ∧
        ∃ wred : SymplecticForm EQ Q,
          Form.pullback (E := EZ) (fun p : Z ↦ p.1) w.form =
            Form.pullback (E := EZ) (Quotient.mk r) wred.form

/-- Definition 24.2: invariant observables. -/
def SmoothAction.IsIntegralOfMotion (ψ : SmoothAction D G E M) (f : M → ℝ) : Prop :=
  ∀ (g : G) (p : M), f (ψ.action g p) = f p

/-- Constancy of a moment map along the Hamiltonian trajectories of f. -/
def MomentMapConserved (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (f : M → ℝ) : Prop :=
  ∀ (γ : ℝ → M) (a b : ℝ),
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ (hamiltonianVector w f) (Icc a b) →
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, μ (γ s) = μ (γ t)

/-- Theorem 24.1 as printed. Its converse back to full invariance generally
requires that G be connected. -/
def noetherPrintedStatement (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (f : M → ℝ) : Prop :=
  ψ.IsSymplectic w → IsMomentMap ψ w μ → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    (ψ.IsIntegralOfMotion f ↔ MomentMapConserved w μ f)

/-- Definition 24.2: a global Hamiltonian flow preserving the moment map. -/
def IsHamiltonianSymmetry (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (ρ : Isotopy E M) : Prop :=
  ∃ (f : M → ℝ) (X : SmoothVectorField E M),
    IsHamiltonianVectorField w f X ∧ IsFlowOf ρ X ∧ MomentMapConserved w μ f

end CannasHarness.Smooth
