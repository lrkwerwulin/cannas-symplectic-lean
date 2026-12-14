import CannasHarness.Chapter28ActualFiniteVertexOriginalFiber
import CannasHarness.Chapter28ActualBookVertexExposingCircleFiber

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookVertexScalarFiberDiscrete
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections
open CannasHarness.Chapter28ActualFiniteVertexOriginalFiber
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber

local notation "Dₙ" n => (Fin n → ℝ)
local notation "Vₙ" n => ActualBookUnitMoment n
local notation "Tₙ" n => ActualBookUnitTorus n

/-- For a strict integral exposing direction of the same original
system, the actual scalar minimum level is finite and discrete.
Only a separately supplied preconnectedness of that level forces
the original extreme fibre to have exactly one point. The native
torus structure supporting the given action is retained as input. -/
theorem actualBookExtremeScalarMinimum_discrete_and_preconnected_iff_original_singleton
    {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace (Dₙ n) (Tₙ n)] [LieGroup 𝓘(ℝ,Dₙ n) ∞ (Tₙ n)] [MulAction (Tₙ n) M]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
    (μ : M → Vₙ n) (hInv : ∀ (g : Tₙ n) (p : M), μ (g • p) = μ p)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Vₙ n) ∞ μ) (hConv : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient (Tₙ n) M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (hAct : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,Dₙ n) 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun gp : (Tₙ n)×M ↦ gp.1 • gp.2))
    (wForm : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hNondeg : ∀ (p : M) (v : E), (∀ u : E, wForm p v u = 0) → v = 0)
    (hHam : ∀ (p : M) (X : Dₙ n) (u : E),
      wForm p (actualOriginalVertexOrbitJet (D:=Dₙ n) (E:=E) (G:=Tₙ n) p X) u =
        (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p) u)
    (p : M) (hp : μ p ∈ originalRangeExtremePoints (range μ)) (z : Fin n → ℤ)
    (hz : actualBookIntegralLieEmbedding n z ∈ actualStrictVertexLieDirections (range μ) (μ p)) :
    let S := actualBookScalarMomentAlong μ z ⁻¹' {actualBookScalarMomentAlong μ z p}
    S.Nonempty ∧ IsCompact S ∧ IsDiscrete S ∧ S.Finite ∧
      (IsPreconnected S ↔ μ ⁻¹' {μ p} = {p}) := by
  letI : PreconnectedSpace (Tₙ n) := (inferInstance : PreconnectedSpace (Fin n → AddCircle (1 : ℝ)))
  have hF := actualOriginalExtremeFiber_native_finite_discrete μ hInv hμ hConv w
    hAct wForm hNondeg hHam (μ p) hp
  have hOne := actualOriginalExtremeFiber_preconnected_iff_singleton μ hInv hμ hConv w
    hAct wForm hNondeg hHam p hp
  obtain ⟨_,hEq,_⟩ := actualBookStrictDirection_literal_minimum_fiber μ p z hz
  dsimp only
  rw [hEq]
  exact ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2.1,hOne⟩

#print axioms actualBookExtremeScalarMinimum_discrete_and_preconnected_iff_original_singleton
end CannasHarness.Chapter28ActualBookVertexScalarFiberDiscrete
