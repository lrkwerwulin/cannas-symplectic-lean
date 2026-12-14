import CannasHarness.Chapter28ActualFixedOrbitFiberPointWindows
import CannasHarness.Chapter28ActualAttainedFiniteVertexFixed
import Mathlib.Topology.Connected.TotallyDisconnected

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualFiniteVertexOriginalFiber
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualAttainedFiniteVertexFixed
open CannasHarness.Chapter28ActualFixedOrbitFiberPointWindows

variable {D E G M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [MulAction G M] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [PreconnectedSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]

local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "V" => (D →L[ℝ] ℝ)
local notation "Q" => MulAction.orbitRel.Quotient G M

/-- The actual inherited fibre over any attained extreme value of the
same native compact system is nonempty, compact, discrete and finite.
The fixed point status inside it is deduced, not an additional input. -/
theorem actualOriginalExtremeFiber_native_finite_discrete
    (μ : M → V) (hInv : ∀ (g : G) (p : M), μ (g • p) = μ p)
    (hμ : ContMDiff IE 𝓘(ℝ,V) ∞ μ)
    (hConv : Convex ℝ (range μ))
    (w : ∀ x : Q, OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (hAct : ContMDiff (ModelWithCorners.prod ID IE) IE ∞ (fun gp : G×M ↦ gp.1 • gp.2))
    (wForm : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hNondeg : ∀ (p : M) (v : E), (∀ u : E, wForm p v u = 0) → v = 0)
    (hHam : ∀ (p : M) (X : D) (u : E),
      wForm p (actualOriginalVertexOrbitJet (D:=D) (E:=E) (G:=G) p X) u =
        (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p) u)
    (v : V) (hv : v ∈ originalRangeExtremePoints (range μ)) :
    (μ ⁻¹' {v}).Nonempty ∧ IsCompact (μ ⁻¹' {v}) ∧
      IsDiscrete (μ ⁻¹' {v}) ∧ (μ ⁻¹' {v}).Finite ∧
      ∀ p ∈ μ ⁻¹' {v}, ∀ g : G, g • p = p := by
  have hFix : ∀ p ∈ μ ⁻¹' {v}, ∀ g : G, g • p = p := by
    intro p hp
    have he : μ p = v := hp
    have hExt : μ p ∈ originalRangeExtremePoints (range μ) := he.symm ▸ hv
    exact (actualOriginalMoment_all_attained_extreme_representatives_fixed
      μ hInv hμ hConv w hAct wForm hNondeg hHam p hExt).1
  have hD : IsDiscrete (μ ⁻¹' ({v} : Set V)) :=
    actualMomentFiber_isDiscrete_of_fixed_centred_charts (G:=G) μ hInv v
      (fun p _ ↦ w (Quotient.mk'' p)) hFix
  have hClosed : IsClosed (μ ⁻¹' ({v} : Set V)) :=
    isClosed_singleton.preimage hμ.continuous
  have hK : IsCompact (μ ⁻¹' ({v} : Set V)) := hClosed.isCompact
  obtain ⟨p,hp⟩ := hv.1
  exact ⟨⟨p,hp⟩,hK,hD,hK.finite hD,hFix⟩

/-- The connectedness-to-singleton implication is only at this
original vertex fibre. Nothing here proves that fibre preconnected. -/
theorem actualOriginalExtremeFiber_preconnected_iff_singleton
    (μ : M → V) (hInv : ∀ (g : G) (p : M), μ (g • p) = μ p)
    (hμ : ContMDiff IE 𝓘(ℝ,V) ∞ μ)
    (hConv : Convex ℝ (range μ))
    (w : ∀ x : Q, OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (hAct : ContMDiff (ModelWithCorners.prod ID IE) IE ∞ (fun gp : G×M ↦ gp.1 • gp.2))
    (wForm : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hNondeg : ∀ (p : M) (v : E), (∀ u : E, wForm p v u = 0) → v = 0)
    (hHam : ∀ (p : M) (X : D) (u : E),
      wForm p (actualOriginalVertexOrbitJet (D:=D) (E:=E) (G:=G) p X) u =
        (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p) u)
    (p : M) (hp : μ p ∈ originalRangeExtremePoints (range μ)) :
    IsPreconnected (μ ⁻¹' {μ p}) ↔ μ ⁻¹' {μ p} = {p} := by
  have h := actualOriginalExtremeFiber_native_finite_discrete μ hInv hμ hConv w
    hAct wForm hNondeg hHam (μ p) hp
  constructor
  · intro hc
    exact ((hc.isDiscrete_iff_subsingleton).mp h.2.2.1).eq_singleton_of_mem
      (show p ∈ μ ⁻¹' {μ p} from rfl)
  · intro he
    rw [he]
    exact isPreconnected_singleton

#print axioms actualOriginalExtremeFiber_native_finite_discrete
#print axioms actualOriginalExtremeFiber_preconnected_iff_singleton
end CannasHarness.Chapter28ActualFiniteVertexOriginalFiber
