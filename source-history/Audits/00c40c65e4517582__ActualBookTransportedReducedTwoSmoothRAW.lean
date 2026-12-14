import CannasHarness.Chapter30ActualTransportedReducedTwoSmooth
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace ActualRankTwoReducedSmoothAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem ht : |(1/2:ℝ)| < (1:ℝ) := by norm_num
private def t : ↥(bookActualClockOpens Y 1) := bookActualMarkedAxisClock (1/2) ht 1

variable {G E F H V M : Type*} [Group G] [TopologicalSpace M] [T2Space M] [MulAction G M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G]
  {μ : M → Y} {hInv : ∀ (g : G) x, μ (g • x)=μ x} {c : Y}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv c)]
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "p" => (bookBandOrbitClass G : Lt → Qt)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IV" => 𝓘(ℝ,V)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualRankTwoReducedSmoothAuditProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c) Y (↥(bookActualClockOpens Y 1))

/-- Full native coefficient smoothness at every point of the actual
nonzero rank-two level chart, not merely evaluation on fixed pairs. -/
theorem audit_actual_rank_two_reduced_native_chart_contDiffAt
    (m : Y ≃L[ℝ] V) (P : BookActualMomentBandHomeo μ hInv c 1)
    (Ω : BookNativeTwoForm E M) (hΩs : BookNativeTwoSmoothInCharts Ω)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (hFree₀ : ∀ (g : G) (z : L₀), g • z = z → g = 1)
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c 1,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun y : U => (P.physical.symm y).1))
    (hAct : ContMDiff ((IV).prod IE) IE ∞ (fun z : G×M => z.1 • z.2))
    (hInvΩ : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : M => g • x) Ω = Ω)
    (hΩ : ∀ (y : Lt) (v : E), (∀ w : E, Ω y.val ![v,w] = 0) → v = 0)
    (hHam : ∀ (y : Lt) (a : Y) (v : E),
      Ω y.val ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val a,v] =
        ∑ k, a k * (show Y from mfderiv IE IY μ y.val v) k) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    ∀ (b : Qt) (y : H), y ∈ (chartAt H b).target →
      ContDiffAt ℝ ∞
        (bookActualNativeTwoInChart (bookActualTransportedReducedTwoTensor t P Ω A₀) b) y := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  intro b y hy
  have hSmooth := book_actual_transported_reduced_two_smooth t P m Ω hΩs A₀ hFree₀ hμ hF hB hAct hInvΩ hΩ hHam
  exact (hSmooth b).contDiffAt ((chartAt H b).open_target.mem_nhds hy)

end ActualRankTwoReducedSmoothAudit

section ActualSectionAudit
variable {G E F H X M : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace X] [ChartedSpace F X] [MulAction G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
  [IsManifold 𝓘(ℝ,H) ∞ (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IQ" => 𝓘(ℝ,H)

/-- Independently test the literal original open section domain and its
ambient derivative on every ordered pair, for all points in the open. -/
theorem audit_actual_reduced_chart_pair_on_original_open
    (A : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=X))
    (i : X → M) (hi : ContMDiff IF IE ∞ i)
    (Ω : BookNativeTwoForm E M) (Γ : BookNativeTwoForm H Q)
    (hΓ : bookNativeTwoPullback (E:=F) (F:=H) p Γ = bookNativeTwoPullback (E:=F) (F:=E) i Ω)
    (b : Q) (y : H) (hy : y ∈ (chartAt H b).target) :
    ∃ (U : Opens Q) (s : Q → X),
      let c := chartAt H b
      let V := c.target ∩ ((c.symm : H → Q) ⁻¹' (U : Set Q))
      let K := (i ∘ s) ∘ (c.symm : H → Q)
      IsOpen V ∧ y ∈ V ∧ ∀ (z : H), z ∈ V → ∀ v w : H,
        p (s (c.symm z)) = c.symm z ∧
          bookActualNativeTwoInChart Γ b z ![v,w] =
            Ω (K z) ![(mfderiv IQ IE K z) v,(mfderiv IQ IE K z) w] := by
  obtain ⟨U,s,hps,_,hV,hyV,_,hEq⟩ :=
    book_actual_fixed_orbit_two_chart_original_section A i hi Ω Γ hΓ b y hy
  let c := chartAt H b
  let K : H → M := (i ∘ s) ∘ (c.symm : H → Q)
  refine ⟨U,s,hV,hyV,?_⟩
  intro z hz v w
  let L : H →L[ℝ] E := mfderiv IQ IE K z
  have he := congrArg (fun T : H [⋀^Fin 2]→L[ℝ] ℝ => T ![v,w]) (hEq hz)
  change bookActualNativeTwoInChart Γ b z ![v,w] =
    (Ω (K z)).compContinuousLinearMap L ![v,w] at he
  exact ⟨hps _ hz.2,he.trans (book_actual_two_tensor_comp_pair (Ω (K z)) L v w)⟩

end ActualSectionAudit

#print axioms book_actual_reduced_coeff_pullback_contDiffAt
#print axioms book_actual_native_two_pullback_comp_at
#print axioms book_actual_native_two_pullback_congr_germ
#print axioms bookActualNativeTwoInChart
#print axioms BookNativeTwoSmoothInCharts
#print axioms book_actual_native_two_model_pullback_coordinates
#print axioms book_actual_native_two_model_pullback_smooth_at
#print axioms book_actual_fixed_orbit_two_section_pullback
#print axioms book_actual_fixed_orbit_two_chart_original_section
#print axioms book_actual_fixed_orbit_two_smooth_from_original
#print axioms book_actual_transported_reduced_two_smooth
#print axioms ActualRankTwoReducedSmoothAudit.audit_actual_rank_two_reduced_native_chart_contDiffAt
#print axioms audit_actual_reduced_chart_pair_on_original_open
end Cannas.ActualBookNearbyFree
