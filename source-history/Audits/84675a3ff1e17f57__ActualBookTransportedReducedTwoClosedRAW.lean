import CannasHarness.Chapter30ActualTransportedReducedTwoClosed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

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

namespace ActualRankTwoReducedClosedAudit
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
local instance bookActualRankTwoReducedClosedAuditProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c) Y (↥(bookActualClockOpens Y 1))

/-- The exact nonzero marked rank-two layer is smooth and truly closed
in the same actual chart, with the literal signed Fréchet operator. -/
theorem audit_actual_rank_two_reduced_original_signed_closed
    (m : Y ≃L[ℝ] V) (P : BookActualMomentBandHomeo μ hInv c 1)
    (Ω : BookNativeTwoForm E M) (hΩs : BookNativeTwoSmoothInCharts Ω)
    (hΩd : BookNativeTwoClosedInCharts Ω)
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
    let Γ := bookActualTransportedReducedTwoTensor t P Ω A₀
    BookNativeTwoSmoothInCharts Γ ∧
    ∀ (b : Qt) (y : H), y ∈ (chartAt H b).target →
      ContinuousAlternatingMap.alternatizeUncurryFin
        (fderivWithin ℝ (bookActualNativeTwoInChart Γ b) (chartAt H b).target y) = 0 := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  refine ⟨book_actual_transported_reduced_two_smooth t P m Ω hΩs A₀ hFree₀ hμ hF hB hAct hInvΩ hΩ hHam,?_⟩
  intro b y hy
  rw [book_actual_real_two_exterior_within_open _ _ (chartAt H b).open_target hy]
  exact (book_actual_transported_reduced_two_closed t P m Ω hΩs hΩd A₀ hFree₀ hμ hF hB hAct hInvΩ hΩ hHam) b y hy

end ActualRankTwoReducedClosedAudit

/-- Independent literal calibration of all three signs on the ordered
three-slot real exterior. No factorial term is present. -/
theorem audit_actual_chart_exterior_ordered_three_signs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → E [⋀^Fin 2]→L[ℝ] ℝ) (x u v w : E) :
    bookActualRealTwoExterior A x ![u,v,w] =
      fderiv ℝ A x u ![v,w] - fderiv ℝ A x v ![u,w] + fderiv ℝ A x w ![u,v] := by
  have h0 : Fin.removeNth (0 : Fin 3) ![u,v,w] = ![v,w] := by
    funext j
    fin_cases j <;> rfl
  have h1 : Fin.removeNth (1 : Fin 3) ![u,v,w] = ![u,w] := by
    funext j
    fin_cases j <;> rfl
  have h2 : Fin.removeNth (2 : Fin 3) ![u,v,w] = ![u,v] := by
    funext j
    fin_cases j <;> rfl
  rw [bookActualRealTwoExterior,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_three,h0,h1,h2]
  change (1 : ℤ) • fderiv ℝ A x u ![v,w] +
      (-1 : ℤ) • fderiv ℝ A x v ![u,w] +
      (1 : ℤ) • fderiv ℝ A x w ![u,v] = _
  simp only [one_zsmul,neg_zsmul,sub_eq_add_neg]

#print axioms bookActualRealTwoExterior
#print axioms book_actual_real_two_exterior_within_open
#print axioms book_actual_real_two_exterior_pullback
#print axioms BookNativeTwoClosedInCharts
#print axioms book_actual_native_two_model_pullback_closed_at
#print axioms book_actual_fixed_orbit_two_closed_from_original
#print axioms book_actual_transported_reduced_two_closed
#print axioms ActualRankTwoReducedClosedAudit.audit_actual_rank_two_reduced_original_signed_closed
#print axioms audit_actual_chart_exterior_ordered_three_signs
end Cannas.ActualBookNearbyFree
