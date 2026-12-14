import CannasHarness.Chapter30ActualRadianProperFreeScalarBand

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace ActualRankTwoRadianFreeScalarAudit

local notation "Y" => (Fin 2 → ℝ)
local notation "G" => (BookRadianTorus (Fin 2))
local notation "IY" => 𝓘(ℝ,Fin 2→ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
private def a : Y := ![(1:ℝ),-2]

variable {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction G M] [ContinuousSMul G M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IAct" => (ModelWithCorners.prod IY IE)

/-- Literal signed non-coordinate direction on the true original
rank-two proper band, with the original native Hamiltonian data
explicit. This does not provide data for a concrete example. -/
theorem audit_radian_rank_two_mixed_scalar_on_proper_band
    (hAct : ContMDiff IAct IE ∞ (bookRadianRealClockAction (ι:=Fin 2) (M:=M)))
    (μ : M → Y) (hSmooth : ContMDiff IE IY ∞ μ) (hμ : IsProperMap μ)
    (hInv : ∀ (g : G) x, μ (g • x) = μ x)
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (b : Y) (v : E),
      Ω x (bookRadianMarkedAmbientOrbitJet (E:=E) x b) v =
        bookRadianMarkedScalarMomentJet μ b x v)
    (hΩ : ∀ (x : M) (u : E), (∀ v : E, Ω x u v = 0) → u = 0)
    (hFree : ∀ x : M, μ x=0 → ∀ g : G, g • x=x → g=1) :
    ∃ r > 0, IsCompact (μ ⁻¹' Metric.closedBall (0:Y) (2*r)) ∧
      (∀ x ∈ μ ⁻¹' Metric.closedBall (0:Y) (2*r),
        HasMFDerivAt IE IR (fun p : M => μ p 0 - 2*μ p 1) x
          (mfderiv IE IR (fun p : M => μ p 0 - 2*μ p 1) x) ∧
        Surjective (mfderiv IE IR (fun p : M => μ p 0 - 2*μ p 1) x)) := by
  have hne : a≠0 := by
    intro h
    have hh := congrFun h (0:Fin 2)
    change (1:ℝ) = 0 at hh
    exact one_ne_zero hh
  have he : bookRadianMarkedScalarMoment μ a = fun p : M => μ p 0 - 2*μ p 1 := by
    funext p
    rw [book_radian_marked_scalar_moment_apply,Fin.sum_univ_two]
    change 1 * μ p 0 + (-2) * μ p 1 = μ p 0 - 2*μ p 1
    rw [one_mul,neg_mul,sub_eq_add_neg]
  obtain ⟨r,hr,hc,_,_,_,h⟩ := book_actual_radian_proper_nearby_free_scalar_regular_band
    hAct μ hSmooth hμ hInv Ω hHam hΩ hFree
  refine ⟨r,hr,hc,fun x hx => ?_⟩
  have hh := (h x hx).2 a hne
  change HasMFDerivAt IE IR (bookRadianMarkedScalarMoment μ a) x
      (mfderiv IE IR (bookRadianMarkedScalarMoment μ a) x) ∧
    Surjective (mfderiv IE IR (bookRadianMarkedScalarMoment μ a) x) at hh
  rw [he] at hh
  exact hh

end ActualRankTwoRadianFreeScalarAudit

#print axioms book_actual_radian_free_point_scalar_moment_regular
#print axioms book_actual_radian_proper_nearby_free_scalar_regular_band
#print axioms ActualRankTwoRadianFreeScalarAudit.audit_radian_rank_two_mixed_scalar_on_proper_band

end Cannas.ActualBookNearbyFree
