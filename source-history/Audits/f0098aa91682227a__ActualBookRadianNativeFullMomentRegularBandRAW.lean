import CannasHarness.Chapter30ActualRadianProperFreeNativeFullMomentBand

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 420000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ActualRadianNativeFullMomentAudits

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "Y0" => (Fin 0 → ℝ)
local notation "I0" => 𝓘(ℝ,Fin 0→ℝ)

/-- Genuine zero-rank finite moment target; no nonempty rank premise
and no invented nonzero scalar direction. -/
theorem audit_rank_zero_full_actual_moment_jet
    (μ : M → Y0) (hSmooth : ContMDiff IE I0 ∞ μ) (x : M) :
    HasMFDerivAt IE I0 μ x (mfderiv IE I0 μ x) ∧
      Surjective (mfderiv IE I0 μ x : E →L[ℝ] Y0) := by
  apply book_native_full_moment_jet_surjective_of_scalar_onto μ hSmooth x
  intro a ha
  have h0 : a = 0 := funext (fun i => Fin.elim0 i)
  exact (ha h0).elim

local notation "Y" => (Fin 2 → ℝ)
local notation "G" => (BookRadianTorus (Fin 2))
local notation "IY" => 𝓘(ℝ,Fin 2→ℝ)
local notation "IAct" => (ModelWithCorners.prod IY IE)
variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [MulAction G M] [ContinuousSMul G M]

/-- At every point of the same actual compact outer preimage, the
full native jet of the literal μ hits two specified coordinates
simultaneously using a SINGLE tangent vector. -/
theorem audit_rank_two_full_actual_jet_hits_signed_vector
    (hAct : ContMDiff IAct IE ∞ (bookRadianRealClockAction (ι:=Fin 2) (M:=M)))
    (μ : M → Y) (hSmooth : ContMDiff IE IY ∞ μ) (hμ : IsProperMap μ)
    (hInv : ∀ (g : G) x, μ (g • x) = μ x)
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (a : Y) (v : E),
      Ω x (bookRadianMarkedAmbientOrbitJet (ι:=Fin 2) (E:=E) x a) v =
        bookRadianMarkedScalarMomentJet (E:=E) μ a x v)
    (hΩ : ∀ (x : M) (u : E), (∀ v : E, Ω x u v = 0) → u = 0)
    (hFree : ∀ x : M, μ x=0 → ∀ g : G, g • x=x → g=1) :
    ∃ r > 0, IsCompact (μ ⁻¹' Metric.closedBall (0:Y) (2*r)) ∧
      ∀ x ∈ μ ⁻¹' Metric.closedBall (0:Y) (2*r),
        HasMFDerivAt IE IY μ x (mfderiv IE IY μ x) ∧
        ∃ v : E, (mfderiv IE IY μ x : E →L[ℝ] Y) v = ![(1:ℝ),-2] := by
  obtain ⟨r,hr,hK,_,_,_,hFull⟩ :=
    book_actual_radian_proper_nearby_free_full_moment_regular_band (ι:=Fin 2) (E:=E)
      hAct μ hSmooth hμ hInv Ω hHam hΩ hFree
  exact ⟨r,hr,hK,fun x hx => ⟨(hFull x hx).2.1, (hFull x hx).2.2 ![(1:ℝ),-2]⟩⟩

end ActualRadianNativeFullMomentAudits

#print axioms book_native_full_moment_jet_surjective_of_scalar_onto
#print axioms book_actual_radian_proper_nearby_free_full_moment_regular_band
#print axioms ActualRadianNativeFullMomentAudits.audit_rank_zero_full_actual_moment_jet
#print axioms ActualRadianNativeFullMomentAudits.audit_rank_two_full_actual_jet_hits_signed_vector

end Cannas.ActualBookNearbyFree
