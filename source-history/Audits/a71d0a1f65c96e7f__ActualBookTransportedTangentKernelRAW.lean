import CannasHarness.Chapter30ActualTransportedPhysicalTangentKernel
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

namespace RankTwoTangentAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem ha : |(1/2:ℝ)| < (1:ℝ) := by norm_num
private def t : ↥(bookActualClockOpens Y 1) := bookActualMarkedAxisClock (1/2) ha 1
private def ν : Y := Pi.single 0 2 + Pi.single 1 (-3)

variable {G E F M : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : M → Y} {hInv : ∀ (g : G) x, μ (g • x)=μ x} {c : Y}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualRankTwoTangentAuditProductChart : ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c) Y (↥(bookActualClockOpens Y 1))

/-- On the nonzero marked rank-two physical level, the genuine
ambient inclusion has exactly the original moment kernel as its
tangent image. The unchanged actual transverse jet reproduces a
marked vector with both positive and negative nonzero coordinate. -/
theorem audit_rank_two_axis_literal_transport_tangent
    (P : BookActualMomentBandHomeo μ hInv c 1)
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB :
      let U : Opens M := ⟨μ ⁻¹' Metric.ball c 1,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun z : U => (P.physical.symm z).1))
    (y : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
    let A : F →L[ℝ] E := mfderiv IF IE (Subtype.val : Lt → M) y
    let D : E →L[ℝ] Y := mfderiv IE IY μ y.val
    μ y.val = c + Pi.single 1 (1/2:ℝ) ∧ Injective A ∧ A.range = D.ker ∧
      D (bookActualPhysicalClockTangentLift (E:=E) (F:=F) P (e.symm y,t) ν) = ν ∧ ν 0 = 2 ∧ ν 1 = -3 := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  obtain ⟨hA,hK,hR⟩ := book_actual_transported_level_tangent_kernel t P hμ hF hB y
  refine ⟨y.property,hA,hK,DFunLike.congr_fun hR ν,?_,?_⟩
  · norm_num [ν,Pi.single_apply]
  · norm_num [ν,Pi.single_apply]

/-- The same original map and its true inverse have the physical
clock readout and a bidirectional product differential at the
actual reference representative with positive second clock. -/
theorem audit_rank_two_axis_actual_band_inverse
    (P : BookActualMomentBandHomeo μ hInv c 1)
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB :
      let U : Opens M := ⟨μ ⁻¹' Metric.ball c 1,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun z : U => (P.physical.symm z).1))
    (z : L₀) :
    let q : BookActualPhysicalBandDomain μ hInv c 1 := (z,t)
    let D : (F×Y) →L[ℝ] E := mfderiv IN IE (bookActualPhysicalBandAmbient P) q
    (((P.physical.symm (P.physical q)).2 : Y) = μ (P.physical q).val - c) ∧
    (∃ B : E →L[ℝ] F×Y, B.comp D = ContinuousLinearMap.id ℝ (F×Y) ∧
      D.comp B = ContinuousLinearMap.id ℝ E) :=
  ⟨book_actual_band_inverse_real_clock P (P.physical (z,t)),
   book_actual_physical_band_tangent_inverse P hμ hF hB (z,t)⟩

end RankTwoTangentAudit

#print axioms book_hasMFDerivAt_open_model_clock_val
#print axioms BookActualPhysicalBandDomain
#print axioms book_actual_band_inverse_real_clock
#print axioms book_actual_band_inverse_clock_smooth
#print axioms book_actual_physical_moment_clock_jet
#print axioms bookActualPhysicalClockTangentLift
#print axioms book_actual_physical_clock_tangent_right_split
#print axioms book_actual_physical_band_tangent_inverse
#print axioms book_actual_transported_level_horizontal_jet
#print axioms book_actual_transported_level_tangent_kernel
#print axioms RankTwoTangentAudit.audit_rank_two_axis_literal_transport_tangent
#print axioms RankTwoTangentAudit.audit_rank_two_axis_actual_band_inverse
end Cannas.ActualBookNearbyFree
