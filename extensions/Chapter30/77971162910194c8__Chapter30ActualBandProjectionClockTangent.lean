import CannasHarness.Chapter30ActualBandProjectionMomentFactor

/-! Push the old normalized physical clock through the
true literal projection derivative to the same quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

variable {ι G E F H M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "N" => (BookActualPhysicalBandDomain μ hInv c r)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local instance actualOrbitClockJetPhysicalProduct : ChartedSpace (F×Y) N :=
  prodChartedSpace F L₀ Y ↥C
local notation "ν" => (bookPhysicalBandOrbitMoment (μ:=μ) (hInv:=hInv) (c:=c) (r:=r))
local notation "IE" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IN" => 𝓘(ℝ,F×Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
variable [ChartedSpace (H × BookActualClockCoordinates ι)
  (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
variable (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,BookActualClockCoordinates ι) ∞ μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous)
local notation "p" => (fun u : U => p_U u)
local notation "DP" => (fun u : U => (mfderiv IE IQ p u : E →L[ℝ] H×Y))
local notation "Dν" => (fun q : Q_U => (mfderiv IQ IY ν q : H×Y →L[ℝ] Y))

/-- The quotient clock lift is the actual normalized physical
clock jet pushed through the derivative of the literal p_U
at that SAME physical band point. -/
def bookActualBandOriginalQuotientClockLift (q : N) : Y →L[ℝ] (H×Y) :=
  (DP (P.physical q)).comp (bookActualPhysicalClockTangentLift (E:=E) (F:=F) P q)

theorem book_actual_band_original_quotient_clock_right_split
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hp : ContMDiff IE IQ ∞ p) (hν : ContMDiff IQ IY ∞ ν) (q : N) :
    let u : U := P.physical q
    (Dν (p_U u)).comp (bookActualBandOriginalQuotientClockLift (H:=H) (F:=F) P hμ q) =
      ContinuousLinearMap.id ℝ Y := by
  let u : U := P.physical q
  let T := bookActualPhysicalClockTangentLift (E:=E) (F:=F) P q
  have hd := book_actual_band_projection_jet_moment_factor hμ hp hν u
  have hl := book_actual_physical_clock_tangent_right_split (F:=F) P hμ hF q
  apply ContinuousLinearMap.ext
  intro y
  exact (DFunLike.congr_fun hd (T y)).trans (DFunLike.congr_fun hl y)

/-- At every actually represented original quotient point
there is a true transverse lift for the descended clock. -/
theorem book_actual_band_descended_clock_has_tangent_right_split
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hp : ContMDiff IE IQ ∞ p) (hν : ContMDiff IQ IY ∞ ν) (q : Q_U) :
    ∃ T : Y →L[ℝ] H×Y, (Dν q).comp T = ContinuousLinearMap.id ℝ Y := by
  have hs : Function.Surjective p_U := book_band_orbit_class_surjective G
  obtain ⟨u,hu⟩ := hs q
  let b := P.physical.symm u
  have h : p_U (P.physical b) = q := (congrArg p_U (P.physical.apply_symm_apply u)).trans hu
  refine ⟨bookActualBandOriginalQuotientClockLift (H:=H) (F:=F) P hμ b,?_⟩
  rw [← h]
  exact book_actual_band_original_quotient_clock_right_split P hμ hF hp hν b

end Cannas.ActualBookNearbyFree
