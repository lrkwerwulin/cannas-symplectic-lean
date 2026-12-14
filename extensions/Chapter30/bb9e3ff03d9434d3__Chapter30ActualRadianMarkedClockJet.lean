import CannasHarness.Chapter30ActualRadianMarkedPhase
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Actual native real-clock orbit jets for the same original finite radian group. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 120000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
variable {ι : Type*} {M : Type*} [MulAction (BookRadianTorus ι) M]
local notation "Y" => (ι → ℝ)
variable {E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IY" => 𝓘(ℝ,ι→ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IAct" => (ModelWithCorners.prod IY IE)

def bookRadianMarkedAmbientOrbitJet (x : M) : Y →L[ℝ] E :=
  mfderiv IY IE (bookRadianMarkedOrbitMap (ι:=ι) x) (0:Y)

theorem book_radian_marked_orbit_map_smooth
    (hAct : ContMDiff IAct IE ∞ (bookRadianRealClockAction (ι:=ι) (M:=M))) (x : M) :
    ContMDiff IY IE ∞ (bookRadianMarkedOrbitMap (ι:=ι) x) := by
  have h : ContMDiff IY IAct ∞ (fun u : Y => (u,x)) := contMDiff_id.prodMk contMDiff_const
  exact hAct.comp h

theorem book_radian_marked_orbit_line_smooth
    (hAct : ContMDiff IAct IE ∞ (bookRadianRealClockAction (ι:=ι) (M:=M))) (x : M) (u : Y) :
    ContMDiff IR IE ∞ (bookRadianMarkedOrbitLine (ι:=ι) x u) := by
  let s : ℝ →L[ℝ] Y := ContinuousLinearMap.toSpanSingleton ℝ u
  have hs : ContMDiff IR IY ∞ s := s.contMDiff
  exact (book_radian_marked_orbit_map_smooth (ι:=ι) (E:=E) hAct x).comp hs

/-- Actual native real derivative of the ORIGINAL one-parameter
orbit, with the positive marked multivariate generator at zero. -/
theorem book_radian_marked_orbit_line_has_jet_zero
    (hAct : ContMDiff IAct IE ∞ (bookRadianRealClockAction (ι:=ι) (M:=M))) (x : M) (u : Y) :
    HasMFDerivAt IR IE (bookRadianMarkedOrbitLine (ι:=ι) x u) (0:ℝ)
      ((bookRadianMarkedAmbientOrbitJet (E:=E) x).comp (ContinuousLinearMap.toSpanSingleton ℝ u)) := by
  let s : ℝ →L[ℝ] Y := ContinuousLinearMap.toSpanSingleton ℝ u
  have hs : HasMFDerivAt IR IY s (0:ℝ) s := s.hasFDerivAt.hasMFDerivAt
  have hx : HasMFDerivAt IY IE (bookRadianMarkedOrbitMap (ι:=ι) x) (s 0)
      (bookRadianMarkedAmbientOrbitJet (E:=E) x) := by
    rw [map_zero]
    exact ((book_radian_marked_orbit_map_smooth (ι:=ι) (E:=E) hAct x).mdifferentiableAt (by simp)).hasMFDerivAt
  exact hx.comp (0:ℝ) hs

end Cannas.ActualBookNearbyFree
