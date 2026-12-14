import CannasHarness.Chapter30ActualBandProjectionClockTangent

/-! The true descended clock jet factors the original
moment jet through the same physical orbit projection.
Push the already normalized actual transverse clock into
the actual quotient and separate it from the orbit jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

variable {ι G E F M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "N" => (BookActualPhysicalBandDomain μ hInv c r)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local instance actualOrbitClockSeparationProduct : ChartedSpace (F×Y) N :=
  prodChartedSpace F L₀ Y ↥C
local notation "IE" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IN" => 𝓘(ℝ,F×Y)
variable (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,BookActualClockCoordinates ι) ∞ μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous)
local notation "μ_U" => (fun u : U => μ (Subtype.val u))
local notation "Dμ" => (fun u : U => (mfderiv IE IY μ (Subtype.val u) : E →L[ℝ] Y))

section ActualVertical
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G]
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IV IE)
local notation "aU" => (bookActualBandOriginalSmul (hInv:=hInv) (c:=c) (r:=r) hμ.continuous)
local notation "DO" => (BookActualNativeFiniteAnchoredPhaseCover.literalBandOrbitTangent
  (E:=E) (V:=V) (hInv:=hInv) (c:=c) (r:=r) (hμ:=hμ.continuous))

include hμ in
/-- Differentiate original moment invariance on the actual
native physical orbit. This uses the original moment, not
just the abstract fixed point in the quotient. -/
theorem book_actual_band_moment_kills_native_orbit
    (hA : ContMDiff IP IE ∞ (fun w : G×M => w.1 • w.2)) (u : U) :
    (Dμ u).comp (DO u) = 0 := by
  let o (g : G) : U := aU g u
  have ho : ContMDiff IV IE ∞ o :=
    (book_actual_native_physical_band_action_smooth (c:=c) (r:=r) (hInv:=hInv) hμ hA).comp
      (contMDiff_id.prodMk contMDiff_const)
  have h₀ : o 1 = u := one_smul (α:=U₀) G u
  have hm : MDifferentiableAt IE IY μ_U (o 1) := by
    rw [h₀]
    exact (book_actual_band_moment_restriction_derivative hμ u).mdifferentiableAt
  have hd := mfderiv_comp (I:=IV) (I':=IE) (I'':=IY) (f:=o) (g:=μ_U) (1:G)
    hm (ho.mdifferentiableAt (by simp))
  have hc : μ_U ∘ o = fun _ => μ u.val := funext (fun g => hInv g u.val)
  rw [hc,mfderiv_const,h₀,(book_actual_band_moment_restriction_derivative hμ u).mfderiv] at hd
  exact hd.symm

include hμ in
/-- An actual normalized clock tangent can agree with the
genuine infinitesimal orbit only at clock velocity zero.
The comparison is in the original ambient tangent model. -/
theorem book_actual_band_native_orbit_clock_separated
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hA : ContMDiff IP IE ∞ (fun w : G×M => w.1 • w.2)) (q : N) (d : V) (y : Y)
    (h : bookActualPhysicalClockTangentLift (E:=E) (F:=F) P q y =
      DO (P.physical q : U) d) : y = 0 := by
  let u : U := P.physical q
  let T : Y →L[ℝ] E := bookActualPhysicalClockTangentLift (E:=E) (F:=F) P q
  have hl : (Dμ u).comp T = ContinuousLinearMap.id ℝ Y :=
    book_actual_physical_clock_tangent_right_split (F:=F) P hμ hF q
  have hv : (Dμ u).comp (DO u) = 0 :=
    book_actual_band_moment_kills_native_orbit (hInv:=hInv) (c:=c) (r:=r) hμ hA u
  have hy : Dμ u (T y) = y := DFunLike.congr_fun hl y
  have hzero : Dμ u (DO u d) = 0 := DFunLike.congr_fun hv d
  exact hy.symm.trans ((congrArg (Dμ u) h).trans hzero)

end ActualVertical
end Cannas.ActualBookNearbyFree
