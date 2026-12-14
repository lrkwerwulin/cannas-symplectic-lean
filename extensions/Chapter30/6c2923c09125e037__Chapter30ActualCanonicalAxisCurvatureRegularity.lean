import CannasHarness.Chapter30ActualCanonicalSignedAxisCurvature
import CannasHarness.Chapter30ActualCanonicalReferenceSymplectic

/-! The actual descended coefficients are genuine smooth closed
two-forms on the existing reference quotient. This uses individual
level regularity only; neither a band smooth family nor closedness
of a supplied target field is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1850000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace ContinuousAlternatingMap
open scoped ContDiff Manifold BigOperators

section LinearChartCalculus
variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace H X]

/-- The scaled difference of genuine smooth closed native fields
has the same actual chart derivative linearity. This uses the
literal Fréchet signed exterior on the open chart target. -/
theorem book_actual_native_two_scaled_difference_smooth_closed
    (s : ℝ) (A B : BookNativeTwoForm H X)
    (hA : BookNativeTwoSmoothInCharts A) (hB : BookNativeTwoSmoothInCharts B)
    (hAd : BookNativeTwoClosedInCharts A) (hBd : BookNativeTwoClosedInCharts B) :
    BookNativeTwoSmoothInCharts (s • (A-B)) ∧ BookNativeTwoClosedInCharts (s • (A-B)) := by
  have hChart (b : X) :
      bookActualNativeTwoInChart (s • (A-B)) b =
        fun y => s • (bookActualNativeTwoInChart A b y - bookActualNativeTwoInChart B b y) :=
    book_native_two_pullback_scaled_difference (E:=H) (F:=H)
      ((chartAt H b).symm : H → X) s A B
  constructor
  · intro b
    rw [hChart b]
    exact ((hA b).sub (hB b)).const_smul s
  · intro b y hy
    let a := bookActualNativeTwoInChart A b
    let d := bookActualNativeTwoInChart B b
    have hU := (chartAt H b).open_target.mem_nhds hy
    have hDa : DifferentiableAt ℝ a y := ((hA b).contDiffAt hU).differentiableAt (by simp)
    have hDb : DifferentiableAt ℝ d y := ((hB b).contDiffAt hU).differentiableAt (by simp)
    have hJ : fderiv ℝ (fun x => s • (a x-d x)) y =
        s • (fderiv ℝ a y - fderiv ℝ d y) :=
      ((hDa.hasFDerivAt.sub hDb.hasFDerivAt).const_smul s).fderiv
    have ha : alternatizeUncurryFinCLM (n:=2) ℝ H ℝ (fderiv ℝ a y) = 0 := hAd b y hy
    have hd : alternatizeUncurryFinCLM (n:=2) ℝ H ℝ (fderiv ℝ d y) = 0 := hBd b y hy
    rw [bookActualRealTwoExterior,hChart b,hJ,← alternatizeUncurryFinCLM_apply,
      map_smul,map_sub,ha,hd,sub_self,smul_zero]

end LinearChartCalculus

section Canonical
variable {ι G E F H M V : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction G M]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IH" => 𝓘(ℝ,H)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualAxisRegularityBandProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- Every actual individual target field is smooth and closed when
read on the same original reference atlas via the verified physical
quotient diffeomorphism. This is not a joint-in-time smoothness claim. -/
theorem book_actual_canonical_transported_two_smooth_closed
    (t : ↥(bookActualClockOpens Y r))
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (hΩs : BookNativeTwoSmoothInCharts Ω) (hΩd : BookNativeTwoClosedInCharts Ω)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P)) :
    let T := bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀
    BookNativeTwoSmoothInCharts T ∧ BookNativeTwoClosedInCharts T := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let Qt := BookPhysicalMomentQuotient μ hInv (c+t.val)
  letI : IsManifold IH ∞ Qt := book_actual_transported_fixed_orbit_manifold (H:=H) t P
  let d := bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P
  let Γ := bookActualTransportedReducedTwoTensor t P Ω A₀
  have hS : BookNativeTwoSmoothInCharts Γ :=
    book_actual_transported_reduced_two_smooth t P m Ω hΩs A₀ D.freeReference
      D.smoothMoment hF D.smoothInverseFirst D.smoothAction D.invariant
      (fun y => D.nondegenerate y.val (bookActualBandLayerIncl t y).property)
      (fun y => D.hamiltonian y.val (bookActualBandLayerIncl t y).property)
  have hD : BookNativeTwoClosedInCharts Γ :=
    book_actual_transported_reduced_two_closed t P m Ω hΩs hΩd A₀ D.freeReference
      D.smoothMoment hF D.smoothInverseFirst D.smoothAction D.invariant
      (fun y => D.nondegenerate y.val (bookActualBandLayerIncl t y).property)
      (fun y => D.hamiltonian y.val (bookActualBandLayerIncl t y).property)
  exact book_actual_native_two_pullback_smooth_closed (d : Q₀ → Qt) d.contMDiff Γ hS hD

variable [DecidableEq ι]

/-- The same coefficient that the actual signed curvature identity
descends is a genuine smooth closed field on the original quotient. -/
theorem book_actual_canonical_axis_curvature_smooth_closed
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (hΩs : BookNativeTwoSmoothInCharts Ω) (hΩd : BookNativeTwoClosedInCharts Ω)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : ι → L₀ → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (a : ℝ) (ha : |a| < r) (j : ι) :
    let γ := bookActualCanonicalAxisCurvature P Ω A₀ a ha j
    BookNativeTwoSmoothInCharts γ ∧ BookNativeTwoClosedInCharts γ := by
  let z := bookActualPhysicalZeroClock P
  let t := bookActualMarkedAxisClock a ha j
  have hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P) := K.smoothPhysical
  obtain ⟨h₀,h₁⟩ := book_actual_canonical_transported_two_smooth_closed P z m Ω hΩs hΩd A₀ D hF
  obtain ⟨h₂,h₃⟩ := book_actual_canonical_transported_two_smooth_closed P t m Ω hΩs hΩd A₀ D hF
  exact book_actual_native_two_scaled_difference_smooth_closed a⁻¹ _ _ h₀ h₂ h₁ h₃

end Canonical
end Cannas.ActualBookNearbyFree
