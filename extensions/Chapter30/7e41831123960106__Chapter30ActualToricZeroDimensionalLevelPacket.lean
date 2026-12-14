import CannasHarness.Chapter30ActualZeroDimensionalNativeBeta
import CannasHarness.Chapter30ActualRegularBandQuotientVolume

/-! An original rank-n toric orbit window in 2n ambient
dimensions has zero-dimensional reduced level model. The
literal packet on the same original quotient is a Dirac atom
with the actual deck denominator, retaining all isotropy. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Topology Manifold MeasureTheory Module
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ToricZeroBeta
open Ch30ActualPhaseCoarea Ch30ActualPhaseHaar Ch30ActualSliceLevelAtlas
open Ch30ActualCrossWindow Ch30ActualBetaBorelGluing Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualIsotropyBetaRefinement Ch30ActualCoarseBetaAgreement Ch30ActualEffectiveLinearModel
open CannasHarness.Chapter29StandardCircleProductManifold

section Window
variable {I : Type} {M B X : Type*} [Fintype I]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local instance stockAtlasForToricZeroWindow : ChartedSpace D G := standardCircleProductChartedSpace I

/-- The dimension comes from the actual ambient local
diffeomorphism derivative of the original orbit product.
Neither a zero-dimensional level nor a tube is added as data. -/
theorem actual_toric_window_reduced_model_finrank_zero
    {ψ : SmoothAction D G ES M} (W : ActualNativeMomentWindow ψ B X)
    (x : X) (hn : Fintype.card I=n) :
    finrank ℝ (ActualStandardLevelCoordinates B TD)=0 := by
  classical
  let J := (W.ambient_localDiff ((1:G),x)).mfderivToContinuousLinearEquiv (by simp)
  have hJ : finrank ℝ (D×B)=finrank ℝ ES := J.toLinearEquiv.finrank_eq
  have hd : finrank ℝ D=Fintype.card I := Module.finrank_eq_card_basis (actualStockMarkedPhaseBasis (I:=I))
  have hd' : finrank ℝ TD=Fintype.card I :=
    Module.finrank_eq_card_basis (actualCoareaContinuousDualBasis (actualStockMarkedPhaseBasis (I:=I)))
  change finrank ℝ (D×B)=finrank ℝ (EuclideanSpace ℝ (Fin (2*n))) at hJ
  rw [Module.finrank_prod,hd,finrank_euclideanSpace_fin] at hJ
  have hb : finrank ℝ B=Fintype.card I := by omega
  change finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ B-finrank ℝ TD)))=0
  rw [finrank_euclideanSpace_fin,hb,hd',Nat.sub_self]
end Window

section Packet
attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

variable {I M : Type} [Fintype I] {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "ID" => 𝓘(ℝ,D)
local instance stockAtlasForToricZeroPacket : ChartedSpace D G := standardCircleProductChartedSpace I

variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  {μ : M→(CircleProductModel I→L[ℝ]ℝ)} {hμ : IsMomentMap ψ w μ}
  {hmul : ContMDiff ((𝓘(ℝ,CircleProductModel I)).prod 𝓘(ℝ,CircleProductModel I))
    𝓘(ℝ,CircleProductModel I) ∞ (fun t : (I→Circle)×(I→Circle)=>t.1*t.2)}
  {c : CircleProductModel I→L[ℝ]ℝ}
  (P : ActualOriginalCoarseBetaWindow ψ w μ hμ hmul c)

theorem actual_toric_parent_beta_packet_halfdim_zero (hn : Fintype.card I=n) :
    P.halfdim=0 := by
  have hd := actual_toric_window_reduced_model_finrank_zero P.window P.center.val hn
  have h := P.frame.toLinearEquiv.finrank_eq
  change finrank ℝ (EuclideanSpace ℝ (Fin (2*P.halfdim)))=
    finrank ℝ (ActualStandardLevelCoordinates P.model TD) at h
  rw [finrank_euclideanSpace_fin,hd] at h
  omega

theorem actual_toric_parent_beta_packet_carrier_singleton (hn : Fintype.card I=n) :
    (P.carrier:Set (P.window.Level μ c))={P.center} := by
  letI := P.window.levelChart μ c hμ hmul
  letI : Subsingleton (ActualStandardLevelCoordinates P.model TD) :=
    Module.finrank_zero_iff.mp (actual_toric_window_reduced_model_finrank_zero P.window P.center.val hn)
  exact actual_subsingleton_native_chart_open_eq_singleton P.center P.carrier P.center_mem P.chart_in

theorem actual_toric_parent_beta_packet_image_singleton (hn : Fintype.card I=n) :
    (P.openImage:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c))=
      {P.window.originalOrbitAnchor μ hμ c P.center} := by
  change P.window.originalOrbitAnchor μ hμ c '' (P.carrier:Set (P.window.Level μ c))=_
  rw [actual_toric_parent_beta_packet_carrier_singleton P hn,Set.image_singleton]

/-- This is the existing canonical packet on the literal
quotient, with no freeness or effectiveness silently inserted. -/
theorem actual_toric_parent_beta_packet_dirac (hn : Fintype.card I=n) (hω : ψ.IsSymplectic w) :
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    letI := borel Q
    P.betaMeasure hω = (Nat.card P.H:ℝ≥0∞)⁻¹ • Measure.dirac (P.window.originalOrbitAnchor μ hμ c P.center) := by
  let L := P.window.Level μ c
  let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI := P.window.levelChart μ c hμ hmul
  letI := P.window.levelIsManifold μ c hμ hmul
  let β := actualOriginalWindowBeta hω μ hμ hmul P.window c
  let f := P.window.originalOrbitAnchor μ hμ c
  change actualFiniteChartPushforward P.H f
    (actualBetaNativeWindowMeasure β P.frame P.center P.carrier)=_
  rw [actual_zero_native_beta_window_dirac (actual_toric_parent_beta_packet_halfdim_zero P hn)
    β P.frame P.center P.carrier P.center_mem,actualFiniteChartPushforward,
    Measure.map_dirac' (P.window.originalOrbitAnchor_continuous_open μ hμ c).1.measurable]
end Packet

#print axioms actual_toric_window_reduced_model_finrank_zero
#print axioms actual_toric_parent_beta_packet_halfdim_zero
#print axioms actual_toric_parent_beta_packet_carrier_singleton
#print axioms actual_toric_parent_beta_packet_image_singleton
#print axioms actual_toric_parent_beta_packet_dirac
end CannasHarness.Smooth.Ch30ToricZeroBeta
