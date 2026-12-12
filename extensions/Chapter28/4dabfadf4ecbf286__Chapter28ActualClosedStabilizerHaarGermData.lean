import CannasHarness.Chapter28ActualClosedStabilizerParameterWindow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualClosedStabilizerHaarGermData
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockParameterRetraction
open CannasHarness.Chapter28ActualSourceActionCoordinateWindow
open CannasHarness.Chapter28ActualEmbeddedCompactParameterAverage
open CannasHarness.Chapter28ActualClosedStabilizerParameterWindow

variable {N E M:Type} [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
local notation "G" => (N→Circle)
local notation "P" => (N→ℂ)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

local instance actualRestrCompact (ψ:SmoothAction Dɢ G E M) (p:M) :
    CompactSpace ↥(ψ.stabilizer p) :=
  isCompact_iff_compactSpace.mp (actualStockStabilizer_closed ψ p).isCompact
local instance actualRestrMeasure (ψ:SmoothAction Dɢ G E M) (p:M) :
    MeasurableSpace ↥(ψ.stabilizer p) := borel ↥(ψ.stabilizer p)
local instance actualRestrBorel (ψ:SmoothAction Dɢ G E M) (p:M) :
    BorelSpace ↥(ψ.stabilizer p) := ⟨rfl⟩

/-- Normalization on the actual closed subgroup, without presuming
that the compact subgroup is connected or is a stock torus. -/
def actualClosedStockStabilizerProbability (ψ:SmoothAction Dɢ G E M) (p:M) :
    Measure ↥(ψ.stabilizer p) :=
  haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts ↥(ψ.stabilizer p))

instance actualClosedStockStabilizerProbability_prob (ψ:SmoothAction Dɢ G E M) (p:M) :
    IsProbabilityMeasure (actualClosedStockStabilizerProbability ψ p) :=
  isProbabilityMeasure_iff.mpr (haarMeasure_self
    (K₀:=(⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts ↥(ψ.stabilizer p))))

instance actualClosedStockStabilizerProbability_left (ψ:SmoothAction Dɢ G E M) (p:M) :
    IsMulLeftInvariant (actualClosedStockStabilizerProbability ψ p) := by
  unfold actualClosedStockStabilizerProbability
  infer_instance

omit [T2Space M] in
def actualClosedStockWeightedCoordinate (ψ:SmoothAction Dɢ G E M) (p:M)
    (x:E) (h:ψ.stabilizer p) : E :=
  actualClosedStockStabilizerOperator ψ p h (actualSourceCenteredAction ψ p (x,(h⁻¹).val))

def actualClosedStockAveragedCoordinate (ψ:SmoothAction Dɢ G E M) (p:M) (x:E) : E :=
  ∫h,actualClosedStockWeightedCoordinate ψ p x h ∂actualClosedStockStabilizerProbability ψ p

variable [IsManifold 𝓘(ℝ,E) ∞ M] [CompleteSpace E]

/-- The actual closed subgroup Haar average of the original
centered coordinates is jointly assembled from ambient parameter
charts of the original action only. Its true derivative at zero
is identity; separate pointwise differentiability is not substituted
for differentiability of the literal integral. -/
theorem exists_actualClosedStockAveragedCoordinate_regular (ψ:SmoothAction Dɢ G E M) (p:M) :
    ∃U:Set E,IsOpen U ∧ (0:E)∈U ∧
      ContDiffOn ℝ ∞ (actualClosedStockAveragedCoordinate ψ p) U ∧
      HasFDerivAt (actualClosedStockAveragedCoordinate ψ p) (ContinuousLinearMap.id ℝ E) (0:E) ∧
      ∀x∈U,Integrable (actualClosedStockWeightedCoordinate ψ p x)
        (actualClosedStockStabilizerProbability ψ p) := by
  obtain ⟨U,V,F,hU,h0,hV,hMem,hF,hEq,hJ⟩ :=
    exists_actualClosedStockStabilizerParameterWindow ψ p
  let R := actualClosedStockStabilizerOperator ψ p
  let μ := actualClosedStockStabilizerProbability ψ p
  let j (h:ψ.stabilizer p) : P×P :=
    (actualStockParameterEmbedding h.val,actualStockParameterEmbedding (h⁻¹).val)
  let Z := V×ˢV
  let K (q:E×(P×P)) : E :=
    actualAmbientSpatialDerivative F (0,q.2.1) (F (q.1,q.2.2))
  have hZ : IsOpen Z := hV.prod hV
  have hj : Continuous j :=
    (actualStockParameterEmbedding_continuous.comp continuous_subtype_val).prodMk
      (actualStockParameterEmbedding_continuous.comp (continuous_subtype_val.comp continuous_inv))
  have hjV (h:ψ.stabilizer p) : j h∈Z := ⟨hMem h,hMem h⁻¹⟩
  have hL : ContDiffOn ℝ ∞ (fun q:E×(P×P)↦actualAmbientSpatialDerivative F (0,q.2.1)) (U×ˢZ) := by
    have a : ContDiff ℝ ∞ (fun q:E×(P×P)↦((0:E),q.2.1)) :=
      contDiff_const.prodMk (contDiff_fst.comp contDiff_snd)
    exact (actualAmbientSpatialDerivative_contDiffOn F hU hV hF).comp
      a.contDiffOn (fun _ hq↦⟨h0,hq.2.1⟩)
  have hA : ContDiffOn ℝ ∞ (fun q:E×(P×P)↦F (q.1,q.2.2)) (U×ˢZ) := by
    have a : ContDiff ℝ ∞ (fun q:E×(P×P)↦(q.1,q.2.2)) :=
      contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    exact hF.comp a.contDiffOn (fun _ hq↦⟨hq.1,hq.2.2⟩)
  have hK : ContDiffOn ℝ ∞ K (U×ˢZ) := hL.clm_apply hA
  have hVal (x:E) (h:ψ.stabilizer p) : K (x,j h)=actualClosedStockWeightedCoordinate ψ p x h :=
    congrArg₂ (fun (A:E→L[ℝ]E) (z:E)↦A z) (hJ h) (hEq x h⁻¹)
  have he : (fun x:E↦∫h,K (x,j h) ∂μ)=actualClosedStockAveragedCoordinate ψ p := by
    funext x
    exact integral_congr_ae (Eventually.of_forall (hVal x))
  have hD (h:ψ.stabilizer p) : HasFDerivAt (fun x:E↦K (x,j h)) (ContinuousLinearMap.id ℝ E) (0:E) := by
    have hp := (R h).hasFDerivAt.comp (0:E) (actualStockCenteredAction_jet_of_actualFixedElement ψ p h⁻¹)
    have hId : (R h).comp (R h⁻¹)=ContinuousLinearMap.id ℝ E := by
      change R h*R h⁻¹=1
      rw [←map_mul,mul_inv_cancel,map_one]
    change HasFDerivAt (actualClosedStockWeightedCoordinate ψ p · h) ((R h).comp (R h⁻¹)) 0 at hp
    rwa [hId,←funext (fun x↦hVal x h)] at hp
  have hD' (h:ψ.stabilizer p) : actualAmbientSpatialDerivative K (0,j h)=ContinuousLinearMap.id ℝ E :=
    (actualAmbientSpatialDerivative_hasFDerivAt K hU hZ hK h0 (hjV h)).fderiv.symm.trans (hD h).fderiv
  have hInt : (∫h,actualAmbientSpatialDerivative K (0,j h) ∂μ)=ContinuousLinearMap.id ℝ E := by
    simp_rw [hD',integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have hS := actualEmbeddedCompactParameterAverage_contDiffOn μ j hj hU hZ hjV K hK
  have hh := hasFDerivAt_actualEmbeddedCompactParameterAverage μ j hj K hU hZ hjV hK h0
  rw [he] at hS
  rw [he,hInt] at hh
  refine ⟨U,hU,h0,hS,hh,?_⟩
  intro x hx
  have hc : ContinuousOn (fun h:ψ.stabilizer p↦K (x,j h)) univ :=
    hK.continuousOn.comp (continuous_const.prodMk hj).continuousOn (fun h _↦⟨hx,hjV h⟩)
  have hi := (continuousOn_univ.mp hc).integrable_of_hasCompactSupport
    (μ:=μ) (HasCompactSupport.of_compactSpace _)
  rwa [funext (hVal x)] at hi

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual subgroup fixes the averaged coordinate in precisely
the way its true native derivative dictates. It suffices that the
input and its given translate lie in the original preferred chart;
the formula makes no false equivariance claim about the ordinary
coordinate before averaging. -/
theorem actualClosedStockAveragedCoordinate_equivariant (ψ:SmoothAction Dɢ G E M) (p:M)
    (h:ψ.stabilizer p) (x:M) (hx:x∈(chartAt E p).source)
    (hy:ψ.action h.val x∈(chartAt E p).source)
    (hInt:Integrable (actualClosedStockWeightedCoordinate ψ p (actualSourceCenteredChart p x))
      (actualClosedStockStabilizerProbability ψ p)) :
    actualClosedStockAveragedCoordinate ψ p (actualSourceCenteredChart p (ψ.action h.val x))=
      actualClosedStockStabilizerOperator ψ p h
        (actualClosedStockAveragedCoordinate ψ p (actualSourceCenteredChart p x)) := by
  let R := actualClosedStockStabilizerOperator ψ p
  let μ := actualClosedStockStabilizerProbability ψ p
  let A := actualClosedStockWeightedCoordinate ψ p
  let c := actualSourceCenteredChart (E:=E) p
  have hh (k:ψ.stabilizer p) : A (c (ψ.action h.val x)) (h*k)= R h (A (c x) k) := by
    unfold A actualClosedStockWeightedCoordinate actualSourceCenteredAction
    dsimp only
    rw [actualSourceCenteredInverse_chart p hy,actualSourceCenteredInverse_chart p hx]
    change R (h*k) (c (ψ.action ((h*k)⁻¹).val (ψ.action h.val x))) =
      R h (R k (c (ψ.action (k⁻¹).val x)))
    have he : ((h*k)⁻¹).val*h.val=(k⁻¹).val := by
      change (h.val*k.val)⁻¹*h.val=k.val⁻¹
      rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    rw [←ψ.mul,he,map_mul R]
    rfl
  change (∫k,A (c (ψ.action h.val x)) k ∂μ)=R h (∫k,A (c x) k ∂μ)
  rw [←integral_mul_left_eq_self (μ:=μ) (A (c (ψ.action h.val x))) h]
  simp_rw [hh]
  exact (R h).integral_comp_comm hInt

#print axioms exists_actualClosedStockAveragedCoordinate_regular
#print axioms actualClosedStockAveragedCoordinate_equivariant
end CannasHarness.Chapter28ActualClosedStabilizerHaarGermData
