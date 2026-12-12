import CannasHarness.Chapter28ActualStockParameterRetraction
import CannasHarness.Chapter28ActualEmbeddedCompactParameterAverage
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockAmbientHaarAverage
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockParameterRetraction
open CannasHarness.Chapter28ActualEmbeddedCompactParameterAverage

variable {K:Type} [Fintype K]
local notation "T" => (K→Circle)
local notation "P" => (K→ℂ)
local notation "D" => CircleProductModel K
local notation "Iᵀ" => 𝓘(ℝ,D)
local notation "W" => actualStockParameterNeighborhood (K:=K)
local instance stockAtlas : ChartedSpace D T := standardCircleProductChartedSpace K

variable {E V:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Iᴱ" => 𝓘(ℝ,E)
local notation "Iⱽ" => 𝓘(ℝ,V)

section NativeFamily
variable [MeasurableSpace (K→Circle)] [BorelSpace (K→Circle)]
  (μ:Measure (K→Circle)) [IsFiniteMeasure μ]

/-- Integrate an actual jointly native stock family through one genuine
ambient normed product. This reuses its literal parameter values and
does not choose, compare, or patch any local torus parameter charts. -/
theorem actualStockAmbientAverage_contDiffOn [CompleteSpace V]
    (F:E×T→V) {U:Set E} (hU:IsOpen U)
    (hF:ContMDiffOn (Iᴱ.prod Iᵀ) Iⱽ ∞ F (U×ˢ(univ:Set T))) :
    ContDiffOn ℝ ∞ (fun x:E↦∫g, F (x,g) ∂μ) U := by
  obtain ⟨f,hf,he⟩ := actualStockParameterAmbientLift F hF
  have h := actualEmbeddedCompactParameterAverage_contDiffOn μ (actualStockParameterEmbedding (K:=K))
    actualStockParameterEmbedding_continuous hU (actualStockParameterNeighborhood (K:=K)).isOpen actualStockParameterEmbedding_mem f hf
  exact h.congr (fun x _↦integral_congr_ae (Eventually.of_forall (fun g↦(he x g).symm)))

/-- The true averaged jet is the actual integral of any pointwise
identified spatial jets. No joint regularity of a separately offered
jet family is used: the genuine ambient extension supplies it. -/
theorem actualStockAmbientAverage_hasFDerivAt
    (F:E×T→V) {U:Set E} (hU:IsOpen U)
    (hF:ContMDiffOn (Iᴱ.prod Iᵀ) Iⱽ ∞ F (U×ˢ(univ:Set T)))
    {x:E} (hx:x∈U) (J:T→E→L[ℝ]V)
    (hJ:∀ g:T,HasFDerivAt (fun y:E↦F (y,g)) (J g) x) :
    HasFDerivAt (fun y:E↦∫g, F (y,g) ∂μ) (∫g,J g ∂μ) x := by
  obtain ⟨f,hf,he⟩ := actualStockParameterAmbientLift F hF
  have ha := hasFDerivAt_actualEmbeddedCompactParameterAverage μ (actualStockParameterEmbedding (K:=K))
    actualStockParameterEmbedding_continuous f hU (actualStockParameterNeighborhood (K:=K)).isOpen actualStockParameterEmbedding_mem hf hx
  have hJ₁ (g:T) : actualAmbientSpatialDerivative f (x,actualStockParameterEmbedding g)=J g := by
    have h := actualAmbientSpatialDerivative_hasFDerivAt f hU (actualStockParameterNeighborhood (K:=K)).isOpen hf hx (actualStockParameterEmbedding_mem g)
    have hE : (fun y:E↦f (y,actualStockParameterEmbedding g))=(fun y:E↦F (y,g)) :=
      funext (fun y↦he y g)
    rw [hE] at h
    exact h.fderiv.symm.trans (hJ g).fderiv
  have hIntF : (fun y:E↦∫g, f (y,actualStockParameterEmbedding g) ∂μ)=
      (fun y:E↦∫g, F (y,g) ∂μ) :=
    funext (fun y↦integral_congr_ae (Eventually.of_forall (he y)))
  have hIntJ : (∫g, actualAmbientSpatialDerivative f (x,actualStockParameterEmbedding g) ∂μ)=
      ∫g,J g ∂μ := integral_congr_ae (Eventually.of_forall hJ₁)
  rwa [hIntF,hIntJ] at ha

end NativeFamily

section StockHaar
local instance nativeStockMeasurable : MeasurableSpace (K→Circle) := borel (K→Circle)
local instance nativeStockBorel : BorelSpace (K→Circle) := ⟨rfl⟩

/-- Normalized *actual* Haar probability of the unchanged product. -/
def actualStockAmbientProbabilityHaar (K:Type) [Fintype K] : Measure (K→Circle) :=
  haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts (K→Circle))

instance actualStockAmbientProbabilityHaar_probability :
    IsProbabilityMeasure (actualStockAmbientProbabilityHaar K) :=
  isProbabilityMeasure_iff.mpr (haarMeasure_self
    (K₀:=(⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts (K→Circle))))

instance actualStockAmbientProbabilityHaar_leftInvariant :
    IsMulLeftInvariant (actualStockAmbientProbabilityHaar K) := by
  unfold actualStockAmbientProbabilityHaar
  infer_instance

/-- No general sample or replacement measure is used for the torus:
left translation preserves the actual normalized Haar average. -/
theorem actualStockAmbientHaar_integral_mul_left (A:T→V) (h:T) :
    (∫g, A (h*g) ∂actualStockAmbientProbabilityHaar K)=
      ∫g, A g ∂actualStockAmbientProbabilityHaar K :=
  integral_mul_left_eq_self (μ:=actualStockAmbientProbabilityHaar K) A h

end StockHaar

#print axioms actualStockAmbientAverage_contDiffOn
#print axioms actualStockAmbientAverage_hasFDerivAt
#print axioms actualStockAmbientHaar_integral_mul_left
end CannasHarness.Chapter28ActualStockAmbientHaarAverage
