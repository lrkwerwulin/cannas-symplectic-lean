import CannasHarness.Chapter27ActualHW21SubgroupParameterWindow
import CannasHarness.Chapter28ActualEmbeddedCompactParameterAverage
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Actual Haar averages over a compact subgroup in an ambient open parameter window

The measured subgroup is never given a manifold structure. The
integrand is smooth only on the actual needed ambient open window,
and its subgroup average has the exact integral of the original jets.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27HW21ArbitraryFixed
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockParameterRetraction
open CannasHarness.Chapter28ActualEmbeddedCompactParameterAverage

variable {K E : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "P" => (K → ℂ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local instance hw21JetAtlas : ChartedSpace D T := standardCircleProductChartedSpace K

variable (G : Subgroup (K → Circle))
local instance hw21ClosedSubgroupMeasurable : MeasurableSpace G := borel G
local instance hw21ClosedSubgroupBorel : BorelSpace G := ⟨rfl⟩

omit [Fintype K] in
/-- The genuine compact inherited topology on the closure, with no
closed-subgroup Lie theorem or chosen parameter chart. -/
theorem hw21SubgroupClosure_compactSpace : CompactSpace G.topologicalClosure :=
  isCompact_iff_compactSpace.mp G.isClosed_topologicalClosure.isCompact

variable [CompactSpace G]

def hw21ActualSubgroupHaar : Measure G :=
  haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts G)

instance hw21ActualSubgroupHaar_probability : IsProbabilityMeasure (hw21ActualSubgroupHaar G) :=
  isProbabilityMeasure_iff.mpr (haarMeasure_self
    (K₀ := (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts G)))

instance hw21ActualSubgroupHaar_left : IsMulLeftInvariant (hw21ActualSubgroupHaar G) := by
  unfold hw21ActualSubgroupHaar
  infer_instance

omit [Fintype K] in
theorem hw21ActualSubgroupHaar_translate (F : G → E) (h : G) :
    (∫ g : G, F (h*g) ∂hw21ActualSubgroupHaar G) = ∫ g : G, F g ∂hw21ActualSubgroupHaar G :=
  integral_mul_left_eq_self (μ := hw21ActualSubgroupHaar G) F h

/-- Original stock ambient family smooth only near the compact subgroup
may be averaged over its actual normalized inherited Haar measure. -/
theorem hw21SubgroupAverage_contDiffOn [CompleteSpace E] (F : E × T → E) {U : Set E} {V : Set T}
    (hU : IsOpen U) (hV : IsOpen V) (hGV : (G : Set T) ⊆ V)
    (hF : ContMDiffOn ((IE).prod IT) IE ∞ F (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun x : E => ∫ g : G, F (x,g.val) ∂hw21ActualSubgroupHaar G) U := by
  obtain ⟨W,hW,heW,A,hA,hEq⟩ := hw21ActualParameterWindowLift F hV hF
  let j : G → P := fun g => actualStockParameterEmbedding (K := K) g.val
  have hj : Continuous j := actualStockParameterEmbedding_continuous.comp continuous_subtype_val
  have hjW (g : G) : j g ∈ W := heW g (hGV g.property)
  have h := actualEmbeddedCompactParameterAverage_contDiffOn (hw21ActualSubgroupHaar G)
    j hj hU hW hjW A hA
  exact h.congr (fun x _ => integral_congr_ae (Eventually.of_forall (fun g => (hEq x g.val).symm)))

/-- Actual average of the subgroup derivatives, established from the
literal native spatial jets before averaging. -/
theorem hw21SubgroupAverage_hasFDerivAt (F : E × T → E) {U : Set E} {V : Set T}
    (hU : IsOpen U) (hV : IsOpen V) (hGV : (G : Set T) ⊆ V)
    (hF : ContMDiffOn ((IE).prod IT) IE ∞ F (U ×ˢ V)) {x : E} (hx : x ∈ U)
    (J : G → E →L[ℝ] E)
    (hJ : ∀ g : G, HasFDerivAt (fun y : E => F (y,g.val)) (J g) x) :
    HasFDerivAt (fun y : E => ∫ g : G, F (y,g.val) ∂hw21ActualSubgroupHaar G)
      (∫ g, J g ∂hw21ActualSubgroupHaar G) x := by
  obtain ⟨W,hW,heW,A,hA,hEq⟩ := hw21ActualParameterWindowLift F hV hF
  let j : G → P := fun g => actualStockParameterEmbedding (K := K) g.val
  have hj : Continuous j := actualStockParameterEmbedding_continuous.comp continuous_subtype_val
  have hjW (g : G) : j g ∈ W := heW g (hGV g.property)
  have h := hasFDerivAt_actualEmbeddedCompactParameterAverage (hw21ActualSubgroupHaar G)
    j hj A hU hW hjW hA hx
  have hJ' (g : G) : actualAmbientSpatialDerivative A (x,j g) = J g := by
    have hD := actualAmbientSpatialDerivative_hasFDerivAt A hU hW hA hx (hjW g)
    have he : (fun y : E => A (y,j g)) = fun y : E => F (y,g.val) := funext (fun y => hEq y g.val)
    rw [he] at hD
    exact hD.fderiv.symm.trans (hJ g).fderiv
  have hInt : (fun y : E => ∫ g : G, A (y,j g) ∂hw21ActualSubgroupHaar G) =
      (fun y : E => ∫ g : G, F (y,g.val) ∂hw21ActualSubgroupHaar G) :=
    funext (fun y => integral_congr_ae (Eventually.of_forall (fun g => hEq y g.val)))
  have hIntJ : (∫ g, actualAmbientSpatialDerivative A (x,j g) ∂hw21ActualSubgroupHaar G) =
      ∫ g, J g ∂hw21ActualSubgroupHaar G := integral_congr_ae (Eventually.of_forall hJ')
  rwa [hInt,hIntJ] at h

/-- The exact normalized identity jet required by a Bochner chart. -/
theorem hw21SubgroupAverage_identityJet [CompleteSpace E] (F : E × T → E) {U : Set E} {V : Set T}
    (hU : IsOpen U) (hV : IsOpen V) (hGV : (G : Set T) ⊆ V)
    (hF : ContMDiffOn ((IE).prod IT) IE ∞ F (U ×ˢ V)) {x : E} (hx : x ∈ U)
    (hJ : ∀ g : G, HasFDerivAt (fun y : E => F (y,g.val)) (ContinuousLinearMap.id ℝ E) x) :
    HasFDerivAt (fun y : E => ∫ g : G, F (y,g.val) ∂hw21ActualSubgroupHaar G)
      (ContinuousLinearMap.id ℝ E) x := by
  have h := hw21SubgroupAverage_hasFDerivAt G F hU hV hGV hF hx (fun _ => ContinuousLinearMap.id ℝ E) hJ
  rwa [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h

#print axioms hw21SubgroupClosure_compactSpace
#print axioms hw21ActualSubgroupHaar_translate
#print axioms hw21SubgroupAverage_contDiffOn
#print axioms hw21SubgroupAverage_hasFDerivAt
#print axioms hw21SubgroupAverage_identityJet
end CannasHarness.Smooth.Ch27HW21ArbitraryFixed
