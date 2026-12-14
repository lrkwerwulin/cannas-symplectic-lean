import CannasHarness.Chapter30ActualCoisotropicHaarBundleIntegrand
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Integrate the previously constructed real whole-group
conjugation in the actual output fibre over the original marked
point. Verify integrability and the exact change to any genuine
target trivialization. The original fibrewise-linear family is
given, and no smoothness of its average is postulated. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

noncomputable section
open Set Function Bundle Topology MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

section Haar
variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The standard normalized Haar measure, here on the whole original group. -/
def actualMarkedUnitHaar (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts G)

theorem actual_markedUnitHaar_univ : actualMarkedUnitHaar G (univ : Set G) = 1 :=
  Measure.haarMeasure_self

/-- The actual compact probability Haar is right invariant even
for a noncommutative original group, as its right translate is
left invariant and has the same mass. -/
theorem actual_markedUnitHaar_right : Measure.IsMulRightInvariant (actualMarkedUnitHaar G) := by
  let ν := actualMarkedUnitHaar G
  letI : IsProbabilityMeasure ν := ⟨actual_markedUnitHaar_univ⟩
  letI : Measure.IsHaarMeasure ν := by
    dsimp only [ν,actualMarkedUnitHaar]
    infer_instance
  letI : MeasurableMul G :=
    ⟨fun g ↦ (continuous_const_mul g).measurable,fun g ↦ (continuous_mul_const g).measurable⟩
  constructor
  intro g
  let m : Measure G := Measure.map (·*g) ν
  have hp : m univ = 1 := by
    change Measure.map (·*g) ν univ = 1
    rw [Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ,preimage_univ]
    exact measure_univ
  letI : IsProbabilityMeasure m := ⟨hp⟩
  letI : Measure.IsMulLeftInvariant m := by
    dsimp only [m]
    infer_instance
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace m ν
  have hmass := congrArg (fun x : Measure G ↦ x univ) h
  have hscalar : (Measure.haarScalarFactor m ν : ℝ≥0∞) = 1 := by
    simpa only [hp,Measure.smul_apply,measure_univ,ENNReal.smul_def,smul_eq_mul,mul_one] using hmass.symm
  have h1 : Measure.haarScalarFactor m ν = 1 := ENNReal.coe_eq_one.mp hscalar
  exact h.trans (by rw [h1,one_smul])

end Haar

variable {D G W Z E M F N : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "IG" => 𝓘(ℝ,D)
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

section Average

def actualMarkedHaarIntegrandValue
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (z : Z) (v : E) (g : G) : F :=
  (actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L (g,⟨z,v⟩)).2

variable [MeasurableSpace G]

/-- The literal integral of the previously constructed integrand,
still regarded as a vector in the actual output fibre over z. -/
def actualMarkedHaarAverageValue
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (ν : Measure G) (z : Z) (v : E) : F :=
  ∫ g : G, actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v g ∂ν

def actualMarkedHaarAverageTotal
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (ν : Measure G) (t : ActualMarkedTangentBundle i₀) : ActualMarkedTangentBundle i₁ :=
  ⟨t.proj,(show F from actualMarkedHaarAverageValue a b₀ b₁ i₀ i₁ L ν t.proj (show E from t.2))⟩

end Average

section FibreCharts
variable [IsManifold 𝓘(ℝ,F) ∞ N]

/-- The conversion uses one true fibrewise linear trivialization
at the fixed base z, not a fixed coordinate chart for all z. -/
theorem actual_markedHaarIntegrand_trivialization_eval
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i₁→Z))
    [MemTrivializationAtlas e] (z : Z) (hz : z ∈ e.baseSet) (v : E) (g : G) :
    (e (actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L (g,⟨z,v⟩))).2 =
      (show F≃L[ℝ]F from e.continuousLinearEquivAt ℝ z hz)
        (actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v g) := by
  let p := actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L (g,⟨z,v⟩)
  have hp : p.proj = z := actual_markedHaarBundleIntegrand_proj a b₀ b₁ i₀ i₁ L (g,⟨z,v⟩)
  have heq : p = (⟨z,p.2⟩ : ActualMarkedTangentBundle i₁) :=
    congrArg (fun w : Z ↦ (⟨w,p.2⟩ : ActualMarkedTangentBundle i₁)) hp
  exact congrArg (fun t : ActualMarkedTangentBundle i₁ ↦ (e t).2) heq

end FibreCharts

section Analytic
variable [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
variable (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮𝓘(ℝ,W),Z;𝓘(ℝ,E),M⟯) (i₁ : C^∞⟮𝓘(ℝ,W),Z;𝓘(ℝ,F),N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hL : ContMDiff (𝓘(ℝ,W).prod 𝓘(ℝ,E)) (𝓘(ℝ,W).prod 𝓘(ℝ,F)) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))

include he₀ he₁ hL in
theorem actual_markedHaarIntegrandValue_continuous (z : Z) (v : E) :
    Continuous (actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v) := by
  let e := trivializationAt F ((i₁ : Z→N) *ᵖ (TangentSpace IN)) z
  letI : MemTrivializationAtlas e :=
    ⟨FiberBundle.trivialization_mem_atlas F ((i₁ : Z→N) *ᵖ (TangentSpace IN)) z⟩
  have hz : z ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F ((i₁ : Z→N) *ᵖ (TangentSpace IN)) z
  let B : F≃L[ℝ]F := e.continuousLinearEquivAt ℝ z hz
  let t : ActualMarkedTangentBundle i₀ := ⟨z,v⟩
  let K : G→ActualMarkedTangentBundle i₁ :=
    fun g ↦ actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L (g,t)
  have hFull := actual_markedHaarBundleIntegrand_contMDiff a b₀ b₁ i₀ i₁ L he₀ he₁ hL
  have hS : ContMDiff IG ((IZ).prod IN) ∞ K :=
    hFull.comp (contMDiff_id.prodMk contMDiff_const)
  have he (g : G) : K g ∈ e.source := by
    apply e.mem_source.mpr
    exact (actual_markedHaarBundleIntegrand_proj a b₀ b₁ i₀ i₁ L (g,t)).symm ▸ hz
  have hC := ((e.contMDiff_iff he).1 hS).2.continuous
  have hEq : (fun g : G ↦ B.symm (e (K g)).2) = actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v := by
    funext g
    rw [show (e (K g)).2 = B (actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v g)
      from actual_markedHaarIntegrand_trivialization_eval a b₀ b₁ i₀ i₁ L e z hz v g,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [← hEq]
  exact B.symm.continuous.comp hC

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
include he₀ he₁ hL in
theorem actual_markedHaarIntegrandValue_integrable (ν : Measure G) [IsFiniteMeasure ν] (z : Z) (v : E) :
    Integrable (actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v) ν :=
  Continuous.integrable_of_hasCompactSupport
    (actual_markedHaarIntegrandValue_continuous a b₀ b₁ i₀ i₁ L he₀ he₁ hL z v) (HasCompactSupport.of_compactSpace _)

variable [CompleteSpace F]
include he₀ he₁ hL in
theorem actual_markedHaarAverage_in_targetChart
    (ν : Measure G) [IsFiniteMeasure ν] (t : ActualMarkedTangentBundle i₀)
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i₁→Z))
    [MemTrivializationAtlas e] (ht : t.proj ∈ e.baseSet) :
    (e (actualMarkedHaarAverageTotal a b₀ b₁ i₀ i₁ L ν t)).2 =
      ∫ g : G, (e (actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L (g,t))).2 ∂ν := by
  rcases t with ⟨z,v⟩
  let B : F≃L[ℝ]F := e.continuousLinearEquivAt ℝ z ht
  have hInt := actual_markedHaarIntegrandValue_integrable a b₀ b₁ i₀ i₁ L he₀ he₁ hL ν z v
  change B (∫ g : G, actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v g ∂ν) = _
  calc
    B (∫ g : G, actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v g ∂ν) =
        ∫ g : G, B (actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v g) ∂ν :=
      (B.toContinuousLinearMap.integral_comp_comm hInt).symm
    _ = _ := integral_congr_ae <| Eventually.of_forall fun g ↦
      (actual_markedHaarIntegrand_trivialization_eval a b₀ b₁ i₀ i₁ L e z ht v g).symm

end Analytic

#print axioms actual_markedUnitHaar_right
#print axioms actual_markedHaarIntegrandValue_integrable
#print axioms actual_markedHaarAverage_in_targetChart
end CannasHarness.Smooth.Ch30ActualMarkedBundles
