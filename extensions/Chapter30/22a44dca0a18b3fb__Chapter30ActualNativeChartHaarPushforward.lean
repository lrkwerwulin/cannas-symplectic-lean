import CannasHarness.Chapter30ActualPrincipalOrbitMeasureSheets
import CannasHarness.Chapter30ActualNativeEffectivePrincipalChart
import Mathlib.GroupTheory.OrderOfElement

/-! For the true native Bochner chart the source measure is
the restriction of one real additive Haar measure to the actual
open vector target. Its actual finite linear group preserves
this measure by the determinant. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
open Ch30ActualLevelIsotropyLinearization Ch30ActualOneLinearOrbitChart

section Linear
variable {K E : Type*} [Group K] [Finite K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem actual_finite_linear_abs_det
    (ρ : K→*(E≃L[ℝ]E)) (a : K) :
    |LinearMap.det ((ρ a : E→L[ℝ]E) : E→ₗ[ℝ]E)|=1 := by
  let δ : K→*ℝ :=
    { toFun := fun k=>LinearMap.det ((ρ k : E→L[ℝ]E) : E→ₗ[ℝ]E)
      map_one' := by
        rw [map_one]
        exact LinearMap.det.map_one
      map_mul' := fun x y=>by
        rw [map_mul]
        exact LinearMap.det_comp _ _ }
  have hp : δ a ^ Nat.card K=1 := by rw [←map_pow,pow_card_eq_one',map_one]
  change |δ a|=1
  exact (abs_pow_eq_one (δ a) (Nat.ne_of_gt (Nat.card_pos (α:=K)))).mp (by rw [hp,abs_one])
end Linear

variable {H E L : Type*} [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
  {x : L} (hs : ∀ a : MulAction.stabilizer H x,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : L=>a.val•y))
  (C : ActualSeparatedIsotropyLinearization H E x)
local notation "K" => MulAction.stabilizer H x
local notation "R" => actualNativeStabilizerLinearRep x hs
local notation "Keff" => ActualEffectiveLinearGroup R
local notation "T" => actualIsotropyLinearTarget C
local notation "A" => actualNativeEffectiveTargetRegular hs C

theorem actual_native_effective_target_continuous_const_smul :
    letI := actualNativeEffectiveTargetAction hs C
    ContinuousConstSMul Keff T := by
  letI := actualNativeEffectiveTargetAction hs C
  refine ⟨fun a=>?_⟩
  exact ((actualEffectiveLinearRep R a).continuous.comp continuous_subtype_val).subtype_mk _

theorem actual_native_effective_regular_smul (a : Keff) (v : T) :
    letI := actualNativeEffectiveTargetAction hs C
    a•v∈A ↔ v∈A := by
  letI := actualNativeEffectiveTargetAction hs C
  exact actual_linear_rep_regular_invariant (actualEffectiveLinearRep R) a v.val

theorem actual_native_effective_regular_free (v : T) (hv : v∈A) (a : Keff)
    (ha : letI := actualNativeEffectiveTargetAction hs C; a•v=v) : a=1 := by
  letI := actualNativeEffectiveTargetAction hs C
  exact hv a (congrArg Subtype.val ha)

variable [MeasurableSpace E] [BorelSpace E]

/-- The literal additive Haar measure on a genuine open subtype,
not a separately chosen quotient measure. -/
def actualLinearChartHaar (ν : Measure E) (V : Opens E) : Measure V :=
  Measure.comap (Subtype.val : V→E) ν

omit [NormedSpace ℝ E] in
theorem actual_linear_chart_haar_apply (ν : Measure E) (V : Opens E) (B : Set V) :
    actualLinearChartHaar ν V B=ν ((Subtype.val : V→E) '' B) :=
  (MeasurableEmbedding.subtype_coe V.isOpen.measurableSet).comap_apply _ _

variable [Finite H] [FiniteDimensional ℝ E] (ν : Measure E) [Measure.IsAddHaarMeasure ν]

theorem actual_native_chart_haar_action_image (a : Keff) (B : Set T) :
    letI := actualNativeEffectiveTargetAction hs C
    actualLinearChartHaar ν T ((fun v : T=>a•v) '' B)=actualLinearChartHaar ν T B := by
  letI := actualNativeEffectiveTargetAction hs C
  letI : Finite Keff := actual_effective_linear_group_finite R
  rw [actual_linear_chart_haar_apply,actual_linear_chart_haar_apply,←image_comp]
  let f : E→L[ℝ]E := (actualEffectiveLinearRep R a).toContinuousLinearMap
  change ν ((f∘(Subtype.val : T→E)) '' B)=_
  rw [image_comp,Measure.addHaar_image_continuousLinearMap]
  have hD : |LinearMap.det (f : E→ₗ[ℝ]E)|=1 :=
    actual_finite_linear_abs_det (actualEffectiveLinearRep R) a
  simp only [hD,ENNReal.ofReal_one,one_mul]

theorem actual_native_chart_haar_nonprincipal_null :
    actualLinearChartHaar ν T (Aᶜ)=0 := by
  rw [actual_linear_chart_haar_apply]
  have h : (Subtype.val : T→E) '' Aᶜ =
      (T:Set E) \ actualLinearRepRegular (actualEffectiveLinearRep R) := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,hu⟩
    · rintro ⟨hv,hr⟩
      exact ⟨⟨v,hv⟩,hr,rfl⟩
  rw [h]
  exact (actual_native_effective_chart_regular_open_dense_conull hs C ν).2.2.1

#print axioms actual_finite_linear_abs_det
#print axioms actual_native_effective_target_continuous_const_smul
#print axioms actual_native_effective_regular_free
#print axioms actual_native_chart_haar_action_image
#print axioms actual_native_chart_haar_nonprincipal_null
end CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
