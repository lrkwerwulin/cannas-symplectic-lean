import CannasHarness.Chapter30ActualBetaNativeWindowMeasure

/-! Change from an arbitrary true smooth Euclidean parameter to
one existing native beta chart. The comparison uses the signed
top form and the genuine Jacobian, not a choice of Haar scale. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualReducedBeta
open Ch30ActualIsotropyBetaRefinement Ch30ActualInvariantBeta

variable {V L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace L] [ChartedSpace V L] [IsManifold 𝓘(ℝ,V) ∞ L] {m : ℕ}
local notation "EU" => RealCoordinates (2*m)
local notation "IE" => 𝓘(ℝ,EU)
local notation "IV" => 𝓘(ℝ,V)

theorem actual_beta_arbitrary_parameter_signed_jacobian
    (β : SymplecticForm V L) (e : EU≃L[ℝ]V) (p : L) (j : EU→L) (x : EU)
    (hj : ContMDiffAt IE IV ∞ j x) (hx : j x∈(chartAt V p).source) :
    let t := actualBetaChartCoord e p ∘ j
    ContDiffAt ℝ ∞ t x ∧
      actualBetaParamSigned β j x =
        LinearMap.det (fderiv ℝ t x).toLinearMap * actualBetaChartSigned β e p (t x) := by
  let t := actualBetaChartCoord e p ∘ j
  let f := chartAt V p
  let k := actualBetaChartParam e p
  have hs : ContMDiffAt IV IV ∞ (f : L→V) (j x) :=
    contMDiffOn_chart.contMDiffAt (f.open_source.mem_nhds hx)
  have hE : ContMDiffAt IV IE ∞ (e.symm : V→EU) (f (j x)) :=
    e.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt
  have ht : ContDiffAt ℝ ∞ t x := (hE.comp x (hs.comp x hj)).contDiffAt
  have hk : t x∈actualBetaChartDomain e p := by
    change e (e.symm (f (j x)))∈f.target
    rw [e.apply_symm_apply]
    exact f.map_source hx
  have he : k∘t=ᶠ[𝓝 x] j :=
    Filter.eventuallyEq_of_mem (hj.continuousAt.preimage_mem_nhds (f.open_source.mem_nhds hx))
      fun y hy=>by
        change f.symm (e (e.symm (f (j y))))=j y
        rw [e.apply_symm_apply,f.left_inv hy]
  exact ⟨ht,(actual_beta_param_signed_eventuallyEq β _ _ x he).symm.trans
    (actual_beta_param_signed_linear_jacobian β k t x ht
      (actual_beta_chart_param_smooth e p (t x) hk))⟩

variable [MeasurableSpace L] [BorelSpace L]

/-- Every genuine matched Borel piece has the same mass as the
native chart's existing beta-window measure. -/
theorem actual_beta_native_window_mass_of_Borel_parameter
    (β : SymplecticForm V L) (e : EU≃L[ℝ]V) (p : L)
    (U : Opens L) (hU : (U:Set L)⊆(chartAt V p).source)
    (j : EU→L) (A : Set EU) (hA : MeasurableSet A) (hi : InjOn j A)
    (hs : ∀ x∈A,ContMDiffAt IE IV ∞ j x) (hjU : j '' A ⊆ U)
    (hJA : MeasurableSet (j '' A)) :
    actualBetaNativeWindowMeasure β e p U (j '' A) =
      ∫⁻ y in A, ENNReal.ofReal |actualBetaParamSigned β j y| ∂volume := by
  let t := actualBetaChartCoord e p ∘ j
  let k := actualBetaChartParam e p
  let f := chartAt V p
  have hJ (x : EU) (hx : x∈A) : j x∈U := hjU ⟨x,hx,rfl⟩
  have hk (x : EU) (hx : x∈A) : k (t x)=j x := by
    change f.symm (e (e.symm (f (j x))))=j x
    rw [e.apply_symm_apply,f.left_inv (hU (hJ x hx))]
  have hD (x : EU) (hx : x∈A) : t x∈actualBetaChartDomain e p := by
    change e (e.symm (f (j x)))∈f.target
    rw [e.apply_symm_apply]
    exact f.map_source (hU (hJ x hx))
  have htI : InjOn t A := fun x hx y hy e=>hi hx hy ((hk x hx).symm.trans
    ((congrArg k e).trans (hk y hy)))
  have hS (x : EU) (hx : x∈A) := actual_beta_arbitrary_parameter_signed_jacobian
    β e p j x (hs x hx) (hU (hJ x hx))
  have hDt (x : EU) (hx : x∈A) : HasFDerivWithinAt t (fderiv ℝ t x) A x :=
    ((hS x hx).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have htA : MeasurableSet (t '' A) := measurable_image_of_fderivWithin hA hDt htI
  have hSet : actualShrunkenChartCoordinates e p U ∩ k ⁻¹' (j '' A)=t '' A := by
    ext y
    constructor
    · rintro ⟨⟨hy,_⟩,x,hx,he⟩
      have hte : t x=y := by
        apply actual_beta_chart_param_injective e p (hD x hx) hy
        exact (hk x hx).trans he
      exact ⟨x,hx,hte⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨hD x hx,?_⟩,x,hx,(hk x hx).symm⟩
      change k (t x)∈U
      rw [hk x hx]
      exact hJ x hx
  rw [actual_beta_native_window_measure_apply _ _ _ _ _ hJA]
  change actualBetaWeightedCoordinates β e p (actualShrunkenChartCoordinates e p U ∩
    k ⁻¹' (j '' A)) = _
  rw [hSet,actualBetaWeightedCoordinates,withDensity_apply _ htA,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hDt htI]
  apply setLIntegral_congr_fun hA
  intro y hy
  change ENNReal.ofReal |LinearMap.det (fderiv ℝ t y).toLinearMap| *
      ENNReal.ofReal |actualBetaChartSigned β e p (t y)| =
    ENNReal.ofReal |actualBetaParamSigned β j y|
  rw [(hS y hy).2,abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]

#print axioms actual_beta_arbitrary_parameter_signed_jacobian
#print axioms actual_beta_native_window_mass_of_Borel_parameter
end CannasHarness.Smooth.Ch30ActualReducedBeta
