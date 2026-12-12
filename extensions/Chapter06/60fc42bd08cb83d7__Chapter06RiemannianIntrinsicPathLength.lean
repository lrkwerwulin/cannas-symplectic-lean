import CannasHarness.Chapter06RiemannianNormalLengthComparison
import CannasHarness.Chapter06RiemannianNativeGeodesicGerm

/-! Intrinsic Riemannian path length from the original manifold metric.
The chart computation follows from the genuine manifold derivative on
the open interval; the endpoints have measure zero. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal Interval
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def intrinsicSpeed (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (t : ℝ) : ℝ :=
  let v := mfderiv IR IE γ t (1 : ℝ)
  Real.sqrt ((G.metric (γ t)).bilinear v v)

def intrinsicELength (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, ENNReal.ofReal (intrinsicSpeed G γ t)

theorem intrinsicELength_mono (G : SmoothRiemannianMetric E M) (γ : ℝ → M)
    {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    intrinsicELength G γ a b ≤ intrinsicELength G γ a' b' :=
  lintegral_mono_set (Icc_subset_Icc ha hb)

@[simp] theorem intrinsicELength_degenerate (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (a : ℝ) :
    intrinsicELength G γ a a = 0 := by simp [intrinsicELength]

theorem intrinsicELength_add (G : SmoothRiemannianMetric E M) (γ : ℝ → M)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    intrinsicELength G γ a b + intrinsicELength G γ b c = intrinsicELength G γ a c := by
  have he : Icc a c = Icc a b ∪ Ioc b c := (Icc_union_Ioc_eq_Icc hab hbc).symm
  symm
  unfold intrinsicELength
  rw [he, lintegral_union measurableSet_Ioc]
  · rw [restrict_Ioc_eq_restrict_Icc]
  · exact disjoint_iff_forall_ne.mpr (fun u hu v hv ↦ (hu.2.trans_lt hv.1).ne)

variable [FiniteDimensional ℝ E] [T2Space M]

omit [T2Space M] in
theorem intrinsicSpeed_of_chart_at_interior (G : SmoothRiemannianMetric E M) (p : M)
    (γ : ℝ → M) (q : ℝ → E) {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hT : MapsTo q (Icc a b) (extChartAt IE p).target)
    (hγ : EqOn γ ((extChartAt IE p).symm ∘ q) (Icc a b)) :
    intrinsicSpeed G γ t =
      Real.sqrt (chartGram G p (q t) (derivWithin q (Icc a b) t) (derivWithin q (Icc a b) t)) := by
  let c := extChartAt IE p
  let D := derivWithin q (Icc a b) t
  have hti : t ∈ Icc a b := mem_Icc_of_Ioo ht
  have hQ : HasDerivAt q D t :=
    ((hq.differentiableOn (by simp) t hti).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hQq : q t ∈ c.target := hT hti
  have hCd : MDifferentiableAt IE IE c.symm (q t) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hQq)).mdifferentiableAt (by simp)
  have hloc : γ =ᶠ[𝓝 t] (c.symm ∘ q) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu using hγ hu
  have hD := mfderiv_comp t hCd hQ.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hQ.hasFDerivAt.fderiv] at hD
  have he : mfderiv IR IE γ t (1:ℝ) = chartFrame p D (c.symm (q t)) := by
    have heq := congrArg (fun L : ℝ →L[ℝ] E => L (1:ℝ)) hD
    change mfderiv IR IE (c.symm ∘ q) t (1:ℝ) =
      (show E →L[ℝ] E from mfderiv IE IE c.symm (q t)) ((1:ℝ) • D) at heq
    rw [one_smul] at heq
    exact (congrArg (fun L : ℝ →L[ℝ] E => L (1:ℝ)) (hloc.mfderiv_eq (I := IR) (I' := IE))).trans
      (heq.trans (chartFrame_eq_actual_dinverse p hQq D).symm)
  have heval : γ t = c.symm (q t) := hγ hti
  change Real.sqrt ((G.metric (γ t)).bilinear (mfderiv IR IE γ t (1 : ℝ)) (mfderiv IR IE γ t (1 : ℝ))) = _
  rw [he,heval]
  exact congrArg Real.sqrt (chartGram_apply G p (q t) D D).symm

/-- Exact agreement between the original intrinsic integral and the
ordinary integral of the genuine chart derivative. -/
theorem intrinsicELength_of_chart (G : SmoothRiemannianMetric E M) (p : M)
    (γ : ℝ → M) (q : ℝ → E) {a b : ℝ} (hab : a < b)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hT : MapsTo q (Icc a b) (extChartAt IE p).target)
    (hγ : EqOn γ ((extChartAt IE p).symm ∘ q) (Icc a b)) :
    intrinsicELength G γ a b = ENNReal.ofReal (chartPathLength (chartGram G p) q a b) := by
  let T := Icc a b
  let D : ℝ → E := fun t => derivWithin q T t
  let f : ℝ → ℝ := fun t => Real.sqrt (chartGram G p (q t) (D t) (D t))
  have hD : ContinuousOn D T := hq.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hG : ContinuousOn (fun t => chartGram G p (q t)) T :=
    (actual_chart_metric G p).smooth.continuousOn.comp hq.continuousOn hT
  have hf : ContinuousOn f T :=
    Real.continuous_sqrt.continuousOn.comp ((hG.clm_apply hD).clm_apply hD) (mapsTo_univ _ _)
  have hInt : Integrable f (volume.restrict T) := hf.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict T] f :=
    Eventually.of_forall (fun _ => Real.sqrt_nonneg _)
  unfold intrinsicELength chartPathLength
  change (∫⁻ t in T, ENNReal.ofReal (intrinsicSpeed G γ t)) = ENNReal.ofReal (∫ t in a..b, f t)
  rw [intervalIntegral.integral_of_le hab.le, restrict_Ioc_eq_restrict_Icc,
    ofReal_integral_eq_lintegral_ofReal hInt hnn]
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  exact congrArg ENNReal.ofReal (intrinsicSpeed_of_chart_at_interior G p γ q ht hq hT hγ)

#print axioms intrinsicSpeed_of_chart_at_interior
#print axioms intrinsicELength_of_chart
end CannasHarness.Smooth.Ch06RiemannianCoordinates
