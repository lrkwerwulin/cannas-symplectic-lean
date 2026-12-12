import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
noncomputable section
open Set Function Filter Topology Manifold Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27NativeCompactFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual forward chart expression of the given native smooth field.
The genuine (moving-source) tangent coordinate change is used. -/
def actualNativePushedField (V : SmoothVectorField E M) (p : M) (y : E) : E :=
  let q := (extChartAt IE p).symm y
  tangentCoordChange IE q p q (V.atPoint q)

/-- The native chart field is C¹ at the genuine chart center. -/
theorem actualNativePushedField_contDiffAt (V : SmoothVectorField E M) (p : M) :
    ContDiffAt ℝ 1 (actualNativePushedField V p) (extChartAt IE p p) := by
  have hv : ContMDiffAt IE (IE).tangent 1
      (fun q => (⟨q,V.atPoint q⟩ : TangentBundle IE M)) p :=
    V.smooth.contMDiffAt.of_le (by simp)
  rw [contMDiffAt_iff] at hv
  have hInt : (IE).IsInteriorPoint p := BoundarylessManifold.isInteriorPoint
  exact (hv.2.contDiffAt (range_mem_nhds_isInteriorPoint hInt)).snd

/-- Push the genuine coordinate ODE back by the actual inverse chart
and its true tangent change, at any point in the chart target.
The differential calculation is the chart calculation underlying
Mathlib's native integral-curve existence theorem. -/
theorem actualNativePushedSolution_to_native (V : SmoothVectorField E M) (p : M)
    (β : ℝ → E) (t : ℝ) (ht : β t ∈ (extChartAt IE p).target)
    (hβ : HasDerivAt β (actualNativePushedField V p (β t)) t) :
    let γ : ℝ → M := (extChartAt IE p).symm ∘ β
    HasMFDerivAt IR IE γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint (γ t))) := by
  let q : M := (extChartAt IE p).symm (β t)
  have hpq : q ∈ (extChartAt IE p).source := (extChartAt IE p).map_target ht
  have hqq : q ∈ (extChartAt IE q).source := mem_extChartAt_source q
  change HasMFDerivAt IR IE ((extChartAt IE p).symm ∘ β) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint q))
  refine ⟨(continuousAt_extChartAt_symm'' ht).comp hβ.continuousAt,?_⟩
  have hh : HasDerivAt ((extChartAt IE q ∘ (extChartAt IE p).symm) ∘ β) (V.atPoint q : E) t := by
    rw [← tangentCoordChange_self (I := IE) (x := q) (z := q) (v := V.atPoint q) hqq,
      ← tangentCoordChange_comp (x := p) ⟨⟨hqq,hpq⟩,hqq⟩]
    apply HasFDerivAt.comp_hasDerivAt _ _ hβ
    apply HasFDerivWithinAt.hasFDerivAt (s := range IE) _ (by simp)
    rw [← (extChartAt IE p).right_inv ht]
    exact hasFDerivWithinAt_tangentCoordChange ⟨hpq,hqq⟩
  change HasFDerivWithinAt ((extChartAt IE q ∘ (extChartAt IE p).symm) ∘ β)
    ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint q : E)) (range IR) (extChartAt IR t t)
  simpa only [mfld_simps,ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using
    (hh.hasDerivWithinAt (s := univ)).hasFDerivWithinAt

variable [FiniteDimensional ℝ E]

/-- Actual Picard local native flow: on an OPEN neighborhood of the
genuine initial point and common signed time, the map is jointly
continuous, solves the original native ODE at every retained time,
and starts at each actual initial point. No chosen pointwise curve,
ambient continuation, time witness, or flow supplied. -/
theorem exists_actual_native_local_picard_flow (V : SmoothVectorField E M) (p : M) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ d > (0 : ℝ), ∃ Φ : M × ℝ → M,
      ContinuousOn Φ (W ×ˢ Ioo (-d) d) ∧ (∀ x ∈ W, Φ (x,0) = x) ∧
      ∀ x ∈ W, IsMIntegralCurveOn (I := IE) (fun t => Φ (x,t)) V.atPoint (Ioo (-d) d) := by
  let e := extChartAt IE p
  obtain ⟨ε,hε,a,r,L,K,hr,hp⟩ := IsPicardLindelof.of_contDiffAt_one
    (actualNativePushedField_contDiffAt V p)
  obtain ⟨α,hα,hαC⟩ := (hp 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  let D : Set (E × ℝ) := closedBall (e p) r ×ˢ Icc (0-ε) (0+ε)
  have hD : D ∈ 𝓝 (e p,(0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds _ (by exact_mod_cast hr)) (Icc_mem_nhds (by linarith) (by linarith))
  have h0 : α (e p,0) = e p := (hα (e p) (mem_closedBall_self (NNReal.zero_le_coe))).1
  have hC : ContinuousAt α (e p,0) := by
    apply ContinuousWithinAt.continuousAt _ hD
    exact hαC (e p,0) (mem_of_mem_nhds hD)
  have htarg : e.target ∈ 𝓝 (α (e p,0)) := by
    rw [h0]
    exact extChartAt_target_mem_nhds p
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hD (hC.preimage_mem_nhds htarg))
  let d := min δ ε / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdδ : d < δ := by dsimp [d]; linarith [min_le_left δ ε]
  have hdε : d < ε := by dsimp [d]; linarith [min_le_right δ ε]
  have hkeep {y : E} {t : ℝ} (hy : y ∈ ball (e p) d) (ht : t ∈ Ioo (-d) d) :
      (y,t) ∈ D ∧ α (y,t) ∈ e.target := by
    have ht' : t ∈ ball (0 : ℝ) d := by simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using ht
    have hprod : (y,t) ∈ ball (e p,(0 : ℝ)) d := by
      rw [← ball_prod_same]
      exact ⟨hy,ht'⟩
    exact hsub (ball_subset_ball hdδ.le hprod)
  let W := e.source ∩ e ⁻¹' ball (e p) d
  have hW : IsOpen W :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  have hpW : p ∈ W := ⟨mem_extChartAt_source p,mem_ball_self hd⟩
  let k : M × ℝ → E × ℝ := fun z => (e z.1,z.2)
  let Φ : M × ℝ → M := e.symm ∘ α ∘ k
  have hk : ContinuousOn k (W ×ˢ Ioo (-d) d) := by
    exact ( (continuousOn_extChartAt p).comp continuous_fst.continuousOn (fun _ hz => hz.1.1)
      ).prodMk continuous_snd.continuousOn
  have hmaps : MapsTo k (W ×ˢ Ioo (-d) d) D := fun _ hz => (hkeep hz.1.2 hz.2).1
  have hΦ : ContinuousOn Φ (W ×ˢ Ioo (-d) d) := by
    apply (continuousOn_extChartAt_symm p).comp (hαC.comp hk hmaps)
    exact fun _ hz => (hkeep hz.1.2 hz.2).2
  have hd0 : (0 : ℝ) ∈ Ioo (-d) d := ⟨by linarith,hd⟩
  refine ⟨W,hW,hpW,d,hd,Φ,hΦ,?_,?_⟩
  · intro x hx
    change e.symm (α (e x,0)) = x
    rw [(hα (e x) (hkeep hx.2 hd0).1.1).1]
    exact e.left_inv hx.1
  · intro x hx t ht
    have hs := hkeep hx.2 ht
    have ht' : t ∈ Ioo (0-ε) (0+ε) := by
      simp only [zero_sub,zero_add]
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hDerv : HasDerivAt (fun s => α (e x,s))
        (actualNativePushedField V p (α (e x,t))) t :=
      ((hα (e x) hs.1.1).2 t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    exact (actualNativePushedSolution_to_native V p _ t hs.2 hDerv).hasMFDerivWithinAt

#print axioms actualNativePushedField
#print axioms actualNativePushedField_contDiffAt
#print axioms actualNativePushedSolution_to_native
#print axioms exists_actual_native_local_picard_flow
end CannasHarness.Smooth.Ch27NativeCompactFlow
