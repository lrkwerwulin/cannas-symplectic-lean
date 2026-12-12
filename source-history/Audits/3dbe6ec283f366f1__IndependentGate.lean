import CannasHarness.Chapter27ActualNativeCompactCompleteFlow
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27NativeCompactFlow

namespace IndependentCompactNativeFlowGate
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem actual_chart_ode_trial [FiniteDimensional ℝ E] (V : SmoothVectorField E M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ d : ℝ, 0 < d ∧ ∃ Φ : M × ℝ → M,
      ContinuousOn Φ (U ×ˢ Ioo (-d) d) ∧
      ∀ x ∈ U, Φ (x,0) = x ∧ ∀ t ∈ Ioo (-d) d,
        HasMFDerivAt IR IE (fun s => Φ (x,s)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint (Φ (x,t)))) := by
  obtain ⟨U,hU,hp,d,hd,Φ,hc,h0,hD⟩ := exists_actual_native_local_picard_flow V p
  exact ⟨U,hU,hp,d,hd,Φ,hc,fun x hx => ⟨h0 x hx,fun t ht =>
    (hD x hx t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht)⟩⟩

theorem actual_compact_shared_time_window [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    (V : SmoothVectorField E M) :
    ∃ d > 0, ∃ Φ : M × ℝ → M, ContinuousOn Φ (univ ×ˢ Ioo (-d) d)
      ∧ (∀ x, Φ (x,0) = x) ∧
      ∀ x, ∀ t ∈ Ioo (-d) d, HasMFDerivAt IR IE (fun s => Φ (x,s)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint (Φ (x,t)))) := by
  obtain ⟨d,hd,Φ,hc,h0,hD⟩ := exists_actual_uniform_compact_short_flow V
  exact ⟨d,hd,Φ,hc,h0,fun x t ht => (hD x t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht)⟩

theorem actual_join_preserves_both [T2Space M] (V : SmoothVectorField E M)
    (p q r s a b t : ℝ) (P : ActualNativeClockPatch V p q) (Q : ActualNativeClockPatch V r s)
    (hp : t ∈ Ioo p q) (hq : t ∈ Ioo r s)
    (heq : ∀ x, P.eval (x,t) = Q.eval (x,t)) (hc : Ioo a b ⊆ Ioo p q ∪ Ioo r s) :
    ∃ R : ActualNativeClockPatch V a b,
      (∀ x, ∀ u ∈ Ioo p q, R.eval (x,u) = P.eval (x,u)) ∧
        ∀ x, ∀ u ∈ Ioo r s, R.eval (x,u) = Q.eval (x,u) := by
  obtain ⟨R,hP,hQ⟩ := actual_native_clock_join V p q r s a b t P Q hp hq heq hc
  exact ⟨R,fun x u hu => hP ⟨mem_univ _,hu⟩,fun x u hu => hQ ⟨mem_univ _,hu⟩⟩

theorem actual_complete_all_initial_and_times [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    (V : SmoothVectorField E M) :
    ∃ Φ : M × ℝ → M, Continuous Φ ∧ (∀ x, Φ (x,0) = x)
      ∧ (∀ x t, HasMFDerivAt IR IE (fun t' => Φ (x,t')) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint (Φ (x,t)))))
      ∧ ∀ x s t, Φ (x,s+t) = Φ (Φ (x,t),s) := by
  obtain ⟨P⟩ := exists_actual_native_compact_complete_flow V
  exact ⟨P.eval,P.joint,P.zero,P.derivative,P.time_add⟩

theorem actual_complete_unique_all_curves [T2Space M] {V : SmoothVectorField E M}
    (P Q : ActualNativeCompleteFlow V) : P.eval = Q.eval := by
  funext z
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := (0 : ℝ))
    (native_field_contMDiff_one V) (P.derivative z.1) (Q.derivative z.1)
      ((P.zero z.1).trans (Q.zero z.1).symm)) z.2

theorem actual_complete_time_hom_inverse [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    (V : SmoothVectorField E M) :
    ∃ Φ : M × ℝ → M, Continuous Φ ∧ ∀ t : ℝ, ∃ e : M ≃ₜ M,
      (∀ x, e x = Φ (x,t)) ∧ (∀ x, e.symm x = Φ (x,-t)) := by
  obtain ⟨P⟩ := exists_actual_native_compact_complete_flow V
  exact ⟨P.eval,P.joint,fun t => ⟨P.timeHomeomorph t,fun _ => rfl,fun _ => rfl⟩⟩

theorem actual_complete_neg_time_undoes [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    (V : SmoothVectorField E M) :
    ∃ Φ : M × ℝ → M, (∀ x t, IsMIntegralCurveAt (I := IE) (fun s => Φ (x,s)) V.atPoint t)
      ∧ ∀ x t, Φ (Φ (x,t),-t) = x ∧ Φ (Φ (x,-t),t) = x := by
  obtain ⟨P⟩ := exists_actual_native_compact_complete_flow V
  exact ⟨P.eval,(fun x t => Filter.Eventually.of_forall (P.derivative x)),fun x t =>
    ⟨(P.timeHomeomorph t).symm_apply_apply x,(P.timeHomeomorph t).apply_symm_apply x⟩⟩

theorem actual_complete_zero_stationary [T2Space M] {V : SmoothVectorField E M}
    (P : ActualNativeCompleteFlow V) (x : M) (h : V.atPoint x = 0) (t : ℝ) :
    P.eval (x,t) = x := by
  have hC : IsMIntegralCurve (I := IE) (fun _ : ℝ => x) V.atPoint := by
    intro t'
    change HasMFDerivAt IR IE (fun _ : ℝ => x) t' ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint x))
    rw [h,ContinuousLinearMap.smulRight_zero]
    exact hasMFDerivAt_const (I := IR) (I' := IE) x t'
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := (0 : ℝ))
    (native_field_contMDiff_one V) (P.derivative x) hC (P.zero x)) t

theorem actual_stationary_when_zero [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    (V : SmoothVectorField E M) : ∃ P : ActualNativeCompleteFlow V,
      ∀ x t, V.atPoint x = 0 → P.eval (x,t) = x := by
  obtain ⟨P⟩ := exists_actual_native_compact_complete_flow V
  exact ⟨P,fun x t hz => actual_complete_zero_stationary P x hz t⟩

theorem actual_pair_of_time_restrictions [T2Space M] {V : SmoothVectorField E M}
    (P : ActualNativeCompleteFlow V) (a b : ℝ) :
    ∃ F : M × ℝ → M, F=P.eval ∧ ContinuousOn F (univ ×ˢ Ioo a b) ∧
      ∀ x, IsMIntegralCurveOn (I := IE) (fun t => F (x,t)) V.atPoint (Ioo a b) := by
  let W : ActualNativeClockPatch V a b := ⟨P.eval,P.joint.continuousOn,fun x =>
    (P.derivative x).isMIntegralCurveOn _⟩
  exact ⟨W.eval,rfl,W.joint,W.derivative⟩

#print axioms actual_chart_ode_trial
#print axioms actual_compact_shared_time_window
#print axioms actual_join_preserves_both
#print axioms actual_complete_all_initial_and_times
#print axioms actual_complete_unique_all_curves
#print axioms actual_complete_time_hom_inverse
#print axioms actual_complete_neg_time_undoes
#print axioms actual_complete_zero_stationary
#print axioms actual_stationary_when_zero
#print axioms actual_pair_of_time_restrictions
end IndependentCompactNativeFlowGate
