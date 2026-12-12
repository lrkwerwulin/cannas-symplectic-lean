import CannasHarness.Chapter06ActualLocalTwoTimeFlow
import CannasHarness.Chapter06TimeFieldChartCriterion
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4650000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "I2" => ModelWithCorners.prod IR (ModelWithCorners.prod IR IE)
def ActualGlobalTimeFlow.isotopy {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (P : ActualGlobalTimeFlow V) : Isotopy E M := by
  have hJ : ContMDiff IP I2 ∞ (fun q : M×ℝ => (q.2,(0:ℝ),q.1)) :=
    contMDiff_snd.prodMk (contMDiff_const.prodMk contMDiff_fst)
  exact ⟨fun t => P.diffeo hV t 0,P.diagonal 0,P.jointly.comp hJ⟩
theorem ActualGlobalTimeFlow.isotopy_eval {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (P : ActualGlobalTimeFlow V) (t : ℝ) (x : M) :
    (P.isotopy hV).atTime t x=P.eval t 0 x := rfl
theorem ActualGlobalTimeFlow.isotopy_inv_eval {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (P : ActualGlobalTimeFlow V) (t : ℝ) (x : M) :
    ((P.isotopy hV).atTime t).symm x=P.eval 0 t x := rfl
theorem ActualGlobalTimeFlow.isotopy_two_time_formula {V : ActualTimeField E M}
    (hV : SmoothTimeField V) (P : ActualGlobalTimeFlow V) (t s : ℝ) (x : M) :
    (P.isotopy hV).atTime t (((P.isotopy hV).atTime s).symm x)=P.eval t s x :=
  P.composition hV t 0 s x
omit [T2Space M] [IsManifold IE ∞ M] in
private theorem timeFlow_isotopy_ext {ρ σ : Isotopy E M} (h : ρ.atTime=σ.atTime) : ρ=σ := by
  cases ρ
  cases σ
  cases h
  rfl
variable [FiniteDimensional ℝ E]
theorem original_global_time_dependent_isotopy (V : ActualTimeField E M)
    (hV : SmoothTimeFieldInCharts V)
    (hK : IsCompact (univ : Set M) ∨ ActualTimeSupportOnCompactIntervals V) :
    ∃! ρ : Isotopy E M,
      ∀ x : M,∀ t : ℝ, MDifferentiableAt IR IE (fun s => ρ.atTime s x) t ∧
        mfderiv IR IE (fun s => ρ.atTime s x) t (1:ℝ)=V t (ρ.atTime t x) := by
  have hV' := (smoothTimeField_iff_native_charts V).mpr hV
  have h : ActualTimeSupportOnCompactIntervals V := hK.elim
    (fun hC _ _ => ⟨univ,hC,fun _ _ _ hx => False.elim (hx (mem_univ _))⟩) id
  obtain ⟨P⟩ := exists_actual_global_time_flow V hV' h
  refine ⟨P.isotopy hV',?_,?_⟩
  · intro x t
    exact (timeSolution_iff_direction V univ (fun s => P.eval s 0 x)).mp
      (P.derivative 0 x) t (mem_univ _)
  · intro ρ hρ
    apply timeFlow_isotopy_ext
    funext t
    apply Diffeomorph.ext
    intro x
    exact P.unique hV' 0 x (fun s => ρ.atTime s x)
      ((timeSolution_iff_direction V univ (fun s => ρ.atTime s x)).mpr (fun u _ => hρ x u))
      (ρ.starts x) t
theorem original_local_time_dependent_flow (V : ActualTimeField E M)
    (hV : SmoothTimeFieldInCharts V) (τ : ℝ) (p : M) :
    ∃ a b : ℝ, ∃ U : Set M, τ∈Ioo a b ∧ IsOpen U ∧ p∈U ∧
      Nonempty (ActualLocalTimeFlow V (Ioo a b) U) :=
  exists_actual_local_two_time_flow V ((smoothTimeField_iff_native_charts V).mpr hV) τ p
#print axioms ActualGlobalTimeFlow.isotopy_two_time_formula
#print axioms original_global_time_dependent_isotopy
#print axioms original_local_time_dependent_flow
end CannasHarness.Smooth.Ch06ActualTimeFlow
