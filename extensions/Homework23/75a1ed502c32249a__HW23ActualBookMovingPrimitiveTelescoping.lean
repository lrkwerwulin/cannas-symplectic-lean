import CannasHarness.HW23ActualBookMovingPrimitiveFold
import CannasHarness.HW23ActualBookMovingHorizontalTop

/-! Telescoping in the original native moving ordinary exterior algebra:
adjacent Cartan coefficients give the actual ordinary primitive. The
hypotheses here are the explicit adjacent identities to be discharged by
the native original Cartan extraction, not supplied differential laws. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 95000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "OpenM[" act "]" => hw23ActualBookMovingOpen act
local notation "Fms[" act "]" => invariantForms IM (OpenM[act])
local notation "Pure[" act "]" => formDegree IM (OpenM[act]) (Fms[act])
local notation "TimeU[" act "]" => hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth act)
local notation "Ins[" act "]" => actualCartanContraction (OpenM[act]) (TimeU[act])
local notation "Der[" act "]" => actualCartanOrdinary (OpenM[act]) (TimeU[act])
local notation "Conn[" act "]" => Subtype.val (hw23ActualBookMovingHaarOne act)
local notation "Curv[" act "]" => Subtype.val (hw23ActualBookMovingHaarCurvature act)

theorem hw23ActualBookMovingPrimitiveFold_ordinaryD
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (C : ℕ → (Fms[h])) (n : ℕ)
    (hc : ∀ i ≤ n, C i ∈ (Pure[h]) (2*i))
    (hd : ∀ i ≤ n, (Der[h]) (C i) = (Ins[h]) (C (i+1))) :
    (Der[h]) (hw23ActualBookMovingPrimitiveFold h C (n+1)) = (Ins[h]) (C (n+1)) := by
  induction n with
  | zero =>
    have h₀ := hc 0 (by omega)
    change C 0 ∈ (Pure[h]) 0 at h₀
    have hz : (Ins[h]) (C 0) = 0 := invariantInsert_killZero IM (OpenM[h]) (circleOrbitField IM (OpenM[h]))
      (circleOrbitField_smooth IM (OpenM[h]) (TimeU[h]))
      (circleOrbitField_related IM (OpenM[h]) (TimeU[h]) (circleRotation_MDifferentiable_of_nativeTime (OpenM[h]) (TimeU[h]))) h₀
    rw [hw23ActualBookMovingPrimitiveFold,
      show hw23ActualBookMovingPrimitiveFold h C 0 = 0 from rfl, mul_zero,add_zero,
      hw23ActualBookMovingHorizontalPart_ordinaryD h (C 0) h₀,
      hd 0 (by omega), hz, actualCartanContraction_square_full (OpenM[h]) (TimeU[h]), mul_zero, mul_zero, sub_zero,sub_zero]
  | succ n ih =>
    let S := hw23ActualBookMovingPrimitiveFold h C (n+1)
    have hs := hw23ActualBookMovingPrimitiveFold_grade h C n (fun i hi => hc i (by omega))
    have hr := ih (fun i hi => hc i (by omega)) (fun i hi => hd i (by omega))
    change S ∈ (Pure[h]) (2*n) at hs
    change (Der[h]) S = (Ins[h]) (C (n+1)) at hr
    change (Der[h]) (hw23ActualBookMovingHorizontalPart h (C (n+1)) + (Curv[h])*S) = (Ins[h]) (C (n+2))
    rw [map_add, hw23ActualBookMovingHorizontalPart_ordinaryD h (C (n+1)) (hc _ (by omega)),
      hw23ActualBookMovingCurvature_times_ordinaryD h S hs, hr, hd (n+1) (by omega),
      actualCartanContraction_square_full (OpenM[h]) (TimeU[h]), mul_zero, sub_zero]
    change (Ins[h]) (C (n+2)) - (Curv[h]) * (Ins[h]) (C (n+1)) + (Curv[h]) * (Ins[h]) (C (n+1)) = (Ins[h]) (C (n+2))
    exact sub_add_cancel _ _

def hw23ActualBookMovingPrimitive
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (C : ℕ → (Fms[h])) (n : ℕ) : (Fms[h]) :=
  (-1:ℝ) • ((Conn[h]) * hw23ActualBookMovingPrimitiveFold h C (n+1))

theorem hw23ActualBookMovingPrimitive_exact
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (C : ℕ → (Fms[h])) (n : ℕ)
    (hn : Module.finrank ℝ E = 2*(n+1)) (hc : ∀ i ≤ n+1, C i ∈ (Pure[h]) (2*i))
    (hd : ∀ i ≤ n, (Der[h]) (C i) = (Ins[h]) (C (i+1))) :
    hw23ActualBookMovingPrimitive h C n ∈ (Pure[h]) (2*n+1) ∧
      (Der[h]) (hw23ActualBookMovingPrimitive h C n) = C (n+1) := by
  let S := hw23ActualBookMovingPrimitiveFold h C (n+1)
  have hs : S ∈ (Pure[h]) (2*n) :=
    hw23ActualBookMovingPrimitiveFold_grade h C n (fun i hi => hc i (by omega))
  have hr : (Der[h]) S = (Ins[h]) (C (n+1)) :=
    hw23ActualBookMovingPrimitiveFold_ordinaryD h C n (fun i hi => hc i (by omega)) hd
  have ht : (Conn[h])*S ∈ (Pure[h]) (2*n+1) := fun p => by
    have he := fibre_wedge ((hw23ActualBookMovingHaarOne h).property p) (hs p)
    have hi : 1 + 2*n = 2*n+1 := by omega
    rwa [hi] at he
  refine ⟨Submodule.smul_mem _ (-1:ℝ) ht,?_⟩
  change (Der[h]) ((-1:ℝ) • ((Conn[h])*S)) = C (n+1)
  have hβ : ((Curv[h])*S) ∈ (Pure[h]) (Module.finrank ℝ E) := fun p => by
    have he := fibre_wedge ((hw23ActualBookMovingHaarCurvature h).property p) (hs p)
    have hi : 2 + 2*n = Module.finrank ℝ E := by omega
    rwa [hi] at he
  have hC : hw23ActualBookMovingHorizontalPart h (C (n+1)) ∈ (Pure[h]) (Module.finrank ℝ E) := by
    rw [hn]
    exact hw23ActualBookMovingHorizontalPart_grade h _ (hc _ (by omega))
  have hC₀ :
      hw23ActualBookMovingHorizontalPart h (C (n+1)) = 0 :=
    congrArg Subtype.val (hw23ActualBookMoving_horizontalTop_zero h
      ⟨hw23ActualBookMovingHorizontalPart h (C (n+1)),hC⟩
      (hw23ActualBookMovingHorizontalPart_insert_zero h _))
  change C (n+1) - (Conn[h]) * (Ins[h]) (C (n+1)) = 0 at hC₀
  have hiS : (Ins[h]) S = 0 := hw23ActualBookMovingPrimitiveFold_insert_zero h C (n+1)
  have hI := invariantInsert_super IM (OpenM[h]) (circleOrbitField IM (OpenM[h])) (circleOrbitField_smooth IM (OpenM[h]) (TimeU[h]))
    (circleOrbitField_related IM (OpenM[h]) (TimeU[h]) (circleRotation_MDifferentiable_of_nativeTime (OpenM[h]) (TimeU[h])))
    (hw23ActualBookMovingHaarCurvature h).property S
  change (Ins[h]) ((Curv[h])*S) = (Ins[h]) (Curv[h]) * S + (-1:ℝ)^2 • ((Curv[h]) * (Ins[h]) S) at hI
  rw [hw23ActualBookMovingHaarCurvature_insert_zero h, hiS,zero_mul,mul_zero,smul_zero,add_zero] at hI
  have hβ₀ : (Curv[h])*S = 0 :=
    congrArg Subtype.val (hw23ActualBookMoving_horizontalTop_zero h ⟨(Curv[h])*S,hβ⟩ hI)
  have hW := nativeOrdinaryD_super (OpenM[h]) (circleRotation_C2_of_nativeTime (OpenM[h]) (TimeU[h]))
    (hw23ActualBookMovingHaarOne h).property hs
  change (Der[h]) ((Conn[h])*S) = (Curv[h])*S + (-1:ℝ)^1 • ((Conn[h])*(Der[h]) S) at hW
  have he : (-1:ℝ) * (-1) = 1 := by norm_num
  rw [map_smul,hW,hβ₀,zero_add,pow_one,hr,smul_smul,he,one_smul]
  exact (sub_eq_zero.mp hC₀).symm

#print axioms hw23ActualBookMovingPrimitiveFold_ordinaryD
#print axioms hw23ActualBookMovingPrimitive_exact
end CannasHarness.HW23
