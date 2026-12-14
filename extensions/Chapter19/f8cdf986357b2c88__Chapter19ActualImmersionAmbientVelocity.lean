import CannasHarness.Chapter19ActualConstraintChartCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! An actual ambient-curve derivative lies in the native tangent image
when the curve is locally contained in a genuine smooth embedded subset.
Intrinsic differentiability is obtained, not assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch19ActualConstraint
open Ch19ActualFamily

section ActualCoordinateRecovery

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Recover the velocity of a literal continuous source track from the
differentiable observed track. The finite-dimensional left inverse is
constructed from injection, and applied before the native local IFT. -/
theorem actual_chart_coordinate_velocity_of_injective_derivative
    {B : H → E} {x : H} {η : ℝ → H} {γ : ℝ → E} {s : ℝ} {v : E}
    (hB : ContDiffAt ℝ ∞ B x) (hD : Function.Injective (fderiv ℝ B x))
    (hη : ContinuousAt η s) (hbase : η s = x)
    (hEq : (B ∘ η) =ᶠ[𝓝 s] γ) (hγ : HasDerivAt γ v s) :
    ∃ w : H, HasDerivAt η w s ∧ fderiv ℝ B x w = v := by
  let D := fderiv ℝ B x
  letI : FiniteDimensional ℝ H := FiniteDimensional.of_injective D.toLinearMap hD
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  obtain ⟨L₀, hL₀⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hD)
  let L : E →L[ℝ] H := L₀.toContinuousLinearMap
  let ψ := L ∘ B
  let Id := ContinuousLinearEquiv.refl ℝ H
  have hLD : L.comp D = (Id : H →L[ℝ] H) := by
    ext u
    exact congrArg (fun P : H →ₗ[ℝ] H => P u) hL₀
  have hψ : HasStrictFDerivAt ψ (Id : H →L[ℝ] H) x :=
    (L.hasStrictFDerivAt.comp x (hB.hasStrictFDerivAt (by simp))).congr_fderiv hLD
  let inv := hψ.localInverse ψ Id x
  have hInv : HasFDerivAt inv (Id.symm : H →L[ℝ] H) (ψ x) :=
    hψ.to_localInverse.hasFDerivAt
  have hLG : HasDerivAt (L ∘ γ) (L v) s := L.hasFDerivAt.comp_hasDerivAt s hγ
  have hEq₀ : ψ x = (L ∘ γ) s := by
    have h := hEq.self_of_nhds
    change B (η s) = γ s at h
    rw [hbase] at h
    exact congrArg L h
  have hrec : HasDerivAt (inv ∘ (L ∘ γ)) (L v) s := by
    have hc := hInv.comp_hasDerivAt_of_eq s hLG hEq₀
    exact hc
  have hNear : ∀ᶠ e in 𝓝 s, inv (ψ (η e)) = η e := by
    have ht : Tendsto η (𝓝 s) (𝓝 x) := hbase ▸ hη
    exact ht.eventually hψ.eventually_left_inverse
  have hηrec : η =ᶠ[𝓝 s] inv ∘ (L ∘ γ) := by
    filter_upwards [hNear, hEq] with e he heq
    change B (η e) = γ e at heq
    change η e = inv (L (γ e))
    change inv (L (B (η e))) = η e at he
    rw [← heq]
    exact he.symm
  have hη' := hrec.congr_of_eventuallyEq hηrec
  have hB' := (hB.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq s hη' hbase.symm
  exact ⟨L v, hη', (hB'.congr_of_eventuallyEq hEq.symm).unique hγ⟩

end ActualCoordinateRecovery

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {S : Set (Config n)} [ChartedSpace H S] [IsManifold 𝓘(ℝ,H) ∞ S]
local notation "IChart" => 𝓘(ℝ,H)
local notation "C" => 𝓘(ℝ, Config n)

theorem actual_chart_inclusion_derivative_injective (p x : S)
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n))
    (hx : x ∈ (chartAt H p).source) (hImm : Function.Injective (tangentInclusion (H := H) x)) :
    Function.Injective (fderiv ℝ (chartInclusion p) (chartAt H p x)) := by
  let e := chartAt H p
  have he := mdifferentiable_chart (I := IChart) p
  have hx' : e x ∈ e.target := e.map_source hx
  have hsymm := he.mdifferentiableAt_symm hx'
  have hval : MDifferentiableAt IChart C (Subtype.val : S → Config n) x :=
    (hS.mdifferentiable (by simp)).mdifferentiableAt
  let D : H →L[ℝ] H := mfderiv IChart IChart e.symm (e x)
  have hpoint (u : H) :
      fderiv ℝ (chartInclusion p) (e x) u = tangentInclusion (H := H) x (D u) := by
    have hp := mfderiv_comp_apply_of_eq (e x) hval hsymm (e.left_inv hx) u
    rw [mfderiv_eq_fderiv] at hp
    exact hp
  have hDin : Function.Injective D := he.symm.mfderiv_injective hx'
  intro u w huw
  apply hDin
  apply hImm
  rw [← hpoint u, ← hpoint w]
  exact huw

/-- For the original ambient curve, genuine containment in the original
subtype on a parameter neighborhood is enough. The continuous corestriction
is obtained from the inherited topology and made differentiable in its
actual atlas via the previous coordinate-recovery construction. -/
theorem actual_ambient_velocity_mem_native_tangent (x : S) {γ : ℝ → Config n}
    {s : ℝ} {v : Config n}
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n))
    (hImm : Function.Injective (tangentInclusion (H := H) x))
    (h0 : γ s = x.val) (hmem : ∀ᶠ e in 𝓝 s, γ e ∈ S) (hd : HasDerivAt γ v s) :
    v ∈ Set.range (tangentInclusion (H := H) x : H → Config n) := by
  classical
  let lift := fun e : ℝ => if h : γ e ∈ S then (⟨γ e,h⟩ : S) else x
  have heq : (fun e => (lift e).val) =ᶠ[𝓝 s] γ := by
    filter_upwards [hmem] with e he
    simp [lift, he]
  have hLift0 : lift s = x := Subtype.ext (heq.self_of_nhds.trans h0)
  have hLift : ContinuousAt lift s :=
    (IsInducing.subtypeVal.continuousAt_iff).2 (hd.continuousAt.congr_of_eventuallyEq heq)
  let e := chartAt H x
  let η := fun e' => e (lift e')
  have hx : x ∈ e.source := mem_chart_source H x
  have hsrc : e.source ∈ 𝓝 (lift s) := hLift0 ▸ e.open_source.mem_nhds hx
  have hη : ContinuousAt η s := (e.continuousOn.continuousAt hsrc).comp hLift
  have hη₀ : η s = e x := congrArg e hLift0
  have hEq : chartInclusion x ∘ η =ᶠ[𝓝 s] γ := by
    filter_upwards [hLift.eventually hsrc, heq] with ε hε he'
    change (chartInclusion x) (e (lift ε)) = γ ε
    change (e.symm (e (lift ε))).val = _
    rw [e.left_inv hε]
    exact he'
  have hB : ContDiffAt ℝ ∞ (chartInclusion x) (e x) :=
    (constraint_chart_inclusion_smooth x hS).contDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have hB' := actual_chart_inclusion_derivative_injective x x hS hx hImm
  obtain ⟨w, _, hw⟩ := actual_chart_coordinate_velocity_of_injective_derivative hB hB' hη hη₀ hEq hd
  rw [← chart_inclusion_actual_tangent_range x x hS hx]
  exact ⟨w, hw⟩

#print axioms actual_chart_coordinate_velocity_of_injective_derivative
#print axioms actual_chart_inclusion_derivative_injective
#print axioms actual_ambient_velocity_mem_native_tangent

end CannasHarness.Ch19ActualConstraint
