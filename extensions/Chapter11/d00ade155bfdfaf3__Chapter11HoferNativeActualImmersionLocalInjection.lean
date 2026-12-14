import CannasHarness.Chapter11HoferNativeActualBishopBoundaryLocalInjection
import CannasHarness.Chapter11HoferNativeActualCommonTargetDifference

/-! Actual local injection of a lifted immersion, without
pretending its two-dimensional derivative is onto. A finite
dimensional continuous left inverse supplies the real observation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8600000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeBubble Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem native_hofer_actual_immersed_real_parameter_map_locally_injective
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : P→V} {x : P} (hf : ContDiffAt ℝ ∞ f x)
    {A : P→L[ℝ]V} (hA : HasFDerivAt f A x) (hI : Injective A) :
    ∃ U : Set P,IsOpen U ∧ x∈U ∧ InjOn f U := by
  obtain ⟨B,hB⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hI)
  let L : V→L[ℝ]P := ⟨B,LinearMap.continuous_of_finiteDimensional B⟩
  have hLeft : L.comp A=ContinuousLinearMap.id ℝ P := by
    apply ContinuousLinearMap.ext
    intro z
    exact congrArg (fun D : P→ₗ[ℝ]P=>D z) hB
  have hObs : ContDiffAt ℝ ∞ (L∘f) x := L.contDiff.contDiffAt.comp x hf
  have hD : HasFDerivAt (L∘f) (ContinuousLinearEquiv.refl ℝ P).toContinuousLinearMap x := by
    change HasFDerivAt (L∘f) (ContinuousLinearMap.id ℝ P) x
    rw [←hLeft]
    exact L.hasFDerivAt.comp x hA
  obtain ⟨U,hU,hx,hK⟩ :=
    native_hofer_actual_invertible_strict_real_derivative_gives_open_local_injectivity
      (hObs.hasStrictFDerivAt' hD (by simp))
  exact ⟨U,hU,hx,fun _ hz _ hw he=>hK hz hw (congrArg L he)⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => ModelWithCorners.prod IR IE
local notation "V" => (ℝ×E)

theorem native_hofer_actual_lifted_disk_immersion_locally_injective
    (a : P→ℝ) (u : P→M) (x : P)
    (ha : ContDiffAt ℝ ∞ a x) (hu : ContMDiffAt IP IE ∞ u x)
    (hI : Injective (mfderiv IP IV (fun z=>(a z,u z)) x)) :
    ∃ U : Set P,IsOpen U ∧ x∈U ∧ InjOn (fun z=>(a z,u z)) U := by
  let χ := extChartAt IE (u x)
  let g := nativeHoferActualLiftInFixedChart (E:=E) (u x) a u
  have hχ : ContMDiffAt IE IE ∞ χ (u x) := contMDiffAt_extChartAt
  have hG : ContDiffAt ℝ ∞ g x :=
    ha.prodMk ((hχ.comp x hu).contDiffAt)
  have hd := native_hofer_actual_lift_in_true_meeting_chart_derivative a u x (u x) rfl
    (ha.differentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
  obtain ⟨U,hU,hx,hInj⟩ := native_hofer_actual_immersed_real_parameter_map_locally_injective hG hd hI
  refine ⟨U,hU,hx,?_⟩
  intro z hz w hw he
  exact hInj hz hw (congrArg (fun q : ℝ×M=>(q.1,χ q.2)) he)

#print axioms native_hofer_actual_immersed_real_parameter_map_locally_injective
#print axioms native_hofer_actual_lifted_disk_immersion_locally_injective
end CannasHarness.Smooth.Ch11HoferNativeIntersection
