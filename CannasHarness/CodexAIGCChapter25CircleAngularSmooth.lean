import CannasHarness.CodexAIGCChapter25CircleGlobalGauge
import CannasHarness.CodexAIGCUnnumbered02CotangentNaturality

/-! §25.5, PDF168:b011–012: the global angular shift is a smooth closed
one-form. This verifies the lift-free extension of the printed formula. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch25Curvature
open Ch26TorusTranslation

local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "J" => 𝓡 1

/-- The literal global angular form on the native circle is smooth. -/
theorem nativeCircleAngleForm_isSmooth : angleForm.IsSmooth := by
  intro p y hy
  let e := chartAt C p
  let ι : Circle → ℂ := fun z => z
  let f : C → ℂ := ι ∘ e.symm
  letI ch25AngularSmoothDimension : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
    finrank_real_complex_fact'
  have hι : ContMDiff J 𝓘(ℝ,ℂ) ∞ ι := contMDiff_coe_sphere
  have he (x : C) (hx : x ∈ e.target) : ContMDiffAt J J ∞ e.symm x :=
    (contMDiffOn_chart_symm (I := J) x hx).contMDiffAt (e.open_target.mem_nhds hx)
  have hf : ContDiffAt ℝ ∞ f y := (hι.contMDiffAt.comp y (he y hy)).contDiffAt
  let K := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := C)
    (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hc := ((ContinuousLinearMap.mul ℝ ℂ).contDiff.contDiffAt.comp y
    (Complex.conjCLE.contDiff.contDiffAt.comp y hf)).clm_comp
      (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))
  have hd := (K.contDiff.contDiffAt.comp y
    ((contDiffAt_const (c := Complex.imCLM)).clm_comp hc))
  apply (hd.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [e.open_target.mem_nhds hy] with x hx
  have hm := mfderiv_comp x (hι.mdifferentiableAt (by simp))
    ((he x hx).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hm
  change fderiv ℝ f x = _ at hm
  ext v
  change (angleForm.inChart p x) v =
    (star (f x) * fderiv ℝ f x (v 0)).im
  rw [hm]
  rfl

variable {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

/-- The scalar gauge shift on the base is smooth for every smooth circle map. -/
theorem nativeCircleGaugeShift_isSmooth (h : C^∞⟮𝓘(ℝ,F), B; J, Circle⟯) :
    (Form.pullback (E := F) h angleForm).IsSmooth :=
  scalarOneForm_pullback_isSmooth h h.contMDiff angleForm nativeCircleAngleForm_isSmooth

/-- Its actual exterior derivative is identically zero, without an angle lift. -/
theorem nativeCircleGaugeShift_exteriorDerivative (h : C^∞⟮𝓘(ℝ,F), B; J, Circle⟯)
    (p : B) : Form.exteriorDerivative (Form.pullback (E := F) h angleForm) p = 0 := by
  rw [Ch02Cotangent.exteriorDerivative_pullback_real h h.contMDiff angleForm
    nativeCircleAngleForm_isSmooth p]
  have hz := nativeCircleAngleForm_isClosed (h p) (chartAt C (h p) (h p))
    ((chartAt C (h p)).map_source (mem_chart_source C (h p)))
  unfold Form.exteriorDerivative
  dsimp only
  rw [hz]
  ext v
  rfl

#print axioms nativeCircleAngleForm_isSmooth
#print axioms nativeCircleGaugeShift_isSmooth
#print axioms nativeCircleGaugeShift_exteriorDerivative
end CannasHarness.Smooth.Ch25Curvature
