import CannasHarness.CodexAIGCChapter30NativeCartanSphereBoundaryContinuity

/-! Actual higher-dimensional shrinking weighted boundary integral,
with the negative sign of the native primitive separated from the
opposite sign for a punctured domain's inner boundary. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000

noncomputable section
open scoped Manifold ContDiff Topology BigOperators
open Metric Set Filter MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCartanBoundary

variable {m : ℕ}

theorem ambientForm_smooth_continuous {k : ℕ} (A : Form (Model (m+1)) (Model (m+1)) k)
    (hA : A.IsSmooth) : Continuous (fun x => (show NativeAlt (Model (m+1)) k from A x)) := by
  let E := Model (m+1)
  have h := (hA (0 : E)).continuousOn
  have he : Form.inChart A (0 : E) = (fun x => (show NativeAlt E k from A x)) := by
    funext y
    unfold Form.inChart Form.pullback
    rw [chartAt_self_eq,OpenPartialHomeomorph.refl_symm]
    change (show NativeAlt E k from A y).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) y) = A y
    rw [mfderiv_id]
    rfl
  rw [chartAt_self_eq,OpenPartialHomeomorph.refl_target,continuousOn_univ,he] at h
  exact h

theorem radialBoundary_integral_zeroRadius (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (A : AmbientEvenForms m) :
    sphereOrientedIntegral (sphereFormRegrade (radialBoundaryForm w A 0)) =
      -ambientZeroCoeff A * ((2*Real.pi)^(m+1) / ∏ i, (w i : ℝ)) := by
  have hRegrade {k l : ℕ} (e : k=l) (c : ℝ) (B : Form (SphereModel m) (Sphere m) k) :
      regradeForm e (c • B) = c • regradeForm e B := by
    subst l
    rfl
  rw [radialBoundaryForm_zero]
  unfold sphereFormRegrade sphereOrientedIntegral
  rw [hRegrade,sphereOrientedDensity_smul]
  rw [show (fun q => ((-ambientZeroCoeff A) • sphereOrientedDensity
      (regradeForm (by omega : 2*m+1=m*2+1) (sphereAngularTop w))) q) =
    (fun q => (-ambientZeroCoeff A) * sphereOrientedDensity
      (sphereFormRegrade (sphereAngularTop w)) q) from rfl,integral_const_mul]
  rw [sphereAngular_ordinaryIntegral w hw]

/-- Under the literal adjacent Cartan coefficient equations, the
specific primitive used in the boundary theorem differentiates to the
top coefficient on the actual open moving locus. -/
theorem shrinkingPrimitive_derivative_top (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (α : NativeEvenInvariantForms (blockAction w))
    (hα : NativeEvenCartanEquations (blockAction w) (m+1) α) :
    invariantSmoothD (2*m+1)
      (nativeLocalizationCandidate (connection w hw) (fun k => (blockAction w).movingRestrict (α k)) m) =
        (blockAction w).movingRestrict (α (m+1)) := by
  have hdim := model_finrank (m+1)
  exact nativeLocalization_top_exact (connection w hw) m hdim
    (blockAction w).movingAction_generator_ne_zero _ ((blockAction w).movingRestrict_evenCartanEquations (m+1) α hα)

/-- Ordinary integral of the literal negative Cartan primitive on the
sphere of radius r, parametrized with the outward orientation. At
nonpositive parameters the function is extended by zero; only the
positive-sided germ is used. -/
def outwardShrinkingPrimitiveIntegral (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (α : NativeEvenInvariantForms (blockAction w)) (r : ℝ) : ℝ :=
  if hr : 0 < r then
    sphereOrientedIntegral (sphereFormRegrade
      (Form.pullback (E := SphereModel m) (sphereRadialMoving w hw hr)
        (nativeLocalizationCandidate (connection w hw)
          (fun k => (blockAction w).movingRestrict (α k)) m).val))
  else 0

/-- The negative sign is the actual sign of the prior Cartan
primitive, evaluated using the true outward orientation of the
shrinking spheres. All positive geometric degrees vanish in the
limit; no uniform comparison hypothesis is manufactured. -/
theorem outwardShrinkingPrimitiveIntegral_tendsto (w : Fin (m+1) → ℤ)
    (hw : ∀ i, w i ≠ 0) (α : NativeEvenInvariantForms (blockAction w)) :
    Tendsto (outwardShrinkingPrimitiveIntegral w hw α) (𝓝[>] (0:ℝ))
      (𝓝 (-ambientZeroCoeff (fun k => (α k).val) *
        ((2*Real.pi)^(m+1) / ∏ i, (w i : ℝ)))) := by
  let A : AmbientEvenForms m := fun k => (α k).val
  let B := radialBoundaryForm w A
  have hA k := ambientForm_smooth_continuous (A k) (α k).property.1
  have h := radialBoundaryForm_chartContinuous w hw A hA
  have hO := sphereOrientedIntegral_family_continuous
    (sphereChartContinuous_regrade (by omega : 2*m+1=m*2+1) h)
  have ht : Tendsto (fun r => sphereOrientedIntegral (sphereFormRegrade (B r)))
      (𝓝[>] (0:ℝ)) (𝓝 (sphereOrientedIntegral (sphereFormRegrade (B 0)))) :=
    hO.continuousAt.continuousWithinAt
  rw [radialBoundary_integral_zeroRadius w hw A] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [outwardShrinkingPrimitiveIntegral,dif_pos (show (0 : ℝ) < r from hr),sphereRadialMoving_pullback_primitive]

/-- Reversing the sphere orientation (as for an inner boundary)
therefore yields the positive residue. The local model and nonzero
signed integer weights are actual inputs. This is not an ambient
linearization theorem or a statement of global localization. -/
theorem inwardShrinkingPrimitiveIntegral_tendsto (w : Fin (m+1) → ℤ)
    (hw : ∀ i, w i ≠ 0) (α : NativeEvenInvariantForms (blockAction w)) :
    Tendsto (fun r => -outwardShrinkingPrimitiveIntegral w hw α r) (𝓝[>] (0:ℝ))
      (𝓝 (ambientZeroCoeff (fun k => (α k).val) *
        ((2*Real.pi)^(m+1) / ∏ i, (w i : ℝ)))) := by
  simpa only [neg_mul,neg_neg] using (outwardShrinkingPrimitiveIntegral_tendsto w hw α).neg

end CannasHarness.Smooth.NativeCartanBoundary
