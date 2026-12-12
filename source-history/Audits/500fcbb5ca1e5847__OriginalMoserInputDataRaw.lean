import CannasHarness.Chapter07ActualOriginalMoserData

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07ActualOriginalMoserData
open CannasHarness.Smooth.Ch07ActualManifoldTimeDerivative

/-- Independent original public-facing input shape: the smooth
symplectic family is cohomologous to the original reference form.
All native mutually compatible pre-flow data follow at once. -/
theorem OriginalMoserInputDataRaw {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ,F) ∞ M] [T2Space M] [CompactSpace M]
    (w₀ : SymplecticForm F M) (w : ℝ→Form F M 2) (hw₀ : w 0=w₀.form)
    (hw : Form.IsSmoothFamily w (Icc (0:ℝ) 1))
    (h : ∀t∈Icc (0:ℝ) 1,(w t).IsSymplectic ∧ Form.Cohomologous (k:=1) (w t) w₀.form) :
    ∃ a : ℝ→Form F M 1,Form.IsSmoothFamily a timeInterval ∧
      ∃ X : (t : ℝ)→(p : M)→TangentSpace 𝓘(ℝ,F) p,
        (∀t∈timeInterval,(w t-w₀.form).IsExteriorDerivative (a t)) ∧
        (∀t∈timeInterval,(manifoldTimeDerivative timeInterval w t).IsExteriorDerivative
          (manifoldTimeDerivative timeInterval a t)) ∧
        (∀t∈timeInterval,∀p : M,∀v : F,Form.eval₂ (w t) p (X t p) v=
          -Form.eval₁ (manifoldTimeDerivative timeInterval a t) p v) ∧
        ∀p : M,ContDiffOn ℝ ∞ (fun z : ℝ×F=>
          let q := (chartAt F p).symm z.2
          (show F→L[ℝ]F from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (chartAt F p) q) (X z.1 q))
          (timeInterval×ˢ(chartAt F p).target) := by
  have h' : ∀t∈timeInterval,(w t).IsSymplectic∧Form.Cohomologous (k:=1) (w t) (w 0) := by
    rw [hw₀]
    exact h
  obtain ⟨d⟩ := exists_actual_original_moser_data w hw h'
  refine ⟨d.primitive,d.primitive_smooth,d.field,?_,?_,?_,d.field_chart_smooth⟩
  · simpa only [hw₀] using d.primitive_exact
  · simpa only [d.forcing_is_time_derivative] using d.forcing_exact
  · simpa only [d.forcing_is_time_derivative] using d.signed_equation

#print axioms OriginalMoserInputDataRaw
