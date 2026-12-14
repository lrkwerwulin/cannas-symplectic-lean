import CannasHarness.Chapter19ActualPositionLinearTiltGenericity

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped ContDiff Topology
open CannasHarness.Smooth.Ch19PositionOnly

namespace CannasRawPositionOnly
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def literalEquation (F : E → ℝ) (γ : ℝ → E) (a b : ℝ) : Prop :=
  let v := fun t => derivWithin γ (Icc a b) t
  ∀ t ∈ Ioo a b, HasDerivWithinAt
    (fun s => fderiv ℝ (fun w : E => (fun z : E × E => F z.1) (γ s,w)) (v s))
    (fderiv ℝ (fun x : E => (fun z : E × E => F z.1) (x,v t)) (γ t)) (Icc a b) t

theorem literal_critical_set_iff {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) {a b : ℝ} (hab : a < b) {γ : ℝ → E}
    (hg : ContDiffOn ℝ ∞ γ (Icc a b)) (hm : MapsTo γ (Icc a b) U) :
    literalEquation F γ a b ↔ ∀ t ∈ Icc a b, fderiv ℝ F (γ t) = 0 := by
  have he := actual_eulerLagrange_iff_critical_set hU (contDiffOn_infty.mp hF 1) hab hg.continuousOn hm
  exact ⟨fun h t ht => (he.mp h ht).2,fun h => he.mpr (fun t ht => ⟨hm ht,h t ht⟩)⟩

theorem literal_constant_path_endpoints {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) (hiso : IsDiscrete {x ∈ U | fderiv ℝ F x = 0})
    {a b : ℝ} (hab : a < b) (p q : E) :
    (∃ γ : ℝ → E, γ a = p ∧ γ b = q ∧ ContDiffOn ℝ ∞ γ (Icc a b) ∧
      MapsTo γ (Icc a b) U ∧ literalEquation F γ a b) ↔
        p = q ∧ p ∈ U ∧ fderiv ℝ F p = 0 :=
  actual_positionOnly_endpoints_iff hU (contDiffOn_infty.mp hF 1) hiso hab p q

private def actualGood (U : Set E) (F : E → ℝ) : Set (E →L[ℝ] ℝ) :=
  {ℓ | ∀ x ∈ U, fderiv ℝ (fun y => F y - ℓ y) x = 0 →
    Bijective (fderiv ℝ (fderiv ℝ (fun y => F y - ℓ y)) x)}

private theorem actualGood_eq (U : Set E) (F : E → ℝ) :
    actualGood U F = {ℓ : E →L[ℝ] ℝ | MorseOn U (linearTilt F ℓ)} := by
  ext ℓ
  exact ⟨fun h x hx => h x hx.1 hx.2,fun h x hx hzero => h x ⟨hx,hzero⟩⟩

variable [FiniteDimensional ℝ E]

theorem literal_generic_linear_parameters
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    (μ : Measure (E →L[ℝ] ℝ)) [IsAddHaarMeasure μ] {U : Set E}
    (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    IsGδ (actualGood U F) ∧ Dense (actualGood U F) ∧
      (∀ᵐ ℓ ∂μ, ℓ ∈ actualGood U F) := by
  rw [actualGood_eq]
  exact actual_Morse_tilt_parameters_full_dense_Gdelta μ hU (contDiffOn_infty.mp hF 2)

theorem literal_small_perturbation {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) (ε : ℝ) (hε : 0 < ε) :
    ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ < ε ∧ IsDiscrete {x ∈ U | fderiv ℝ (fun y => F y - ℓ y) x = 0} := by
  have hF₂ : ContDiffOn ℝ 2 F U := contDiffOn_infty.mp hF 2
  obtain ⟨ℓ,hn,hm⟩ := arbitrarily_small_actual_Morse_tilts hU hF₂ hε
  exact ⟨ℓ,hn,criticalSet_isDiscrete_of_MorseOn hU (linearTilt_contDiffOn hF₂ ℓ) hm⟩

theorem literal_generic_paths_are_constant
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    (μ : Measure (E →L[ℝ] ℝ)) [IsAddHaarMeasure μ] {U : Set E}
    (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ∀ᵐ ℓ ∂μ, IsDiscrete {x ∈ U | fderiv ℝ (fun y => F y - ℓ y) x = 0} ∧
      ∀ {a b : ℝ}, a < b → ∀ γ : ℝ → E, ContDiffOn ℝ ∞ γ (Icc a b) →
        MapsTo γ (Icc a b) U → literalEquation (fun y => F y - ℓ y) γ a b →
          EqOn γ (fun _ => γ a) (Icc a b) := by
  filter_upwards [ae_actual_tilt_has_only_constant_trajectories μ hU (contDiffOn_infty.mp hF 2)]
    with ℓ h
  exact ⟨h.1,fun hab γ hg hm he => h.2 hab γ hg.continuousOn hm he⟩

#print axioms literal_critical_set_iff
#print axioms literal_constant_path_endpoints
#print axioms literal_generic_linear_parameters
#print axioms literal_small_perturbation
#print axioms literal_generic_paths_are_constant

end CannasRawPositionOnly
