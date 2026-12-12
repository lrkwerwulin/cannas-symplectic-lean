import CannasHarness.Chapter05ActualBilliardArea
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasActualAreaRaw
open CannasHarness.Smooth
open Ch05GeneratedAreaCalculus Ch05ActualChordGenerating Ch05NegativeChordDifferential
open Ch05ActualBilliardArea Ch05NativeArclengthCharts Ch05OriginalChiAnnulus Ch05OriginalChiCircle
variable (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
variable (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
variable (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1) (hId : BookOneTurnIdentification χ)
local notation "F" => actualLocalReturn K hK hs χ hχ hb hu hp hId
local notation "A" => chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId

theorem raw_actual_return_generating_components (ci co : ℝ) (x : ℝ × ℝ)
    (hx : x ∈ (arclengthChart ci).source) (ht : A (arclengthChart ci x) ∈ (arclengthChart co).target) :
    χ x.1 ≠ χ (F ci co x).1 ∧
      ch05ChordComponent χ x.1 (F ci co x).1 (deriv χ x.1) = x.2 ∧
      ch05ChordComponent χ x.1 (F ci co x).1 (deriv χ (F ci co x).1) = (F ci co x).2 :=
  actual_local_return_chord_components K hK hs χ hχ hb hu hp hId ci co x hx ht

theorem raw_literal_negative_chord_actual_derivatives (ci co : ℝ) (x : ℝ × ℝ)
    (hx : x ∈ (arclengthChart ci).source) (ht : A (arclengthChart ci x) ∈ (arclengthChart co).target) :
    HasDerivAt (fun t => ch05NegativeChord χ t (F ci co x).1) x.2 x.1 ∧
      HasDerivAt (fun t => ch05NegativeChord χ x.1 t) (-(F ci co x).2) (F ci co x).1 := by
  have hc := actual_local_return_chord_components K hK hs χ hχ hb hu hp hId ci co x hx ht
  constructor
  · simpa only [hc.2.1] using ch05NegativeChord_hasDerivAt_left χ x.1 (F ci co x).1 _
      (hχ.differentiable (by simp) _).hasDerivAt hc.1
  · simpa only [hc.2.2] using ch05NegativeChord_hasDerivAt_right χ x.1 (F ci co x).1 _
      (hχ.differentiable (by simp) _).hasDerivAt hc.1

include hχ in
theorem raw_full_actual_negative_chord_covector (p : ℝ × ℝ) (hn : χ p.1 ≠ χ p.2) (v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => ch05NegativeChord χ q.1 q.2) p v =
      ch05ChordComponent χ p.1 p.2 (deriv χ p.1) * v.1 - ch05ChordComponent χ p.1 p.2 (deriv χ p.2) * v.2 :=
  negativeChord_fderiv_formula χ hχ p hn v

-- Explicit SUPPORT-ONLY hypothesis audit. The concrete final test below
-- has no supplied primitive, generating relation, or smooth-map premise.
theorem raw_native_Schwarz_primitive_area (P Y W : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (hP : ContDiffAt ℝ ∞ P x) (hY : ContDiffAt ℝ ∞ Y x) (hW : ContDiffAt ℝ ∞ W x)
    (hprimitive : ∀ᶠ y in 𝓝 x, ∀ v : ℝ × ℝ,
      fderiv ℝ P y v = y.2 * v.1 - W y * fderiv ℝ Y y v) :
    ∀ v w : ℝ × ℝ, planeArea (fderiv ℝ (fun y => (Y y, W y)) x v)
      (fderiv ℝ (fun y => (Y y, W y)) x w) = planeArea v w :=
  planeArea_pullback_of_actual_primitive P Y W x hP hY hW hprimitive

-- Literal actual constructed map: no smoothness, twist, mixed Hessian,
-- generating identities, inverse, or primitive is an input.
include hχ hb hu hp hId in
theorem raw_actual_return_area_no_extra_premise (x : ℝ × ℝ) (hx : x.2 ∈ Ioo (-1 : ℝ) 1) :
    ∃ a : ℝ, x ∈ (arclengthChart (x.1 - 1 / 2)).source ∧
      A (arclengthChart (x.1 - 1 / 2) x) ∈ (arclengthChart (a - 1 / 2)).target ∧
      ContDiffAt ℝ ∞ (F (x.1 - 1 / 2) (a - 1 / 2)) x ∧
      ∀ v w : ℝ × ℝ, planeArea (fderiv ℝ (F (x.1 - 1 / 2) (a - 1 / 2)) x v)
        (fderiv ℝ (F (x.1 - 1 / 2) (a - 1 / 2)) x w) = planeArea v w :=
  actual_chi_billiard_preserves_area K hK hs χ hχ hb hu hp hId x hx

include hχ hb hu hp hId in
theorem raw_actual_jacobian_one (x : ℝ × ℝ) (hx : x.2 ∈ Ioo (-1 : ℝ) 1) :
    ∃ a : ℝ, let D := fderiv ℝ (F (x.1 - 1 / 2) (a - 1 / 2)) x
      (D (1, 0)).1 * (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2 = 1 := by
  obtain ⟨a, _, _, _, harea⟩ := actual_chi_billiard_preserves_area K hK hs χ hχ hb hu hp hId x hx
  exact ⟨a, by simpa [planeArea] using harea (1, 0) (0, 1)⟩

include hχ hb hu hp hId in
theorem raw_actual_differential_has_no_kernel (x : ℝ × ℝ) (hx : x.2 ∈ Ioo (-1 : ℝ) 1) :
    ∃ a : ℝ, ∀ v : ℝ × ℝ, fderiv ℝ (F (x.1 - 1 / 2) (a - 1 / 2)) x v = 0 → v = 0 := by
  obtain ⟨a, _, _, _, harea⟩ := actual_chi_billiard_preserves_area K hK hs χ hχ hb hu hp hId x hx
  refine ⟨a, ?_⟩
  intro v hv
  have h₁ := harea v (0, 1)
  have h₂ := harea v (1, 0)
  rw [hv] at h₁ h₂
  simp [planeArea] at h₁ h₂
  exact Prod.ext h₁.symm h₂

theorem raw_area_on_any_valid_smooth_actual_chart (ci co : ℝ) (x : ℝ × ℝ)
    (hx : x ∈ (arclengthChart ci).source) (ht : A (arclengthChart ci x) ∈ (arclengthChart co).target)
    (hsm : ContDiffAt ℝ ∞ (F ci co) x) :
    ∀ v w : ℝ × ℝ, planeArea (fderiv ℝ (F ci co) x v) (fderiv ℝ (F ci co) x w) = planeArea v w :=
  actual_local_return_area_from_smooth_chart K hK hs χ hχ hb hu hp hId ci co x hx ht hsm

#print axioms raw_actual_return_generating_components
#print axioms raw_literal_negative_chord_actual_derivatives
#print axioms raw_full_actual_negative_chord_covector
#print axioms raw_native_Schwarz_primitive_area
#print axioms raw_actual_return_area_no_extra_premise
#print axioms raw_actual_jacobian_one
#print axioms raw_actual_differential_has_no_kernel
#print axioms raw_area_on_any_valid_smooth_actual_chart
end CannasActualAreaRaw
