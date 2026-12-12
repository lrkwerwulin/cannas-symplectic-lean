import CannasHarness.Chapter11SphereRadialPotential
import CannasHarness.Chapter11SymplectizationNative

/-! # Cannas's explicit sphere symplectization comparison
Print64/PDF72:b003–b007. The actual global radial native diffeomorphism,
the literal log squared radius, and the exact standard-form comparison
are combined. Generic Proposition11.2 is reused, not counted again.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch11SphereSymplectizationComplete
open Ch11SphereRadialDiffeomorph Ch11SphereRadialPotential Ch11StandardSphereComplete
  Ch11PullbackNaturalityScoped Ch11LinearContactPotential Ch11SphereCoordinateComplex
local instance dimFact (n : ℕ) : Fact (Module.finrank ℝ (ReebSphereAmbient n) = (2*n+1)+1) :=
  ⟨by simp [ReebSphereAmbient]⟩
local instance productCharts (n : ℕ) : ChartedSpace (Model n × ℝ) (ReebUnitSphere n × ℝ) := by
  change ChartedSpace (ModelProd (Model n) ℝ) (ReebUnitSphere n × ℝ)
  infer_instance
local instance modelProductSelf (n : ℕ) : ChartedSpace (Model n × ℝ) (Model n × ℝ) := chartedSpaceSelf _
local instance productSmooth (n : ℕ) : IsManifold 𝓘(ℝ,Model n × ℝ) ∞ (ReebUnitSphere n × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,Model n)) (I' := 𝓘(ℝ,ℝ)) (ReebUnitSphere n) ℝ

theorem sigma_smooth (n : ℕ) : Form.IsSmooth (reebSphereAmbientForm n) := by
  rw [ambientForm_eq_potential]
  exact potential_smooth _

/-- The comparison two-form is natively symplectic. The earlier generic
Proposition11.2 is used on the now-proved actual standard sphere form. -/
theorem sphere_primitive_isSymplectic (n : ℕ) :
    Form.IsSymplectic (Form.exteriorDerivative (primitive n)) := by
  have h := Ch11SymplectizationNative.proposition11_2 (sphereAlpha n) (standardSphereContactForm n)
  exact h

/-- Native actual d(e^tau pi*alpha) is the radial pullback of d sigma. -/
theorem radial_standard_form_identity (n : ℕ) :
    Form.exteriorDerivative (primitive n) =
      Form.pullback (outward n) (Form.exteriorDerivative (reebSphereAmbientForm n)) := by
  rw [← outward_pullback_sigma]
  funext pt
  exact exteriorDerivative_pullback_real (outward n) (outward_smooth n)
    (reebSphereAmbientForm n) (sigma_smooth n) pt

/-- d sigma is literally the printed standard sum dX_i wedge dY_i,
verified as a native actual two-form, not an abstract supplied model. -/
theorem standard_form_coordinate_eval (n : ℕ) (p u v : ReebSphereAmbient n) :
    Form.eval₂ (Form.exteriorDerivative (reebSphereAmbientForm n)) p u v =
      ∑ i : Fin (n+1), (u (xIndex n i)*v (yIndex n i)-u (yIndex n i)*v (xIndex n i)) := by
  rw [ambientForm_eq_potential]
  exact (potential_exterior _ (complexOperator_skew n) p u v).trans (complexOperator_pair n u v)

/-- The printed explicit radial comparison, in one native result: the
source is symplectic, its two-form is the exact radial standard pullback,
and the inverse time coordinate is exactly log of the squared radius. -/
theorem sphere_symplectization_comparison (n : ℕ) :
    Form.IsSymplectic (Form.exteriorDerivative (primitive n)) ∧
    Form.exteriorDerivative (primitive n) = Form.pullback (outward n)
      (Form.exteriorDerivative (reebSphereAmbientForm n)) ∧
    (∀ pt : ReebUnitSphere n × ℝ, (sphereRadialDiffeomorph n pt).val =
      Real.exp (pt.2/2) • pt.1.val) ∧
    ∀ v : punctured n, ((sphereRadialDiffeomorph n).symm v).2 = Real.log (‖v.val‖^2) :=
  ⟨sphere_primitive_isSymplectic n,radial_standard_form_identity n,fun _ => rfl,log_squared_radius n⟩

#print axioms sphere_symplectization_comparison
#print axioms standard_form_coordinate_eval
end CannasHarness.Smooth.Ch11SphereSymplectizationComplete
