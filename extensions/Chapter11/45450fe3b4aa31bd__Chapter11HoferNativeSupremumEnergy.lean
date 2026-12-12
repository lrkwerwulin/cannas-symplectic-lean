import CannasHarness.Chapter11HoferNativeZeroEnergyConstancy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Actual Hofer cutoff supremum on an oriented open plane-model
domain. The statements concern given cylindrical CR data and do not
construct a pseudo-holomorphic plane or prove orbit existence. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open scoped ContDiff Manifold ENNReal
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- A smooth real cutoff valued in [0,1] with nonnegative derivative
on all of the real line. In particular no cutoff is supplied to the
global positivity theorem. -/
structure AdmissibleHoferCutoff where
  toFun : ℝ→ℝ
  smooth : ContDiff ℝ ∞ toFun
  lower : ∀ x, 0≤toFun x
  upper : ∀ x, toFun x≤1
  deriv_nonneg : ∀ x, 0≤deriv toFun x

private def modelStrictCutoff (x : ℝ) : ℝ :=
  (1+Real.exp (-x))⁻¹

private theorem modelStrictCutoff_smooth : ContDiff ℝ ∞ modelStrictCutoff := by
  have hExp : ContDiff ℝ ∞ (fun x : ℝ=>Real.exp (-x)) :=
    Real.contDiff_exp.comp contDiff_id.neg
  exact (contDiff_const.add hExp).inv (fun _=>by positivity)

private theorem modelStrictCutoff_pos (x : ℝ) : 0<modelStrictCutoff x := by
  unfold modelStrictCutoff
  positivity

private theorem modelStrictCutoff_upper (x : ℝ) : modelStrictCutoff x<1 := by
  exact inv_lt_one_of_one_lt₀ ((lt_add_iff_pos_right (1:ℝ)).mpr (Real.exp_pos _))

private theorem modelStrictCutoff_deriv_pos (x : ℝ) : 0<deriv modelStrictCutoff x := by
  have hE : HasDerivAt (fun t : ℝ=>Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg' x).exp
  have hD : HasDerivAt modelStrictCutoff
      (-(-Real.exp (-x))/(1+Real.exp (-x))^2) x :=
    (hE.const_add 1).inv (by positivity)
  rw [hD.deriv, neg_neg]
  positivity

/-- A bona fide admissible cutoff whose two coefficients are strictly
positive at every finite coordinate. -/
def strictHoferCutoff : AdmissibleHoferCutoff where
  toFun := modelStrictCutoff
  smooth := modelStrictCutoff_smooth
  lower := fun x=>(modelStrictCutoff_pos x).le
  upper := fun x=>(modelStrictCutoff_upper x).le
  deriv_nonneg := fun x=>(modelStrictCutoff_deriv_pos x).le

theorem strictHoferCutoff_strict (x : ℝ) :
    0<strictHoferCutoff.toFun x ∧ 0<deriv strictHoferCutoff.toFun x :=
  ⟨modelStrictCutoff_pos x,modelStrictCutoff_deriv_pos x⟩

/-- Supremum of cutoff integrals, in extended nonnegative reals.
At the cylindrical CR data with tame J under discussion these
densities are nonnegative, so there is no clipping discrepancy. -/
def actualOpenDomainHoferEnergy
    (α : Form E M 1) (u : P→M) (a : P→ℝ) (U : Set P) : ℝ≥0∞ :=
  ⨆ c : AdmissibleHoferCutoff,
    ∫⁻ x in U, ENNReal.ofReal (actualHoferDensity α u a c.toFun x) ∂volume

/-- The actual admissible cutoff supremum can vanish only for a
constant pair on an open preconnected source. -/
theorem actual_hofer_supremum_zero_constant_on_preconnected
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (u : P→M)
    {U : Set P} (hU : IsOpen U) (hconn : IsPreconnected U) (hu : ContMDiffOn IP IE ∞ u U)
    (a : P→ℝ) (ha : ContDiffOn ℝ ∞ a U)
    (hCR : ∀ z∈U, CylindricalCRAt α R (J (u z)) u a z)
    (hJ0 : ∀ p, J p 0=0)
    (hJ : ∀ p v, Form.eval₁ α p v=0 → v≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (h0 : actualOpenDomainHoferEnergy α u a U=0) :
    ∀ x∈U,∀ y∈U, a x=a y ∧ u x=u y := by
  have hLe :
      (∫⁻ x in U, ENNReal.ofReal (actualHoferDensity α u a strictHoferCutoff.toFun x) ∂volume) ≤
        actualOpenDomainHoferEnergy α u a U := by
    exact le_iSup (fun c : AdmissibleHoferCutoff =>
      ∫⁻ x in U, ENNReal.ofReal (actualHoferDensity α u a c.toFun x) ∂volume) strictHoferCutoff
  rw [h0] at hLe
  exact actual_hofer_zero_cutoff_integral_constant_on_preconnected α hα R hR J u hU hconn hu
    a strictHoferCutoff.toFun ha strictHoferCutoff.smooth hCR
    (fun z _=>(strictHoferCutoff_strict (a z)).1)
    (fun z _=>(strictHoferCutoff_strict (a z)).2) hJ0 hJ
    (le_antisymm hLe (by positivity))

/-- A nonconstant given cylindrical CR map has strictly positive
actual Hofer energy. No cutoff or energy sign is supplied. -/
theorem actual_hofer_supremum_positive_of_nonconstant
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (u : P→M)
    {U : Set P} (hU : IsOpen U) (hconn : IsPreconnected U) (hu : ContMDiffOn IP IE ∞ u U)
    (a : P→ℝ) (ha : ContDiffOn ℝ ∞ a U)
    (hCR : ∀ z∈U, CylindricalCRAt α R (J (u z)) u a z)
    (hJ0 : ∀ p, J p 0=0)
    (hJ : ∀ p v, Form.eval₁ α p v=0 → v≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hNC : ∃ x∈U,∃ y∈U, (a x,u x)≠(a y,u y)) :
    0<actualOpenDomainHoferEnergy α u a U := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hNC
  refine pos_iff_ne_zero.mpr fun h0=>hxy ?_
  have h := actual_hofer_supremum_zero_constant_on_preconnected α hα R hR J u hU hconn hu
    a ha hCR hJ0 hJ h0 x hx y hy
  exact Prod.ext h.1 h.2

#print axioms strictHoferCutoff_strict
#print axioms actual_hofer_supremum_zero_constant_on_preconnected
#print axioms actual_hofer_supremum_positive_of_nonconstant
end CannasHarness.Smooth.Ch11HoferEnergy
