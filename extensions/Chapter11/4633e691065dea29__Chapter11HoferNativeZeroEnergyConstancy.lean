import CannasHarness.Chapter11HoferNativePositiveLocalEnergy
import Mathlib.Topology.LocallyConstant.Basic

/-! Zero genuine cutoff energy forces constancy on a preconnected
source with true cylindrical Cauchy–Riemann and strict compatibility
conditions. This neither supplies a holomorphic curve nor asserts it
has finite energy. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open scoped ContDiff Manifold ENNReal
open Set Topology MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- Native zero derivative implies actual local constancy, using
a true injective target chart and a convex ball in the open source. -/
theorem actual_cylinder_mfderiv_zero_locally_constant
    (u : P→M) {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U)
    (hD : ∀ x∈U, mfderiv IP IE u x=0) :
    IsLocallyConstant (fun z : U=>u z) := by
  refine (IsLocallyConstant.iff_exists_open _).2 ?_
  intro z
  let z₀ : P := z.val
  let e := chartAt E (u z₀)
  let W := U∩u⁻¹'e.source
  have hW : IsOpen W := hu.continuousOn.isOpen_inter_preimage hU e.open_source
  have hzW : z₀∈W := ⟨z.property,mem_chart_source E (u z₀)⟩
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hW z₀ hzW
  let B := Metric.ball z₀ r
  have hB₀ : z₀∈B := Metric.mem_ball_self hr
  let F : P→E := e∘u
  have hUs (x : P) (hx : x∈B) : ContMDiffAt IP IE ∞ u x :=
    (hu x (hBall hx).1).contMDiffAt (hU.mem_nhds (hBall hx).1)
  have hEs (x : P) (hx : x∈B) : ContMDiffAt IE IE ∞ e (u x) := by
    have he := (hBall hx).2
    have hc : ContMDiffOn IE IE ∞ e e.source := contMDiffOn_chart
    exact (hc (u x) he).contMDiffAt (e.open_source.mem_nhds he)
  have hF (x : P) (hx : x∈B) : DifferentiableAt ℝ F x :=
    ((hEs x hx).comp x (hUs x hx)).contDiffAt.differentiableAt (by simp)
  have hFD (x : P) (hx : x∈B) : fderiv ℝ F x=0 := by
    have he := mfderiv_comp x ((hEs x hx).mdifferentiableAt (by simp))
      ((hUs x hx).mdifferentiableAt (by simp))
    rw [← mfderiv_eq_fderiv]
    change mfderiv IP IE (e∘u) x=0
    rw [he,hD x (hBall hx).1,ContinuousLinearMap.comp_zero]
    rfl
  refine ⟨Subtype.val ⁻¹' B,Metric.isOpen_ball.preimage continuous_subtype_val,hB₀,?_⟩
  intro y hy
  have hEq : F y=F z₀ := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball z₀ r).isPreconnected (fun x hx=>(hF x hx).differentiableWithinAt)
    (fun x hx=>hFD x hx) hy hB₀
  exact e.injOn (hBall hy).2 (hBall hB₀).2 hEq

/-- Actual zero local cutoff integral rules out all nonconstant maps
under the stated strict conditions, on any open preconnected source. -/
theorem actual_hofer_zero_cutoff_integral_constant_on_preconnected
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (u : P→M)
    {U : Set P} (hU : IsOpen U) (hconn : IsPreconnected U) (hu : ContMDiffOn IP IE ∞ u U)
    (a : P→ℝ) (φ : ℝ→ℝ) (ha : ContDiffOn ℝ ∞ a U) (hφ : ContDiff ℝ ∞ φ)
    (hCR : ∀ z∈U, CylindricalCRAt α R (J (u z)) u a z)
    (hφ0 : ∀ z∈U, 0<φ (a z)) (hφd : ∀ z∈U, 0<deriv φ (a z))
    (hJ0 : ∀ p, J p 0=0)
    (hJ : ∀ p v, Form.eval₁ α p v=0 → v≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (h0 : (∫⁻ x in U, ENNReal.ofReal (actualHoferDensity α u a φ x) ∂volume)=0) :
    ∀ x∈U,∀ y∈U, a x=a y ∧ u x=u y := by
  have hZero := actual_hofer_zero_cutoff_integral_all_derivatives α hα R hR J u hU hu a φ ha hφ
    hCR hφ0 hφd hJ0 hJ h0
  have hLocal := actual_cylinder_mfderiv_zero_locally_constant u hU hu
    (fun x hx=>(hZero x hx).2)
  letI : PreconnectedSpace U := Subtype.preconnectedSpace hconn
  intro x hx y hy
  exact ⟨hU.is_const_of_fderiv_eq_zero hconn (ha.differentiableOn (by simp))
    (fun z hz=>(hZero z hz).1) hx hy,
    hLocal.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩⟩

#print axioms actual_cylinder_mfderiv_zero_locally_constant
#print axioms actual_hofer_zero_cutoff_integral_constant_on_preconnected
end CannasHarness.Smooth.Ch11HoferEnergy
