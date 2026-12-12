import CannasHarness.Chapter28NativeSurfaceStraightening
import CannasHarness.Chapter29IntervalResidualHamiltonian

/-! Exact moment normalization after the CONSTRUCTED general plane-form
straightening. Actual integer circle weights and the frozen period-one
curve are retained. The Hamiltonian equation is a raw input identity,
not a supplied primitive or quadratic moment normal form.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28SurfaceHamiltonianNormal
open CannasHarness.Smooth
open CannasHarness.Chapter28SurfaceRadialChart
open CannasHarness.Chapter28NativeSurfaceStraightening
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian

def weightedCurve (k : ℤ) (z : ℂ) (t : ℝ) : ℂ := chartRotation 0 z ((k : ℝ)*t)
def weightedVelocity (k : ℤ) (z : ℂ) : ℂ := (k : ℝ) • chartVelocity 0 z

def planeContraction (v : ℂ) : ℂ →L[ℝ] ℝ := v.re • Complex.imCLM-v.im • Complex.reCLM

@[simp] theorem planeContraction_apply (v t : ℂ) : planeContraction v t = planeArea v t := by
  rfl

def quadraticMoment (k : ℤ) (z : ℂ) : ℝ := -Real.pi*(k : ℝ)*‖z‖^2

@[simp] theorem weightedCurve_zero (k : ℤ) (z : ℂ) : weightedCurve k z 0 = z := by
  simp [weightedCurve]

theorem hasFDerivAt_weightedCurve_zero (k : ℤ) (z : ℂ) :
    HasFDerivAt (weightedCurve k z) (weightedVelocity k z • Complex.ofRealCLM) 0 := by
  have hlin : HasFDerivAt (fun t : ℝ ↦ (k : ℝ)*t) ((k : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id 0).const_mul (k : ℝ)
  have hc : HasFDerivAt (chartRotation 0 z) (chartVelocity 0 z • Complex.ofRealCLM) ((k : ℝ)*0) := by
    simpa only [mul_zero] using hasFDerivAt_chartRotation_zero 0 z
  convert! hc.comp 0 hlin using 1
  apply ContinuousLinearMap.ext
  intro t
  simp [weightedVelocity,smul_apply,smul_eq_mul,mul_comm,mul_left_comm]

/-- Differentiate the actual full-circle intertwining equation, not a
supplied infinitesimal-equivariance assumption. -/
theorem equivariant_differential (e : OpenPartialHomeomorph ℂ ℂ)
    (hE : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e e.source)
    (hEquiv : ∀ (u : Circle) (z : ℂ), z ∈ e.source →
      (u : ℂ)*z ∈ e.source ∧ e ((u : ℂ)*z) = (u : ℂ)*e z)
    (k : ℤ) {z : ℂ} (hz : z ∈ e.source) :
    fderiv ℝ e z (weightedVelocity k z) = weightedVelocity k (e z) := by
  have hd : DifferentiableAt ℝ e z :=
    (((hE.contDiffOn) z hz).contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hf : e ∘ weightedCurve k z = weightedCurve k (e z) := by
    funext t
    simpa only [weightedCurve,chartRotation,chartCharacter,Fin.isValue,ite_true,Function.comp_apply] using
      (hEquiv (unitPeriodCircle ((k : ℝ)*t)) z hz).2
  have hd' : HasFDerivAt e (fderiv ℝ e z) (weightedCurve k z 0) := by
    rw [weightedCurve_zero]
    exact hd.hasFDerivAt
  have hc := hd'.comp 0 (hasFDerivAt_weightedCurve_zero k z)
  rw [hf] at hc
  have he := congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1)
    (hc.unique (hasFDerivAt_weightedCurve_zero k (e z)))
  simpa only [ContinuousLinearMap.comp_apply,smul_apply,Complex.ofRealCLM_apply,
    Complex.ofReal_one,smul_eq_mul,mul_one] using he

/-- Literal standard quadratic moment for the actual integer weight k,
with the same contraction=dH convention as the original native action. -/
theorem quadraticMoment_hasFDerivAt (k : ℤ) (z : ℂ) :
    HasFDerivAt (quadraticMoment k) (planeContraction (weightedVelocity k z)) z := by
  have hr : HasFDerivAt (fun z : ℂ ↦ z.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun z : ℂ ↦ z.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hc := ((hr.pow 2).add (hi.pow 2)).const_mul (-Real.pi*(k : ℝ))
  convert! hc using 1
  · funext x
    change -Real.pi*(k : ℝ)*‖x‖^2 = -Real.pi*(k : ℝ)*(x.re^2+x.im^2)
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  · apply ContinuousLinearMap.ext
    intro v
    simp [planeContraction,weightedVelocity,chartVelocity,chartSign,smul_apply,smul_eq_mul,
      Complex.mul_re,Complex.mul_im]
    ring

/-- For ANY actual native invariant positive plane two-form and ANY raw
smooth Hamiltonian for the actual integer circle rotation, construct
one common native smooth equivariant symplectic chart and derive the
EXACT quadratic Hamiltonian on its whole invariant ball. -/
theorem exists_native_circleHamiltonian_normal (η : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ) (H : ℂ → ℝ)
    (r : ℝ) (hr : 0 < r) (hη : ContDiffOn ℝ ∞ η (ball 0 r)) (hpos : 0 < η 0 ![1,Complex.I])
    (hInv : ∀ (u : Circle) (z : ℂ), z ∈ ball 0 r →
      (η ((u : ℂ)*z)).compContinuousLinearMap ((u : ℂ) • ContinuousLinearMap.id ℝ ℂ) = η z)
    (k : ℤ) (hH : ContDiffOn ℝ 1 H (ball 0 r))
    (hHam : ∀ z ∈ ball 0 r, ∀ v : ℂ, fderiv ℝ H z v = η z ![weightedVelocity k z,v]) :
    ∃ (δ : ℝ) (_ : 0 < δ) (e : OpenPartialHomeomorph ℂ ℂ),
      e.source = ball 0 δ ∧ e.source ⊆ ball 0 r ∧ e 0 = 0 ∧
      ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e.symm e.target ∧
      (∀ z ∈ e.source, Form.pullback (E := ℂ) (M := ℂ) e (fun _ ↦ planeAlternating) z = η z) ∧
      (∀ (u : Circle) (z : ℂ), z ∈ e.source →
        (u : ℂ)*z ∈ e.source ∧ e ((u : ℂ)*z) = (u : ℂ)*e z) ∧
      ∀ z ∈ e.source, H z = H 0-Real.pi*(k : ℝ)*‖e z‖^2 := by
  obtain ⟨δ,hδ,e,hSrc,hSub,h0,_hEq,hE,hI,hForm,hEquiv⟩ :=
    exists_native_surfaceStraightening η r hr hη hpos
  have hEquiv' := hEquiv hInv
  let Q : ℂ → ℝ := fun z ↦ H 0+quadraticMoment k (e z)
  have hQ : DifferentiableOn ℝ Q e.source := by
    intro z hz
    have hd : DifferentiableAt ℝ e z :=
      (((hE.contDiffOn) z hz).contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)
    exact ((quadraticMoment_hasFDerivAt k (e z)).comp z hd.hasFDerivAt).const_add (H 0) |>.differentiableAt.differentiableWithinAt
  have hD : ∀ z ∈ e.source, fderiv ℝ H z = fderiv ℝ Q z := by
    intro z hz
    have hd : DifferentiableAt ℝ e z :=
      (((hE.contDiffOn) z hz).contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)
    have hqd := ((quadraticMoment_hasFDerivAt k (e z)).comp z hd.hasFDerivAt).const_add (H 0)
    change fderiv ℝ H z = fderiv ℝ (fun x ↦ H 0+(quadraticMoment k ∘ e) x) z
    rw [hqd.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    rw [hHam z (hSub hz) v]
    have he := congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![weightedVelocity k z,v]) (hForm z hz)
    have he' : planeArea (fderiv ℝ e z (weightedVelocity k z)) (fderiv ℝ e z v) =
        η z ![weightedVelocity k z,v] := by
      unfold Form.pullback at he
      rw [mfderiv_eq_fderiv] at he
      exact he
    rw [equivariant_differential e hE hEquiv' k hz] at he'
    exact he'.symm
  have hS : IsPreconnected e.source := hSrc ▸ (convex_ball (0 : ℂ) δ).isPreconnected
  have hH' : DifferentiableOn ℝ H e.source := (hH.differentiableOn one_ne_zero).mono hSub
  have he0 : (0 : ℂ) ∈ e.source := hSrc ▸ mem_ball_self hδ
  have hQ0 : H 0 = Q 0 := by simp [Q,h0,quadraticMoment]
  have heq := e.open_source.eqOn_of_fderiv_eq hS hH' hQ hD he0 hQ0
  refine ⟨δ,hδ,e,hSrc,hSub,h0,hE,hI,hForm,hEquiv',?_⟩
  intro z hz
  simpa only [Q,quadraticMoment,sub_eq_add_neg,neg_mul] using heq hz

end CannasHarness.Chapter28SurfaceHamiltonianNormal
