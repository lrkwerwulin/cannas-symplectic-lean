import CannasHarness.Chapter11HoferNativeSupremumEnergy
import CannasHarness.Chapter11HoferNativeLogPolarChangeOfVariables

/-! True positive affine plane reparametrizations and all admissible
height translations, for nonstandard as well as standard targets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Filter Function Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

def nativeBubbleAffine (b : P) (r : ℝ) (z : P) : P := b+r • z
def nativeBubbleAffineDerivative (r : ℝ) : P→L[ℝ]P := r • ContinuousLinearMap.id ℝ P

theorem native_bubble_affine_hasFDerivAt (b : P) (r : ℝ) (z : P) :
    HasFDerivAt (nativeBubbleAffine b r) (nativeBubbleAffineDerivative r) z :=
  (nativeBubbleAffineDerivative r).hasFDerivAt.const_add b

theorem native_bubble_affine_smooth (b : P) (r : ℝ) : ContDiff ℝ ∞ (nativeBubbleAffine b r) :=
  contDiff_const.add (nativeBubbleAffineDerivative r).contDiff

theorem native_bubble_affine_injective (b : P) {r : ℝ} (hr : r≠0) :
    Injective (nativeBubbleAffine b r) := by
  intro z w h
  apply smul_right_injective P hr
  exact add_left_cancel h

theorem native_bubble_affine_surjective (b : P) {r : ℝ} (hr : r≠0) :
    Surjective (nativeBubbleAffine b r) := by
  intro z
  refine ⟨r⁻¹ • (z-b),?_⟩
  rw [nativeBubbleAffine,smul_smul,mul_inv_cancel₀ hr,one_smul]
  abel

theorem native_bubble_affine_det (r : ℝ) : (nativeBubbleAffineDerivative r).det=r^2 := by
  change (r • (LinearMap.id : P→ₗ[ℝ]P)).det=r^2
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  simp [CylinderModel,Module.finrank_prod]

theorem native_bubble_affine_lintegral (b : P) {r : ℝ} (hr : r ≠ 0)
    {U : Set P} (hU : MeasurableSet U) (g : P→ℝ≥0∞) :
    (∫⁻ z in ((nativeBubbleAffine b r) ⁻¹' U),
      ENNReal.ofReal (r^2)*g (nativeBubbleAffine b r z) ∂volume)=∫⁻ q in U,g q ∂volume := by
  let T := nativeBubbleAffine b r
  have hPre : MeasurableSet (T ⁻¹' U) := (native_bubble_affine_smooth b r).continuous.measurable hU
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume:Measure P) hPre
    (fun z _=>(native_bubble_affine_hasFDerivAt b r z).hasFDerivWithinAt)
    ((native_bubble_affine_injective b hr).injOn) g
  have hIm : T '' (T ⁻¹' U)=U := (native_bubble_affine_surjective b hr).image_preimage U
  change (∫⁻ q in T '' (T ⁻¹' U),g q ∂volume)=_ at h
  rw [hIm,native_bubble_affine_det,abs_of_nonneg (sq_nonneg r)] at h
  exact h.symm

theorem native_cutoff_height_shift_derivative (c : AdmissibleHoferCutoff) (shift x : ℝ) :
    deriv (fun t=>c.toFun (t-shift)) x=deriv c.toFun (x-shift) := by
  have hC := (c.smooth.differentiable (by simp) (x-shift)).hasDerivAt
  have hT : HasDerivAt (fun t : ℝ=>t-shift) 1 x := (hasDerivAt_id x).sub_const shift
  have h : HasDerivAt (fun t=>c.toFun (t-shift)) (deriv c.toFun (x-shift)*1) x := hC.comp x hT
  simpa only [mul_one] using h.deriv

def nativeShiftedHoferCutoff (c : AdmissibleHoferCutoff) (shift : ℝ) : AdmissibleHoferCutoff where
  toFun := fun t=>c.toFun (t-shift)
  smooth := c.smooth.comp (contDiff_id.sub contDiff_const)
  lower := fun t=>c.lower (t-shift)
  upper := fun t=>c.upper (t-shift)
  deriv_nonneg := fun t=>native_cutoff_height_shift_derivative c shift t ▸ c.deriv_nonneg (t-shift)

theorem native_shifted_hofer_cutoff_surjective (shift : ℝ) :
    Surjective (fun c : AdmissibleHoferCutoff=>nativeShiftedHoferCutoff c shift) := by
  intro c
  refine ⟨nativeShiftedHoferCutoff c (-shift),?_⟩
  cases c with
  | mk f hs h0 h1 hd =>
    have hf : (fun t : ℝ=>f ((t-shift)-(-shift)))=f := by
      funext t
      congr 1
      ring
    change AdmissibleHoferCutoff.mk (fun t : ℝ=>f ((t-shift)-(-shift))) _ _ _ _ =
      AdmissibleHoferCutoff.mk f hs h0 h1 hd
    congr 1

#print axioms native_bubble_affine_hasFDerivAt
#print axioms native_bubble_affine_det
#print axioms native_bubble_affine_lintegral
#print axioms native_shifted_hofer_cutoff_surjective
end CannasHarness.Smooth.Ch11HoferNativeBubble
