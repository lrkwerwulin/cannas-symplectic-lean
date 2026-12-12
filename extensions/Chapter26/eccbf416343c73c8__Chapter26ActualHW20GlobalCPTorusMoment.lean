import CannasHarness.Chapter26ActualHW20GlobalCPMatrixLift
import CannasHarness.Chapter26ActualHW20GlobalCPMomentDescent
import CannasHarness.Chapter26ActualHW20ProjectiveTorusMoment
import CannasHarness.Chapter25ActualHW19WeightedTorusMoment
/-! The literal full T^(n+1), not its effective quotient or a covering
real vector group, acts on the same CP by independent complex phases.
Exact signed normalized moment components in actual radian tangent
coordinates and their period-one conversion are proved globally. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter ContinuousLinearMap
open scoped Manifold ContDiff InnerProductSpace BigOperators Matrix ComplexConjugate
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch25HW19Unitary Ch25HW19Weights Ch26HW20Hopf
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP
open scoped CannasHarness.Smooth.Ch25HW19Weights

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "E" => EuclideanSpace ℂ N
local notation "V" => N → ℂ
local notation "T" => N → Circle
local notation "B" => CircleProductModel N
local notation "P" => HW20NativeCP n
local notation "F" => HW20CPModel n
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,B →L[ℝ] ℝ)

def hw20TorusDiagonalLinear (g : T) : E →L[ℂ] E :=
  hw20ComplexMatrixLinear (Matrix.diagonal (fun j => (g j : ℂ)))

theorem hw20TorusDiagonalLinear_apply (g : T) (z : E) (j : N) :
    hw20TorusDiagonalLinear g z j = (g j : ℂ) * z j := by
  rw [hw20TorusDiagonalLinear, hw20ComplexMatrixLinear_apply, Matrix.mulVec_diagonal]
  rfl

theorem hw20TorusDiagonalLinear_raw (g : T) (z : E) :
    hw20CPRawEquiv n (hw20TorusDiagonalLinear g z) =
      (actualWeightedTorusAction (fun _ : N => 1)).action g (hw20CPRawEquiv n z) := by
  funext j
  change hw20TorusDiagonalLinear g z j =
    actualWeightedLinear (fun _ : N => 1) g (hw20CPRawEquiv n z) j
  rw [hw20TorusDiagonalLinear_apply,actualWeightedLinear_apply]
  simp only [zpow_one]
  rfl

variable (n) in
def hw20TorusLinearLift : HW20ComplexLinearLift n B T :=
  hw20ComplexLinearLiftFromRaw (n := n) (actualWeightedTorusAction (fun _ : N => 1))
    hw20TorusDiagonalLinear hw20TorusDiagonalLinear_raw

theorem hw20TorusLinearLift_inner (g : T) (u v : E) :
    inner ℂ ((hw20TorusLinearLift n).linear g u) ((hw20TorusLinearLift n).linear g v) =
      inner ℂ u v := by
  change inner ℂ (hw20TorusDiagonalLinear g u) (hw20TorusDiagonalLinear g v) = _
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Complex.star_def,
    hw20TorusDiagonalLinear_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  have hh : conj (g j : ℂ) * (g j : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  calc
    _ = (conj (g j : ℂ) * (g j : ℂ)) * (v j * conj (u j)) := by ring
    _ = _ := by rw [hh,one_mul]

theorem hw20TorusLinearLift_squareNorm (g : T) (z : E) :
    bookSquareNorm ((hw20TorusLinearLift n).linear g z) = bookSquareNorm z := by
  simp only [bookSquareNorm,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),hw20TorusLinearLift_inner]

theorem hw20TorusLinearLift_fundamental (X : B) (z : E) :
    (hw20TorusLinearLift n).homogeneousAction.fundamental X z =
      bookProjectiveTorusRayGenerator (actualBookRadianCoords N X) z := by
  calc
    _ = (hw20CPRawEquiv n).symm
        ((actualWeightedTorusAction (fun _ : N => 1)).fundamental X (hw20CPRawEquiv n z)) :=
      hw20ComplexLinearLiftFromRaw_fundamental (actualWeightedTorusAction (fun _ : N => 1))
        hw20TorusDiagonalLinear hw20TorusDiagonalLinear_raw X z
    _ = _ := by
      rw [actualWeightedTorusFundamental]
      apply (hw20CPRawEquiv n).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      funext j
      change (((((1 : ℤ) : ℝ) * (actualBookRadianCoords N X j)) : ℝ) : ℂ) * Complex.I * z j =
        bookProjectiveTorusRayGenerator (actualBookRadianCoords N X) z j
      simp only [bookProjectiveTorusRayGenerator_apply,Int.cast_one,one_mul]

variable (n) in
def hw20OriginalCPTorusAction : SmoothAction B T F P :=
  (hw20TorusLinearLift n).projectiveAction

theorem hw20OriginalCPTorusAction_on_ray (g : T) (z : E) (hz : z ≠ 0) :
    (hw20OriginalCPTorusAction n).action g (hw20CPProjection n z) =
      hw20CPProjection n (hw20TorusDiagonalLinear g z) :=
  (hw20TorusLinearLift n).projectiveMap_projection g z hz

def hw20TorusMomentHom (z : E) : B →L[ℝ] ℝ :=
  (bookSquareNorm z)⁻¹ • actualWeightedTorusMoment (fun _ : N => 1) 0 (hw20CPRawEquiv n z)

theorem hw20TorusMomentHom_apply (z : E) (X : B) :
    hw20TorusMomentHom z X =
      ∑ j : N, bookProjectiveTorusMomentEntry z j * actualBookRadianCoords N X j := by
  rw [hw20TorusMomentHom,_root_.smul_apply,smul_eq_mul,actualWeightedTorusMoment_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [actualWeightedMomentCoordinate,Int.cast_one,Pi.zero_apply,add_zero,
    bookProjectiveTorusMomentEntry,div_eq_mul_inv]
  change (bookSquareNorm z)⁻¹ * ((-(1 : ℝ) * 2⁻¹ * Complex.normSq (z j)) *
    actualBookRadianCoords N X j) = _
  ring

theorem hw20TorusMomentHom_eq_ray (z : E) (X : B) :
    hw20TorusMomentHom z X = rayHamiltonian (bookProjectiveTorusRayGenerator
      (actualBookRadianCoords N X)) z :=
  (hw20TorusMomentHom_apply z X).trans (bookProjectiveTorusMomentPair_eq_ray _ z)

theorem hw20TorusMomentHom_scale (a : ℂ) (z : E) (ha : a ≠ 0) (hz : z ≠ 0) :
    hw20TorusMomentHom (a • z) = hw20TorusMomentHom z := by
  ext X
  simp only [hw20TorusMomentHom_eq_ray,rayHamiltonian_const_scale _ _ _ ha hz]

theorem hw20TorusMomentHom_smooth (z : E) (hz : z ≠ 0) :
    ContMDiffAt IE ID ∞ hw20TorusMomentHom z := by
  have hp := (hw20BookSquareNorm_contDiff (n := n)).contDiffAt.inv (bookSquareNorm_ne hz)
  have hE : ContMDiff IE 𝓘(ℝ,V) ∞ (hw20CPRawEquiv n) :=
    ((hw20CPRawEquiv n).toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff
  have hA := (actualWeightedTorusMoment_smooth (fun _ : N => 1) 0).comp hE
  exact hp.contMDiffAt.smul hA.contMDiffAt

theorem hw20TorusMomentHom_equivariant (g : T) (z : E) (X : B) :
    hw20TorusMomentHom ((hw20TorusLinearLift n).linear g z) X =
      hw20TorusMomentHom z (adjointAtOne (D := B) g⁻¹ X) := by
  simp only [hw20TorusMomentHom, hw20TorusLinearLift_squareNorm,_root_.smul_apply,smul_eq_mul]
  change (bookSquareNorm z)⁻¹ * actualWeightedTorusMoment (fun _ : N => 1) 0
    (hw20CPRawEquiv n (hw20TorusDiagonalLinear g z)) X = _
  rw [hw20TorusDiagonalLinear_raw]
  exact congrArg ((bookSquareNorm z)⁻¹ * ·) (actualWeightedTorusMoment_equivariant _ _ g _ X)

variable (n) in
def hw20OriginalCPTorusMoment (p : P) : B →L[ℝ] ℝ :=
  hw20CPDescendedMoment hw20TorusMomentHom p

variable (n) in
theorem hw20OriginalCPTorusMoment_isMomentMap :
    IsMomentMap (hw20OriginalCPTorusAction n) (hw20OriginalFubiniStudy n)
      (hw20OriginalCPTorusMoment n) := by
  apply (hw20TorusLinearLift n).projectiveAction_moment hw20TorusMomentHom
    hw20TorusMomentHom_scale hw20TorusMomentHom_smooth
    (fun g z X _ => hw20TorusMomentHom_equivariant g z X)
  intro X z u hz
  simp only [hw20TorusMomentHom_eq_ray,hw20TorusLinearLift_fundamental]
  exact rayHamiltonian_homogeneous_FS _ z u hz (bookProjectiveTorusRayGenerator_skew _)

variable (n) in
theorem hw20OriginalCPTorus_isHamiltonian :
    (hw20OriginalCPTorusAction n).IsHamiltonian (hw20OriginalFubiniStudy n) :=
  ⟨(hw20TorusLinearLift n).projectiveAction_preservesFS hw20TorusLinearLift_inner,
    hw20OriginalCPTorusMoment n, hw20OriginalCPTorusMoment_isMomentMap n⟩

theorem hw20OriginalCPTorusMoment_radian_formula (z : E) (hz : z ≠ 0) (a : N → ℝ) :
    hw20OriginalCPTorusMoment n (hw20CPProjection n z) (actualNativeRadianTangent a) =
      ∑ j : N, (-(1/2 : ℝ) * Complex.normSq (z j) / bookSquareNorm z) * a j := by
  change hw20CPDescendedMoment hw20TorusMomentHom _ _ = _
  rw [hw20CPDescendedMoment_projection _ hw20TorusMomentHom_scale z hz,hw20TorusMomentHom_apply,
    actualBookRadianCoords_radianTangent]
  rfl

theorem hw20OriginalCPTorusMoment_periodOne_formula (z : E) (hz : z ≠ 0) (a : N → ℝ) :
    hw20OriginalCPTorusMoment n (hw20CPProjection n z) (actualStockPeriodExponentialJet a) =
      (2 * Real.pi) * ∑ j : N, (-(1/2 : ℝ) * Complex.normSq (z j) / bookSquareNorm z) * a j := by
  change hw20CPDescendedMoment hw20TorusMomentHom _ _ = _
  rw [hw20CPDescendedMoment_projection _ hw20TorusMomentHom_scale z hz, hw20TorusMomentHom_apply,
    actualBookRadianCoords_on_periodJet, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change bookProjectiveTorusMomentEntry z j * ((2 * Real.pi) * a j) = _
  rw [bookProjectiveTorusMomentEntry]
  ring

/-- The literal center of the full torus acts trivially; a nonzero
constant Hamiltonian for this direction is not a nontrivial action. -/
theorem hw20OriginalCPTorus_center_acts_trivially (g : Circle) (p : P) :
    (hw20OriginalCPTorusAction n).action (fun _ : N => g) p = p := by
  obtain ⟨z, hz, rfl⟩ := hw20CPProjection_exists_nonzero p
  rw [hw20OriginalCPTorusAction_on_ray _ z hz]
  have he : hw20TorusDiagonalLinear (fun _ : N => g) z = (g:ℂ) • z := by
    apply WithLp.ofLp_injective
    funext j
    exact hw20TorusDiagonalLinear_apply _ z j
  rw [he]
  exact (hw20CPProjection_eq_iff_scale _ _ (smul_ne_zero g.coe_ne_zero hz) hz).mpr
    ⟨(g:ℂ),g.coe_ne_zero,rfl⟩

theorem hw20OriginalCPTorus_center_moment (c : ℝ) (p : P) :
    hw20OriginalCPTorusMoment n p (actualNativeRadianTangent (fun _ : N => c)) = -(1/2 : ℝ) * c := by
  obtain ⟨z, hz, rfl⟩ := hw20CPProjection_exists_nonzero p
  rw [hw20OriginalCPTorusMoment_radian_formula z hz]
  change (∑ j : N, bookProjectiveTorusMomentEntry z j * c) = _
  rw [← Finset.sum_mul, bookProjectiveTorusMomentEntry_sum z hz]

#print axioms hw20TorusLinearLift
#print axioms hw20TorusLinearLift_fundamental
#print axioms hw20OriginalCPTorusAction_on_ray
#print axioms hw20OriginalCPTorusMoment_isMomentMap
#print axioms hw20OriginalCPTorus_isHamiltonian
#print axioms hw20OriginalCPTorusMoment_radian_formula
#print axioms hw20OriginalCPTorusMoment_periodOne_formula
#print axioms hw20OriginalCPTorus_center_acts_trivially
#print axioms hw20OriginalCPTorus_center_moment
end CannasHarness.Smooth.Ch26HW20NativeCP
