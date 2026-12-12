import CannasHarness.Chapter11SphereHopfFlow
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! # Actual complex-projective Hopf fibers are the native Reeb orbit circles
The base is Mathlib's genuine complex projectivization of C^(n+1), not a
boolean or an assumed quotient relation. No separate local-triviality or
principal-bundle theorem is asserted by this fiber-identification result. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
namespace CannasHarness.Smooth.Ch11ActualHopfFibers
open Ch11SpherePhaseRotation Ch11SphereHopfFlow Ch11SphereCoordinateComplex

def complexCoordinates (n : ℕ) (p : ReebSphereAmbient n) : Fin (n+1) → ℂ :=
  fun i => ⟨p (xIndex n i),p (yIndex n i)⟩

theorem complexCoordinates_injective (n : ℕ) : Function.Injective (complexCoordinates n) := by
  intro u v huv
  apply ext_coordinates n
  · intro i
    exact congrArg Complex.re (congrFun huv i)
  · intro i
    exact congrArg Complex.im (congrFun huv i)

theorem complexCoordinates_combo (n : ℕ) (p : ReebSphereAmbient n) (a b : ℝ) :
    complexCoordinates n (a • p+b • complexOperator n p) =
      (⟨a,b⟩ : ℂ) • complexCoordinates n p := by
  funext i
  apply Complex.ext
  · simp only [complexCoordinates,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
      complexOperator_x,Complex.mul_re,Pi.smul_apply]
    ring
  · simp only [complexCoordinates,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
      complexOperator_y,Complex.mul_im,Pi.smul_apply]

theorem complexCoordinates_ne_zero (n : ℕ) (p : ReebUnitSphere n) : complexCoordinates n p.val ≠ 0 := by
  intro h
  have hzero : complexCoordinates n (0 : ReebSphereAmbient n) = 0 := rfl
  exact ne_zero_of_mem_unit_sphere p (complexCoordinates_injective n (h.trans hzero.symm))

/-- The actual standard Hopf projection to complex projective n-space. -/
def hopfMap (n : ℕ) (p : ReebUnitSphere n) : Projectivization ℂ (Fin (n+1) → ℂ) :=
  Projectivization.mk ℂ (complexCoordinates n p.val) (complexCoordinates_ne_zero n p)

private theorem realCombo_inner (n : ℕ) (p : ReebUnitSphere n) (a b : ℝ) :
    inner ℝ (a • p.val+b • complexOperator n p.val) (a • p.val+b • complexOperator n p.val) = a^2+b^2 := by
  have hp : inner ℝ p.val p.val = 1 := by
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp p.property]
    norm_num
  have hd := complexOperator_diagonal n p.val
  have hd' : inner ℝ (complexOperator n p.val) p.val = 0 := (real_inner_comm _ _).trans hd
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    complexOperator_orthogonal,hp,hd,hd',mul_one,mul_zero,zero_add,add_zero]
  ring

/-- Equality in the actual projective base is equivalent to the concrete
unit complex-phase circle, not merely arbitrary real collinearity. -/
theorem hopfMap_eq_iff_circle (n : ℕ) (q p : ReebUnitSphere n) :
    hopfMap n q = hopfMap n p ↔ q ∈ hopfCircle n p := by
  constructor
  · intro he
    obtain ⟨z,hz⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _
      (complexCoordinates_ne_zero n q) (complexCoordinates_ne_zero n p)).mp he
    have hq : q.val = z.re • p.val+z.im • complexOperator n p.val := by
      apply complexCoordinates_injective n
      rw [complexCoordinates_combo]
      change complexCoordinates n q.val = z • complexCoordinates n p.val
      exact hz.symm
    have hs := realCombo_inner n p z.re z.im
    rw [← hq] at hs
    have hunit : inner ℝ q.val q.val = 1 := by
      rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp q.property]
      norm_num
    exact ⟨z.re,z.im,hs.symm.trans hunit,hq⟩
  · rintro ⟨a,b,_,hq⟩
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _
      (complexCoordinates_ne_zero n q) (complexCoordinates_ne_zero n p)).mpr
    refine ⟨(⟨a,b⟩ : ℂ),?_⟩
    rw [hq,complexCoordinates_combo]

/-- The actual global native Reeb orbit is exactly the fiber of the
actual complex-projective Hopf map, in every odd dimension. -/
theorem orbit_range_eq_hopfFiber (n : ℕ) (p : ReebUnitSphere n) :
    Set.range (fun t : ℝ => phase n t p) = (hopfMap n) ⁻¹' {hopfMap n p} := by
  rw [orbit_range_eq_hopfCircle]
  ext q
  simpa only [mem_preimage,mem_singleton_iff] using (hopfMap_eq_iff_circle n q p).symm

#print axioms orbit_range_eq_hopfFiber
end CannasHarness.Smooth.Ch11ActualHopfFibers
