import CannasHarness.Chapter10GrayNativeContactCoordinates

/-! The canonical contact plaque Pfaff tensor ∑ x_i dy_i is an
actual jointly smooth native-model one-form, and its exterior
differential is exactly the book's standard two-form with the
original sign and order of coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch10ActualStandardContactPfaff
open Ch10GrayNativeContactCoordinates Ch10GrayRankOneSolver
variable {n : ℕ}

def contactStdX (i : Fin n) : DarbouxModel n→L[ℝ]ℝ :=
  (PiLp.proj (𝕜:=ℝ) (p:=2) (fun _ : Fin n=>ℝ) i : EuclideanSpace ℝ (Fin n)→L[ℝ]ℝ).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))

def contactStdY (i : Fin n) : DarbouxModel n→L[ℝ]ℝ :=
  (PiLp.proj (𝕜:=ℝ) (p:=2) (fun _ : Fin n=>ℝ) i : EuclideanSpace ℝ (Fin n)→L[ℝ]ℝ).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))

@[simp] theorem contact_std_X_eval (i : Fin n) (x : DarbouxModel n) : contactStdX i x=x.1 i := rfl
@[simp] theorem contact_std_Y_eval (i : Fin n) (x : DarbouxModel n) : contactStdY i x=x.2 i := rfl

def actualStandardContactPlaqueCovectors (n : ℕ) :
    DarbouxModel n →L[ℝ] Covector (DarbouxModel n) :=
  ∑ i : Fin n, (contactStdX i).smulRight (contactStdY i)

theorem actual_standard_contact_plaque_covectors_eval (x v : DarbouxModel n) :
    actualStandardContactPlaqueCovectors n x v=∑ i : Fin n,x.1 i*v.2 i := by
  simp [actualStandardContactPlaqueCovectors,smul_eq_mul]

def actualStandardContactPlaqueOne (n : ℕ) :
    DarbouxModel n→(DarbouxModel n [⋀^Fin 1]→L[ℝ]ℝ) :=
  fun x=>unbundleOne.symm (actualStandardContactPlaqueCovectors n x)

theorem actual_standard_contact_plaque_one_smooth (n : ℕ) :
    ContDiff ℝ ∞ (actualStandardContactPlaqueOne n) :=
  unbundleOne.symm.contDiff.comp (actualStandardContactPlaqueCovectors n).contDiff

theorem actual_standard_contact_plaque_one_origin (n : ℕ) :
    actualStandardContactPlaqueOne n 0=0 := by
  change unbundleOne.symm (actualStandardContactPlaqueCovectors n 0)=0
  rw [map_zero,map_zero]

theorem actual_standard_contact_plaque_one_eval (x v : DarbouxModel n) :
    actualStandardContactPlaqueOne n x ![v]=∑ i : Fin n,x.1 i*v.2 i := by
  rw [←unbundleOne_apply]
  change unbundleOne (unbundleOne.symm (actualStandardContactPlaqueCovectors n x)) v=_
  rw [ContinuousLinearEquiv.apply_symm_apply,actual_standard_contact_plaque_covectors_eval]

theorem actual_standard_contact_plaque_exterior (x u v : DarbouxModel n) :
    extDeriv (actualStandardContactPlaqueOne n) x ![u,v]=standardFormValue u v := by
  let C := actualStandardContactPlaqueCovectors n
  let beta0 := actualStandardContactPlaqueOne n
  have hBeta := ((actual_standard_contact_plaque_one_smooth n).differentiable (by simp)) x
  have h := (dCoordinate_unbundleOne_eq_extDeriv beta0 hBeta u v).symm
  have he : (fun x=>unbundleOne (beta0 x))=C := by
    funext x
    exact unbundleOne.apply_symm_apply (C x)
  rw [he] at h
  change extDeriv beta0 x ![u,v]= (fderiv ℝ C x) u v-(fderiv ℝ C x) v u at h
  rw [C.hasFDerivAt.fderiv] at h
  change extDeriv beta0 x ![u,v]=_
  rw [h,actual_standard_contact_plaque_covectors_eval,actual_standard_contact_plaque_covectors_eval]
  rw [standardFormValue,Finset.sum_sub_distrib]

#print axioms actual_standard_contact_plaque_one_smooth
#print axioms actual_standard_contact_plaque_one_origin
#print axioms actual_standard_contact_plaque_one_eval
#print axioms actual_standard_contact_plaque_exterior
end CannasHarness.Smooth.Ch10ActualStandardContactPfaff

