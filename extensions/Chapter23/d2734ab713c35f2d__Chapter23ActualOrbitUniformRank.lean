import CannasHarness.Chapter23ActualOrbitSmoothAtlas

/-! Along the literal original orbit, the model dimension of the
global atlas equals the native orbit differential rank at every
base point. The two resulting orbit derivatives are conjugate by
actual smooth group and ambient transformations. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Manifold ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch23ActualOrbit
open Ch22HW17.ConstantRank Ch22OrbitStabilizer
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IG" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)
variable (ψ : SmoothAction D G E M) (p : M)

private def conjugateG (g : G) : G ≃ₘ⟮IG,IG⟯ G where
  toEquiv := (Equiv.mulLeft g).trans (Equiv.mulRight g⁻¹)
  contMDiff_toFun := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  contMDiff_invFun := contMDiff_const.mul (contMDiff_id.mul contMDiff_const)

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
def translateAmbient (g : G) : M ≃ₘ⟮IM,IM⟯ M where
  toEquiv := {
    toFun := ψ.action g
    invFun := ψ.action g⁻¹
    left_inv y := by rw [← ψ.mul,inv_mul_cancel,ψ.one]
    right_inv y := by rw [← ψ.mul,mul_inv_cancel,ψ.one] }
  contMDiff_toFun := actionSlice_smooth ψ g
  contMDiff_invFun := actionSlice_smooth ψ g⁻¹

theorem actualOrbit_rank_along_orbit (g : G) :
    Module.finrank ℝ (orbitDerivative ψ (ψ.action g p) 1).range =
      Module.finrank ℝ (orbitDerivative ψ p 1).range := by
  let q := ψ.action g p
  let o : G → M := fun h => ψ.action h p
  let oq : G → M := fun h => ψ.action h q
  let C := conjugateG (D := D) g
  let A := translateAmbient ψ g
  let L : D ≃L[ℝ] D := C.mfderivToContinuousLinearEquiv (by simp) (1:G)
  let B : E ≃L[ℝ] E := A.mfderivToContinuousLinearEquiv (by simp) p
  have ho : ContMDiff IG IM ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hq : ContMDiff IG IM ∞ oq := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hC : C 1 = 1 := by change g * 1 * g⁻¹ = 1; simp
  have hfun : oq ∘ C = A ∘ o := by
    funext h
    change ψ.action (g * h * g⁻¹) (ψ.action g p) = ψ.action g (ψ.action h p)
    rw [← ψ.mul,mul_assoc (g*h),inv_mul_cancel,mul_one,ψ.mul]
  have hc := mfderiv_comp (I := IG) (I' := IG) (I'' := IM) (1:G)
    (hq.mdifferentiableAt (by simp)) (C.contMDiff_toFun.mdifferentiableAt (by simp))
  have ha := mfderiv_comp (I := IG) (I' := IM) (I'' := IM) (1:G)
    (A.contMDiff_toFun.mdifferentiableAt (by simp)) (ho.mdifferentiableAt (by simp))
  change (mfderiv IG IM (oq ∘ C) 1 : D →L[ℝ] E) =
    (orbitDerivative ψ q (C 1)).comp L.toContinuousLinearMap at hc
  let derA : M → E →L[ℝ] E := fun z => mfderiv IM IM A z
  change (mfderiv IG IM (A ∘ o) 1 : D →L[ℝ] E) =
    (derA (o 1)).comp (orbitDerivative ψ p 1) at ha
  rw [hfun,hC] at hc
  rw [show derA (o 1) = B.toContinuousLinearMap from congrArg derA (ψ.one p)] at ha
  have he := hc.symm.trans ha
  have h : orbitDerivative ψ q 1 =
      B.toContinuousLinearMap.comp ((orbitDerivative ψ p 1).comp L.symm.toContinuousLinearMap) := by
    ext v
    have hv := DFunLike.congr_fun he (L.symm v)
    change orbitDerivative ψ q 1 (L (L.symm v)) = B (orbitDerivative ψ p 1 (L.symm v)) at hv
    rwa [L.apply_symm_apply] at hv
  change Module.finrank ℝ (orbitDerivative ψ q 1).range = _
  rw [h]
  exact linearRangeRank_of_actual_coordinate_equivs L.symm B _

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actualOrbit_model_dimension (y : ψ.orbit p) :
    Module.finrank ℝ (rangeAt (orbitCoord ψ p) (chartAt D (1:G) 1)) =
      Module.finrank ℝ (orbitDerivative ψ y.val 1).range := by
  obtain ⟨g,hg⟩ := y.property
  rw [← hg]
  exact (orbitCoord_fderiv_rank ψ p _ (orbitCoordDomain_base ψ p)).trans
    (actualOrbit_rank_along_orbit ψ p g).symm

#print axioms translateAmbient
#print axioms actualOrbit_rank_along_orbit
#print axioms actualOrbit_model_dimension
end CannasHarness.Smooth.Ch23ActualOrbit
