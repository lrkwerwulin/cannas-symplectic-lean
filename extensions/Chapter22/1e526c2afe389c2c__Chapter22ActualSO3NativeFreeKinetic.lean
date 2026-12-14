import CannasHarness.Chapter22ActualSO3NativeCotangentComoment

/-! Free kinetic Noether test of the literal §22.4 SO(3) cotangent
rotation and angular momentum (PDF pp. 145–146), using the principle
printed in Ch21 and Thm. 24.1. This is a specialization, not a newly
numbered theorem or the historical model phase-space computation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section

open Matrix Function Bundle
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3NativeFreeKinetic
open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3CotangentGlobal Chapter22ActualSO3NativeAngular
  Chapter22ActualSO3NativeCotangentComoment Chapter22ActualSO3GramAtlas
open Chapter22ActualSO3GramIdentityChart (Skew)
local instance : ChartedSpace Skew SO3 := actualSO3GramChartedSpace
local notation "IG" => 𝓘(ℝ,Skew)
local instance : IsManifold IG ∞ SO3 := actualSO3Gram_isManifold
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))
local notation "W" => Position × Cov
local notation "IW" => 𝓘(ℝ,W)

private def rieszCLM : Cov →L[ℝ] Position :=
  (({ toFun := rieszVector
      map_add' := by
        intro a b
        ext i
        rfl
      map_smul' := by
        intro c a
        ext i
        rfl } : Cov →ₗ[ℝ] Position)).toContinuousLinearMap

private def momentumVector : W →L[ℝ] Position :=
  rieszCLM.comp (ContinuousLinearMap.snd ℝ Position Cov)

/-- Mechanical kinetic energy, using the actual cotangent fiber and
its real Riesz vector (physical mass is positive). -/
def actualFreeKinetic (m : ℝ) (q : NativeCotangent) : ℝ :=
  (2*m)⁻¹ * q.snd (rieszVector q.snd)

private def chartKinetic (m : ℝ) (z : W) : ℝ :=
  (2*m)⁻¹ * z.2 (momentumVector z)

private theorem kinetic_coordinates (m : ℝ) :
    actualFreeKinetic m = chartKinetic m ∘ cotCoords := rfl

theorem actualFreeKinetic_contMDiff (m : ℝ) :
    ContMDiff IT IR ∞ (actualFreeKinetic m) := by
  have h : ContDiff ℝ ∞ (chartKinetic m) :=
    contDiff_const.mul (contDiff_snd.clm_apply momentumVector.contDiff)
  rw [kinetic_coordinates]
  exact h.contMDiff.comp cotCoords_smooth

/-- The true pullback along the actual simultaneous cotangent rotation,
on every point of the original total space. -/
theorem actualFreeKinetic_pullback (m : ℝ) (g : SO3) :
    actualFreeKinetic m ∘ nativeCotangentRotation g = actualFreeKinetic m := by
  funext q
  obtain ⟨p,hp⟩ := phaseRieszEquiv.surjective q
  change phaseRieszPack p = q at hp
  rw [Function.comp_apply,← hp,nativeCotangentRotation_Riesz_square]
  change (2*m)⁻¹ * rieszCovector (rotationCLM g p.2) (rieszVector
    (rieszCovector (rotationCLM g p.2))) =
    (2*m)⁻¹ * rieszCovector p.2 (rieszVector (rieszCovector p.2))
  rw [rieszVector_covector,rieszVector_covector]
  congr 1
  rw [← riesz_rotates_as_inverse_derivative g p.1 p.2]
  change rieszCovector p.2
    (mfderiv 𝓘(ℝ,Position) 𝓘(ℝ,Position) (rotationCLM g⁻¹)
      (rotationCLM g p.1) (rotationCLM g p.2)) = _
  rw [(rotationCLM g⁻¹).mfderiv_eq]
  exact congrArg (fun y : Position => rieszCovector p.2 y)
    ((rotationDiffeomorph g).left_inv p.2)

private theorem kinetic_coords_derivative (q : NativeCotangent) :
    mfderiv IT IW cotCoords q = ContinuousLinearMap.id ℝ W := by
  have eqc : ((extChartAt IT q) : NativeCotangent → W) = cotCoords :=
    funext (cotangent_extChart_coordinates q)
  rw [← eqc]
  exact mfderiv_extChartAt_self

private theorem dual_riesz_symm (a b : Cov) :
    a (rieszVector b) = b (rieszVector a) := by
  calc
    a (rieszVector b) = rieszCovector (rieszVector a) (rieszVector b) :=
      (DFunLike.congr_fun (rieszCovector_vector a) (rieszVector b)).symm
    _ = rieszCovector (rieszVector b) (rieszVector a) :=
      real_inner_comm (rieszVector b) (rieszVector a)
    _ = b (rieszVector a) := DFunLike.congr_fun (rieszCovector_vector b) (rieszVector a)

/-- True native derivative: no derivative of a base-only surrogate. -/
theorem actualFreeKinetic_derivative (m : ℝ) (q : NativeCotangent) (v : W) :
    (mfderiv IT IR (actualFreeKinetic m) q v : ℝ) =
      v.2 (m⁻¹ • rieszVector q.snd) := by
  let z := cotCoords q
  let S := ContinuousLinearMap.snd ℝ Position Cov
  have hF := S.hasFDerivAt.clm_apply (x := z) momentumVector.hasFDerivAt
  have hh : HasFDerivAt (chartKinetic m)
      ((2*m)⁻¹ • ((S z).comp momentumVector + S.flip (momentumVector z))) (cotCoords q) :=
    hF.const_mul ((2*m)⁻¹)
  have hD : MDifferentiableAt IW IR (chartKinetic m) (cotCoords q) :=
    hh.differentiableAt.mdifferentiableAt
  have hC := (cotCoords_smooth q).mdifferentiableAt (by simp)
  rw [kinetic_coordinates,mfderiv_comp q hD hC,kinetic_coords_derivative,
    mfderiv_eq_fderiv,hh.fderiv]
  let p : Cov := q.snd
  change (2*m)⁻¹ * (p (rieszVector v.2) + v.2 (rieszVector p)) =
    v.2 (m⁻¹ • rieszVector p)
  rw [dual_riesz_symm p v.2,map_smul,smul_eq_mul,_root_.mul_inv_rev]
  norm_num
  ring

theorem actualFreeKinetic_hamiltonian (m : ℝ) (q : NativeCotangent) :
    actualNativeCotangentHamiltonian (actualFreeKinetic m) q =
      (m⁻¹ • rieszVector q.snd,0) := by
  apply actualNativeCanonicalContraction.injective
  rw [actualNativeCotangentHamiltonian,actualNativeCanonicalContraction.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro v
  let x : W := (m⁻¹ • rieszVector q.snd,0)
  change (mfderiv IT IR (actualFreeKinetic m) q v : ℝ) =
    actualNativeCanonicalContraction x v
  calc
    _ = v.2 (m⁻¹ • rieszVector q.snd) := actualFreeKinetic_derivative m q v
    _ = nativeCanonicalTwo q ![x,v] := by
      rw [nativeCanonicalTwo_eval]
      change v.2 (m⁻¹ • rieszVector q.snd) =
        v.2 (m⁻¹ • rieszVector q.snd) - (0 : Cov) v.1
      simp
    _ = _ := (actualNativeCanonicalContraction_eval q x v).symm

/-- Differentiate the literal actual SO(3) pullback in the Gram
manifold; its derivative on each actual angular generator vanishes. -/
theorem actualFreeKinetic_angular_derivative_zero (m : ℝ) (A : Skew) (q : NativeCotangent) :
    (mfderiv IT IR (actualFreeKinetic m) q
      (mfderiv IG IT (actualSO3Orbit q) 1 A) : ℝ) = 0 := by
  let H := actualFreeKinetic m
  let O := actualSO3Orbit q
  have hc : H ∘ O = fun _ : SO3 => H q := by
    funext g
    exact congrFun (actualFreeKinetic_pullback m g) q
  have hdH : MDifferentiableAt IT IR H (O 1) :=
    (actualFreeKinetic_contMDiff m (O 1)).mdifferentiableAt (by simp)
  have hdO : MDifferentiableAt IG IT O (1 : SO3) :=
    (actualSO3Orbit_hasMFDerivAt_one q).mdifferentiableAt
  have hh := mfderiv_comp_apply (f := O) (g := H) (1 : SO3) hdH hdO A
  rw [hc,mfderiv_const] at hh
  have he : O 1 = q := nativeCotangentRotation_one q
  let u : W := mfderiv IG IT O 1 A
  change (0 : ℝ) = mfderiv IT IR H (O 1) u at hh
  exact (hh.trans (congrArg (fun s : NativeCotangent =>
    (mfderiv IT IR H s u : ℝ)) he)).symm

private theorem canonical_two_swap (q : NativeCotangent) (u v : W) :
    nativeCanonicalTwo q ![u,v] = -nativeCanonicalTwo q ![v,u] := by
  rw [nativeCanonicalTwo_eval,nativeCanonicalTwo_eval]
  ring

theorem actualFreeKinetic_commutes_with_comoment (m : ℝ) (A : Skew) (q : NativeCotangent) :
    actualNativeCotangentPoisson (actualFreeKinetic m) (actualNativeSO3Comoment A) q = 0 ∧
    actualNativeCotangentPoisson (actualNativeSO3Comoment A) (actualFreeKinetic m) q = 0 := by
  have h₁ :
      actualNativeCotangentPoisson (actualFreeKinetic m) (actualNativeSO3Comoment A) q = 0 := by
    unfold actualNativeCotangentPoisson
    rw [actualNativeCotangentHamiltonian,actualNativeSO3Comoment_hamiltonian A q,
      actualNativeCanonicalContraction_inverse_eval]
    exact actualFreeKinetic_angular_derivative_zero m A q
  refine ⟨h₁,?_⟩
  let u := actualNativeCotangentHamiltonian (actualNativeSO3Comoment A) q
  let v := actualNativeCotangentHamiltonian (actualFreeKinetic m) q
  change nativeCanonicalTwo q ![u,v] = 0
  calc
    _ = -nativeCanonicalTwo q ![v,u] := canonical_two_swap q u v
    _ = 0 := by
      change -actualNativeCotangentPoisson (actualFreeKinetic m) (actualNativeSO3Comoment A) q = 0
      rw [h₁,neg_zero]

/-- Ordinary time along an actual supplied solution. The true angular
component's derivative is zero, without postulating any flow exists. -/
theorem actualFreeKinetic_angular_conservation (m : ℝ) (A : Skew) (γ : ℝ → NativeCotangent)
    (hγ : MDifferentiable IR IT γ)
    (hode : ∀ t : ℝ, (mfderiv IR IT γ t (1 : ℝ) : W) =
      actualNativeCotangentHamiltonian (actualFreeKinetic m) (γ t)) (t s : ℝ) :
    actualNativeSO3Comoment A (γ t) = actualNativeSO3Comoment A (γ s) := by
  let f := actualNativeSO3Comoment A
  have hf : ∀ y, MDifferentiableAt IT IR f y := fun y =>
    (actualNativeSO3Comoment_contMDiff A y).mdifferentiableAt (by simp)
  have hD : Differentiable ℝ (f ∘ γ) :=
    mdifferentiable_iff_differentiable.mp (fun t => (hf (γ t)).comp t (hγ t))
  apply is_const_of_deriv_eq_zero hD _ t s
  intro a
  have hj : deriv (f ∘ γ) a = (mfderiv IR IR (f ∘ γ) a (1 : ℝ) : ℝ) := by
    let L : ℝ →L[ℝ] ℝ := mfderiv IR IR (f ∘ γ) a
    have hL : L = fderiv ℝ (f ∘ γ) a := mfderiv_eq_fderiv
    change deriv (f ∘ γ) a = L 1
    rw [hL]
    exact fderiv_apply_one_eq_deriv.symm
  have hh := mfderiv_comp_apply (f := γ) (g := f) a (hf (γ a)) (hγ a) (1 : ℝ)
  have hc := (actualFreeKinetic_commutes_with_comoment m A (γ a)).2
  let v := actualNativeCotangentHamiltonian (actualFreeKinetic m) (γ a)
  change nativeCanonicalTwo (γ a)
    ![actualNativeCanonicalContraction.symm (mfderiv IT IR f (γ a)),v] = 0 at hc
  rw [actualNativeCanonicalContraction_inverse_eval] at hc
  exact (hj.trans hh).trans ((congrArg (fun x : W => (mfderiv IT IR f (γ a) x : ℝ))
    (hode a)).trans hc)

#print axioms actualFreeKinetic_contMDiff
#print axioms actualFreeKinetic_pullback
#print axioms actualFreeKinetic_derivative
#print axioms actualFreeKinetic_hamiltonian
#print axioms actualFreeKinetic_angular_derivative_zero
#print axioms actualFreeKinetic_commutes_with_comoment
#print axioms actualFreeKinetic_angular_conservation
end CannasHarness.Chapter22ActualSO3NativeFreeKinetic
