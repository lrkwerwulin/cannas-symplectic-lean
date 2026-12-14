import CannasHarness.Chapter22ActualSO3NativeFreeKinetic

/-! Supplemental free-flight example for the original §22.4 cotangent
rotations: the actual #610 kinetic Hamiltonian has a jointly smooth
all-time flow on the same native cotangent bundle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
noncomputable section

open Function Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3NativeFreeFlow
open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3CotangentJoint Chapter22ActualSO3NativeCotangentComoment
  Chapter22ActualSO3NativeFreeKinetic
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,Position)
local notation "ID" => 𝓘(ℝ,Cov)
local notation "IP" => 𝓘(ℝ,Phase)
local notation "IT" => ModelWithCorners.prod IB ID
local notation "IJ" => ModelWithCorners.prod IR IT
local notation "W" => Position × Cov
local notation "IW" => 𝓘(ℝ,W)

def actualFreeVelocity (m : ℝ) (q : NativeCotangent) : W :=
  (m⁻¹ • rieszVector q.snd,0)

/-- Actual cotangent free flow, with its covector carried to the
literal new base-point fiber of the same tangent-manifold model. -/
def actualFreeFlow (m t : ℝ) (q : NativeCotangent) : NativeCotangent :=
  cotPack (q.proj + t • (actualFreeVelocity m q).1,q.snd)

@[simp] theorem actualFreeFlow_fiber (m t : ℝ) (q : NativeCotangent) :
    (cotCoords (actualFreeFlow m t q)).2 = (cotCoords q).2 := rfl

@[simp] theorem actualFreeFlow_zero (m : ℝ) (q : NativeCotangent) :
    actualFreeFlow m 0 q = q := by
  change cotPack (q.proj + 0 • (actualFreeVelocity m q).1,q.snd) = q
  rw [zero_smul,add_zero]
  exact cotPack_coords q

theorem actualFreeFlow_add (m t s : ℝ) (q : NativeCotangent) :
    actualFreeFlow m (t+s) q = actualFreeFlow m t (actualFreeFlow m s q) := by
  let v : Position := (actualFreeVelocity m q).1
  change cotPack (q.proj + (t+s) • v,q.snd) = cotPack ((q.proj+s • v)+t • v,q.snd)
  congr 1
  apply Prod.ext
  · rw [add_comm t s,add_smul,add_assoc]
  · rfl

theorem actualFreeFlow_joint_contMDiff (m : ℝ) :
    ContMDiff IJ IT ∞ (fun z : ℝ × NativeCotangent => actualFreeFlow m z.1 z.2) := by
  have ht : ContMDiff IJ IR ∞ (Prod.fst : ℝ × NativeCotangent → ℝ) := contMDiff_fst
  have hq : ContMDiff IJ IT ∞ (Prod.snd : ℝ × NativeCotangent → NativeCotangent) :=
    contMDiff_snd
  have hx : ContMDiff IJ IB ∞ (fun z : ℝ × NativeCotangent => z.2.proj) :=
    cotProj_smooth.comp hq
  have hR : ContMDiff IJ IP ∞ (fun z : ℝ × NativeCotangent => phaseRieszUnpack z.2) :=
    phaseRieszUnpack_isSmooth.comp hq
  have hy : ContMDiff IJ IB ∞ (fun z : ℝ × NativeCotangent => rieszVector z.2.snd) :=
    contDiff_snd.contMDiff.comp hR
  have hm : ContMDiff IJ IR ∞ (fun _ : ℝ × NativeCotangent => m⁻¹) :=
    contMDiff_const
  have hv : ContMDiff IJ IB ∞ (fun z : ℝ × NativeCotangent =>
      z.1 • (m⁻¹ • rieszVector z.2.snd)) :=
    ht.smul (hm.smul hy)
  have hξ : ContMDiff IJ ID ∞ (fun z : ℝ × NativeCotangent => (cotCoords z.2).2) :=
    contDiff_snd.contMDiff.comp (cotCoords_smooth.comp hq)
  exact cotPack_smooth.comp ((hx.add hv).prodMk_space hξ)

theorem actualFreeFlow_time_contMDiff (m t : ℝ) :
    ContMDiff IT IT ∞ (actualFreeFlow m t) :=
  (actualFreeFlow_joint_contMDiff m).comp
    ((contMDiff_const : ContMDiff IT IR ∞ (fun _ : NativeCotangent => t)).prodMk contMDiff_id)

def actualFreeFlow_diffeomorph (m t : ℝ) : NativeCotangent ≃ₘ⟮IT,IT⟯ NativeCotangent where
  toFun := actualFreeFlow m t
  invFun := actualFreeFlow m (-t)
  left_inv q := by rw [← actualFreeFlow_add,neg_add_cancel,actualFreeFlow_zero]
  right_inv q := by rw [← actualFreeFlow_add,add_neg_cancel,actualFreeFlow_zero]
  contMDiff_toFun := actualFreeFlow_time_contMDiff m t
  contMDiff_invFun := actualFreeFlow_time_contMDiff m (-t)

private theorem actualPackDerivative (z : W) :
    mfderiv IW IT cotPack z = ContinuousLinearMap.id ℝ W := by
  have h := mfderivWithin_range_extChartAt_symm (I := IT) (x := cotPack z)
  rw [ModelWithCorners.range_eq_univ IT,mfderivWithin_univ,
    preferredNativeCotangentChart_inverse,cotangent_extChart_coordinates,cotCoords_pack] at h
  exact h

def actualFreeClockLinear (m : ℝ) (q : NativeCotangent) : ℝ →L[ℝ] W :=
  ContinuousLinearMap.toSpanSingleton ℝ (actualFreeVelocity m q)

private def clockCoords (m : ℝ) (q : NativeCotangent) (t : ℝ) : W :=
  cotCoords q + actualFreeClockLinear m q t

private theorem actualFlow_clockCoordinates (m : ℝ) (q : NativeCotangent) :
    (fun t : ℝ => actualFreeFlow m t q) = cotPack ∘ clockCoords m q := by
  funext t
  change cotPack (q.proj+t • (actualFreeVelocity m q).1,q.snd) =
    cotPack (q.proj+t • (actualFreeVelocity m q).1,(cotCoords q).2+t • (0 : Cov))
  rw [smul_zero,add_zero]
  rfl

/-- The actual native mfderiv is the velocity, not just the derivative
of one component in an auxiliary space. -/
theorem actualFreeFlow_mfderiv (m : ℝ) (q : NativeCotangent) (t : ℝ) :
    mfderiv IR IT (fun s : ℝ => actualFreeFlow m s q) t = actualFreeClockLinear m q := by
  have h : HasFDerivAt (clockCoords m q) (actualFreeClockLinear m q) t :=
    (actualFreeClockLinear m q).hasFDerivAt.const_add (cotCoords q)
  have H : HasMFDerivAt IR IW (clockCoords m q) t (actualFreeClockLinear m q) := h.hasMFDerivAt
  have K : MDifferentiableAt IW IT cotPack (clockCoords m q t) :=
    (cotPack_smooth (clockCoords m q t)).mdifferentiableAt (by simp)
  rw [actualFlow_clockCoordinates,mfderiv_comp t K H.mdifferentiableAt,H.mfderiv,
    actualPackDerivative]
  exact ContinuousLinearMap.id_comp _

theorem actualFreeFlow_solves_kinetic (m : ℝ) (q : NativeCotangent) (t : ℝ) :
    (mfderiv IR IT (fun s : ℝ => actualFreeFlow m s q) t (1 : ℝ) : W) =
      actualNativeCotangentHamiltonian (actualFreeKinetic m) (actualFreeFlow m t q) := by
  have h := DFunLike.congr_fun (actualFreeFlow_mfderiv m q t) (1 : ℝ)
  have hh : actualFreeClockLinear m q 1 = actualFreeVelocity m q := one_smul ℝ _
  exact h.trans (hh.trans (actualFreeKinetic_hamiltonian m (actualFreeFlow m t q)).symm)

private theorem actualFreeFlow_metric_coordinates (m t : ℝ) (p : Phase) :
    actualFreeFlow m t (phaseRieszPack p) =
      phaseRieszPack (p.1 + t • (m⁻¹ • p.2),p.2) := by
  change cotPack (p.1 + t • (m⁻¹ • rieszVector (rieszCovector p.2)),rieszCovector p.2) = _
  rw [rieszVector_covector]
  rfl

theorem actualFreeFlow_commutes_rotation (m t : ℝ) (g : SO3) (q : NativeCotangent) :
    actualFreeFlow m t (nativeCotangentRotation g q) =
      nativeCotangentRotation g (actualFreeFlow m t q) := by
  obtain ⟨p,hp⟩ := phaseRieszEquiv.surjective q
  change phaseRieszPack p = q at hp
  rw [← hp,nativeCotangentRotation_Riesz_square,actualFreeFlow_metric_coordinates,
    actualFreeFlow_metric_coordinates,nativeCotangentRotation_Riesz_square]
  rw [map_add,map_smul,map_smul]

private theorem clockChartActualDerivative (q : NativeCotangent) :
    mfderiv IT IW cotCoords q = ContinuousLinearMap.id ℝ W := by
  have h : ((extChartAt IT q) : NativeCotangent → W) = cotCoords :=
    funext (cotangent_extChart_coordinates q)
  rw [← h]
  exact mfderiv_extChartAt_self

private theorem wholeClock_derivative_in_actual_chart (m : ℝ) (γ : ℝ → NativeCotangent)
    (hγ : MDifferentiable IR IT γ)
    (hode : ∀ s : ℝ, (mfderiv IR IT γ s (1 : ℝ) : W) =
      actualNativeCotangentHamiltonian (actualFreeKinetic m) (γ s)) (t : ℝ) :
    HasFDerivAt (cotCoords ∘ γ) (actualFreeClockLinear m (γ t)) t := by
  have ht := (cotCoords_smooth (γ t)).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (cotCoords ∘ γ) t :=
    mdifferentiableAt_iff_differentiableAt.mp (ht.comp t (hγ t))
  let L : ℝ →L[ℝ] W := mfderiv IR IW (cotCoords ∘ γ) t
  have hL : fderiv ℝ (cotCoords ∘ γ) t = L := mfderiv_eq_fderiv.symm
  have e : L 1 = actualFreeVelocity m (γ t) := by
    have h := mfderiv_comp_apply (f := γ) (g := cotCoords) t ht (hγ t) (1 : ℝ)
    let C : W →L[ℝ] W := mfderiv IT IW cotCoords (γ t)
    let v : W := mfderiv IR IT γ t (1 : ℝ)
    change L 1 = C v at h
    have hc : C = ContinuousLinearMap.id ℝ W := clockChartActualDerivative (γ t)
    rw [hc] at h
    exact h.trans ((hode t).trans (actualFreeKinetic_hamiltonian m (γ t)))
  have hEq : L = actualFreeClockLinear m (γ t) := by
    apply ContinuousLinearMap.ext
    intro r
    calc
      L r = r • L (1 : ℝ) := by rw [← map_smul,smul_eq_mul,mul_one]
      _ = actualFreeClockLinear m (γ t) r := by rw [e]; rfl
  have hh := hd.hasFDerivAt
  rwa [hL,hEq] at hh

/-- Uniqueness on the supplied all-real clock follows by first
holding the literal fiber constant, then subtracting the constant
base velocity in the actual cotangent chart. -/
theorem actualFreeFlow_unique_whole_clock (m : ℝ) (γ : ℝ → NativeCotangent)
    (hγ : MDifferentiable IR IT γ)
    (hode : ∀ s : ℝ, (mfderiv IR IT γ s (1 : ℝ) : W) =
      actualNativeCotangentHamiltonian (actualFreeKinetic m) (γ s)) (t : ℝ) :
    γ t = actualFreeFlow m t (γ 0) := by
  let Z := cotCoords ∘ γ
  let S := ContinuousLinearMap.snd ℝ Position Cov
  have hZ : ∀ s, HasFDerivAt Z (actualFreeClockLinear m (γ s)) s :=
    wholeClock_derivative_in_actual_chart m γ hγ hode
  have hP : ∀ s : ℝ, HasFDerivAt (S ∘ Z) (0 : ℝ →L[ℝ] Cov) s := by
    intro s
    have h := S.hasFDerivAt.comp s (hZ s)
    have he : S.comp (actualFreeClockLinear m (γ s)) = 0 := by
      apply ContinuousLinearMap.ext
      intro a
      change a • (0 : Cov) = (0 : Cov)
      exact smul_zero _
    rwa [he] at h
  have hp (s : ℝ) : (Z s).2 = (Z 0).2 :=
    is_const_of_fderiv_eq_zero (fun u => (hP u).differentiableAt)
      (fun u => (hP u).fderiv) s 0
  let A := actualFreeClockLinear m (γ 0)
  have hY : ∀ s : ℝ, HasFDerivAt (fun r => Z r - A r) (0 : ℝ →L[ℝ] W) s := by
    intro s
    have h := (hZ s).sub A.hasFDerivAt
    have he : actualFreeVelocity m (γ s) = actualFreeVelocity m (γ 0) := by
      exact congrArg (fun p : Cov => ((m⁻¹ • rieszVector p,0) : W)) (hp s)
    rw [show actualFreeClockLinear m (γ s) = A from congrArg (ContinuousLinearMap.toSpanSingleton ℝ) he,
      sub_self] at h
    exact h
  have hT := is_const_of_fderiv_eq_zero (fun u => (hY u).differentiableAt)
    (fun u => (hY u).fderiv) t 0
  change Z t - A t = Z 0 - A 0 at hT
  rw [map_zero,sub_zero] at hT
  have hz : Z t = Z 0 + A t := sub_eq_iff_eq_add.mp hT
  exact (cotPack_coords (γ t)).symm.trans
    ((congrArg cotPack hz).trans (congrFun (actualFlow_clockCoordinates m (γ 0)) t).symm)

#print axioms actualFreeFlow_add
#print axioms actualFreeFlow_joint_contMDiff
#print axioms actualFreeFlow_diffeomorph
#print axioms actualFreeFlow_mfderiv
#print axioms actualFreeFlow_solves_kinetic
#print axioms actualFreeFlow_commutes_rotation
#print axioms actualFreeFlow_unique_whole_clock
end CannasHarness.Chapter22ActualSO3NativeFreeFlow
