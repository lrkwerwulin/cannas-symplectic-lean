import CannasHarness.Chapter26ActualHW20NativeCPFSDescent

/-!
# Smoothness and closedness of every actual affine tensor

The real normalized homogeneous curvature is the exterior
derivative of the real part of the normalized logarithmic primitive.
Pull back this real primitive along the true affine representative.
This supplies an actual smooth primitive, not a closedness premise.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch26HW20Hopf
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

private theorem hw20ExtDeriv_postCLM {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (B : ℂ →L[ℝ] ℝ) (b : V → V [⋀^Fin k]→L[ℝ] ℂ) (x : V)
    (hb : DifferentiableAt ℝ b x) :
    extDeriv (fun y => B.compContinuousAlternatingMap (b y)) x =
      B.compContinuousAlternatingMap (extDeriv b x) := by
  let L := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ V ℂ ℝ (Fin k) B
  have h : DifferentiableAt ℝ (fun y => B.compContinuousAlternatingMap (b y)) x :=
    L.differentiableAt.comp x hb
  apply ContinuousAlternatingMap.ext
  intro u
  rw [extDeriv_apply h]
  change (∑ i : Fin (k+1), (-1 : ℤ)^i.val •
    fderiv ℝ (fun y => B (b y (i.removeNth u))) x (u i)) = B (extDeriv b x u)
  rw [extDeriv_apply hb,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : DifferentiableAt ℝ (fun y => b y (i.removeNth u)) x :=
    (ContinuousAlternatingMap.apply ℝ V ℂ (i.removeNth u)).differentiableAt.comp x hb
  have hd := (B.hasFDerivAt.comp x he.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => B (b y (i.removeNth u))) x =
    B.comp (fderiv ℝ (fun y => b y (i.removeNth u)) x) at hd
  rw [hd,ContinuousLinearMap.comp_apply,map_zsmul]

/-- The real component of multiplication by the literal complex i/2. -/
private def hw20RealCurvatureFactor : ℂ →L[ℝ] ℝ :=
  (-(1/2) : ℝ) • Complex.imCLM

private theorem hw20RealCurvatureFactor_eval (c : ℂ) :
    hw20RealCurvatureFactor c = ((Complex.I/2) * c).re := by
  change -(1/2 : ℝ) * c.im = ((Complex.I/2) * c).re
  rw [Complex.mul_re]
  simp only [Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.I_re,Complex.I_im,zero_div,zero_mul,zero_sub]
  ring

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "E" => EuclideanSpace ℂ N
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "F" => HW20CPModel n

def hw20HomogeneousRealPrimitive (n : ℕ) (z : EuclideanSpace ℂ (Fin (n+1))) :
    (EuclideanSpace ℂ (Fin (n+1))) [⋀^Fin 1]→L[ℝ] ℝ :=
  hw20RealCurvatureFactor.compContinuousAlternatingMap (homogeneousBar z)

theorem hw20HomogeneousRealPrimitive_smoothAt (z : E) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (hw20HomogeneousRealPrimitive n) z :=
  (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℝ (Fin 1)
    hw20RealCurvatureFactor).contDiff.contDiffAt.comp z (homogeneousBar_smooth_at z hz)

theorem hw20HomogeneousRealPrimitive_extDeriv (z : E) (hz : z ≠ 0) :
    extDeriv (hw20HomogeneousRealPrimitive n) z = hw20HomogeneousRealFS n z := by
  unfold hw20HomogeneousRealPrimitive
  rw [hw20ExtDeriv_postCLM _ _ _ ((homogeneousBar_smooth_at z hz).differentiableAt (by simp))]
  apply ContinuousAlternatingMap.ext
  intro v
  exact hw20RealCurvatureFactor_eval (extDeriv homogeneousBar z v)

private def hw20OldAffineLinear (i : N) : F →L[ℂ] (N → ℂ) :=
  ({toFun := fun w => hw16ProjectiveAffineVector 0 i w - hw16ProjectiveAffineVector 0 i 0
    map_add' := by
      intro u v
      funext j
      by_cases hj : j = i
      · simp [hw16ProjectiveAffineVector,hj]
      · simp [hw16ProjectiveAffineVector,hj]
    map_smul' := by
      intro c v
      funext j
      by_cases hj : j = i
      · simp [hw16ProjectiveAffineVector,hj]
      · simp [hw16ProjectiveAffineVector,hj]} : F →ₗ[ℂ] (N → ℂ)).toContinuousLinearMap

/-- The actual derivative of the normalized affine representative
is constant, with both source and target kept as real tangent models. -/
def hw20CPRepresentativeLinear (i : N) : A →L[ℂ] E :=
  (hw20CPRawEquiv n).symm.toContinuousLinearMap.comp
    ((hw20OldAffineLinear i).comp (hw20CPReindexLin i).symm.toContinuousLinearMap)

private theorem hw20CPRepresentative_const_add (i : N) :
    hw20CPRepresentative i = fun w => hw20CPRepresentative i 0 + hw20CPRepresentativeLinear i w := by
  funext w
  apply (hw20CPRawEquiv n).injective
  simp [hw20CPRepresentative,hw20CPRepresentativeLinear,hw20OldAffineLinear]

theorem hw20CPRepresentative_fderiv (i : N) (w : A) :
    fderiv ℝ (hw20CPRepresentative i) w = (hw20CPRepresentativeLinear i).restrictScalars ℝ := by
  rw [hw20CPRepresentative_const_add]
  exact (((hw20CPRepresentativeLinear i).restrictScalars ℝ).hasFDerivAt.const_add
    (hw20CPRepresentative i 0)).fderiv

/-- A true local affine primitive; the form need not be globally exact
on projective space, and no such assertion is made. -/
def hw20AffineRealPrimitive (i : N) (w : A) : A [⋀^Fin 1]→L[ℝ] ℝ :=
  (hw20HomogeneousRealPrimitive n (hw20CPRepresentative i w)).compContinuousLinearMap
    (fderiv ℝ (hw20CPRepresentative i) w)

theorem hw20AffineRealPrimitive_smooth (i : N) : ContDiff ℝ ∞ (hw20AffineRealPrimitive i) := by
  let D := (hw20CPRepresentativeLinear i).restrictScalars ℝ
  let L : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (A [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM D
  have hr : (hw20AffineRealPrimitive i) = fun w => L (hw20HomogeneousRealPrimitive n (hw20CPRepresentative i w)) := by
    funext w
    unfold hw20AffineRealPrimitive
    rw [hw20CPRepresentative_fderiv]
    rfl
  rw [hr]
  refine L.contDiff.comp (contDiff_iff_contDiffAt.mpr fun w => ?_)
  exact (hw20HomogeneousRealPrimitive_smoothAt _ (hw20CPRepresentative_ne_zero i w)).comp w
    (hw20CPRepresentative_smooth i).contDiffAt

theorem hw20RealAffineFS_eq_extDeriv (i : N) : hw20RealAffineFS i = extDeriv (hw20AffineRealPrimitive i) := by
  funext w
  have hs := (hw20HomogeneousRealPrimitive_smoothAt _ (hw20CPRepresentative_ne_zero i w)).differentiableAt
    (by simp)
  have he : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hd := extDeriv_pullback hs (hw20CPRepresentative_smooth i).contDiffAt (by simpa using he)
  exact ((hd.trans (congrArg
    (fun f : E [⋀^Fin 2]→L[ℝ] ℝ => f.compContinuousLinearMap (fderiv ℝ (hw20CPRepresentative i) w))
    (hw20HomogeneousRealPrimitive_extDeriv _ (hw20CPRepresentative_ne_zero i w)))).symm)

theorem hw20RealAffineFS_smooth (i : N) :
    ContDiff ℝ ∞ (fun w : A => (show A [⋀^Fin 2]→L[ℝ] ℝ from hw20RealAffineFS i w)) := by
  have he : (fun w : A => (show A [⋀^Fin 2]→L[ℝ] ℝ from hw20RealAffineFS i w)) =
      extDeriv (hw20AffineRealPrimitive i) := hw20RealAffineFS_eq_extDeriv i
  rw [he]
  exact (alternatizeUncurryFinCLM (n := 1) ℝ A ℝ).contDiff.comp
    ((contDiff_infty_iff_fderiv.mp (hw20AffineRealPrimitive_smooth i)).2)

theorem hw20RealAffineFS_extDeriv_zero (i : N) : extDeriv (hw20RealAffineFS i) = 0 := by
  rw [hw20RealAffineFS_eq_extDeriv]
  have he : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  exact extDeriv_extDeriv (hw20AffineRealPrimitive_smooth i) (by simpa using he)

#print axioms hw20HomogeneousRealPrimitive_extDeriv
#print axioms hw20CPRepresentative_fderiv
#print axioms hw20AffineRealPrimitive_smooth
#print axioms hw20RealAffineFS_eq_extDeriv
#print axioms hw20RealAffineFS_smooth
#print axioms hw20RealAffineFS_extDeriv_zero
end CannasHarness.Smooth.Ch26HW20NativeCP
