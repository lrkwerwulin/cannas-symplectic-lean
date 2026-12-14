import CannasHarness.Chapter29LiteralBookSphereNativeRotationJet
import CannasHarness.Chapter29LiteralBookSphereRoundAreaComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1750000
noncomputable section

open Set Function Topology Complex ContinuousLinearMap
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29LiteralBookSpherePhysicalHeightJets
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSphereRoundAreaComparison
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativeRotationJet

local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "I₃" => 𝓘(ℝ,BookCartesian3)

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I₂ ∞ BookRoundSphere := bookRoundSphere_real_isManifold

def bookSphereCartesianSlot (i : Fin 3) : BookCartesian3 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

theorem bookPhysicalHeight_contMDiff :
    ContMDiff I₂ I₁ ∞ bookSphereHeight :=
  (bookSphereCartesianSlot 2).contDiff.contMDiff.comp bookSphereCartesian_contMDiff

theorem bookPhysicalHeight_mfderiv (p : BookRoundSphere) (v : TangentSpace I₂ p) :
    mfderiv I₂ I₁ bookSphereHeight p v =
      (mfderiv I₂ I₃ bookSphereCartesian p v) 2 := by
  have hp : MDifferentiableAt I₂ I₃ bookSphereCartesian p :=
    bookSphereCartesian_contMDiff.mdifferentiableAt (by simp)
  have hl : MDifferentiableAt I₃ I₁ (bookSphereCartesianSlot 2) (bookSphereCartesian p) :=
    (bookSphereCartesianSlot 2).differentiableAt.mdifferentiableAt
  have hm : (mfderiv I₃ I₁ (bookSphereCartesianSlot 2) (bookSphereCartesian p) :
      BookCartesian3 →L[ℝ] ℝ) = bookSphereCartesianSlot 2 :=
    ((bookSphereCartesianSlot 2).hasFDerivAt
      (x := bookSphereCartesian p)).hasMFDerivAt.mfderiv
  exact (mfderiv_comp_apply (x := p) hl hp v).trans
    (congrArg (fun L : BookCartesian3 →L[ℝ] ℝ => L (mfderiv I₂ I₃ bookSphereCartesian p v)) hm)

def bookSphereCartesianDot (p v : BookCartesian3) : ℝ :=
  p 0 * v 0 + p 1 * v 1 + p 2 * v 2

def bookSphereCartesianEnergy (p : BookCartesian3) : ℝ :=
  bookSphereCartesianDot p p

theorem bookSphereCartesianEnergy_unit (p : BookRoundSphere) :
    bookSphereCartesianEnergy (bookSphereCartesian p) = 1 := by
  have h := bookSphere_coordinates_energy p
  rw [Complex.normSq_apply,pow_two] at h
  exact h

def bookSphereCartesianEnergyJet (p : BookCartesian3) : BookCartesian3 →L[ℝ] ℝ :=
  (p 0 • bookSphereCartesianSlot 0 + p 0 • bookSphereCartesianSlot 0) +
  (p 1 • bookSphereCartesianSlot 1 + p 1 • bookSphereCartesianSlot 1) +
  (p 2 • bookSphereCartesianSlot 2 + p 2 • bookSphereCartesianSlot 2)

theorem bookSphereCartesianEnergy_hasFDerivAt (p : BookCartesian3) :
    HasFDerivAt bookSphereCartesianEnergy (bookSphereCartesianEnergyJet p) p := by
  have h0 : HasFDerivAt (fun w : BookCartesian3 => w 0) (bookSphereCartesianSlot 0) p :=
    (bookSphereCartesianSlot 0).hasFDerivAt
  have h1 : HasFDerivAt (fun w : BookCartesian3 => w 1) (bookSphereCartesianSlot 1) p :=
    (bookSphereCartesianSlot 1).hasFDerivAt
  have h2 : HasFDerivAt (fun w : BookCartesian3 => w 2) (bookSphereCartesianSlot 2) p :=
    (bookSphereCartesianSlot 2).hasFDerivAt
  exact ((h0.mul h0).add (h1.mul h1)).add (h2.mul h2)

theorem bookSphereCartesianEnergyJet_apply (p v : BookCartesian3) :
    bookSphereCartesianEnergyJet p v = 2 * bookSphereCartesianDot p v := by
  simp [bookSphereCartesianEnergyJet,bookSphereCartesianDot,bookSphereCartesianSlot]
  ring

/-- A true tangent vector pushed forward through the actual Cartesian
inclusion is orthogonal to the unit radial vector. -/
theorem bookSphereNativeCartesian_tangent (p : BookRoundSphere) (v : TangentSpace I₂ p) :
    bookSphereCartesianDot (bookSphereCartesian p)
      (mfderiv I₂ I₃ bookSphereCartesian p v) = 0 := by
  have hf : MDifferentiableAt I₂ I₃ bookSphereCartesian p :=
    bookSphereCartesian_contMDiff.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I₃ I₁ bookSphereCartesianEnergy (bookSphereCartesian p) :=
    (bookSphereCartesianEnergy_hasFDerivAt (bookSphereCartesian p)).differentiableAt.mdifferentiableAt
  have he : bookSphereCartesianEnergy ∘ bookSphereCartesian = fun _ : BookRoundSphere => (1 : ℝ) :=
    funext bookSphereCartesianEnergy_unit
  have hd := mfderiv_comp_apply (x := p) hg hf v
  rw [he,mfderiv_const] at hd
  have hm : (mfderiv I₃ I₁ bookSphereCartesianEnergy (bookSphereCartesian p) :
      BookCartesian3 →L[ℝ] ℝ) = bookSphereCartesianEnergyJet (bookSphereCartesian p) :=
    (bookSphereCartesianEnergy_hasFDerivAt (bookSphereCartesian p)).hasMFDerivAt.mfderiv
  have hz : (0 : ℝ) =
      bookSphereCartesianEnergyJet (bookSphereCartesian p) (mfderiv I₂ I₃ bookSphereCartesian p v) :=
    hd.trans (congrArg (fun L : BookCartesian3 →L[ℝ] ℝ => L (mfderiv I₂ I₃ bookSphereCartesian p v)) hm)
  rw [bookSphereCartesianEnergyJet_apply] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (by norm_num)

def bookSphereClockCartesianVelocity (p : BookRoundSphere) : BookCartesian3 :=
  ![-(2*Real.pi) * bookSphereCartesian p 1, (2*Real.pi) * bookSphereCartesian p 0, 0]

private theorem bookSphereClockHorizontal_hasDerivAt (p : BookRoundSphere) :
    HasDerivAt (fun t : ℝ => bookSphereHorizontal (bookSphereRealRotation t p))
      (bookSpherePeriodRate * bookSphereHorizontal p) 0 := by
  have he : (fun t : ℝ => bookSphereHorizontal (bookSphereRealRotation t p)) =
      fun t => bookSpherePoleCharacter false t * bookSphereHorizontal p :=
    funext (fun t => bookSphereRealRotation_horizontal t p)
  rw [he]
  have h : HasDerivAt (fun t : ℝ => bookSpherePoleCharacter false t * bookSphereHorizontal p)
      (bookSpherePoleCharacter false 0 * bookSphereRateInPoleChart false * bookSphereHorizontal p) 0 :=
    (bookSpherePoleCharacter_hasDerivAt false 0).mul_const (bookSphereHorizontal p)
  rw [bookSpherePoleCharacter_zero,one_mul] at h
  exact h

private theorem physical_real_velocity (p : BookRoundSphere) :
    (bookSpherePeriodRate * bookSphereHorizontal p).re = -(2*Real.pi) * bookSphereCartesian p 1 := by
  simp [bookSpherePeriodRate,bookSphereCartesian,bookSphereHorizontal,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]

private theorem physical_im_velocity (p : BookRoundSphere) :
    (bookSpherePeriodRate * bookSphereHorizontal p).im = (2*Real.pi) * bookSphereCartesian p 0 := by
  simp [bookSpherePeriodRate,bookSphereCartesian,bookSphereHorizontal,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]

theorem bookSphereActualCartesianClock_hasFDerivAt (p : BookRoundSphere) :
    HasFDerivAt (fun t : ℝ => bookSphereCartesian (bookSphereRealRotation t p))
      (ContinuousLinearMap.toSpanSingleton ℝ (bookSphereClockCartesianVelocity p)) 0 := by
  apply hasFDerivAt_pi'.mpr
  intro j
  rw [ContinuousLinearMap.comp_toSpanSingleton]
  fin_cases j
  · have h := (Complex.reCLM.hasFDerivAt
        (x := bookSphereHorizontal (bookSphereRealRotation 0 p))).comp 0
        (bookSphereClockHorizontal_hasDerivAt p).hasFDerivAt
    rw [ContinuousLinearMap.comp_toSpanSingleton] at h
    change HasFDerivAt (fun t : ℝ => (bookSphereHorizontal (bookSphereRealRotation t p)).re)
      (toSpanSingleton ℝ (-(2*Real.pi) * bookSphereCartesian p 1)) 0
    rw [← physical_real_velocity]
    exact h
  · have h := (Complex.imCLM.hasFDerivAt
        (x := bookSphereHorizontal (bookSphereRealRotation 0 p))).comp 0
        (bookSphereClockHorizontal_hasDerivAt p).hasFDerivAt
    rw [ContinuousLinearMap.comp_toSpanSingleton] at h
    change HasFDerivAt (fun t : ℝ => (bookSphereHorizontal (bookSphereRealRotation t p)).im)
      (toSpanSingleton ℝ ((2*Real.pi) * bookSphereCartesian p 0)) 0
    rw [← physical_im_velocity]
    exact h
  · change HasFDerivAt (fun t : ℝ => bookSphereHeight (bookSphereRealRotation t p))
      (toSpanSingleton ℝ (0 : ℝ)) 0
    rw [show (fun t : ℝ => bookSphereHeight (bookSphereRealRotation t p)) =
      fun _ : ℝ => bookSphereHeight p from funext (fun t => bookSphereRealRotation_height t p),
      ContinuousLinearMap.toSpanSingleton_zero]
    exact hasFDerivAt_const (𝕜 := ℝ) (bookSphereHeight p) (0 : ℝ)

/-- The native derivative of the physical inclusion sends the true
unit-period generator to the genuine vector 2π(−y,x,0). -/
theorem bookSphereNativeGenerator_cartesian (p : BookRoundSphere) :
    mfderiv I₂ I₃ bookSphereCartesian p (bookSpherePeriodGenerator p) =
      bookSphereClockCartesianVelocity p := by
  have hf : MDifferentiableAt I₁ I₂ (fun t : ℝ => bookSphereRealRotation t p) 0 :=
    (bookSphereRealOrbit_smooth p).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I₂ I₃ bookSphereCartesian (bookSphereRealRotation 0 p) :=
    bookSphereCartesian_contMDiff.mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (x := (0 : ℝ)) hg hf (1 : ℝ)
  change mfderiv I₁ I₃ (fun t : ℝ => bookSphereCartesian (bookSphereRealRotation t p)) (0 : ℝ) (1 : ℝ) =
    mfderiv I₂ I₃ bookSphereCartesian (bookSphereRealRotation 0 p) (bookSpherePeriodGenerator p) at h
  rw [bookSphereRealRotation_zero] at h
  refine h.symm.trans ?_
  let f : ℝ → BookCartesian3 := fun t => bookSphereCartesian (bookSphereRealRotation t p)
  change (mfderiv I₁ I₃ f 0 : ℝ →L[ℝ] BookCartesian3) (1 : ℝ) = _
  have hm : (mfderiv I₁ I₃ f 0 : ℝ →L[ℝ] BookCartesian3) =
      toSpanSingleton ℝ (bookSphereClockCartesianVelocity p) :=
    (bookSphereActualCartesianClock_hasFDerivAt p).hasMFDerivAt.mfderiv
  have hunit : (toSpanSingleton ℝ (bookSphereClockCartesianVelocity p) :
      ℝ →L[ℝ] BookCartesian3) (1 : ℝ) = bookSphereClockCartesianVelocity p := one_smul ℝ _
  exact (congrArg (fun L : ℝ →L[ℝ] BookCartesian3 => L (1 : ℝ)) hm).trans hunit

#print axioms bookPhysicalHeight_contMDiff
#print axioms bookPhysicalHeight_mfderiv
#print axioms bookSphereCartesianEnergy_unit
#print axioms bookSphereCartesianEnergy_hasFDerivAt
#print axioms bookSphereNativeCartesian_tangent
#print axioms bookSphereActualCartesianClock_hasFDerivAt
#print axioms bookSphereNativeGenerator_cartesian
end CannasHarness.Chapter29LiteralBookSpherePhysicalHeightJets
