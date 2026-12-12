import CannasHarness.Chapter28ActualBookPolarInverseTangent
import CannasHarness.Chapter28ActualCornerGradientSymmetry
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Chapter28ActualPhaseGaugeMap
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter28ActualRegularBookShearTransfer
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28LiteralEuclideanTransitionPhase

theorem bookPolarAngularFactor_contDiff : ContDiff ℝ ∞ bookPolarAngularFactor := by
  have h : ContDiff ℝ ∞ (fun t : ℝ↦((2*Real.pi*t:ℝ):ℂ)*Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
  have hC : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
  have hE : ContDiff ℝ ∞ Complex.exp := hC.restrict_scalars ℝ
  change ContDiff ℝ ∞ (fun t : ℝ ↦ (Circle.exp (2*Real.pi*t):ℂ))
  simp only [Circle.coe_exp]
  exact hE.comp h

theorem bookPolarAngularFactor_cancel (t : ℝ) :
    bookPolarAngularFactor (-t)*bookPolarAngularFactor t=1 := by
  rw [←bookPolarAngularFactor_add,neg_add_cancel,bookPolarAngularFactor,mul_zero,Circle.exp_zero,Circle.coe_one]

variable {ι : Type}
local notation "V" => (ι→ℝ)
local notation "C" => (ι→ℂ)
local notation "P" => (V×V)

/-- Genuine phase-generated complex-coordinate rotation, with no
chosen argument or nonzero-radii assumption in its definition. -/
def actualBookPhaseGauge (τ : V→V) (z : C) : C :=
  fun i↦bookPolarAngularFactor (τ (actualComplexMomentRadii z) i)*z i

theorem actualBookPhaseGauge_norm (τ : V→V) (z : C) (i : ι) :
    ‖actualBookPhaseGauge τ z i‖=‖z i‖ := by
  rw [actualBookPhaseGauge,norm_mul,bookPolarAngularFactor_unit,one_mul]

theorem actualBookPhaseGauge_radii (τ : V→V) (z : C) :
    actualComplexMomentRadii (actualBookPhaseGauge τ z)=actualComplexMomentRadii z :=
  funext fun i↦congrArg (fun x : ℝ↦x^2) (actualBookPhaseGauge_norm τ z i)

theorem actualBookPhaseGauge_mapsTo_disk (τ : V→V) (r : ℝ) :
    MapsTo (actualBookPhaseGauge τ) (actualComplexPolydisk r) (actualComplexPolydisk r) := by
  intro z hz i hi
  change ‖actualBookPhaseGauge τ z i‖<r
  exact (actualBookPhaseGauge_norm τ z i) ▸ hz i hi

/-- True reverse rotation, including all collapsed coordinates. -/
theorem actualBookPhaseGauge_inv (τ : V→V) (z : C) :
    actualBookPhaseGauge (-τ) (actualBookPhaseGauge τ z)=z := by
  funext i
  unfold actualBookPhaseGauge at *
  change bookPolarAngularFactor (-(τ (actualComplexMomentRadii
    (actualBookPhaseGauge τ z)) i))*(bookPolarAngularFactor (τ (actualComplexMomentRadii z) i)*z i)=z i
  rw [actualBookPhaseGauge_radii,←mul_assoc,bookPolarAngularFactor_cancel,one_mul]

theorem actualBookPhaseGauge_two_sided (τ : V→V) :
    Function.LeftInverse (actualBookPhaseGauge (-τ)) (actualBookPhaseGauge τ) ∧
    Function.RightInverse (actualBookPhaseGauge (-τ)) (actualBookPhaseGauge τ) :=
  ⟨actualBookPhaseGauge_inv τ,fun z↦by simpa only [neg_neg] using actualBookPhaseGauge_inv (-τ) z⟩

theorem actualComplexMomentRadii_mapsTo_half (r : ℝ) (hr : 0<r) :
    MapsTo (actualComplexMomentRadii (ι:=ι)) (actualComplexPolydisk r) (finiteHalfMomentCorner (r^2)) := by
  intro z hz i hi
  have h := hz i hi
  change ‖z i‖<r at h
  change ‖z i‖^2∈Ico (0:ℝ) (r^2)
  exact ⟨sq_nonneg _,by nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hr (norm_nonneg (z i)))]⟩

theorem actualBookPhaseGauge_polar_eq (τ : V→V) (p : P) (hp : ∀i,0≤p.2 i) :
    actualBookPhaseGauge τ (finiteBookPolar (fun _↦(1:ℂ)) p) =
      finiteBookPolar (fun _↦(1:ℂ)) (actualBookAngleShear τ p) := by
  have hR : actualComplexMomentRadii (finiteBookPolar (fun _↦(1:ℂ)) p)=p.2 :=
    funext fun i↦finiteBookPolar_squared_norm (fun _↦(1:ℂ)) p i norm_one (hp i)
  apply finiteBookPolar_shear_conjugacy (actualBookPhaseGauge τ) (fun _↦1)
    (fun q i↦bookPolarAngularFactor (τ q i)) τ p
  · intro i
    unfold actualBookPhaseGauge
    rw [hR]
  · intro i
    rw [one_mul]

variable [Fintype ι]

theorem actualComplexMomentRadii_contDiff : ContDiff ℝ ∞ (actualComplexMomentRadii (ι:=ι)) := by
  apply contDiff_pi.mpr
  intro i
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι↦ℂ) i
  have hr : ContDiff ℝ ∞ (fun z : C↦(z i).re) := Complex.reCLM.contDiff.comp L.contDiff
  have hi : ContDiff ℝ ∞ (fun z : C↦(z i).im) := Complex.imCLM.contDiff.comp L.contDiff
  have hEq : (fun z : C↦(actualComplexMomentRadii z) i)=
      fun z : C↦(z i).re*(z i).re+(z i).im*(z i).im := funext fun z↦by
    change ‖z i‖^2=(z i).re*(z i).re+(z i).im*(z i).im
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  rw [hEq]
  exact (hr.mul hr).add (hi.mul hi)

/-- Ordinary smoothness on the original open complex polydisk,
even when the phase has only within regularity in squared radii. -/
theorem actualBookPhaseGauge_contDiffOn_complex (τ : V→V) (r : ℝ) (hr : 0<r)
    (hτ : ContDiffOn ℝ ∞ τ (finiteHalfMomentCorner (r^2))) :
    ContDiffOn ℝ ∞ (actualBookPhaseGauge τ) (actualComplexPolydisk r) := by
  have hM := hτ.comp actualComplexMomentRadii_contDiff.contDiffOn
    (actualComplexMomentRadii_mapsTo_half r hr)
  apply contDiffOn_pi.mpr
  intro i
  have hQ : ContDiffOn ℝ ∞ (fun z : C↦τ (actualComplexMomentRadii z) i) (actualComplexPolydisk r) :=
    contDiffOn_pi.mp hM i
  exact (bookPolarAngularFactor_contDiff.comp_contDiffOn hQ).mul
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι↦ℂ) i).contDiff.contDiffOn)
end CannasHarness.Chapter28ActualPhaseGaugeMap
