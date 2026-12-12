import CannasHarness.Chapter27ActualCirclePeriodizationSubgroup
import Mathlib.Analysis.Real.Cardinality

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
namespace CannasHarness.Chapter28ActualFullPhasePeriodReadout
open CannasHarness.Smooth.Ch27ClosedLiftLattice

variable {K N : Type}
local notation "exp₀" => actualTorusPeriodization
local notation "ℤ₀" => realIntegerLatticePoint

/-- Exact returns of the fixed native period-one map, in the original
ambient integer lattice rather than a real spanning condition. -/
theorem actualPeriodization_returns_iff_integer (x:K→ℝ) :
    exp₀ x=1 ↔ ∃ z:K→ℤ,x=ℤ₀ z := by
  constructor
  · intro h
    have hc (k:K) : ∃ z:ℤ,x k=(z:ℝ) := by
      have hh := congrFun h k
      change Circle.exp (2*Real.pi*x k)=1 at hh
      obtain ⟨z,hz⟩ := Circle.exp_eq_one.mp hh
      refine ⟨z,mul_left_cancel₀ (show (2*Real.pi:ℝ)≠0 by positivity) ?_⟩
      simpa only [mul_comm (z:ℝ)] using hz
    choose z hz using hc
    exact ⟨z,funext hz⟩
  · rintro ⟨z,rfl⟩
    exact actualTorusPeriodization_integer z

theorem actualPeriodization_equal_iff_difference_integer (x y:K→ℝ) :
    exp₀ x=exp₀ y ↔ ∃ z:K→ℤ,x-y=ℤ₀ z := by
  rw [←actualPeriodization_returns_iff_integer]
  simp only [sub_eq_add_neg,actualTorusPeriodization_add,actualTorusPeriodization_neg,
    mul_inv_eq_one]

variable (H : Subgroup (N→Circle)) (χ : H≃*(K→Circle)) (U : (K→ℝ)→ₗ[ℝ](N→ℝ))

/-- The same embedded H and the actual full complex phase frame.
This is a calibration hypothesis on a genuine multiplicative
equivalence, not a closure or smooth-subgroup assumption. -/
def ActualFullPhaseCalibration : Prop :=
  ∀ x:K→ℝ,(χ.symm (exp₀ x)).val=exp₀ (U x)

variable (hCal : ActualFullPhaseCalibration H χ U)
include hCal

/-- Full phase faithfulness proves integral saturation of the actual
parameter map when tested on an ambient integral period. -/
theorem actualFullPhase_readout_integer (x:K→ℝ) (z:N→ℤ)
    (hz:U x=ℤ₀ z) : ∃ a:K→ℤ,x=ℤ₀ a := by
  apply (actualPeriodization_returns_iff_integer x).mp
  apply χ.symm.injective
  apply Subtype.ext
  rw [hCal x,hz,actualTorusPeriodization_integer,map_one]
  rfl

/-- The true rate map is injective: otherwise a nonzero real
direction can be rescaled to a nonintegral half-return. -/
theorem actualFullPhase_rateMap_injective : Injective U := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  have hx0 : U x=0 := LinearMap.mem_ker.mp hx
  rw [Submodule.mem_bot]
  funext k
  by_contra hn
  have hn' : x k≠0 := hn
  let t : ℝ := (2*x k)⁻¹
  have hval : t*x k=1/2 := by
    dsimp [t]
    field_simp
  have hub : U (t•x)=ℤ₀ (0:N→ℤ) := by
    rw [map_smul,hx0,smul_zero]
    funext i
    change (0:ℝ)=(↑(0:ℤ):ℝ)
    exact Int.cast_zero.symm
  obtain ⟨a,ha⟩ := actualFullPhase_readout_integer H χ U hCal (t•x) 0 hub
  have he : (a k:ℝ)=1/2 := (congrFun ha k).symm.trans hval
  have h0 : (0:ℤ)<a k := by
    have hh : 0<(a k:ℝ) := by linarith
    exact_mod_cast hh
  have h1 : a k<1 := by
    have hh : (a k:ℝ)<1 := by linarith
    exact_mod_cast hh
  omega

variable [Fintype N]

/-- The entire real space integrating into the SAME embedded full H
is exactly the range of the true calibrated phase rates. If a
direction were outside the range, its distinct real parameters
would require distinct vectors in the countable ambient lattice. -/
theorem actualFullPhase_range_eq_wholeLine :
    U.range=fullRealLineSpace (actualTorusClosedLift H) := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩ t
    change exp₀ (t•U x)∈H
    rw [←map_smul,←hCal (t•x)]
    exact (χ.symm (exp₀ (t•x))).property
  · intro hv
    have h (t:ℝ) : ∃ (a:K→ℝ) (b:N→ℤ), t•v=U a+ℤ₀ b := by
      let g : H := ⟨exp₀ (t•v),hv t⟩
      have hs : Surjective (exp₀ : (K→ℝ)→K→Circle) := by
        intro p
        choose y hy using fun k:K↦periodOneCircle_surjective_open.1 (p k)
        exact ⟨y,funext hy⟩
      obtain ⟨a,ha⟩ := hs (χ g)
      have he : exp₀ (t•v)=exp₀ (U a) := by
        rw [←hCal a,ha,χ.symm_apply_apply]
      obtain ⟨z,hz⟩ := (actualPeriodization_equal_iff_difference_integer (t•v) (U a)).mp he
      exact ⟨a,z, (sub_eq_iff_eq_add.mp hz).trans (add_comm _ _)⟩
    choose a b hb using h
    by_contra hn
    have hi : Injective b := by
      intro t s hEq
      by_contra hne
      have hd : (t-s)•v=U (a t-a s) := by
        rw [sub_smul,hb t,hb s,hEq,add_sub_add_right_eq_sub,map_sub]
      have hd' : (t-s)•v∈U.range := ⟨a t-a s,hd.symm⟩
      have hm := U.range.smul_mem (t-s)⁻¹ hd'
      rw [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul] at hm
      exact hn hm
    letI : Countable ℝ := hi.countable
    exact Cardinal.not_countable_real Set.countable_univ

/-- Exact integral weights on every literal ambient integral
circle whose whole period line lies in H. The integer solution is
unique and recovers the original character phases for all times. -/
theorem actualFullPhase_integralLine_readout (z:N→ℤ)
    (hz:∀t:ℝ,exp₀ (t•ℤ₀ z)∈H) :
    ∃! a : K→ℤ, U (ℤ₀ a)=ℤ₀ z ∧
      ∀ t:ℝ,χ (⟨exp₀ (t•ℤ₀ z),hz t⟩:H)=exp₀ (t•ℤ₀ a) := by
  have hr : ℤ₀ z∈U.range := by
    rw [actualFullPhase_range_eq_wholeLine H χ U hCal]
    exact hz
  obtain ⟨x,hx⟩ := hr
  obtain ⟨a,rfl⟩ := actualFullPhase_readout_integer H χ U hCal x z hx
  refine ⟨a,⟨hx,?_⟩,?_⟩
  · intro t
    apply χ.symm.injective
    rw [χ.symm_apply_apply]
    apply Subtype.ext
    change exp₀ (t•ℤ₀ z)=(χ.symm (exp₀ (t•ℤ₀ a))).val
    rw [hCal,map_smul,hx]
  · rintro b ⟨hb,_⟩
    have he := actualFullPhase_rateMap_injective H χ U hCal (hb.trans hx.symm)
    funext k
    apply Int.cast_injective (α:=ℝ)
    exact congrFun he k

end CannasHarness.Chapter28ActualFullPhasePeriodReadout

