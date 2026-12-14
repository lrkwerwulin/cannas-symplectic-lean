import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The explicit positive radial halfspace coordinates for a round
Euclidean disk. Their inverse is the actual positive square root;
smoothness of that branch is proved using the stock inverse function
theorem, not an assumed boundary chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Smooth.HW23PositiveRadialHalfspace

private def positiveSquare : OpenPartialHomeomorph ℝ ℝ where
  toPartialEquiv := {
    toFun := fun s => s^2
    invFun := Real.sqrt
    source := Ioi 0
    target := Ioi 0
    map_source' := fun _ hx => mem_Ioi.mpr (sq_pos_of_pos (mem_Ioi.mp hx))
    map_target' := fun _ hx => mem_Ioi.mpr (Real.sqrt_pos.mpr (mem_Ioi.mp hx))
    left_inv' := fun _ hx => Real.sqrt_sq hx.le
    right_inv' := fun _ hx => Real.sq_sqrt hx.le
  }
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := (continuous_id.pow 2).continuousOn
  continuousOn_invFun := Real.continuous_sqrt.continuousOn

private theorem positiveSqrt_smoothAt {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ Real.sqrt x := by
  let S := positiveSquare
  have hs : x ∈ S.target := by
    change x ∈ Ioi (0:ℝ)
    exact mem_Ioi.mpr hx
  have hpos : 0 < S.symm x := by
    change 0 < Real.sqrt x
    exact Real.sqrt_pos.mpr hx
  have hD : HasDerivAt S (2*S.symm x) (S.symm x) := by
    change HasDerivAt (fun s : ℝ => s^2) (2*S.symm x) (S.symm x)
    simpa only [Nat.reduceSubDiff,pow_one,Nat.cast_ofNat] using
      (hasDerivAt_pow 2 (S.symm x))
  have hSmooth : ContDiffAt ℝ ∞ S (S.symm x) := by
    change ContDiffAt ℝ ∞ (fun s : ℝ => s^2) (S.symm x)
    exact (contDiff_id.pow 2).contDiffAt
  exact S.contDiffAt_symm_deriv (mul_ne_zero two_ne_zero hpos.ne') hs hD hSmooth

local notation "P" => ℝ × ℝ

def radialPlaneFlatten (r : ℝ) : OpenPartialHomeomorph P P where
  toPartialEquiv := {
    toFun := fun u => (u.1^2+u.2^2-r^2,u.2)
    invFun := fun w => (Real.sqrt (w.1+r^2-w.2^2),w.2)
    source := {u | 0 < u.1}
    target := {w | 0 < w.1+r^2-w.2^2}
    map_source' := by
      intro u hu
      change 0 < (u.1^2+u.2^2-r^2)+r^2-u.2^2
      linarith only [sq_pos_of_pos (show 0 < u.1 from hu)]
    map_target' := fun _ hw => Real.sqrt_pos.mpr hw
    left_inv' := by
      intro u hu
      apply Prod.ext
      · change Real.sqrt ((u.1^2+u.2^2-r^2)+r^2-u.2^2) = u.1
        rw [show (u.1^2+u.2^2-r^2)+r^2-u.2^2 = u.1^2 by ring]
        exact Real.sqrt_sq (show 0 < u.1 from hu).le
      · rfl
    right_inv' := by
      intro w hw
      apply Prod.ext
      · change Real.sqrt (w.1+r^2-w.2^2)^2+w.2^2-r^2 = w.1
        rw [Real.sq_sqrt (show 0 < w.1+r^2-w.2^2 from hw).le]
        ring
      · rfl
  }
  open_source := isOpen_lt continuous_const continuous_fst
  open_target := isOpen_lt continuous_const ((continuous_fst.add continuous_const).sub (continuous_snd.pow 2))
  continuousOn_toFun :=
    ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).sub continuous_const).prodMk
      continuous_snd).continuousOn
  continuousOn_invFun :=
    ((Real.continuous_sqrt.comp ((continuous_fst.add continuous_const).sub
      (continuous_snd.pow 2))).prodMk continuous_snd).continuousOn

theorem radialPlaneFlatten_smooth (r : ℝ) : ContDiff ℝ ∞ (radialPlaneFlatten r : P → P) :=
  ((((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const).prodMk contDiff_snd)

theorem radialPlaneFlatten_inverse_smooth (r : ℝ) :
    ContDiffOn ℝ ∞ ((radialPlaneFlatten r).symm : P → P) (radialPlaneFlatten r).target := by
  intro w hw
  have h : ContDiff ℝ ∞ (fun u : P => u.1+r^2-u.2^2) :=
    (contDiff_fst.add contDiff_const).sub (contDiff_snd.pow 2)
  have hg := (positiveSqrt_smoothAt (show 0 < w.1+r^2-w.2^2 from hw)).comp w h.contDiffAt
  have hp := hg.prodMk (contDiff_snd.contDiffAt (x := w))
  exact hp.contDiffWithinAt

/-- The two exact sides of the boundary in these coordinates. -/
theorem radialPlaneFlatten_maps_exterior (r : ℝ) (u : P) :
    (0 ≤ (radialPlaneFlatten r u).1 ↔ r^2 ≤ u.1^2+u.2^2) ∧
    ((radialPlaneFlatten r u).1 = 0 ↔ u.1^2+u.2^2 = r^2) :=
  ⟨sub_nonneg,sub_eq_zero⟩

def radialPlaneJacobian (u : P) : P →L[ℝ] P :=
  (((2*u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((2*u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem radialPlaneFlatten_hasFDerivAt (r : ℝ) (u : P) :
    HasFDerivAt (radialPlaneFlatten r : P → P) (radialPlaneJacobian u) u := by
  have hF := ((hasFDerivAt_fst (𝕜 := ℝ) (p := u)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := u)).pow 2)
  have h := (hF.sub_const (r^2)).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := u))
  have hEq : (radialPlaneFlatten r : P → P) =
    (fun x : P => (((fun z : P => z.1^2)+(fun z : P => z.2^2)) x-r^2,x.2)) := rfl
  rw [hEq]
  simpa only [Nat.reduceSubDiff,pow_one,two_nsmul,two_mul,radialPlaneJacobian] using h

/-- The actual derivative matrix of the coordinate map has positive
determinant in the (outward radial, counterclockwise tangent) frame. -/
theorem radialPlaneFlatten_positiveDet (r : ℝ) (u : P) (hu : u ∈ (radialPlaneFlatten r).source) :
    let D := fderiv ℝ (radialPlaneFlatten r : P → P) u
    0 < (D (1,0)).1 * (D (0,1)).2 - (D (1,0)).2 * (D (0,1)).1 := by
  change 0 < ((fderiv ℝ (radialPlaneFlatten r : P → P) u) (1,0)).1 *
       ((fderiv ℝ (radialPlaneFlatten r : P → P) u) (0,1)).2 -
     ((fderiv ℝ (radialPlaneFlatten r : P → P) u) (1,0)).2 *
       ((fderiv ℝ (radialPlaneFlatten r : P → P) u) (0,1)).1
  rw [(radialPlaneFlatten_hasFDerivAt r u).fderiv]
  have h1 : radialPlaneJacobian u (1,0) = (2*u.1,0) := by
    apply Prod.ext
    · change (2*u.1)*(1:ℝ)+(2*u.2)*0 = 2*u.1
      ring
    · rfl
  have h2 : radialPlaneJacobian u (0,1) = (2*u.2,1) := by
    apply Prod.ext
    · change (2*u.1)*(0:ℝ)+(2*u.2)*1 = 2*u.2
      ring
    · rfl
  rw [h1,h2]
  change 0 < (2*u.1)*1-0*(2*u.2)
  linarith only [show 0 < u.1 from hu]

#print axioms radialPlaneFlatten_inverse_smooth
#print axioms radialPlaneFlatten_maps_exterior
#print axioms radialPlaneFlatten_positiveDet
end CannasHarness.Smooth.HW23PositiveRadialHalfspace
