import CannasHarness.Chapter28ActualNativeLeftCoframe
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Actual native inverse-curve derivative at the ORIGINAL group
unit, derived from differentiating c*c^{-1}=1. No Lie algebra inversion
formula, tangent matching, commutativity or subgroup atlas is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeUnitInverseCurve
open CannasHarness.Chapter28ActualNativeLeftCoframe
variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)

/-- Genuine differential of actual multiplication at the native unit. -/
theorem native_multiplication_unit_jet (a b : D) :
    (mfderiv ((ID).prod ID) ID (fun z : G×G ↦ z.1*z.2) (1,1) : (D×D) →L[ℝ] D) (a,b) = a+b := by
  have hM : MDifferentiableAt ((ID).prod ID) ID (fun z : G×G ↦ z.1*z.2) (1,1) :=
    (contMDiff_mul ID ∞).mdifferentiableAt (by simp)
  have h := mfderiv_prod_eq_add_apply (v := (a,b)) hM
  change (mfderiv ((ID).prod ID) ID (fun z : G×G ↦ z.1*z.2) (1,1) : (D×D) →L[ℝ] D) (a,b) =
    mfderiv ID ID (fun x : G ↦ x*1) 1 a + mfderiv ID ID (fun x : G ↦ 1*x) 1 b at h
  have hL : (fun x : G ↦ x*1) = id := funext fun x ↦ mul_one x
  have hR : (fun x : G ↦ 1*x) = id := funext fun x ↦ one_mul x
  rw [hL,hR,mfderiv_id] at h
  exact h

/-- The native inverse-curve jet is negative the actual original curve
jet, proved from actual multiplication, not a supplied unit identity. -/
theorem native_inverse_curve_jet (c : ℝ → G) (hc0 : c 0 = 1)
    (hc : MDifferentiableAt 𝓘(ℝ,ℝ) ID c 0) :
    mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ (c t)⁻¹) 0 (1 : ℝ) =
      -mfderiv 𝓘(ℝ,ℝ) ID c 0 (1 : ℝ) := by
  let i : ℝ → G := fun t ↦ (c t)⁻¹
  have hi : MDifferentiableAt 𝓘(ℝ,ℝ) ID i 0 :=
    (contMDiff_inv ID ∞ : ContMDiff ID ID ∞ (fun g : G ↦ g⁻¹)).mdifferentiableAt (by simp) |>.comp 0 hc
  have hPair := mfderiv_prodMk hc hi
  have hM : MDifferentiableAt ((ID).prod ID) ID (fun z : G×G ↦ z.1*z.2) (c 0,i 0) :=
    (contMDiff_mul ID ∞).mdifferentiableAt (by simp)
  have hC := mfderiv_comp (0 : ℝ) hM (hc.prodMk hi)
  let dM (q : G×G) : (D×D) →L[ℝ] D := mfderiv ((ID).prod ID) ID (fun z : G×G ↦ z.1*z.2) q
  change (mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ c t*i t) 0 : ℝ →L[ℝ] D) =
    (dM (c 0,i 0)).comp (mfderiv 𝓘(ℝ,ℝ) ((ID).prod ID) (fun t ↦ (c t,i t)) 0) at hC
  have hBase : dM (c 0,i 0) = dM (1,1) := congrArg dM (by simp [i,hc0])
  have hFun : (fun t ↦ c t*i t) = (fun _ : ℝ ↦ (1 : G)) := funext fun t ↦ mul_inv_cancel (c t)
  rw [hFun,mfderiv_const,hBase,hPair] at hC
  have hValue := congrArg (fun L : ℝ →L[ℝ] D ↦ L (1 : ℝ)) hC
  change (0 : D) = dM (1,1) (mfderiv 𝓘(ℝ,ℝ) ID c 0 (1 : ℝ),
    mfderiv 𝓘(ℝ,ℝ) ID i 0 (1 : ℝ)) at hValue
  let v : D := mfderiv 𝓘(ℝ,ℝ) ID c 0 (1 : ℝ)
  let w : D := mfderiv 𝓘(ℝ,ℝ) ID i 0 (1 : ℝ)
  have hMul := native_multiplication_unit_jet (D := D) (G := G) v w
  have hSum : (0 : D) = v+w := hValue.trans hMul
  change w = -v
  calc
    w = -v+(v+w) := by abel
    _ = -v := (congrArg (fun x : D ↦ -v+x) hSum.symm).trans (add_zero (-v))

/-- Exact original-group jet of g*c(t)^{-1}. -/
theorem native_translated_inverse_curve_jet (c : ℝ → G) (hc0 : c 0 = 1)
    (hc : MDifferentiableAt 𝓘(ℝ,ℝ) ID c 0) (g : G) :
    mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ g*(c t)⁻¹) 0 (1 : ℝ) =
      -nativeLeftTangent (D := D) g (mfderiv 𝓘(ℝ,ℝ) ID c 0 (1 : ℝ)) := by
  let i : ℝ → G := fun t ↦ (c t)⁻¹
  have hi : MDifferentiableAt 𝓘(ℝ,ℝ) ID i 0 :=
    (contMDiff_inv ID ∞ : ContMDiff ID ID ∞ (fun g : G ↦ g⁻¹)).mdifferentiableAt (by simp) |>.comp 0 hc
  have hL : MDifferentiableAt ID ID (fun x : G ↦ g*x) (i 0) :=
    (contMDiff_const.mul contMDiff_id : ContMDiff ID ID ∞ (fun x : G ↦ g*x)).mdifferentiableAt (by simp)
  have hC := mfderiv_comp (0 : ℝ) hL hi
  let dL (q : G) : D →L[ℝ] D := mfderiv ID ID (fun x : G ↦ g*x) q
  change (mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ g*i t) 0 : ℝ →L[ℝ] D) =
    (dL (i 0)).comp (mfderiv 𝓘(ℝ,ℝ) ID i 0) at hC
  have hBase : dL (i 0) = dL 1 := congrArg dL (by simp [i,hc0])
  rw [hBase] at hC
  have hValue := congrArg (fun L : ℝ →L[ℝ] D ↦ L (1 : ℝ)) hC
  change mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ g*(c t)⁻¹) 0 (1 : ℝ) =
    nativeLeftTangent (D := D) g (mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ (c t)⁻¹) 0 (1 : ℝ)) at hValue
  have hInv := native_inverse_curve_jet c hc0 hc
  have hApply := congrArg (nativeLeftTangent (D := D) g) hInv
  exact hValue.trans (hApply.trans (map_neg (nativeLeftTangent (D := D) g) _))

end CannasHarness.Chapter28NativeUnitInverseCurve
