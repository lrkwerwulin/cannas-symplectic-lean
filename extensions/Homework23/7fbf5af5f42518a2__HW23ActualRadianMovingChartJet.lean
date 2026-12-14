import CannasHarness.HW23ActualFixedPointMixedJet
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The mixed derivative governing actual pullback-invariance at a
moving point. The action, radian parameter, native chart and actual
coordinate generator are unchanged. No fixed-point hypothesis enters
this zero-time germ. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualRadianMovingChartJet
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle := actualAddCircleChartedSpace _ Real.two_pi_pos
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (p : M)
local notation "c" => extChartAt IE p

/-- Genuine zero-time smooth action germ at every actual ordinary
chart-target point, not just at the chart center or a fixed point. -/
theorem actualRadianActionInChart_smoothAt_zero_target
    (hA : ActualRadianActionSmooth (E := E) (M := M)) (y : E) (hy : y ∈ (c).target) :
    ContDiffAt ℝ ∞ (actualRadianActionInChart p) ((0:ℝ),y) := by
  have hx : (c).symm y ∈ (chartAt E p).source := by
    rw [← extChartAt_source (I := IE)]
    exact (c).map_target hy
  have hInv : ContMDiffAt IE IE ∞ (c).symm y := by
    apply (contMDiffWithinAt_extChartAt_symm_range p hy).contMDiffAt
    simp only [modelWithCornersSelf_coe,range_id,univ_mem]
  have hArg : ContMDiffAt ((IR).prod IE) ((IR).prod IE) ∞
      (fun s : ℝ × E => ((s.1 : RadianCircle),(c).symm s.2)) ((0:ℝ),y) :=
    (actualRadianCircle_coe_smooth.contMDiffAt.comp ((0:ℝ),y) contMDiffAt_fst).prodMk
      (hInv.comp ((0:ℝ),y) (contMDiffAt_snd : ContMDiffAt ((IR).prod IE) IE ∞ Prod.snd ((0:ℝ),y)))
  have hAct : ContMDiffAt ((IR).prod IE) IE ∞
      (fun s : ℝ × E => (s.1 : RadianCircle) +ᵥ (c).symm s.2) ((0:ℝ),y) :=
    (show ContMDiff ((IR).prod IE) IE ∞ (fun gq : RadianCircle × M => gq.1 +ᵥ gq.2) from hA).contMDiffAt.comp
      ((0:ℝ),y) hArg
  have hRead : ContMDiffAt IE IE ∞ c (((0:ℝ) : RadianCircle) +ᵥ (c).symm y) := by
    have h0 : (((0:ℝ) : RadianCircle) +ᵥ (c).symm y) = (c).symm y := by simp
    rw [h0]
    exact contMDiffAt_extChartAt' hx
  have hJoint : ContMDiffAt ((IR).prod IE) IE ∞ (actualRadianActionInChart p) ((0:ℝ),y) :=
    hRead.comp ((0:ℝ),y) hAct
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hJoint
  exact hJoint.contDiffAt

/-- At an actual chart target the original real time zero has value
y and the unchanged actual radian velocity. -/
theorem actualRadianActionInChart_zero_and_timeDerivative
    (hA : ActualRadianActionSmooth (E := E) (M := M)) (y : E) (hy : y ∈ (c).target) :
    actualRadianActionInChart p (0,y) = y ∧
      HasDerivAt (fun t : ℝ => actualRadianActionInChart p (t,y))
        (actualRadianChartField p y) 0 := by
  have hF := actualRadianActionInChart_smoothAt_zero_target p hA y hy
  have hd := (hF.differentiableAt (by simp)).hasFDerivAt
  have hT := hd.comp_hasDerivAt (0:ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0:ℝ) y).hasDerivAt
  refine ⟨?_,?_⟩
  · rw [actualRadianActionInChart]
    change (c) ((((0:ℝ):RadianCircle)) +ᵥ (c).symm y) = y
    have h0 : (((0:ℝ):RadianCircle)) = 0 := by simp
    rw [h0,zero_vadd,(c).right_inv hy]
  · change HasDerivAt (fun t : ℝ => actualRadianActionInChart p (t,y)) _ 0 at hT
    rw [actualRadianChartField,hT.deriv]
    exact hT

/-- Differentiate the actual spatial differential of the real-time
rotation in any genuine chart germ at zero time. The result is the
ordinary spatial differential of the *same* actual chart generator. -/
theorem actualRadianActionInChart_spaceJet_timeDerivative
    (hA : ActualRadianActionSmooth (E := E) (M := M)) (y : E) (hy : y ∈ (c).target)
    (v : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun z : E => actualRadianActionInChart p (t,z)) y v)
      (fderiv ℝ (actualRadianChartField p) y v) 0 := by
  let F : ℝ × E → E := actualRadianActionInChart p
  let D : ℝ × E → (ℝ × E →L[ℝ] E) := fderiv ℝ F
  let a : ℝ × E := (1,0)
  let b : ℝ × E := (0,v)
  have hF : ContDiffAt ℝ ∞ F ((0:ℝ),y) :=
    actualRadianActionInChart_smoothAt_zero_target p hA y hy
  have hF₁ : ContDiffAt ℝ 1 F ((0:ℝ),y) := hF.of_le (by simp)
  have hLoc : ∀ᶠ q in 𝓝 ((0:ℝ),y), DifferentiableAt ℝ F q :=
    (hF₁.eventually (by simp)).mono (fun _ h => h.differentiableAt_one)
  have hTwo : (2 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hOrder : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
    convert hTwo using 1
    norm_num
  have hD : DifferentiableAt ℝ D ((0:ℝ),y) :=
    (hF.fderiv_right hOrder).differentiableAt one_ne_zero
  have hSym : fderiv ℝ D (0,y) a b = fderiv ℝ D (0,y) b a :=
    (hF.isSymmSndFDerivAt (by simpa only [minSmoothness_of_isRCLikeNormedField] using hTwo)).eq a b
  have hJ (w : ℝ × E) : HasFDerivAt (fun z : ℝ × E => D z w)
      ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ D (0,y))) (0,y) :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp (0,y) hD.hasFDerivAt
  have hTime (z : E) : HasDerivAt (fun t : ℝ => (t,z)) a 0 :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0:ℝ) z).hasDerivAt
  have hSpace (t : ℝ) :
      HasFDerivAt (fun z : E => (t,z)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have hSpaceEq : actualRadianChartField p =ᶠ[𝓝 y] (fun z : E => D (0,z) a) := by
    have hS : Tendsto (fun z : E => ((0:ℝ),z)) (𝓝 y) (𝓝 ((0:ℝ),y)) := (hSpace 0).continuousAt
    filter_upwards [hS.eventually hLoc] with z hz
    exact (hz.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hTime z)).deriv
  have hTimeEq : (fun t : ℝ => fderiv ℝ (fun z : E => F (t,z)) y v) =ᶠ[𝓝 0]
      (fun t : ℝ => D (t,y) b) := by
    have hT : Tendsto (fun t : ℝ => (t,y)) (𝓝 0) (𝓝 ((0:ℝ),y)) := (hTime y).continuousAt
    filter_upwards [hT.eventually hLoc] with t ht
    have hh := ht.hasFDerivAt.comp y (hSpace t)
    exact congrArg (fun L : E →L[ℝ] E => L v) hh.fderiv
  have hDQ := (hJ a).comp y (hSpace 0)
  have hDT := ((hJ b).comp_hasDerivAt (0:ℝ) (hTime y)).congr_of_eventuallyEq hTimeEq
  have hQ := hDQ.congr_of_eventuallyEq hSpaceEq
  have hQV : fderiv ℝ (actualRadianChartField p) y v = fderiv ℝ D (0,y) b a := by
    rw [hQ.fderiv]
    rfl
  change HasDerivAt (fun t : ℝ => fderiv ℝ (fun z : E => F (t,z)) y v)
    (fderiv ℝ D (0,y) a b) 0 at hDT
  rwa [hSym,← hQV] at hDT

#print axioms actualRadianActionInChart_smoothAt_zero_target
#print axioms actualRadianActionInChart_zero_and_timeDerivative
#print axioms actualRadianActionInChart_spaceJet_timeDerivative
end CannasHarness.Smooth.HW23ActualRadianMovingChartJet
