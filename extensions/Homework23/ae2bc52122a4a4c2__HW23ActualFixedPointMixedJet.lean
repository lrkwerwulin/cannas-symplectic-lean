import CannasHarness.HW23ActualFixedPointTangent
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Mixed jet of the original smooth radian circle action at a true
fixed point in its ordinary chart. No linearized chart is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Function Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle :=
  actualAddCircleChartedSpace _ Real.two_pi_pos

local instance : IsManifold 𝓘(ℝ,ℝ) ∞ RadianCircle :=
  actualAddCircle_isManifold _ Real.two_pi_pos

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (p : M)
local notation "c" => extChartAt IE p
local notation "z₀" => (extChartAt IE p) p

/-- The action in the ordinary native chart at p, with its unchanged
radian time and actual action on M. -/
def actualRadianActionInChart (z : ℝ × E) : E :=
  c ((z.1 : RadianCircle) +ᵥ (c).symm z.2)

/-- The ordinary coordinate field of the radian flow. -/
def actualRadianChartField (y : E) : E :=
  deriv (fun t : ℝ => actualRadianActionInChart p (t,y)) 0

/-- Joint smoothness of the genuine action in the unchanged radian atlas. -/
def ActualRadianActionSmooth : Prop :=
  ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
    (fun gq : RadianCircle × M => gq.1 +ᵥ gq.2)

variable
  (hAction : ActualRadianActionSmooth (E := E) (M := M))
  (hFix : ∀ g : RadianCircle, g +ᵥ p = p)

include hAction hFix in
/-- Joint smoothness on the actual coordinate germ at every point on
the fixed time-axis, using the native charts of M and the radian circle. -/
theorem actualRadianActionInChart_smoothAt (t : ℝ) :
    ContDiffAt ℝ ∞ (actualRadianActionInChart p) (t,z₀) := by
  have hp : p ∈ (c).source := mem_extChartAt_source p
  have hz : z₀ ∈ (c).target := (c).map_source hp
  have hcz : (c).symm z₀ = p := (c).left_inv hp
  have hInv : ContMDiffAt IE IE ∞ (c).symm z₀ := by
    apply (contMDiffWithinAt_extChartAt_symm_range p hz).contMDiffAt
    simp only [modelWithCornersSelf_coe,range_id,univ_mem]
  have hA : ContMDiffAt ((IR).prod IE) ((IR).prod IE) ∞
      (fun s : ℝ × E => ((s.1 : RadianCircle), (c).symm s.2)) (t,z₀) :=
    (actualRadianCircle_coe_smooth.contMDiffAt.comp (t,z₀) contMDiffAt_fst).prodMk
      (hInv.comp (t,z₀) (contMDiffAt_snd : ContMDiffAt ((IR).prod IE) IE ∞ Prod.snd (t,z₀)))
  have hB : ContMDiffAt ((IR).prod IE) IE ∞
      (fun s : ℝ × E => (s.1 : RadianCircle) +ᵥ (c).symm s.2) (t,z₀) :=
    (show ContMDiff ((IR).prod IE) IE ∞ (fun gq : RadianCircle × M => gq.1 +ᵥ gq.2) from hAction).contMDiffAt.comp (t,z₀) hA
  have hC : ContMDiffAt IE IE ∞ c ((t : RadianCircle) +ᵥ (c).symm z₀) := by
    rw [hcz,hFix]
    exact contMDiffAt_extChartAt
  have hD : ContMDiffAt ((IR).prod IE) IE ∞ (actualRadianActionInChart p) (t,z₀) :=
    hC.comp (t,z₀) hB
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hD
  exact hD.contDiffAt

omit [IsManifold IE ∞ M] in
include hAction hFix in
/-- This is the exact native tangent action, compared to the coordinate
space derivative without any changed tangent basis. -/
theorem actualRadianActionInChart_spaceDerivative (t : ℝ) :
    fderiv ℝ (fun y : E => actualRadianActionInChart p (t,y)) z₀ =
        actualFixedTangent IE p (t : RadianCircle) := by
  let G : M → M := fun q => (t : RadianCircle) +ᵥ q
  have hg : G p = p := hFix (t : RadianCircle)
  have hd : MDifferentiableAt IE IE G p :=
    ((actualFixedActionSlice_smooth IE hAction (t : RadianCircle)).contMDiffAt).mdifferentiableAt
      (by simp)
  change _ = (show E →L[ℝ] E from mfderiv IE IE G p)
  unfold mfderiv
  rw [if_pos hd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  change _ = fderiv ℝ ((extChartAt IE (G p)) ∘ G ∘ (c).symm) z₀
  rw [hg]
  rfl

private theorem contDiffAt_eventually_differentiableAt
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A → B} {x : A}
    (h : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  obtain ⟨s,hs,hf⟩ : ∃ s ∈ 𝓝 x, ContDiffOn ℝ 1 f s :=
    h.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨o,hos,ho,hxo⟩ := mem_nhds_iff.mp hs
  filter_upwards [ho.mem_nhds hxo] with y hy
  exact ((hf.mono hos y hy).contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero

omit [IsManifold IE ∞ M] in
include hFix in
/-- At the actual fixed point its coordinate field is zero. -/
theorem actualRadianChartField_zero :
    actualRadianChartField p z₀ = 0 := by
  have hp : p ∈ (c).source := mem_extChartAt_source p
  have heq : (fun t : ℝ => actualRadianActionInChart p (t,z₀)) = (fun _ : ℝ => z₀) := by
    funext t
    change c ((t : RadianCircle) +ᵥ (c).symm z₀) = z₀
    rw [(c).left_inv hp,hFix]
  rw [actualRadianChartField,heq,deriv_const]

omit [IsManifold IE ∞ M] in
private theorem actualRadianChartField_eventually_eq_joint
    (hF : ContDiffAt ℝ ∞ (actualRadianActionInChart p) ((0 : ℝ),z₀)) :
    actualRadianChartField p =ᶠ[𝓝 z₀]
      fun y : E => fderiv ℝ (actualRadianActionInChart p) (0,y) (1,0) := by
  have hopp : Tendsto (fun y : E => ((0 : ℝ),y)) (𝓝 z₀) (𝓝 ((0 : ℝ),z₀)) :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) z₀).continuousAt
  filter_upwards [hopp.eventually (contDiffAt_eventually_differentiableAt hF)] with y hy
  exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hy.hasFDerivAt
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) y).hasDerivAt).deriv

include hAction hFix in
/-- The actual smooth coordinate generator, not an arbitrary selected
field having the same value at the center. -/
theorem actualRadianChartField_smoothAt :
    ContDiffAt ℝ ∞ (actualRadianChartField p) z₀ := by
  have hF := actualRadianActionInChart_smoothAt (E := E) p hAction hFix 0
  have hD := hF.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hArg : ContDiffAt ℝ ∞ (fun y : E => ((0 : ℝ),y)) z₀ :=
    contDiffAt_const.prodMk contDiffAt_id
  have hFD : ContDiffAt ℝ ∞ (fun y : E => fderiv ℝ (actualRadianActionInChart p) (0,y)) z₀ :=
    hD.comp z₀ hArg
  have hConst : ContDiffAt ℝ ∞ (fun _ : E => ((1 : ℝ),(0 : E))) z₀ := contDiffAt_const
  exact (hFD.clm_apply hConst).congr_of_eventuallyEq
    (actualRadianChartField_eventually_eq_joint p hF)

include hAction hFix in
/-- The genuine coordinate vector field has the same linearization
as the zero-time derivative of the actual tangent representation.
The equality is the mixed derivative theorem on the actual action. -/
theorem actualRadianChartField_mixedJet (v : E) :
    HasDerivAt (fun t : ℝ => actualFixedTangent IE p (t : RadianCircle) v)
      (fderiv ℝ (actualRadianChartField p) z₀ v) 0 := by
  let F : ℝ × E → E := actualRadianActionInChart p
  let D : ℝ × E → (ℝ × E →L[ℝ] E) := fderiv ℝ F
  let a : ℝ × E := (1,0)
  let b : ℝ × E := (0,v)
  have hF : ContDiffAt ℝ ∞ F ((0 : ℝ), z₀) :=
    actualRadianActionInChart_smoothAt p hAction hFix 0
  have hTwo : (2 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hOrder : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
    convert hTwo using 1
    norm_num
  have hD : DifferentiableAt ℝ D ((0 : ℝ), z₀) :=
    (hF.fderiv_right hOrder).differentiableAt one_ne_zero
  have hSym : fderiv ℝ D (0,z₀) a b = fderiv ℝ D (0,z₀) b a :=
    (hF.isSymmSndFDerivAt (by simpa only [minSmoothness_of_isRCLikeNormedField] using hTwo)).eq a b
  have hJ (w : ℝ × E) : HasFDerivAt (fun z : ℝ × E => D z w)
      ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ D (0,z₀))) (0,z₀) :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp (0,z₀) hD.hasFDerivAt
  have hTime (y : E) : HasDerivAt (fun t : ℝ => (t,y)) a 0 :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) y).hasDerivAt
  have hSpace (t : ℝ) :
      HasFDerivAt (fun y : E => (t,y)) (ContinuousLinearMap.inr ℝ ℝ E) z₀ :=
    hasFDerivAt_prodMk_right t z₀
  have hDQ := (hJ a).comp z₀ (hSpace 0)
  have hDT := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hJ b) (hTime z₀)
  have hQ := hDQ.congr_of_eventuallyEq (actualRadianChartField_eventually_eq_joint p hF)
  have hQV : fderiv ℝ (actualRadianChartField p) z₀ v = fderiv ℝ D (0,z₀) b a := by
    rw [hQ.fderiv]
    rfl
  have heq : (fun t : ℝ => D (t,z₀) b) = fun t : ℝ => actualFixedTangent IE p (t : RadianCircle) v := by
    funext t
    have hs := actualRadianActionInChart_spaceDerivative p hAction hFix t
    have hd := ((actualRadianActionInChart_smoothAt p hAction hFix t).differentiableAt
      (by simp)).hasFDerivAt
    have hg := hd.comp z₀ (hSpace t)
    have hp := congrArg (fun L : E →L[ℝ] E => L v) (hg.fderiv.symm.trans hs)
    exact hp
  change HasDerivAt (fun t : ℝ => D (t,z₀) b) (fderiv ℝ D (0,z₀) a b) 0 at hDT
  rwa [heq, hSym, ← hQV] at hDT

#print axioms actualRadianActionInChart_smoothAt
#print axioms actualRadianActionInChart_spaceDerivative
#print axioms actualRadianChartField_zero
#print axioms actualRadianChartField_smoothAt
#print axioms actualRadianChartField_mixedJet
end CannasHarness.Smooth.HW23ActualFixedPointMixedJet
