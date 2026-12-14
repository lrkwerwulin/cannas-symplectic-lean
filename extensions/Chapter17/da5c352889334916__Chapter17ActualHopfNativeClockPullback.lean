import CannasHarness.Chapter17ActualHopfSmoothProduct
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The actual covering clock in either native stereographic sheet of
S¹ × S³, and the exact period-one pullback of dependent two-forms.
This is the geometric input for a signed mixed-period obstruction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

noncomputable section
open Set Function IsManifold
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Chapter23NativeAddCircleAtlas

attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold

abbrev HopfClockPlane := ℝ × X3
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

def hopfClockSheet (s : ℝ) (hs : s^2=1) (p : HopfClockPlane) : HopfRealProduct :=
  ((p.1 : HopfUnitCircle), actualStereoFrom s hs p.2)

theorem hopfClockSheet_is_actual_chart_inv (a s : ℝ) (hs : s^2=1) (p : HopfClockPlane) :
    (hopfRealProductChart a s hs).symm p = hopfClockSheet s hs p := rfl

theorem hopfClockSheet_mem_matching_target (s : ℝ) (hs : s^2=1) (p : HopfClockPlane) :
    p ∈ (hopfRealProductChart p.1 s hs).target := by
  change p.1 ∈ (actualCircleWindow 1 zero_lt_one (p.1-1/2)).source ∧
    p.2 ∈ (actualStereo s hs).target
  rw [actualCircleWindow_source,actual_stereo_target]
  exact ⟨⟨by linarith,by linarith⟩,mem_univ _⟩

theorem hopfClockSheet_contMDiff (s : ℝ) (hs : s^2=1) :
    ContMDiff I₀ Iₚ ∞ (hopfClockSheet s hs) := by
  intro p
  let e := hopfRealProductChart p.1 s hs
  have hm : e ∈ maximalAtlas Iₚ ∞ HopfRealProduct :=
    IsManifold.subset_maximalAtlas (hopfRealProductChart_mem_atlas p.1 s hs)
  have hx : p ∈ e.target := hopfClockSheet_mem_matching_target s hs p
  have he := contMDiffOn_extend_symm hm
  have hid : (Iₚ : ModelProd ℝ X3 → HopfClockPlane) = (id : HopfClockPlane → HopfClockPlane) := rfl
  rw [hid,Set.image_id] at he
  change ContMDiffOn I₀ Iₚ ∞ (hopfClockSheet s hs) e.target at he
  exact he.contMDiffAt (e.open_target.mem_nhds hx)

def hopfClockShift (p : HopfClockPlane) : HopfClockPlane := p + (1,0)

theorem hopfClockSheet_periodOne (s : ℝ) (hs : s^2=1) (p : HopfClockPlane) :
    hopfClockSheet s hs (hopfClockShift p) = hopfClockSheet s hs p := by
  apply Prod.ext
  · change ((p.1 + 1 : ℝ) : HopfUnitCircle) = (p.1 : HopfUnitCircle)
    exact (hopfUnitCircle_eq_iff _ _).2 ⟨-1,by norm_num⟩
  · change actualStereoFrom s hs (p.2 + 0) = actualStereoFrom s hs p.2
    rw [add_zero]

private theorem hopfClockShift_hasFDerivAt (p : HopfClockPlane) :
    HasFDerivAt hopfClockShift (ContinuousLinearMap.id ℝ HopfClockPlane) p :=
  (hasFDerivAt_id (𝕜 := ℝ) p).add_const ((1 : ℝ),(0 : X3))

theorem hopfClockSheet_mfderiv_periodOne (s : ℝ) (hs : s^2=1) (p : HopfClockPlane) :
    (mfderiv I₀ Iₚ (hopfClockSheet s hs) (hopfClockShift p) : HopfClockPlane →L[ℝ] HopfClockPlane) =
      mfderiv I₀ Iₚ (hopfClockSheet s hs) p := by
  have hD : mfderiv I₀ I₀ hopfClockShift p = ContinuousLinearMap.id ℝ HopfClockPlane := by
    rw [mfderiv_eq_fderiv]
    exact (hopfClockShift_hasFDerivAt p).fderiv
  have hF : MDifferentiableAt I₀ I₀ hopfClockShift p :=
    (hopfClockShift_hasFDerivAt p).differentiableAt.mdifferentiableAt
  have hG : MDifferentiableAt I₀ Iₚ (hopfClockSheet s hs) (hopfClockShift p) :=
    (hopfClockSheet_contMDiff s hs).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp p hG hF
  rw [show hopfClockSheet s hs ∘ hopfClockShift = hopfClockSheet s hs
    from funext (hopfClockSheet_periodOne s hs),hD] at h
  let D₀ : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ (hopfClockSheet s hs) p
  let D₁ : HopfClockPlane →L[ℝ] HopfClockPlane :=
    mfderiv I₀ Iₚ (hopfClockSheet s hs) (hopfClockShift p)
  change D₀ = D₁.comp (ContinuousLinearMap.id ℝ HopfClockPlane) at h
  rw [ContinuousLinearMap.comp_id] at h
  exact h.symm

abbrev HopfProductNativeBilinearField :=
  (p : HopfRealProduct) →
    TangentSpace Iₚ p →L[ℝ] TangentSpace Iₚ p →L[ℝ] ℝ

abbrev HopfClockBilinear := HopfClockPlane →L[ℝ] HopfClockPlane →L[ℝ] ℝ

/-- Pull back an actual dependent bilinear tensor along the true sheet
using its native manifold derivative in both slots. -/
def hopfClockPullback (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (p : HopfClockPlane) : HopfClockBilinear :=
  let D : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ (hopfClockSheet s hs) p
  let A : HopfClockBilinear := Ω (hopfClockSheet s hs p)
  A.bilinearComp D D

theorem hopfClockPullback_slots (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (p u v : HopfClockPlane) :
    hopfClockPullback Ω s hs p u v =
      Ω (hopfClockSheet s hs p)
        (mfderiv I₀ Iₚ (hopfClockSheet s hs) p u)
        (mfderiv I₀ Iₚ (hopfClockSheet s hs) p v) := rfl

theorem hopfClockPullback_periodOne (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (p : HopfClockPlane) :
    hopfClockPullback Ω s hs (hopfClockShift p) = hopfClockPullback Ω s hs p := by
  let A : HopfRealProduct → HopfClockBilinear := fun q => Ω q
  let D (q : HopfClockPlane) : HopfClockPlane →L[ℝ] HopfClockPlane :=
    mfderiv I₀ Iₚ (hopfClockSheet s hs) q
  have hA : A (hopfClockSheet s hs (hopfClockShift p)) = A (hopfClockSheet s hs p) :=
    congrArg A (hopfClockSheet_periodOne s hs p)
  have hD : D (hopfClockShift p) = D p := hopfClockSheet_mfderiv_periodOne s hs p
  exact congrArg₂ (fun (B : HopfClockBilinear) (L : HopfClockPlane →L[ℝ] HopfClockPlane) =>
    B.bilinearComp L L) hA hD

theorem hopfClockPullback_skew (Ω : HopfProductNativeBilinearField)
    (hΩ : ∀ p (u v : TangentSpace Iₚ p), Ω p u v = -Ω p v u) (s : ℝ) (hs : s^2=1)
    (p u v : HopfClockPlane) :
    hopfClockPullback Ω s hs p u v = -hopfClockPullback Ω s hs p v u := by
  rw [hopfClockPullback_slots,hopfClockPullback_slots]
  exact hΩ _ _ _

#print axioms hopfClockSheet_is_actual_chart_inv
#print axioms hopfClockSheet_mem_matching_target
#print axioms hopfClockSheet_contMDiff
#print axioms hopfClockSheet_periodOne
#print axioms hopfClockSheet_mfderiv_periodOne
#print axioms hopfClockPullback_slots
#print axioms hopfClockPullback_periodOne
#print axioms hopfClockPullback_skew
end CannasHarness.Ch17ActualHopf

