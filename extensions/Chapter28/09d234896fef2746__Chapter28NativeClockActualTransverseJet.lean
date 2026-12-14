import CannasHarness.Chapter28NativeClockTransverseSplit
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeClockActualTransverseJet
open CannasHarness.Chapter28NativeClockTransverseSplit

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The prospective slice is the literal transverse affine plane in
the actual preferred native chart, pulled back by its actual inverse. -/
def nativeClockTransverseSlice (r : N) (ℓ : E →L[ℝ] ℝ) (w : ℓ.ker) : N :=
  (chartAt E r).symm ((chartAt E r) r + (w:E))

def nativeClockTransverseSliceDomain (r : N) (ℓ : E →L[ℝ] ℝ) : Set ℓ.ker :=
  (fun w : ℓ.ker ↦ (chartAt E r) r + (w:E)) ⁻¹' (chartAt E r).target

theorem nativeClockTransverseSlice_zero (r : N) (ℓ : E →L[ℝ] ℝ) :
    nativeClockTransverseSlice r ℓ 0 = r := by
  change (chartAt E r).symm ((chartAt E r) r + 0) = r
  rw [add_zero]
  exact (chartAt E r).left_inv (mem_chart_source E r)

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ N]

/-- This is an actual smooth slice parameter at all points of its
open chart window, with checked intrinsic derivative at the center. -/
theorem nativeClockTransverseSlice_geometry (r : N) (ℓ : E →L[ℝ] ℝ) :
    let W := nativeClockTransverseSliceDomain r ℓ
    let σ := nativeClockTransverseSlice r ℓ
    IsOpen W ∧ (0:ℓ.ker) ∈ W ∧ ContMDiffOn 𝓘(ℝ,ℓ.ker) IE ∞ σ W ∧
      HasMFDerivAt 𝓘(ℝ,ℓ.ker) IE σ (0:ℓ.ker) ℓ.ker.subtypeL := by
  let c := chartAt E r
  let f : ℓ.ker → E := fun w ↦ c r + (w:E)
  let W := nativeClockTransverseSliceDomain r ℓ
  let σ := nativeClockTransverseSlice r ℓ
  let IW := 𝓘(ℝ,ℓ.ker)
  have hF : ContDiff ℝ ∞ f := contDiff_const.add ℓ.ker.subtypeL.contDiff
  have hW : IsOpen W := c.open_target.preimage hF.continuous
  have h0 : (0:ℓ.ker) ∈ W := by
    change c r + 0 ∈ c.target
    rw [add_zero]
    exact c.map_source (mem_chart_source E r)
  have hc : ContMDiffOn IE IE ∞ c.symm c.target := contMDiffOn_chart_symm (I:=IE) (n:=∞)
  have hσ : ContMDiffOn IW IE ∞ σ W :=
    hc.comp hF.contMDiff.contMDiffOn (fun _ hw => hw)
  have hA : HasMFDerivAt IW IE f (0:ℓ.ker) ℓ.ker.subtypeL :=
    (ℓ.ker.subtypeL.hasFDerivAt.const_add (c r)).hasMFDerivAt
  have hcc : (show E →L[ℝ] E from mfderiv IE IE c.symm (c r)) = ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_range_extChartAt_symm (I:=IE) (x:=r)
    have hU : Set.range IE = univ := by simp
    rw [hU,mfderivWithin_univ] at h
    exact h
  have hC : HasMFDerivAt IE IE c.symm (f 0) (ContinuousLinearMap.id ℝ E) := by
    change HasMFDerivAt IE IE c.symm (c r+0) _
    rw [add_zero]
    exact ((hc.contMDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source E r)))).mdifferentiableAt
      (by simp)).hasMFDerivAt.congr_mfderiv hcc
  refine ⟨hW,h0,hσ,?_⟩
  exact (hC.comp (0:ℓ.ker) hA).congr_mfderiv (ContinuousLinearMap.id_comp _)

variable [FiniteDimensional ℝ E]

/-- The actual local real product map before applying the inverse
function theorem, on the same native target carrier. -/
def nativeClockTransverseProduct (Γ : ℝ × N → N) (r : N) (ℓ : E →L[ℝ] ℝ)
    (x : ℝ × ℓ.ker) : N :=
  Γ (x.1,nativeClockTransverseSlice r ℓ x.2)

/-- True joint smoothness near the center and its derivative combine
the exact positive-time orbit derivative and the transverse slice
derivative. Neither is an input for the product map itself. -/
theorem nativeClockTransverseProduct_geometry
    (Γ : ℝ × N → N) (hΓ : ContMDiff (ModelWithCorners.prod IR IE) IE ∞ Γ)
    (hZero : ∀ x : N, Γ (0,x) = x)
    (r : N) (Y : E) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ Y = 1)
    (hY : HasMFDerivAt IR IE (fun t : ℝ ↦ Γ (t,r)) 0 (ContinuousLinearMap.toSpanSingleton ℝ Y)) :
    let U := (Prod.snd : ℝ × ℓ.ker → ℓ.ker) ⁻¹' nativeClockTransverseSliceDomain r ℓ
    let Φ := nativeClockTransverseProduct Γ r ℓ
    IsOpen U ∧ (0:ℝ × ℓ.ker) ∈ U ∧ Φ 0 = r ∧
      ContMDiffOn 𝓘(ℝ,ℝ × ℓ.ker) IE ∞ Φ U ∧
      HasMFDerivAt 𝓘(ℝ,ℝ × ℓ.ker) IE Φ 0 (nativeClockTransverseSplit Y ℓ hℓ).toContinuousLinearMap := by
  let W := nativeClockTransverseSliceDomain r ℓ
  let U := (Prod.snd : ℝ × ℓ.ker → ℓ.ker) ⁻¹' W
  let σ := nativeClockTransverseSlice r ℓ
  let Φ := nativeClockTransverseProduct Γ r ℓ
  let IW := 𝓘(ℝ,ℓ.ker)
  let IP := 𝓘(ℝ,ℝ × ℓ.ker)
  obtain ⟨hW,hW0,hσ,hσD⟩ := nativeClockTransverseSlice_geometry r ℓ
  have hU : IsOpen U := hW.preimage continuous_snd
  have hU0 : (0:ℝ × ℓ.ker) ∈ U := hW0
  have hσ0 : σ 0 = r := nativeClockTransverseSlice_zero r ℓ
  have hΦ0 : Φ 0 = r := (hZero (σ 0)).trans hσ0
  have hFst : ContMDiff IP IR ∞ (Prod.fst : ℝ × ℓ.ker → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℓ.ker).contDiff.contMDiff
  have hSnd : ContMDiff IP IW ∞ (Prod.snd : ℝ × ℓ.ker → ℓ.ker) :=
    (ContinuousLinearMap.snd ℝ ℝ ℓ.ker).contDiff.contMDiff
  have hΦ : ContMDiffOn IP IE ∞ Φ U :=
    hΓ.comp_contMDiffOn (hFst.contMDiffOn.prodMk (hσ.comp hSnd.contMDiffOn (fun _ hx => hx)))
  let D : (ℝ × ℓ.ker) →L[ℝ] E := mfderiv IP IE Φ 0
  have hD : HasMFDerivAt IP IE Φ 0 D :=
    ((hΦ.contMDiffAt (hU.mem_nhds hU0)).mdifferentiableAt (by simp)).hasMFDerivAt
  let l := ContinuousLinearMap.inl ℝ ℝ ℓ.ker
  let k := ContinuousLinearMap.inr ℝ ℝ ℓ.ker
  have hl0 : l (0:ℝ) = (0:ℝ × ℓ.ker) := map_zero l
  have hk0 : k (0:ℓ.ker) = (0:ℝ × ℓ.ker) := map_zero k
  have hl : HasMFDerivAt IR IP l (0:ℝ) l := l.hasFDerivAt.hasMFDerivAt
  have hk : HasMFDerivAt IW IP k (0:ℓ.ker) k := k.hasFDerivAt.hasMFDerivAt
  have hEl : Φ ∘ l = fun t : ℝ => Γ (t,r) := by
    funext t
    change Γ (t,σ 0) = Γ (t,r)
    rw [hσ0]
  have hEk : Φ ∘ k = σ := funext fun w => hZero (σ w)
  have hDl : D.comp l = ContinuousLinearMap.toSpanSingleton ℝ Y := by
    have hD' : HasMFDerivAt IP IE Φ (l 0) D := hl0.symm ▸ hD
    have hh := (hD'.comp (0:ℝ) hl).mfderiv
    rw [hEl] at hh
    exact hh.symm.trans hY.mfderiv
  have hDk : D.comp k = ℓ.ker.subtypeL := by
    have hD' : HasMFDerivAt IP IE Φ (k 0) D := hk0.symm ▸ hD
    have hh := (hD'.comp (0:ℓ.ker) hk).mfderiv
    rw [hEk] at hh
    exact hh.symm.trans hσD.mfderiv
  refine ⟨hU,hU0,hΦ0,hΦ,hD.congr_mfderiv ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have hSpl : x = l x.1 + k x.2 := by
    apply Prod.ext <;> simp [l,k]
  have hLx : D (l x.1) = x.1 • Y := congrArg (fun A : ℝ →L[ℝ] E => A x.1) hDl
  have hKx : D (k x.2) = (x.2:E) := congrArg (fun A : ℓ.ker →L[ℝ] E => A x.2) hDk
  calc
    D x = D (l x.1 + k x.2) := congrArg D hSpl
    _ = x.1 • Y + (x.2:E) := by rw [map_add,hLx,hKx]
    _ = nativeClockTransverseSplit Y ℓ hℓ x := (nativeClockTransverseSplit_apply Y ℓ hℓ x).symm

#print axioms nativeClockTransverseSlice_geometry
#print axioms nativeClockTransverseProduct_geometry
end CannasHarness.Chapter28NativeClockActualTransverseJet
