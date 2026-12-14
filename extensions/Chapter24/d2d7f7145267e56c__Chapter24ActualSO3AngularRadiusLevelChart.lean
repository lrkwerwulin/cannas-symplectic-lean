import CannasHarness.Chapter24ActualSO3AngularRadiusRegular
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! §24.4. Actual native local scalar-level chart for the original physical
squared angular radius. The normal arrow is the scale-only right inverse;
no abstract submanifold or regular-value input is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3AngularRadiusLevelChart

open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3AngularRadiusRegular

local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IW" => (𝓘(ℝ,W))
local notation "IR" => (𝓘(ℝ,ℝ))

abbrev ActualAngularRadiusKernel (q : NativeCotangent) := (actualAngularRadiusDifferential q).ker
abbrev ActualAngularRadiusLevelModel (q : NativeCotangent) := ℝ × ActualAngularRadiusKernel q

local instance actualRadiusKernelNormedGroup (q : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel q) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential q).ker

local instance actualRadiusKernelNormedSpace (q : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel q) :=
  Submodule.normedSpace (actualAngularRadiusDifferential q).ker

local instance actualRadiusModelNormedSpace (q : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusLevelModel q) :=
  Prod.normedSpace

/-- First coordinate is the literal original radius difference. The
second is the genuine actual kernel projection of the cotangent displacement. -/
def actualAngularRadiusLevelCoordinates (q : NativeCotangent) (hq : 0 < actualAngularRadiusSquare q)
    (z : W) : ActualAngularRadiusLevelModel q :=
  (actualAngularRadiusSquare (cotPack z) - actualAngularRadiusSquare q,
    (actualAngularRadiusSplit q hq (z - cotCoords q)).2)

theorem actualAngularRadiusLevelCoordinates_center
    (q : NativeCotangent) (hq : 0 < actualAngularRadiusSquare q) :
    actualAngularRadiusLevelCoordinates q hq (cotCoords q) = 0 := by
  unfold actualAngularRadiusLevelCoordinates
  rw [cotPack_coords,sub_self,sub_self,map_zero]
  rfl

private theorem linear_shift_smooth {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (P : W →L[ℝ] K) (z : W) : ContDiff ℝ ∞ (fun w => P (w-z)) := by
  have hP : ContDiff ℝ ∞ (P : W → K) := P.contDiff
  have hS : ContDiff ℝ ∞ (fun w : W => w-z) := contDiff_id.sub contDiff_const
  exact hP.comp hS

private theorem linear_shift_derivative {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (P : W →L[ℝ] K) (z : W) : HasFDerivAt (fun w => P (w-z)) P z := by
  let T : W → W := fun v => v-z
  have hS : HasFDerivAt T (ContinuousLinearMap.id ℝ W) z :=
    (hasFDerivAt_id z).sub_const z
  have hP : HasFDerivAt (P : W → K) P (T z) := P.hasFDerivAt
  have h := HasFDerivAt.comp (f := T) (g := (P : W → K)) z hP hS
  rwa [ContinuousLinearMap.comp_id] at h

theorem actualAngularRadiusLevelCoordinates_smooth
    (q : NativeCotangent) (hq : 0 < actualAngularRadiusSquare q) :
    ContDiff ℝ ∞ (actualAngularRadiusLevelCoordinates q hq) := by
  let P : W →L[ℝ] ActualAngularRadiusKernel q :=
    (ContinuousLinearMap.snd ℝ ℝ (ActualAngularRadiusKernel q)).comp
      (actualAngularRadiusSplit q hq).toContinuousLinearMap
  have h₁ : ContDiff ℝ ∞ (actualAngularRadiusSquare ∘ cotPack) :=
    (actualAngularRadiusSquare_smooth.comp cotPack_smooth).contDiff
  have h₂ : ContDiff ℝ ∞ (fun z : W => P (z - cotCoords q)) :=
    linear_shift_smooth (K := ActualAngularRadiusKernel q) P (cotCoords q)
  exact (h₁.sub contDiff_const).prodMk h₂

theorem actualAngularRadiusLevelCoordinates_derivative
    (q : NativeCotangent) (hq : 0 < actualAngularRadiusSquare q) :
    HasFDerivAt (actualAngularRadiusLevelCoordinates q hq) (actualAngularRadiusSplit q hq).toContinuousLinearMap
      (cotCoords q) := by
  let z := cotCoords q
  let P : W →L[ℝ] ActualAngularRadiusKernel q :=
    (ContinuousLinearMap.snd ℝ ℝ (ActualAngularRadiusKernel q)).comp
      (actualAngularRadiusSplit q hq).toContinuousLinearMap
  have h₁ : HasFDerivAt (fun w : W => actualAngularRadiusSquare (cotPack w) - actualAngularRadiusSquare q)
      (actualAngularRadiusDifferential q) z :=
    (actualAngularRadiusSquare_chart_derivative q).sub_const _
  have h₂ : HasFDerivAt (fun w : W => P (w - z)) P z :=
    linear_shift_derivative (K := ActualAngularRadiusKernel q) P z
  have hEq : (actualAngularRadiusDifferential q).prod P =
      (actualAngularRadiusSplit q hq).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro w
    exact Prod.ext ((actualAngularRadiusSplit_components q hq w).1).symm rfl
  have h : HasFDerivAt
      (fun w : W => (actualAngularRadiusSquare (cotPack w) - actualAngularRadiusSquare q,
        P (w-z))) ((actualAngularRadiusDifferential q).prod P) z :=
    HasFDerivAt.prodMk h₁ h₂
  change HasFDerivAt (actualAngularRadiusLevelCoordinates q hq)
    ((actualAngularRadiusDifferential q).prod P) z at h
  rwa [hEq] at h

/-- One actual split regular-level chart, with smooth inverse on its entire
open target and exact inverse differential on the tangential slice at 0. -/
structure ActualAngularRadiusRegularChart (q : NativeCotangent)
    (hq : 0 < actualAngularRadiusSquare q) where
  chart : OpenPartialHomeomorph W (ActualAngularRadiusLevelModel q)
  center_source : cotCoords q ∈ chart.source
  center_image : chart (cotCoords q) = 0
  formula : (chart : W → ActualAngularRadiusLevelModel q) = actualAngularRadiusLevelCoordinates q hq
  inverse_smooth : ContDiffOn ℝ ∞ (chart.symm : ActualAngularRadiusLevelModel q → W) chart.target
  inverse_derivative : HasFDerivAt (chart.symm : ActualAngularRadiusLevelModel q → W)
    (actualAngularRadiusSplit q hq).symm.toContinuousLinearMap 0

private theorem actual_local_split_ift
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (z : E) (L : E ≃L[ℝ] F) (hf : ContDiff ℝ ∞ f)
    (hd : HasFDerivAt f L.toContinuousLinearMap z) (hc : f z = 0) :
    ∃ M : OpenPartialHomeomorph E F, z ∈ M.source ∧ M z = 0 ∧
      (M : E → F) = f ∧ ContDiffOn ℝ ∞ (M.symm : F → E) M.target ∧
      HasFDerivAt (M.symm : F → E) L.symm.toContinuousLinearMap 0 := by
  have ha : ContDiffAt ℝ ∞ f z := hf.contDiffAt
  let N := ha.toOpenPartialHomeomorph f hd (by simp)
  have hN : (N : E → F) = f := rfl
  have hz : z ∈ N.source := ha.mem_toOpenPartialHomeomorph_source hd (by simp)
  let Iso : Set (E →L[ℝ] F) := range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  have hIso : IsOpen Iso := ContinuousLinearEquiv.isOpen
  have hL : fderiv ℝ f z ∈ Iso := ⟨L,hd.fderiv.symm⟩
  let S := fderiv ℝ f ⁻¹' Iso
  have hS : IsOpen S := hIso.preimage (hf.continuous_fderiv (by simp))
  let M := N.restrOpen S hS
  have hM : (M : E → F) = f := rfl
  have hzM : z ∈ M.source := ⟨hz,hL⟩
  have hcM : M z = 0 := hc
  have h0M : (0 : F) ∈ M.target := hcM ▸ M.map_source hzM
  have hInv0 : M.symm (0 : F) = z :=
    (congrArg (M.symm : F → E) hcM.symm).trans (M.left_inv hzM)
  have hInv : ContDiffOn ℝ ∞ (M.symm : F → E) M.target := by
    intro u hu
    have huM := M.map_target hu
    have hSu : M.symm u ∈ S := huM.2
    obtain ⟨e,he⟩ := hSu
    have hC : ContDiffAt ℝ ∞ f (M.symm u) := hf.contDiffAt
    have hdE : HasFDerivAt f e.toContinuousLinearMap (M.symm u) := by
      rw [he]
      exact (hC.differentiableAt (by simp)).hasFDerivAt
    have huN : u ∈ N.target := hu.1
    exact (N.contDiffAt_symm (f₀' := e) huN (by rwa [hN]) (by rwa [hN]) :
      ContDiffAt ℝ ∞ (M.symm : F → E) u).contDiffWithinAt
  have hdM : HasFDerivAt (M : E → F) L.toContinuousLinearMap (M.symm 0) := by
    rw [hInv0,hM]
    exact hd
  exact ⟨M,hzM,hcM,hM,hInv,M.hasFDerivAt_symm (f' := L) h0M hdM⟩

theorem actualAngularRadius_exists_regular_chart (q : NativeCotangent)
    (hq : 0 < actualAngularRadiusSquare q) : Nonempty (ActualAngularRadiusRegularChart q hq) := by
  let f := actualAngularRadiusLevelCoordinates q hq
  let z := cotCoords q
  let L := actualAngularRadiusSplit q hq
  have hf : ContDiff ℝ ∞ f := actualAngularRadiusLevelCoordinates_smooth q hq
  have hd : HasFDerivAt f L.toContinuousLinearMap z :=
    actualAngularRadiusLevelCoordinates_derivative q hq
  obtain ⟨M,hS,hC,hM,hI,hD⟩ := actual_local_split_ift f z L hf hd
    (actualAngularRadiusLevelCoordinates_center q hq)
  exact ⟨⟨M,hS,hC,hM,hI,hD⟩⟩

/-- In this actual chart the true local same-radius level is exactly first
coordinate zero, in both directions, with no model identification assumed. -/
theorem actualAngularRadiusRegularChart_level
    {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
    (A : ActualAngularRadiusRegularChart q hq) (z : W) :
    actualAngularRadiusSquare (cotPack z) = actualAngularRadiusSquare q ↔ (A.chart z).1 = 0 := by
  have he := congrFun A.formula z
  change A.chart z = actualAngularRadiusLevelCoordinates q hq z at he
  rw [he]
  change actualAngularRadiusSquare (cotPack z) = actualAngularRadiusSquare q ↔
    actualAngularRadiusSquare (cotPack z) - actualAngularRadiusSquare q = 0
  exact sub_eq_zero.symm

theorem actualAngularRadiusRegularChart_level_image
    {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
    (A : ActualAngularRadiusRegularChart q hq) :
    A.chart '' (A.chart.source ∩ {z : W | actualAngularRadiusSquare (cotPack z) = actualAngularRadiusSquare q}) =
      A.chart.target ∩ {u : ActualAngularRadiusLevelModel q | u.1 = 0} := by
  ext u
  constructor
  · rintro ⟨z,⟨hS,hL⟩,rfl⟩
    exact ⟨A.chart.map_source hS,(actualAngularRadiusRegularChart_level A z).mp hL⟩
  · rintro ⟨hT,hL⟩
    refine ⟨A.chart.symm u, ⟨A.chart.map_target hT,?_⟩, A.chart.right_inv hT⟩
    apply (actualAngularRadiusRegularChart_level A (A.chart.symm u)).mpr
    rwa [A.chart.right_inv hT]

/-- The actual level-slice parametrization has at the center precisely the
subtype inclusion of the kernel, rather than a chosen auxiliary tangent. -/
theorem actualAngularRadiusRegularChart_slice_derivative
    {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
    (A : ActualAngularRadiusRegularChart q hq) :
    HasFDerivAt (fun t : ActualAngularRadiusKernel q => A.chart.symm (0,t))
      (actualAngularRadiusDifferential q).ker.subtypeL 0 := by
  let J : ActualAngularRadiusKernel q →L[ℝ] ActualAngularRadiusLevelModel q :=
    ContinuousLinearMap.inr ℝ ℝ (ActualAngularRadiusKernel q)
  let S := actualAngularRadiusSplit q hq
  have hE : HasFDerivAt (A.chart.symm : ActualAngularRadiusLevelModel q → W)
      S.symm.toContinuousLinearMap (J 0) := by
    rw [map_zero]
    exact A.inverse_derivative
  have hJ : HasFDerivAt (J : ActualAngularRadiusKernel q → ActualAngularRadiusLevelModel q) J 0 :=
    ContinuousLinearMap.hasFDerivAt (E := ActualAngularRadiusKernel q)
      (F := ActualAngularRadiusLevelModel q) J
  have h := HasFDerivAt.comp (f := (J : ActualAngularRadiusKernel q → ActualAngularRadiusLevelModel q))
    (g := (A.chart.symm : ActualAngularRadiusLevelModel q → W)) (0 : ActualAngularRadiusKernel q) hE hJ
  have he : S.symm.toContinuousLinearMap.comp J =
      (actualAngularRadiusDifferential q).ker.subtypeL := by
    apply ContinuousLinearMap.ext
    intro v
    change S.symm (0,v) = v.val
    unfold S actualAngularRadiusSplit
    rw [ContinuousLinearEquiv.equivOfRightInverse_symm_apply,map_zero,zero_add]
  rw [he] at h
  exact h

/-- Actual open kernel coordinate domain of the original local level. -/
def actualAngularRadiusKernelWindow
    {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
    (A : ActualAngularRadiusRegularChart q hq) : Set (ActualAngularRadiusKernel q) :=
  (fun v : ActualAngularRadiusKernel q => ((0,v) : ActualAngularRadiusLevelModel q)) ⁻¹' A.chart.target

theorem actualAngularRadiusKernelWindow_open
    {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
    (A : ActualAngularRadiusRegularChart q hq) :
    IsOpen (actualAngularRadiusKernelWindow A) :=
  A.chart.open_target.preimage (continuous_const.prodMk continuous_id)

/-- The local level parametrization in the original native cotangent bundle. -/
def actualAngularRadiusKernelParameter
    {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
    (A : ActualAngularRadiusRegularChart q hq) (v : ActualAngularRadiusKernel q) :
    NativeCotangent := cotPack (A.chart.symm (0,v))

theorem actualAngularRadiusKernelParameter_smooth
    {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
    (A : ActualAngularRadiusRegularChart q hq) :
    ContMDiffOn 𝓘(ℝ,ActualAngularRadiusKernel q) IC ∞
      (actualAngularRadiusKernelParameter A) (actualAngularRadiusKernelWindow A) := by
  let J : ActualAngularRadiusKernel q →L[ℝ] ActualAngularRadiusLevelModel q :=
    ContinuousLinearMap.inr ℝ ℝ (ActualAngularRadiusKernel q)
  have hJ : MapsTo J (actualAngularRadiusKernelWindow A) A.chart.target := fun _ hu => hu
  have hCJ : ContDiff ℝ ∞ (J : ActualAngularRadiusKernel q → ActualAngularRadiusLevelModel q) :=
    ContinuousLinearMap.contDiff (E := ActualAngularRadiusKernel q) (F := ActualAngularRadiusLevelModel q) J
  have hS : ContDiffOn ℝ ∞ ((A.chart.symm : ActualAngularRadiusLevelModel q → W) ∘ J)
      (actualAngularRadiusKernelWindow A) := A.inverse_smooth.comp hCJ.contDiffOn hJ
  exact cotPack_smooth.comp_contMDiffOn hS.contMDiffOn

/-- The slice's image is exactly the original relative radius level
on this chart's open source inside the true cotangent bundle. -/
theorem actualAngularRadiusKernelParameter_image
    {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
    (A : ActualAngularRadiusRegularChart q hq) :
    actualAngularRadiusKernelParameter A '' actualAngularRadiusKernelWindow A =
      {p : NativeCotangent | cotCoords p ∈ A.chart.source ∧
        actualAngularRadiusSquare p = actualAngularRadiusSquare q} := by
  ext p
  constructor
  · rintro ⟨u,hu,rfl⟩
    change ((0,u) : ActualAngularRadiusLevelModel q) ∈ A.chart.target at hu
    have h1 : A.chart.symm (0,u) ∈ A.chart.source := A.chart.map_target hu
    have hr := (actualAngularRadiusRegularChart_level A (A.chart.symm (0,u))).mpr (by
      rw [A.chart.right_inv hu])
    exact ⟨by simpa only [actualAngularRadiusKernelParameter,cotCoords_pack] using h1,hr⟩
  · rintro ⟨hs,hr⟩
    let z := cotCoords p
    let u := (A.chart z).2
    have hEq : A.chart z = (0,u) := by
      apply Prod.ext
      · apply (actualAngularRadiusRegularChart_level A z).mp
        rwa [cotPack_coords]
      · rfl
    have hu : u ∈ actualAngularRadiusKernelWindow A := by
      change ((0,u) : ActualAngularRadiusLevelModel q) ∈ A.chart.target
      rw [← hEq]
      exact A.chart.map_source hs
    refine ⟨u,hu,?_⟩
    unfold actualAngularRadiusKernelParameter
    rw [← hEq,A.chart.left_inv hs]
    exact cotPack_coords p

#print axioms actualAngularRadiusLevelCoordinates_smooth
#print axioms actualAngularRadiusLevelCoordinates_derivative
#print axioms actualAngularRadius_exists_regular_chart
#print axioms actualAngularRadiusRegularChart_level
#print axioms actualAngularRadiusRegularChart_level_image
#print axioms actualAngularRadiusRegularChart_slice_derivative
#print axioms actualAngularRadiusKernelParameter_smooth
#print axioms actualAngularRadiusKernelParameter_image

end CannasHarness.Chapter24ActualSO3AngularRadiusLevelChart
