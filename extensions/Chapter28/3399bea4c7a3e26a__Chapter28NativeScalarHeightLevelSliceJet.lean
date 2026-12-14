import CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeScalarHeightLevelSliceJet
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]
variable {h : N → ℝ} {p : N}
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "K" => NativeScalarHeightKernel (E:=E) h p
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => 𝓘(ℝ,ℝ × K)
variable (A : NativeScalarHeightLocalChart (E:=E) h p)

/-- Actual derivative of the scalar-coordinate formula in the original
native chart, throughout its open source and without a supplied jet. -/
theorem nativeScalarHeightLocalChart_height_hasMFDerivAt (q : N) (hq : q ∈ A.chart.source) :
    HasMFDerivAt IE IR h q ((ContinuousLinearMap.fst ℝ ℝ K).comp (mfderiv IE IP A.chart q)) := by
  let fst : (ℝ × K) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ K
  let g : ℝ × K → ℝ := fun v => h p + fst v
  have hC : HasFDerivAt (fun _ : ℝ × K => h p) (0 : (ℝ × K) →L[ℝ] ℝ) (A.chart q) :=
    hasFDerivAt_const _ _
  have hF := fst.hasFDerivAt (x:=A.chart q)
  have hg : HasFDerivAt g fst (A.chart q) := by
    have ht := hC.add hF
    change HasFDerivAt g ((0 : (ℝ × K) →L[ℝ] ℝ) + fst) (A.chart q) at ht
    simpa only [zero_add] using ht
  have hA := A.forward_smooth.contMDiffAt (A.chart.open_source.mem_nhds hq)
  have hd := (hA.mdifferentiableAt (by simp)).hasMFDerivAt
  have hEq : h =ᶠ[𝓝 q] g ∘ A.chart := by
    filter_upwards [A.chart.open_source.mem_nhds hq] with x hx
    exact A.height_coordinate x hx
  exact (hg.hasMFDerivAt.comp q hd).congr_of_eventuallyEq hEq

/-- Both derivatives are those of the very same smooth local inverse
pair. This is the native differentiability witness for the inverse. -/
theorem nativeScalarHeightLocalChart_inverse_mDifferentiable : A.chart.symm.MDifferentiable IP IE :=
  ⟨fun _ hv => (A.inverse_smooth _ hv).mdifferentiableWithinAt (by simp),
   fun _ hv => (A.forward_smooth _ hv).mdifferentiableWithinAt (by simp)⟩

/-- At every actual target point, the native differential of the
original height after the inverse chart is exactly the first projection. -/
theorem nativeScalarHeightLocalChart_inverse_heightJet (y : ℝ × K) (hy : y ∈ A.chart.target) :
    (nativeScalarHeightJet (E:=E) h (A.chart.symm y)).comp
      (show (ℝ × K) →L[ℝ] E from mfderiv IP IE A.chart.symm y) =
      ContinuousLinearMap.fst ℝ ℝ K := by
  let q := A.chart.symm y
  let L : (ℝ × K) →L[ℝ] E := mfderiv IP IE A.chart.symm y
  let J : E →L[ℝ] (ℝ × K) := mfderiv IE IP A.chart q
  let fst : (ℝ × K) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ K
  have hJ : nativeScalarHeightJet (E:=E) h q = fst.comp J :=
    (nativeScalarHeightLocalChart_height_hasMFDerivAt A q (A.chart.map_target hy)).mfderiv
  have hL : J.comp L = ContinuousLinearMap.id ℝ (ℝ × K) :=
    (nativeScalarHeightLocalChart_inverse_mDifferentiable A).symm_comp_deriv hy
  change (nativeScalarHeightJet (E:=E) h q).comp L = fst
  calc
    _ = fst.comp (J.comp L) := by rw [hJ]; rfl
    _ = fst := by rw [hL]; apply ContinuousLinearMap.ext; intro u; rfl

variable (B : NativeScalarHeightLevelSlice A)

/-- The literal level inverse, valued in the original ambient N. Its
native derivative is obtained by restricting the actual ambient
inverse-chart derivative to the literal zero-slice inclusion (0,·). -/
theorem nativeScalarHeightLevelSlice_hasMFDerivAt (v : K) (hv : v ∈ B.chart.target) :
    HasMFDerivAt IK IE (fun u : K => (B.chart.symm u : N)) v
      ((show (ℝ × K) →L[ℝ] E from mfderiv IP IE A.chart.symm (0,v)).comp
        (ContinuousLinearMap.inr ℝ ℝ K)) := by
  let j : K →L[ℝ] ℝ × K := ContinuousLinearMap.inr ℝ ℝ K
  have hv' : j v ∈ A.chart.target := by
    rw [B.target_eq] at hv
    exact hv
  have hD := (nativeScalarHeightLocalChart_inverse_mDifferentiable A).mdifferentiableAt hv'
  have hj : HasMFDerivAt IK IP j v j := (j.hasFDerivAt).hasMFDerivAt
  have hEq : (fun u : K => (B.chart.symm u : N)) =ᶠ[𝓝 v] A.chart.symm ∘ j := by
    filter_upwards [B.chart.open_target.mem_nhds hv] with u hu
    exact B.inverse_readout u hu
  exact (hD.hasMFDerivAt.comp v hj).congr_of_eventuallyEq hEq

/-- The actual differential of the original level parameter, not a
differential of the level subtype endowed with an unspecified atlas. -/
def nativeScalarHeightLevelSliceJet (v : K) : K →L[ℝ] E :=
  mfderiv IK IE (fun u : K => (B.chart.symm u : N)) v

/-- The actual slice jet factors as a continuous linear isomorphism onto the
current native kernel followed by its literal inclusion. Its inverse on the
kernel is the second coordinate of the inverse ambient linear chart jet. -/
theorem nativeScalarHeightLevelSlice_jet_exact_factor (v : K) (hv : v ∈ B.chart.target) :
    ∃ F : K ≃L[ℝ] NativeScalarHeightKernel (E:=E) h (B.chart.symm v : N),
      nativeScalarHeightLevelSliceJet A B v =
        (NativeScalarHeightKernel (E:=E) h (B.chart.symm v : N)).subtypeL.comp F.toContinuousLinearMap := by
  let y : ℝ × K := (0,v)
  have hy : y ∈ A.chart.target := by
    rw [B.target_eq] at hv
    exact hv
  let L : (ℝ × K) ≃L[ℝ] E :=
    (nativeScalarHeightLocalChart_inverse_mDifferentiable A).mfderiv hy
  let J := nativeScalarHeightLevelSliceJet A B v
  let W := NativeScalarHeightKernel (E:=E) h (B.chart.symm v : N)
  have hJ (u : K) : J u = L (0,u) :=
    DFunLike.congr_fun (nativeScalarHeightLevelSlice_hasMFDerivAt A B v hv).mfderiv u
  have hQ : (B.chart.symm v : N) = A.chart.symm y := B.inverse_readout v hv
  have hF (w : ℝ × K) : nativeScalarHeightJet (E:=E) h (B.chart.symm v : N) (L w) = w.1 := by
    rw [hQ]
    exact DFunLike.congr_fun (nativeScalarHeightLocalChart_inverse_heightJet A y hy) w
  have hMem (u : K) : J u ∈ W := by
    change nativeScalarHeightJet (E:=E) h (B.chart.symm v : N) (J u) = 0
    rw [hJ]
    exact hF (0,u)
  let P : K →L[ℝ] W := J.codRestrict W hMem
  let e : K ≃L[ℝ] W :=
    { P with
      invFun := fun x => (L.symm (x:E)).2
      left_inv := by
        intro u
        change (L.symm (J u)).2 = u
        rw [hJ,L.symm_apply_apply]
      right_inv := by
        intro x
        apply Subtype.ext
        change J ((L.symm (x:E)).2) = (x:E)
        let w := L.symm (x:E)
        have hw : L w = (x:E) := L.apply_symm_apply (x:E)
        have hw0 : w.1 = 0 := by rw [←hF w,hw]; exact x.property
        have hp : ((0:ℝ),w.2) = w := Prod.ext hw0.symm rfl
        exact (hJ w.2).trans ((congrArg L hp).trans hw)
      continuous_invFun := continuous_snd.comp (L.symm.continuous.comp continuous_subtype_val) }
  refine ⟨e,?_⟩
  apply ContinuousLinearMap.ext
  intro u
  rfl

/-- Through every point in the true open parameter window, the
native differential of the literal level parameter is injective
and its image is exactly the current original kernel dH, not just
an inclusion in a fixed kernel at the chart center. -/
theorem nativeScalarHeightLevelSlice_jet_injective_range (v : K) (hv : v ∈ B.chart.target) :
    Injective (nativeScalarHeightLevelSliceJet A B v) ∧
    (nativeScalarHeightLevelSliceJet A B v).toLinearMap.range =
      NativeScalarHeightKernel (E:=E) h (B.chart.symm v : N) := by
  obtain ⟨F,hF⟩ := nativeScalarHeightLevelSlice_jet_exact_factor A B v hv
  rw [hF]
  refine ⟨Subtype.val_injective.comp F.injective,?_⟩
  ext x
  change (∃ u : K, (F u : E) = x) ↔
    x ∈ NativeScalarHeightKernel (E:=E) h (B.chart.symm v : N)
  constructor
  · rintro ⟨u,rfl⟩
    exact (F u).property
  · intro hx
    obtain ⟨u,hu⟩ := F.surjective ⟨x,hx⟩
    exact ⟨u,congrArg Subtype.val hu⟩

#print axioms nativeScalarHeightLocalChart_height_hasMFDerivAt
#print axioms nativeScalarHeightLocalChart_inverse_mDifferentiable
#print axioms nativeScalarHeightLocalChart_inverse_heightJet
#print axioms nativeScalarHeightLevelSlice_hasMFDerivAt
#print axioms nativeScalarHeightLevelSliceJet
#print axioms nativeScalarHeightLevelSlice_jet_exact_factor
#print axioms nativeScalarHeightLevelSlice_jet_injective_range
end CannasHarness.Chapter28NativeScalarHeightLevelSliceJet
