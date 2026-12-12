import CannasHarness.Chapter11HoferNativeActualChartVariableReflection

/-! Smooth varying complementary direction. At every point on the
real slice the derivative of the normal-direction field is multiplied
by zero. It does not get discarded at nonzero normal coordinate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 510000
noncomputable section
open Set Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def nativeHoferVaryingNormalInput (y : X×(X×X)) : X := y.1+y.2.1

def nativeHoferVaryingNormalJoint (H : X→Y) (B : X→(X→L[ℝ]Y)) (y : X×(X×X)) : Y :=
  H (nativeHoferVaryingNormalInput y)+B (nativeHoferVaryingNormalInput y) y.2.2

def nativeHoferVaryingNormalChart (H : X→Y) (B : X→(X→L[ℝ]Y)) (p : X) (z : X×X) : Y :=
  nativeHoferVaryingNormalJoint H B (p,z)

theorem native_hofer_varying_normal_input_contDiff :
    ContDiff ℝ ∞ (@nativeHoferVaryingNormalInput X _) :=
  (ContinuousLinearMap.fst ℝ X (X×X)).contDiff.add
    ((ContinuousLinearMap.fst ℝ X X).contDiff.comp (ContinuousLinearMap.snd ℝ X (X×X)).contDiff)

theorem native_hofer_varying_normal_joint_contDiffOn (H : X→Y) (B : X→(X→L[ℝ]Y)) {U : Set X}
    (hH : ContDiffOn ℝ ∞ H U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (nativeHoferVaryingNormalJoint H B) (nativeHoferVaryingNormalInput ⁻¹' U) := by
  have hP := native_hofer_varying_normal_input_contDiff (X:=X)
  have hT : ContDiff ℝ ∞ (fun y : X×(X×X)=>y.2.2) :=
    (ContinuousLinearMap.snd ℝ X X).contDiff.comp (ContinuousLinearMap.snd ℝ X (X×X)).contDiff
  exact (hH.comp hP.contDiffOn (mapsTo_preimage _ _)).add
    ((hB.comp hP.contDiffOn (mapsTo_preimage _ _)).clm_apply hT.contDiffOn)

theorem native_hofer_varying_normal_chart_slice (H : X→Y) (B : X→(X→L[ℝ]Y)) (p s : X) :
    nativeHoferVaryingNormalChart H B p (s,0)=H (p+s) := by
  unfold nativeHoferVaryingNormalChart nativeHoferVaryingNormalJoint nativeHoferVaryingNormalInput
  simp only [map_zero,add_zero]

theorem native_hofer_varying_normal_slice_hasFDerivAt
    (H : X→Y) (B : X→(X→L[ℝ]Y)) (p s : X)
    (hH : DifferentiableAt ℝ H (p+s)) (hB : DifferentiableAt ℝ B (p+s)) :
    HasFDerivAt (nativeHoferVaryingNormalChart H B p)
      ((fderiv ℝ H (p+s)).coprod (B (p+s))) ((s,0):X×X) := by
  let L := ContinuousLinearMap.fst ℝ X X
  let M := ContinuousLinearMap.snd ℝ X X
  let j : X×X→X := fun w=>p+w.1
  let z : X×X := (s,0)
  have hj : HasFDerivAt j L z := L.hasFDerivAt.const_add p
  have hD := hH.hasFDerivAt.comp z hj
  have hBD := hB.hasFDerivAt.comp z hj
  have hB1 : HasFDerivAt (fun w : X×X=>B (j w) (M w)) ((B (p+s)).comp M) z := by
    have hB0 := hBD.clm_apply M.hasFDerivAt
    have hZ : ((fderiv ℝ B (p+s)).comp L).flip (0:X)=0 := by
      apply ContinuousLinearMap.ext
      intro w
      change (fderiv ℝ B (p+s) (L w)) 0=0
      exact map_zero _
    change HasFDerivAt (fun w : X×X=>B (j w) (M w))
      (((B (p+s)).comp M)+((fderiv ℝ B (p+s)).comp L).flip 0) z at hB0
    rw [hZ,add_zero] at hB0
    exact hB0
  have hh := hD.add hB1
  change HasFDerivAt (nativeHoferVaryingNormalChart H B p)
    (((fderiv ℝ H (p+s)).comp L)+((B (p+s)).comp M)) z at hh
  rw [ContinuousLinearMap.comp_fst_add_comp_snd] at hh
  exact hh

theorem native_hofer_varying_normal_chart_fderiv_from_joint
    (H : X→Y) (B : X→(X→L[ℝ]Y)) (p : X) (z : X×X)
    (hf : DifferentiableAt ℝ (nativeHoferVaryingNormalJoint H B) (p,z)) :
    fderiv ℝ (nativeHoferVaryingNormalChart H B p) z =
      (fderiv ℝ (nativeHoferVaryingNormalJoint H B) (p,z)).comp
        (ContinuousLinearMap.inr ℝ X (X×X)) := by
  have hI : HasFDerivAt (fun w : X×X=>(p,w)) (ContinuousLinearMap.inr ℝ X (X×X)) z :=
    (hasFDerivAt_const p z).prodMk (hasFDerivAt_id (𝕜:=ℝ) z)
  exact (hf.hasFDerivAt.comp z hI).fderiv

theorem native_hofer_varying_normal_chart_contDiffAt_from_joint
    (H : X→Y) (B : X→(X→L[ℝ]Y)) (p : X) (z : X×X)
    (hf : ContDiffAt ℝ ∞ (nativeHoferVaryingNormalJoint H B) (p,z)) :
    ContDiffAt ℝ ∞ (nativeHoferVaryingNormalChart H B p) z :=
  hf.comp z (contDiffAt_const.prodMk contDiffAt_id)

#print axioms native_hofer_varying_normal_joint_contDiffOn
#print axioms native_hofer_varying_normal_chart_slice
#print axioms native_hofer_varying_normal_slice_hasFDerivAt
#print axioms native_hofer_varying_normal_chart_fderiv_from_joint
#print axioms native_hofer_varying_normal_chart_contDiffAt_from_joint
end CannasHarness.Smooth.Ch11HoferNativeBoundary
