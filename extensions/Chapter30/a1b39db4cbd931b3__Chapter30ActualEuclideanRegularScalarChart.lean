import CannasHarness.Chapter27ActualScalarFunctionalSplit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! An actual smooth finite-dimensional scalar submersion
admits a local scalar projection after recharting in the
same model. For null-set transport only a genuine C¹ inverse
near the chart center is needed and obtained. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27ActualRegularChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem actual_regular_scalar_C1_projection_in_same_model
    (f : E→ℝ) (x : E) (hF : ContDiffAt ℝ ∞ f x) (hN : fderiv ℝ f x≠0) :
    let D := fderiv ℝ f x
    ∃ a : OpenPartialHomeomorph E E, x∈a.source ∧ a x=0 ∧
      ContDiffAt ℝ 1 a.symm 0 ∧ ∀ y, f y=f x+D (a y) := by
  let D := fderiv ℝ f x
  let K := LinearMap.ker D.toLinearMap
  obtain ⟨L,hL⟩ := exists_actual_scalar_functional_split D hN
  let B : E→L[ℝ] K := (ContinuousLinearMap.snd ℝ ℝ K).comp L.toContinuousLinearMap
  let T : E→ℝ×K := fun y => (f y-f x,B (y-x))
  let Q : E→E := L.symm ∘ T
  have hB : ContDiff ℝ ∞ (fun y : E => B (y-x)) := by
    simpa only [map_sub] using B.contDiff.sub (contDiff_const (c:=B x))
  have hTat : ContDiffAt ℝ ∞ T x := (hF.sub contDiffAt_const).prodMk hB.contDiffAt
  have hQat : ContDiffAt ℝ ∞ Q x := L.symm.contDiff.contDiffAt.comp x hTat
  have hFD : HasFDerivAt f D x := (hF.differentiableAt (by simp)).hasFDerivAt
  have hBD : HasFDerivAt (fun y => B (y-x)) B x := by
    simpa only [map_sub] using B.hasFDerivAt.sub_const (B x)
  have hDL : D.prod B=L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    exact Prod.ext (hL u).symm rfl
  have hDT : HasFDerivAt T L.toContinuousLinearMap x := hDL ▸ (hFD.sub_const (f x)).prodMk hBD
  have hLin : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap=
      (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    exact L.symm_apply_apply y
  have hQ' : HasFDerivAt Q (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap x :=
    hLin ▸ (L.symm.toContinuousLinearMap.hasFDerivAt.comp x hDT)
  let a := hQat.toOpenPartialHomeomorph Q hQ' (by simp)
  have hx : x∈a.source := hQat.mem_toOpenPartialHomeomorph_source hQ' (by simp)
  have h0 : Q x=0 := by simp [Q,T]
  have hInv : ContDiffAt ℝ ∞ a.symm (Q x) := hQat.to_localInverse hQ' (by simp)
  rw [h0] at hInv
  refine ⟨a,hx,h0,hInv.of_le (by simp),fun y => ?_⟩
  change f y=f x+D (L.symm (T y))
  rw [←hL (L.symm (T y)),L.apply_symm_apply]
  change f y=f x+(f y-f x)
  ring

#print axioms actual_regular_scalar_C1_projection_in_same_model
end CannasHarness.Smooth.Ch30BookCircle
