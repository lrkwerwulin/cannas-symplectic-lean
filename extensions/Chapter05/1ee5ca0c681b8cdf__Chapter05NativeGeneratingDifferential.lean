import CannasHarness.CodexAIGCVariation
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch05NativeGeneratingDifferential
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance generatingProductCharts : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance

/-- Actual native chain rule on the diagonal, including the genuine
joint differential and BOTH original partial differential operators. -/
theorem diagonal_derivative (f : M×M→ℝ)
    (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f) (p : M) :
    (show E→L[ℝ]ℝ from mfderiv IE IR (fun x : M => f (x,x)) p)=
      (show E→L[ℝ]ℝ from partialX (E := E) f p p)+(show E→L[ℝ]ℝ from partialY (E := E) f p p) := by
  have hf' : ContMDiff ((IE).prod IE) IR ∞ f := by
    rwa [modelWithCornersSelf_prod] at hf
  have hd := hf'.contMDiffAt (x := (p,p)) |>.mdifferentiableAt (by simp)
  let D : (E×E)→L[ℝ]ℝ := mfderiv ((IE).prod IE) IR f (p,p)
  have hleft : HasMFDerivAt IE ((IE).prod IE) (fun x : M => (x,p)) p
      (ContinuousLinearMap.inl ℝ E E) := by
    apply ((hasMFDerivAt_id (I := IE) p).prodMk
      (hasMFDerivAt_const (I := IE) (I' := IE) p p)).congr_mfderiv
    ext u <;> rfl
  have hright : HasMFDerivAt IE ((IE).prod IE) (fun y : M => (p,y)) p
      (ContinuousLinearMap.inr ℝ E E) := by
    apply ((hasMFDerivAt_const (I := IE) (I' := IE) p p).prodMk
      (hasMFDerivAt_id (I := IE) p)).congr_mfderiv
    ext u <;> rfl
  have hx := hd.hasMFDerivAt.comp p (f := fun x : M => (x,p)) hleft
  have hy := hd.hasMFDerivAt.comp p (f := fun y : M => (p,y)) hright
  have hX : D.comp (ContinuousLinearMap.inl ℝ E E)=(show E→L[ℝ]ℝ from partialX (E := E) f p p) := by
    exact hx.mfderiv.symm
  have hY : D.comp (ContinuousLinearMap.inr ℝ E E)=(show E→L[ℝ]ℝ from partialY (E := E) f p p) := by
    exact hy.mfderiv.symm
  have hdiag : HasMFDerivAt IE ((IE).prod IE) (fun x : M => (x,x)) p
      ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) :=
    (hasMFDerivAt_id (I := IE) p).prodMk (hasMFDerivAt_id (I := IE) p)
  have h := hd.hasMFDerivAt.comp p (f := fun x : M => (x,x)) hdiag
  have hD : (show E→L[ℝ]ℝ from mfderiv IE IR (fun x : M => f (x,x)) p)=
      D.comp ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) := h.mfderiv
  rw [hD]
  ext u
  have huX := congrArg (fun A : E→L[ℝ]ℝ => A u) hX
  have huY := congrArg (fun A : E→L[ℝ]ℝ => A u) hY
  change D (u,0)=(partialX (E := E) f p p) u at huX
  change D (0,u)=(partialY (E := E) f p p) u at huY
  change D (u,u)=(partialX (E := E) f p p) u+(partialY (E := E) f p p) u
  calc
    D (u,u)=D ((u,0)+(0,u)) := by rw [Prod.mk_add_mk,add_zero,zero_add]
    _=D (u,0)+D (0,u) := D.map_add _ _
    _=_ := by rw [huX,huY]

/-- True criticality is equivalent to the original signed generating
partials cancelling; no derivative identity is supplied as a premise. -/
theorem critical_iff_partials (f : M×M→ℝ)
    (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f) (p : M) :
    mfderiv IE IR (fun x : M => f (x,x)) p=0 ↔ partialX (E := E) f p p= -partialY (E := E) f p p := by
  change (show E→L[ℝ]ℝ from mfderiv IE IR (fun x : M => f (x,x)) p)=0 ↔
    (show E→L[ℝ]ℝ from partialX (E := E) f p p)= -(show E→L[ℝ]ℝ from partialY (E := E) f p p)
  rw [diagonal_derivative f hf p]
  exact add_eq_zero_iff_eq_neg

#print axioms diagonal_derivative
#print axioms critical_iff_partials
end CannasHarness.Smooth.Ch05NativeGeneratingDifferential
