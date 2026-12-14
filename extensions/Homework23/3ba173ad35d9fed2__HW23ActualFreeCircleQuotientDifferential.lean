import CannasHarness.HW23ActualFreeCirclePrincipalAtlas
import CannasHarness.Chapter30ActualNativeOpenCoverRestrictions

/-! In the exact free-circle product at the identity component, the
literal quotient differential is the base projection (up to its true
open inclusion), and the unscaled radian velocity is the vertical
unit plotted by Circle.exp. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 23000
noncomputable section
open Set Function Topology TopologicalSpace Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.HW23
open Smooth.Ch30ActualNativeOrbitWindow

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "IB" => 𝓘(ℝ,B)

section Window
variable [ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))
    (Quotient (MulAction.orbitRel Circle M))]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) ∞
    (Quotient (MulAction.orbitRel Circle M))]

private theorem hw23OpenInclusionIsLocalDiffeomorph
    {F X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
    [ChartedSpace F X] (U : Opens X) :
    IsLocalDiffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (Subtype.val : U → X) := by
  intro x
  refine ⟨actualNativeOpenInclusionPartial (E:=F) U x,?_,fun _ _ => rfl⟩
  rw [actual_native_open_inclusion_partial_source (E:=F)]
  exact mem_univ x

namespace ActualStockFreeCircleWindow
variable {p : M} (W : ActualStockFreeCircleWindow (E:=E) p)
local instance (U : ActualStockFreeCircleWindow (E:=E) p) : ChartedSpace U.normal U.base :=
  TopologicalSpace.Opens.instChartedSpace (H:=U.normal) U.base
local instance (U : ActualStockFreeCircleWindow (E:=E) p) : ChartedSpace U.normal U.slice :=
  actualNativeTwoOpenLevelsChart (E:=U.normal) U.outer U.slice
local instance (U : ActualStockFreeCircleWindow (E:=E) p) : ChartedSpace E U.target :=
  TopologicalSpace.Opens.instChartedSpace (H:=E) U.target

omit [IsManifold IM ∞ M] in
theorem principal_center_differential (hW : W.quotientChart ∈ atlas B Q)
    (hπ : ContMDiff IM IB ∞ (hw23ActualCircleOrbitClass (M:=M))) :
    ∃ (A : (SD × B) ≃L[ℝ] E) (C : B ≃L[ℝ] B),
      (∀ v : SD × B, mfderiv IM IB (hw23ActualCircleOrbitClass (M:=M)) p (A v) = C v.2) ∧
      A (mfderiv IR IC Circle.exp 0 (1:ℝ),0) = circleOrbitField IM M p := by
  let U := W.orbitOpen
  let L : Diffeomorph ((IC).prod IB) IM (Circle × U) W.target ∞ := W.principalProduct hW
  let F : Circle × U → M := (Subtype.val : W.target → M) ∘ L
  let q : U := W.smoothAnchor hW W.origin
  let z : Circle × U := (1,q)
  have hFcenter : F z = p := by
    have hInv : (W.smoothAnchor hW).symm q = W.origin :=
      (W.smoothAnchor hW).symm_apply_apply W.origin
    change (W.product (1,(W.smoothAnchor hW).symm q)).val = p
    rw [hInv]
    exact W.center
  have hLocal :
      IsLocalDiffeomorph ((IC).prod IB) IM ∞ F :=
    fun u => (L.isLocalDiffeomorph u).comp IM M
      (hw23OpenInclusionIsLocalDiffeomorph (F:=E) W.target (L u))
  let A : (SD × B) ≃L[ℝ] E := hLocal.mfderivToContinuousLinearEquiv (by simp) z
  let j : U → Q := Subtype.val
  let hj := hw23OpenInclusionIsLocalDiffeomorph (F:=B) U
  let C : B ≃L[ℝ] B := hj.mfderivToContinuousLinearEquiv (by simp) q
  have hF : ContMDiff ((IC).prod IB) IM ∞ F := contMDiff_subtype_val.comp L.contMDiff
  have hj' : ContMDiff IB IB ∞ j := contMDiff_subtype_val
  have e : hw23ActualCircleOrbitClass ∘ F = j ∘ (Prod.snd : Circle × U → U) := by
    funext w
    exact W.principalProduct_base hW w.1 w.2
  have hz : (Prod.snd : Circle × U → U) z = q := rfl
  have hm : MDifferentiableAt ((IC).prod IB) IB (Prod.snd : Circle × U → U) z :=
    mdifferentiableAt_snd
  refine ⟨A,C,?_,?_⟩
  · intro v
    have h1 := mfderiv_comp_apply_of_eq (I:=((IC).prod IB)) (I':=IM) (I'':=IB)
      (x:=z) (f:=F) (g:=hw23ActualCircleOrbitClass)
      (hπ.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp)) hFcenter v
    have h2 := mfderiv_comp_apply_of_eq (I:=((IC).prod IB)) (I':=IB) (I'':=IB)
      (x:=z) (f:=(Prod.snd : Circle × U → U)) (g:=j)
      (hj'.mdifferentiableAt (by simp)) hm hz v
    have hS : mfderiv ((IC).prod IB) IB (Prod.snd : Circle × U → U) z v = v.2 := by
      rw [mfderiv_snd]
      rfl
    change mfderiv IM IB hw23ActualCircleOrbitClass p
      (mfderiv ((IC).prod IB) IM F z v) = mfderiv IB IB j q v.2
    rw [← hS,← h2,← e,h1]
  · let T : ℝ → Circle × U := fun t => (Circle.exp t,q)
    have hT : ContMDiff IR ((IC).prod IB) ∞ T := contMDiff_circleExp.prodMk contMDiff_const
    have ht : T 0 = z := by simp [T,z]
    have hTa (t : ℝ) : F (T t) = Circle.exp t • p := by
      change (W.principalProduct hW (Circle.exp t,q)).val = Circle.exp t • p
      have h0 : (W.principalProduct hW (1,q)).val = p := hFcenter
      have hv : (W.principalProduct hW (Circle.exp t,q)).val =
          Circle.exp t • (W.principalProduct hW (1,q)).val := by
        simpa only [mul_one] using W.principalProduct_equivariant hW (Circle.exp t) 1 q
      exact hv.trans (congrArg (fun m : M => Circle.exp t • m) h0)
    have he : F ∘ T = fun t : ℝ => Circle.exp t • p := funext hTa
    have hd : mfderiv IR ((IC).prod IB) T 0 (1:ℝ) = (mfderiv IR IC Circle.exp 0 (1:ℝ),0) := by
      change mfderiv IR ((IC).prod IB) (fun t : ℝ => (Circle.exp t,(fun _ : ℝ => q) t)) 0
        (1:ℝ) = (mfderiv IR IC Circle.exp 0 (1:ℝ),0)
      have hdExp : MDifferentiableAt IR IC Circle.exp 0 :=
        (contMDiff_circleExp (m:=∞)).mdifferentiableAt (by simp)
      have hdQ : MDifferentiableAt IR IB (fun _ : ℝ => q) 0 := mdifferentiableAt_const
      rw [mfderiv_prodMk hdExp hdQ,mfderiv_const]
      change (mfderiv IR IC Circle.exp 0 (1:ℝ), (0 : ℝ →L[ℝ] B) 1) = _
      exact Prod.ext rfl (zero_apply 1)
    have hh := mfderiv_comp_apply_of_eq (I:=IR) (I':=((IC).prod IB)) (I'':=IM)
      (x:=(0:ℝ)) (f:=T) (g:=F)
      (hF.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp)) ht (1:ℝ)
    change mfderiv ((IC).prod IB) IM F z (mfderiv IR IC Circle.exp 0 (1:ℝ),0) =
      circleOrbitField IM M p
    rw [← hd,← hh,he]
    rfl
end ActualStockFreeCircleWindow
end Window

variable [T2Space M]

theorem hw23ActualFreeCircleProjectionDifferential
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (p : M) :
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    let d : E →L[ℝ] B := mfderiv IM IB (hw23ActualCircleOrbitClass (M:=M)) p
    Surjective d ∧ d.ker = ℝ ∙ circleOrbitField IM M p := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  let d : E →L[ℝ] B := mfderiv IM IB (hw23ActualCircleOrbitClass (M:=M)) p
  let X : E := circleOrbitField IM M p
  change Surjective d ∧ d.ker = ℝ ∙ X
  let W := hw23ChosenFreeCircleWindow act free p
  have hW : W.quotientChart ∈ atlas B Q := by
    change W.quotientChart ∈ range (fun U : Σ p : M, ActualStockFreeCircleWindow (E:=E) p => U.2.quotientChart)
    exact ⟨⟨p,W⟩,rfl⟩
  obtain ⟨A,C,hpr,hvert⟩ :=
    W.principal_center_differential hW (hw23ActualCircleOrbitProjectionSmooth act free)
  let w : SD := mfderiv IR IC Circle.exp 0 (1:ℝ)
  have hAX : A (w,0) = X := hvert
  have hw : w ≠ 0 := by
    intro hv
    have hX := hw23ActualRadianOrbitField_ne_zero_of_free act p (free p)
    apply hX
    change X = 0
    rw [← hAX,hv]
    exact A.map_zero
  have hdim : Module.finrank ℝ SD = 1 := by simp
  have hgen : ∀ v : SD, ∃ r : ℝ, r • w = v :=
    (finrank_eq_one_iff_of_nonzero' w hw).mp hdim
  constructor
  · intro b
    exact ⟨A (0,C.symm b),(hpr (0,C.symm b)).trans (C.apply_symm_apply b)⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨⟨a,b⟩,rfl⟩ := A.surjective v
      have hzero : C b = 0 := (hpr (a,b)).symm.trans hv
      have hb : b = 0 := C.injective (hzero.trans C.map_zero.symm)
      obtain ⟨s,hs⟩ := hgen a
      apply Submodule.mem_span_singleton.mpr
      refine ⟨s,?_⟩
      rw [hb,←hs,←hAX,←A.map_smul]
      apply congrArg A
      ext <;> simp
    · intro hv
      obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hv
      change d (s • X) = 0
      have h0 : d X = 0 := by
        rw [←hAX]
        exact (hpr (w,0)).trans C.map_zero
      rw [map_smul,h0,smul_zero]

#print axioms ActualStockFreeCircleWindow.principal_center_differential
#print axioms hw23ActualFreeCircleProjectionDifferential

end CannasHarness.HW23
