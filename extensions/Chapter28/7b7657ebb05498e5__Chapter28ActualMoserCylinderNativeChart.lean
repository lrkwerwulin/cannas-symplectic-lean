import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualMoserCylinderNativeChart
open CannasHarness.Smooth
open ContinuousAlternatingMap

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (ModelWithCorners.prod IR IE)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)

/-- The true spatial section at a fixed time, obtained by projection
of the actual globally smooth zero-clock native section. -/
theorem actualZeroClock_fixedTimeSpatialSection
    (X:ℝ→M→E)
    (hZ:ContMDiff IP (IP).tangent ∞
      (fun z:ℝ×M↦(⟨z,(0,X z.1 z.2)⟩:TangentBundle IP (ℝ×M))))
    (t:ℝ) :
    ContMDiff IE (IE).tangent ∞ (fun p:M↦(⟨p,X t p⟩:TangentBundle IE M)) := by
  have h : ContMDiff IP (IE).tangent ∞
      (fun z:ℝ×M↦(⟨z.2,X z.1 z.2⟩:TangentBundle IE M)) :=
    contMDiff_snd.comp ((contMDiff_equivTangentBundleProd (I:=IR) (I':=IE) (n:=∞)).comp hZ)
  exact h.comp (contMDiff_const.prodMk contMDiff_id)

/-- True coordinate expression of a native smooth tangent section,
obtained by the native tangent map of the actual chart, with no
global derivative of a partial chart asserted. -/
theorem actualNativeSectionCoordinate_contDiffAt
    (p:M) (S:M→E)
    (hS:ContMDiff IE (IE).tangent ∞ (fun q:M↦(⟨q,S q⟩:TangentBundle IE M)))
    (y:E) (hy:y∈(chartAt E p).target) :
    ContDiffAt ℝ ∞ (fun x:E↦
      (mfderiv IE IE (chartAt E p:M→E) ((chartAt E p).symm x):E→L[ℝ]E)
        (S ((chartAt E p).symm x))) y := by
  let c := chartAt E p
  let s : E→TangentBundle IE M := fun x↦⟨c.symm x,S (c.symm x)⟩
  have hs : ContMDiffAt IE (IE).tangent ∞ s y :=
    hS.contMDiffAt.comp y ((contMDiffOn_chart_symm (I:=IE) y hy).contMDiffAt (c.open_target.mem_nhds hy))
  let K := tangentMapWithin IE IE c c.source
  have hC : ContMDiffOn IE IE ∞ c c.source := contMDiffOn_chart
  have hK := hC.contMDiffOn_tangentMapWithin (m:=∞) (by simp) c.open_source.uniqueMDiffOn
  let V : Set (TangentBundle IE M) := (TotalSpace.proj:TangentBundle IE M→M) ⁻¹' c.source
  have hV : IsOpen V := c.open_source.preimage (FiberBundle.continuous_proj E (TangentSpace IE (M:=M)))
  have hVs : s y∈V := c.map_target hy
  have hKs : ContMDiffAt (IE).tangent (IE).tangent ∞ K (s y) :=
    (hK (s y) hVs).contMDiffAt (hV.mem_nhds hVs)
  let read : TangentBundle IE E→E := fun z↦z.2
  have hm : ContMDiff (IE).tangent IE ∞ read := by
    change ContMDiff (IE).tangent IE ∞
      ((fun z:ModelProd E E↦z.2) ∘ tangentBundleModelSpaceDiffeomorph IE (⊤:ℕ∞))
    apply ContMDiff.comp _ (tangentBundleModelSpaceDiffeomorph IE (⊤:ℕ∞)).contMDiff
    rw [←modelWithCornersSelf_prod]
    exact (ContinuousLinearMap.snd ℝ E E).contDiff.contMDiff
  have hh := (hm.contMDiffAt.comp y (hKs.comp y hs)).contDiffAt
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds hy] with x hx
  have hsrc := c.map_target hx
  have hhx : mfderivWithin IE IE c c.source (c.symm x)=mfderiv IE IE c (c.symm x) :=
    mfderivWithin_eq_mfderiv (c.open_source.uniqueMDiffWithinAt hsrc)
      ((hC _ hsrc).contMDiffAt (c.open_source.mem_nhds hsrc) |>.mdifferentiableAt (by simp))
  change (mfderiv IE IE c (c.symm x):E→L[ℝ]E) (S (c.symm x))=
    (mfderivWithin IE IE c c.source (c.symm x):E→L[ℝ]E) (S (c.symm x))
  rw [hhx]

/-- Native negative contraction expressed in the actual target
chart, with its forward and inverse derivatives proved to cancel. -/
theorem actualChartContraction
    (A:Form E M 2) (α:Form E M 1) (p q:M) (hq:q∈(chartAt E p).source)
    (v:E) (h:∀w:E,Form.eval₂ A q v w= -Form.eval₁ α q w) :
    let c := chartAt E p
    let j : E→L[ℝ]E := mfderiv IE IE (c:M→E) q
    (Form.inChart A p (c q)).curryLeft (j v)= -(Form.inChart α p (c q)) := by
  let c := chartAt E p
  let j : E→L[ℝ]E := mfderiv IE IE (c:M→E) q
  let j' : E→L[ℝ]E := mfderiv IE IE c.symm (c q)
  have hId : j'.comp j=ContinuousLinearMap.id ℝ E := (mdifferentiable_chart (I:=IE) p).symm_comp_deriv hq
  have hV : j' (j v)=v := congrArg (fun l:E→L[ℝ]E↦l v) hId
  apply ContinuousAlternatingMap.ext
  intro w
  change (A (c.symm (c q))) (j' ∘ Fin.cons (j v) w) = -(α (c.symm (c q))) (j' ∘ w)
  rw [c.left_inv hq]
  have hw : j' ∘ Fin.cons (j v) w=![v,j' (w 0)] := by
    funext i
    fin_cases i
    · exact hV
    · rfl
  have hw' : j' ∘ w=![j' (w 0)] := by
    funext i
    have he : i=0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [hw,hw']
  exact h (j' (w 0))

/-- The local primitive is smooth at each relevant chart point
directly from signed contraction with the actual smooth cutoff field,
without requiring a new primitive witness. -/
theorem actualNativeComparisonPrimitive_smoothAt
    (A:Form E M 2) (hA:A.IsSmooth) (α:Form E M 1)
    (S:M→E) (hS:ContMDiff IE (IE).tangent ∞ (fun q:M↦(⟨q,S q⟩:TangentBundle IE M)))
    (V:Set M) (hV:IsOpen V) (hI:∀q∈V,∀u:E,Form.eval₂ A q (S q) u= -Form.eval₁ α q u)
    (p:M) (y:E) (hy:y∈(chartAt E p).target) (hv:(chartAt E p).symm y∈V) :
    ContDiffAt ℝ ∞ (Form.inChart α p) y := by
  let c := chartAt E p
  let X : E→E := fun x↦(mfderiv IE IE (c:M→E) (c.symm x):E→L[ℝ]E) (S (c.symm x))
  have hX : ContDiffAt ℝ ∞ X y := actualNativeSectionCoordinate_contDiffAt p S hS y hy
  have hAA := (hA p y hy).contDiffAt (c.open_target.mem_nhds hy)
  letI : NormedAddCommGroup (E→L[ℝ]A₁) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E→L[ℝ]A₁) := ContinuousLinearMap.toNormedSpace
  let B : A₂→L[ℝ](E→L[ℝ]A₁) := curryLeftLI.toContinuousLinearMap
  have hBd : ContDiff ℝ ∞ B :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=A₂) (F:=E→L[ℝ]A₁) B
  have hB : ContDiffAt ℝ ∞ (fun x:E↦B (Form.inChart A p x)) y := hBd.contDiffAt.comp y hAA
  have hCon : ContDiffAt ℝ ∞ (fun x:E↦ -B (Form.inChart A p x) (X x)) y := (hB.clm_apply hX).neg
  refine hCon.congr_of_eventuallyEq ?_
  have hNear : ∀ᶠ x:E in 𝓝 y,x∈c.target ∧ c.symm x∈V :=
    (c.continuousOn_symm.isOpen_inter_preimage c.open_target hV).mem_nhds ⟨hy,hv⟩
  filter_upwards [hNear] with x hx
  have hh := actualChartContraction A α p (c.symm x) (c.map_target hx.1)
    (S (c.symm x)) (hI _ hx.2)
  dsimp at hh
  rw [c.right_inv hx.1] at hh
  change Form.inChart α p x= -((Form.inChart A p x).curryLeft (X x))
  have he : (Form.inChart A p x).curryLeft (X x)= -Form.inChart α p x := hh
  rw [he,neg_neg]

/-- At the actual chart center, the native exterior derivative
has the exact usual coefficient, even for a merely local form. -/
theorem actualChartExterior_center (k:ℕ) (A:Form E M k) (p:M) :
    extDeriv (Form.inChart A p) ((chartAt E p) p)=
      Form.inChart (Form.exteriorDerivative A) p ((chartAt E p) p) := by
  let c := chartAt E p
  have hp : p∈c.source := mem_chart_source E p
  have hy : c p∈c.target := c.map_source hp
  let j : E→L[ℝ]E := mfderiv IE IE (c:M→E) p
  let i : E→L[ℝ]E := mfderiv IE IE c.symm (c p)
  have hj : j.comp i=ContinuousLinearMap.id ℝ E := by
    have h := (mdifferentiable_chart (I:=IE) p).comp_symm_deriv hy
    rw [c.left_inv hp] at h
    exact h
  have hC : extDerivWithin (Form.inChart A p) c.target (c p)=extDeriv (Form.inChart A p) (c p) := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
  change extDeriv (Form.inChart A p) (c p)=(Form.exteriorDerivative A (c.symm (c p))).compContinuousLinearMap i
  rw [c.left_inv hp]
  change extDeriv (Form.inChart A p) (c p)=
    ((extDerivWithin (Form.inChart A p) c.target (c p)).compContinuousLinearMap j).compContinuousLinearMap i
  rw [hC]
  apply ContinuousAlternatingMap.ext
  intro v
  have he : (fun l:Fin (k+1)↦j (i (v l)))=v :=
    funext (fun l↦congrArg (fun L:E→L[ℝ]E↦L (v l)) hj)
  change extDeriv (Form.inChart A p) (c p) v=
    extDeriv (Form.inChart A p) (c p) (fun l:Fin (k+1)↦j (i (v l)))
  rw [he]

#print axioms actualZeroClock_fixedTimeSpatialSection
#print axioms actualNativeSectionCoordinate_contDiffAt
#print axioms actualChartContraction
#print axioms actualNativeComparisonPrimitive_smoothAt
#print axioms actualChartExterior_center
end CannasHarness.Chapter28ActualMoserCylinderNativeChart
