import CannasHarness.Chapter28ActualOriginalMoserFieldOnWindow
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
noncomputable section
open Set Function Filter Bundle
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualOriginalMoserNativeSection
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeComparisonPencilCoefficients
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow
open CannasHarness.Chapter28ActualNativeMoserInverseField
open CannasHarness.Chapter28ActualNativeMoserFieldChart

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I𝓡" => 𝓘(ℝ,ℝ)
local notation "I𝕥" => (ModelWithCorners.prod I𝓡 I₀)

/-- The actual inverse chart transports the local time-dependent
coordinate field into the actual native tangent bundle. The
tangent map is proven equal to the pointwise field on its true
open germ. -/
theorem actualNativeSection_smoothAt_of_trueChart
    (X:ℝ→M→E) (p:M) (z:ℝ×M) (hz:z.2∈(chartAt E p).source) (g:ℝ×E→E)
    (hG:ContDiffAt ℝ ∞ g (z.1,(chartAt E p) z.2))
    (hEq:∀ᶠ w:ℝ×M in 𝓝 z,
      let D : E→L[ℝ]E := mfderiv I₀ I₀ (chartAt E p:M→E) w.2
      g (w.1,(chartAt E p) w.2)=D (X w.1 w.2)) :
    ContMDiffAt I𝕥 (I₀).tangent ∞ (fun w:ℝ×M↦(⟨w.2,X w.1 w.2⟩:TangentBundle I₀ M)) z := by
  let c := chartAt E p
  have hc : ContMDiffAt I₀ I₀ ∞ c z.2 :=
    (contMDiffOn_chart (I:=I₀) z.2 hz).contMDiffAt (c.open_source.mem_nhds hz)
  have hC : ContMDiffAt I𝕥 I₀ ∞ (fun q:ℝ×M↦c q.2) z := hc.comp z contMDiffAt_snd
  have hP : ContMDiffAt I𝕥 𝓘(ℝ,ℝ×E) ∞ (fun q:ℝ×M↦(q.1,c q.2)) z := contMDiffAt_fst.prodMk_space hC
  have hD : ContMDiffAt I𝕥 I₀ ∞ (fun q:ℝ×M↦g (q.1,c q.2)) z := hG.contMDiffAt.comp z hP
  let Q (w:ℝ×M) : TangentBundle I₀ E := ⟨c w.2,g (w.1,c w.2)⟩
  have hQ : ContMDiffAt I𝕥 (I₀).tangent ∞ Q z := by
    change ContMDiffAt I𝕥 (I₀).tangent ∞
      ((tangentBundleModelSpaceDiffeomorph I₀ (⊤:ℕ∞)).symm ∘ fun w:ℝ×M↦(c w.2,g (w.1,c w.2))) z
    apply (tangentBundleModelSpaceDiffeomorph I₀ (⊤:ℕ∞)).symm.contMDiffAt.comp z
    rw [←modelWithCornersSelf_prod]
    exact hC.prodMk_space hD
  have hInv : ContMDiffOn I₀ I₀ ∞ c.symm c.target := contMDiffOn_chart_symm
  let K := tangentMapWithin I₀ I₀ c.symm c.target
  have hKT := hInv.contMDiffOn_tangentMapWithin (m:=∞) (by simp) c.open_target.uniqueMDiffOn
  have hOpen : IsOpen ((TotalSpace.proj:TangentBundle I₀ E→E)⁻¹' c.target) :=
    c.open_target.preimage (FiberBundle.continuous_proj E (TangentSpace I₀ (M:=E)))
  have hProj : (Q z).proj∈c.target := c.map_source hz
  have hK : ContMDiffAt (I₀).tangent (I₀).tangent ∞ K (Q z) :=
    (hKT (Q z) hProj).contMDiffAt (hOpen.mem_nhds hProj)
  apply (hK.comp z hQ).congr_of_eventuallyEq
  filter_upwards [hEq,(c.open_source.preimage continuous_snd).mem_nhds hz] with w hw hsrc
  have hy : c w.2∈c.target := c.map_source hsrc
  have hd₁ : mfderivWithin I₀ I₀ c.symm c.target (c w.2)=mfderiv I₀ I₀ c.symm (c w.2) :=
    mfderivWithin_eq_mfderiv (c.open_target.uniqueMDiffWithinAt hy)
      (((hInv (c w.2) hy).contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  let A : E→L[ℝ]E := mfderiv I₀ I₀ c.symm (c w.2)
  let B : E→L[ℝ]E := mfderiv I₀ I₀ (c:M→E) w.2
  have hA : A.comp B=ContinuousLinearMap.id ℝ E :=
    (mdifferentiable_chart (I:=I₀) p).symm_comp_deriv hsrc
  have hR : A (g (w.1,c w.2))=X w.1 w.2 := by
    have ht : g (w.1,c w.2)=B (X w.1 w.2) := hw
    rw [ht]
    exact congrArg (fun V:E→L[ℝ]E↦V (X w.1 w.2)) hA
  change (⟨w.2,X w.1 w.2⟩:TangentBundle I₀ M)=
    ⟨c.symm (c w.2),(mfderivWithin I₀ I₀ c.symm c.target (c w.2)) (g (w.1,c w.2))⟩
  rw [hd₁,c.left_inv hsrc]
  exact congrArg (fun v:E↦(⟨w.2,v⟩:TangentBundle I₀ M)) hR.symm

variable [FiniteDimensional ℝ E]
variable {F N:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- The true original Moser field is jointly smooth into
the actual native tangent bundle on its genuine open spacetime
domain. No globally smooth extension, flow, or atlas is supplied. -/
theorem actualOriginalComparisonMoserNativeSection_smoothOn
    (C:PartialDiffeomorph I₀ 𝓘(ℝ,F) M N ∞) (A:Form E M 2) (B:Form F N 2)
    (hA:A.IsSmooth) (hB:B.IsSmooth) (α:Form E M 1) (O:Set M) (hO:IsOpen O)
    (hα:∀p:M,ContDiffOn ℝ ∞ (Form.inChart α p) ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' O)) :
    let P := actualNativeComparisonAffinePencil C A B
    let U := actualNativeComparisonPencilOpenLocus C A B ∩ Prod.snd ⁻¹' O
    ContMDiffOn I𝕥 (I₀).tangent ∞
      (fun z:ℝ×M↦(⟨z.2,actualNativeMoserInverseField (E:=E) P α z.1 z.2⟩:TangentBundle I₀ M)) U := by
  let P := actualNativeComparisonAffinePencil C A B
  let U := actualNativeComparisonPencilOpenLocus C A B ∩ Prod.snd ⁻¹' O
  have hU : IsOpen U := (actualNativeComparisonPencilOpenLocus_open C A B hA hB).inter (hO.preimage continuous_snd)
  let X : ℝ→M→E := actualNativeMoserInverseField P α
  change ContMDiffOn I𝕥 (I₀).tangent ∞ (fun w:ℝ×M↦(⟨w.2,X w.1 w.2⟩:TangentBundle I₀ M)) U
  intro z hz
  let p := z.2
  let c := chartAt E p
  let V := {w:ℝ×E|w.2∈c.target ∧ (w.1,c.symm w.2)∈actualNativeComparisonPencilOpenLocus C A B ∧ c.symm w.2∈O}
  let g := actualNativeMoserFieldChartValue P α p
  have hc : p∈c.source := mem_chart_source E p
  have hcs : c p∈c.target := c.map_source hc
  have hV0 : (z.1,c p)∈V := by
    refine ⟨hcs,?_⟩
    change (z.1,c.symm (c p))∈actualNativeComparisonPencilOpenLocus C A B ∧ c.symm (c p)∈O
    rw [c.left_inv hc]
    exact hz
  have hInv : ContMDiffOn I₀ I₀ ∞ c.symm c.target := contMDiffOn_chart_symm
  have hVc : ContinuousOn (fun w:ℝ×E↦(w.1,c.symm w.2)) ((univ:Set ℝ)×ˢc.target) :=
    continuous_fst.continuousOn.prodMk ((hInv.continuousOn).comp continuous_snd.continuousOn (fun _ hw↦hw.2))
  have hV : IsOpen V := by
    have h := hVc.isOpen_inter_preimage (isOpen_univ.prod c.open_target) hU
    have hEq : ((univ:Set ℝ)×ˢc.target) ∩ (fun w:ℝ×E↦(w.1,c.symm w.2)) ⁻¹' U=V := by
      ext w
      simp only [mem_inter_iff,mem_prod,mem_univ,true_and,mem_preimage,mem_setOf_eq,U,V]
    rwa [hEq] at h
  have hg : ContDiffAt ℝ ∞ g (z.1,c p) :=
    ((actualOriginalComparisonMoserChart_contDiffOn C A B hA hB α O hα p) _ hV0).contDiffAt (hV.mem_nhds hV0)
  refine (actualNativeSection_smoothAt_of_trueChart X p z hc g hg ?_).contMDiffWithinAt
  filter_upwards [(c.open_source.preimage continuous_snd).mem_nhds hc] with w hw
  have h := c.left_inv hw
  let d : M→E→L[ℝ]E := fun x↦mfderiv I₀ I₀ (c:M→E) x
  change d (c.symm (c w.2)) (X w.1 (c.symm (c w.2)))=d w.2 (X w.1 w.2)
  rw [h]

end CannasHarness.Chapter28ActualOriginalMoserNativeSection
