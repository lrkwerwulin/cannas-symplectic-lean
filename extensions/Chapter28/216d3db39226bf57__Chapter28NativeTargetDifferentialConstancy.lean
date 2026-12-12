import CannasHarness.Chapter28NativeChartDifferentialConstancy
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28NativeTargetDifferentialConstancy
open CannasHarness.Chapter28NativeChartDifferentialConstancy

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) 1 N]
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴺ" => 𝓘(ℝ,F)

/-- A native map into a real boundaryless manifold with zero native
differential is locally constant. Use each actual target chart on
its genuine open preimage, not an assumed global vector codomain. -/
theorem actualNativeMapLocallyConstant_of_mfderiv_zero
    (f : M→N) (hf : ContMDiff Iᴹ Iᴺ 1 f)
    (hD : ∀ x : M,(mfderiv Iᴹ Iᴺ f x : E→L[ℝ]F)=0) : IsLocallyConstant f := by
  intro S
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  let c := chartAt F (f x)
  let U : Opens M := ⟨f ⁻¹' c.source,c.open_source.preimage hf.continuous⟩
  let q : U→M := Subtype.val
  let u : U := ⟨x,mem_chart_source F (f x)⟩
  let j : U→N := f ∘ q
  let g : U→F := c ∘ j
  have hq : ContMDiff Iᴹ Iᴹ 1 q := contMDiff_subtype_val
  have hj : ContMDiff Iᴹ Iᴺ 1 j := hf.comp hq
  have hc : ContMDiffOn Iᴺ Iᴺ 1 c c.source := contMDiffOn_chart
  have hg : ContMDiff Iᴹ Iᴺ 1 g := hc.comp_contMDiff hj (fun v↦v.property)
  have hdj (v : U) : (mfderiv Iᴹ Iᴺ j v : E→L[ℝ]F)=0 := by
    have hF := hf.mdifferentiableAt (x:=q v) (by simp)
    have hQ := hq.mdifferentiableAt (x:=v) (by simp)
    have he := mfderiv_comp v hF hQ
    change (mfderiv Iᴹ Iᴺ j v : E→L[ℝ]F)=
      (mfderiv Iᴹ Iᴺ f (q v) : E→L[ℝ]F).comp (mfderiv Iᴹ Iᴹ q v : E→L[ℝ]E) at he
    exact he.trans ((congrArg (fun B : E→L[ℝ]F↦B.comp (mfderiv Iᴹ Iᴹ q v))
      (hD (q v))).trans (ContinuousLinearMap.zero_comp _))
  have hdg (v : U) : (mfderiv Iᴹ Iᴺ g v : E→L[ℝ]F)=0 := by
    have hC := (hc.contMDiffAt (c.open_source.mem_nhds (show j v∈c.source from v.property))).mdifferentiableAt
      (by simp : (1:ℕ∞ω)≠0)
    have hJ := hj.mdifferentiableAt (x:=v) (by simp)
    have he := mfderiv_comp v hC hJ
    change (mfderiv Iᴹ Iᴺ g v : E→L[ℝ]F)=
      (mfderiv Iᴺ Iᴺ c (j v) : F→L[ℝ]F).comp (mfderiv Iᴹ Iᴺ j v : E→L[ℝ]F) at he
    exact he.trans ((congrArg (fun B : E→L[ℝ]F↦(mfderiv Iᴺ Iᴺ c (j v) : F→L[ℝ]F).comp B)
      (hdj v)).trans (ContinuousLinearMap.comp_zero _))
  let V := g ⁻¹' {g u}
  have hV : IsOpen V := (actualNativeLocallyConstant_of_mfderiv_zero g hg hdg) {g u}
  refine ⟨q '' V,?_,U.isOpen.isOpenMap_subtype_val _ hV,⟨u, rfl, rfl⟩⟩
  rintro y ⟨v,hv,rfl⟩
  have hv' : c (j v)=c (j u) := hv
  have hEq : j v=j u := c.injOn v.property u.property hv'
  exact (congrArg (fun w : N↦w∈S) hEq).mpr hx

end CannasHarness.Chapter28NativeTargetDifferentialConstancy
