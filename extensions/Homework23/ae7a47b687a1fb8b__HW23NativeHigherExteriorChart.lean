import CannasHarness.HW23ExteriorAlternatingRealization
import CannasHarness.HW23NativeExteriorOneNatural

/-! Genuine all-degree local derivative on the original exterior sections.
Here chart differentiability is an explicit regularity condition, not a
supplied formula for the derivative or its transformation rule. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
noncomputable section
open ExteriorAlgebra Set Filter Topology
open scoped BigOperators Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)

def chartExterior (x : M) (s : Sections IM M) (q : E) : EA (Module.Dual ℝ E) :=
  let a := (extChartAt IM x).symm
  ExteriorAlgebra.map (mfderiv IM IM a q).toLinearMap.dualMap (s (a q))

def chartNativeAlternating (n : ℕ) (x : M) (s : Sections IM M) (q : E) : E [⋀^Fin n]→L[ℝ] ℝ :=
  exteriorTupleContinuous n (chartExterior M x s q)

def nativeExteriorDerivativeAtChart (n : ℕ) (x p : M) (s : Sections IM M) :
    EA (Module.Dual ℝ (TangentSpace IM p)) :=
  ExteriorAlgebra.map (chartOutLinear M x p).dualMap
    (realizeAlternatingExterior (n+1)
      (extDeriv (chartNativeAlternating M n x s) (extChartAt IM x p)))

def nativeExteriorDerivative (n : ℕ) (s : Sections IM M) : Sections IM M :=
  fun p => nativeExteriorDerivativeAtChart M n p p s

omit [IsManifold IM ∞ M] in
theorem nativeExteriorDerivativeAtChart_degree (n : ℕ) (x p : M) (s : Sections IM M) :
    nativeExteriorDerivativeAtChart M n x p s ∈ ⋀[ℝ]^(n+1) (Module.Dual ℝ (TangentSpace IM p)) :=
  exteriorMap_homogeneous _ (realizeAlternatingExterior_degree (n+1) _)

theorem chartNativeAlternating_pull_germ (n : ℕ) (s : Sections IM M)
    (f : M → M) (hf : ContMDiff IM IM 2 f) (x y p : M)
    (hx : p ∈ (extChartAt IM x).source) (hy : f p ∈ (extChartAt IM y).source) :
    chartNativeAlternating M n x (fun u => pullNativeExterior M f u (s (f u))) =ᶠ[𝓝 (extChartAt IM x p)] (fun q =>
        (chartNativeAlternating M n y s (actualMapInCharts M f x y q)).compContinuousLinearMap
          (fderiv ℝ (actualMapInCharts M f x y) q)) := by
  let a := extChartAt IM x
  let b := extChartAt IM y
  let g : E → E := actualMapInCharts M f x y
  have hn : a.target ∈ 𝓝 (a p) :=
    (standardExtChartTarget_open M x).mem_nhds (a.map_source hx)
  have hc : ContinuousAt (f ∘ a.symm) (a p) :=
    hf.continuous.continuousAt.comp (continuousAt_extChartAt_symm' (I := IM) hx)
  have hn' : b.source ∈ 𝓝 ((f ∘ a.symm) (a p)) := by
    change b.source ∈ 𝓝 (f (a.symm (a p)))
    rw [a.left_inv hx]
    exact extChartAt_source_mem_nhds' hy
  filter_upwards [hn,hc.preimage_mem_nhds hn'] with q hqx hqy
  have hi : b.symm (g q) = f (a.symm q) := b.left_inv hqy
  have hdG : MDifferentiableAt IM IM g q :=
    (mdifferentiableAt_iff_differentiableAt).2
      ((actualMapInCharts_contDiffAt M f hf x y hqx hqy).differentiableAt (by simp))
  have hdA : MDifferentiableAt IM IM a.symm q := by
    simpa [a,modelWithCornersSelf_coe,range_id,mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm (I := IM) hqx
  have hdB : MDifferentiableAt IM IM b.symm (g q) := by
    have htarget : g q ∈ b.target := b.map_source hqy
    simpa [b,modelWithCornersSelf_coe,range_id,mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm (I := IM) htarget
  have hdF : MDifferentiableAt IM IM f (a.symm q) := (hf (a.symm q)).mdifferentiableAt (by simp)
  have hEq : (b.symm ∘ g) =ᶠ[𝓝 q] (f ∘ a.symm) := by
    have hcont : ContinuousAt (f ∘ a.symm) q :=
      hf.continuous.continuousAt.comp (continuousAt_extChartAt_symm'' (I := IM) hqx)
    filter_upwards [hcont.preimage_mem_nhds (extChartAt_source_mem_nhds' hqy)] with r hr
    exact b.left_inv hr
  have hD := hEq.mfderiv_eq (I := IM) (I' := IM)
  rw [mfderiv_comp q hdB hdG,mfderiv_comp q hdF hdA,mfderiv_eq_fderiv] at hD
  let A : E →ₗ[ℝ] E := (show E →L[ℝ] E from mfderiv IM IM a.symm q).toLinearMap
  let B : E →ₗ[ℝ] E := (fderiv ℝ g q).toLinearMap
  let C : E →ₗ[ℝ] E := (show E →L[ℝ] E from mfderiv IM IM b.symm (g q)).toLinearMap
  let L : E →ₗ[ℝ] E := (show E →L[ℝ] E from mfderiv IM IM f (a.symm q)).toLinearMap
  let S : M → EA (Module.Dual ℝ E) := fun p => s p
  apply ContinuousAlternatingMap.ext
  intro v
  change evaluateExteriorTuple n v
      (ExteriorAlgebra.map A.dualMap (ExteriorAlgebra.map L.dualMap (S (f (a.symm q))))) =
    evaluateExteriorTuple n (B ∘ v) (ExteriorAlgebra.map C.dualMap (S (b.symm (g q))))
  simp only [evaluateExteriorTuple_natural,hi]
  have hV : L ∘ (A ∘ v) = C ∘ (B ∘ v) := by
    funext i
    exact congrArg (fun L' : E →L[ℝ] E => L' (v i)) hD.symm
  rw [hV]

theorem nativeExteriorDerivativeAtChart_natural (n : ℕ) (s : Sections IM M)
    (f : M → M) (hf : ContMDiff IM IM 2 f) (x y p : M)
    (hx : p ∈ (extChartAt IM x).source) (hy : f p ∈ (extChartAt IM y).source)
    (hs : DifferentiableAt ℝ (chartNativeAlternating M n y s) (extChartAt IM y (f p))) :
    nativeExteriorDerivativeAtChart M n x p (fun u => pullNativeExterior M f u (s (f u))) =
      pullNativeExterior M f p (nativeExteriorDerivativeAtChart M n y (f p) s) := by
  let a := extChartAt IM x
  let b := extChartAt IM y
  let g : E → E := actualMapInCharts M f x y
  have hEq : g (a p) = b (f p) := by
    change b (f (a.symm (a p))) = _
    rw [a.left_inv hx]
  have hD : ContDiffAt ℝ 2 g (a p) :=
    actualMapInCharts_contDiffAt M f hf x y (a.map_source hx) (by
      change f (a.symm (a p)) ∈ b.source
      rw [a.left_inv hx]; exact hy)
  have hS : DifferentiableAt ℝ (chartNativeAlternating M n y s) (g (a p)) := hEq.symm ▸ hs
  have he := (chartNativeAlternating_pull_germ M n s f hf x y p hx hy).extDeriv_eq
  have hPull : extDeriv (fun t => (chartNativeAlternating M n y s (g t)).compContinuousLinearMap
      (fderiv ℝ g t)) (a p) = (extDeriv (chartNativeAlternating M n y s) (g (a p))).compContinuousLinearMap
      (fderiv ℝ g (a p)) := extDeriv_pullback hS hD (by simp)
  unfold nativeExteriorDerivativeAtChart
  rw [he,hPull,hEq,realizeAlternatingExterior_natural]
  let A : TangentSpace IM p →ₗ[ℝ] E := chartOutLinear M x p
  let B : E →ₗ[ℝ] E := (fderiv ℝ g (a p)).toLinearMap
  let C : TangentSpace IM (f p) →ₗ[ℝ] E := chartOutLinear M y (f p)
  let L : TangentSpace IM p →ₗ[ℝ] TangentSpace IM (f p) := (mfderiv IM IM f p).toLinearMap
  let z := realizeAlternatingExterior (n+1) (extDeriv (chartNativeAlternating M n y s) (b (f p)))
  have h : B.comp A = C.comp L :=
    congrArg (fun G : E →L[ℝ] E => G.toLinearMap) (actualMapInCharts_chain M f hf x y p hx hy)
  change (ExteriorAlgebra.map A.dualMap |>.comp (ExteriorAlgebra.map B.dualMap)) z =
    (ExteriorAlgebra.map L.dualMap |>.comp (ExteriorAlgebra.map C.dualMap)) z
  simp only [ExteriorAlgebra.map_comp_map,LinearMap.dualMap_comp_dualMap,h]

theorem nativeExteriorDerivativeAtChart_independent (n : ℕ) (s : Sections IM M)
    (x y p : M) (hx : p ∈ (extChartAt IM x).source) (hy : p ∈ (extChartAt IM y).source)
    (hs : DifferentiableAt ℝ (chartNativeAlternating M n y s) (extChartAt IM y p)) :
    nativeExteriorDerivativeAtChart M n x p s = nativeExteriorDerivativeAtChart M n y p s := by
  have hi (q : M) (e : EA (Module.Dual ℝ (TangentSpace IM q))) :
      pullNativeExterior M id q e = e := by
    unfold pullNativeExterior
    rw [mfderiv_id]
    change ExteriorAlgebra.map (LinearMap.id : TangentSpace IM q →ₗ[ℝ] TangentSpace IM q).dualMap e = e
    rw [LinearMap.dualMap_id,ExteriorAlgebra.map_id]
    rfl
  have eq : (fun u => pullNativeExterior M id u (s (id u))) = s :=
    funext (fun q => hi q (s q))
  have he := nativeExteriorDerivativeAtChart_natural M n s id contMDiff_id x y p hx hy hs
  rw [eq,hi] at he
  exact he

theorem chartNativeAlternating_of_exteriorDerivativeAtChart (n : ℕ) (x : M)
    (s : Sections IM M) {q : E} (hq : q ∈ (extChartAt IM x).target)
    (t : Sections IM M)
    (ht : t ((extChartAt IM x).symm q) =
      nativeExteriorDerivativeAtChart M n x ((extChartAt IM x).symm q) s) :
    chartNativeAlternating M (n+1) x t q = extDeriv (chartNativeAlternating M n x s) q := by
  let a := extChartAt IM x
  let A : E →ₗ[ℝ] TangentSpace IM (a.symm q) := (mfderiv IM IM a.symm q).toLinearMap
  let B : TangentSpace IM (a.symm q) →ₗ[ℝ] E := chartOutLinear M x (a.symm q)
  have hCLM := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := IM) hq
  have hR : Set.range (IM : E → E) = Set.univ := by simp [modelWithCornersSelf_coe]
  rw [hR,mfderivWithin_univ] at hCLM
  have h : B.comp A = LinearMap.id := by
    ext v
    exact congrArg (fun F : E →L[ℝ] E => F v) hCLM
  let u := realizeAlternatingExterior (n+1) (extDeriv (chartNativeAlternating M n x s) q)
  have e : ExteriorAlgebra.map A.dualMap (ExteriorAlgebra.map B.dualMap u) = u := by
    change (ExteriorAlgebra.map A.dualMap |>.comp (ExteriorAlgebra.map B.dualMap)) u = u
    rw [ExteriorAlgebra.map_comp_map,LinearMap.dualMap_comp_dualMap,h,LinearMap.dualMap_id,
      ExteriorAlgebra.map_id]
    rfl
  change exteriorTupleContinuous (n+1) (ExteriorAlgebra.map A.dualMap (t (a.symm q))) = _
  rw [ht]
  unfold nativeExteriorDerivativeAtChart
  rw [a.right_inv hq]
  change exteriorTupleContinuous (n+1) (ExteriorAlgebra.map A.dualMap
    (ExteriorAlgebra.map B.dualMap u)) = _
  rw [e,exteriorTupleContinuous_realize]

#print axioms nativeExteriorDerivativeAtChart_degree
#print axioms chartNativeAlternating_pull_germ
#print axioms nativeExteriorDerivativeAtChart_natural
#print axioms nativeExteriorDerivativeAtChart_independent
#print axioms chartNativeAlternating_of_exteriorDerivativeAtChart

end CannasHarness.HW23
