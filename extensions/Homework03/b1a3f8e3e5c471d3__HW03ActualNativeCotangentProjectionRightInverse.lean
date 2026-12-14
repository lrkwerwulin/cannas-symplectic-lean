import CannasHarness.HW03ActualNativeCotangentAlphaChartNaturality

/-! Canonical cotangent projection as used in the literal last step
of Cannas Homework 3(3): a real local section through any actual
covector, and its true differential gives an actual right inverse
to the original projection's manifold derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.HW03ActualCotangentEuler

open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "IP" => 𝓘(ℝ,Phase E)
local notation "P" => Phase E

/-- In the original cotangent chart, keep the true covector's fiber
coordinate fixed and vary the base. The actual section assertions
are all restricted to the genuine chart source. -/
def nativeEulerProjectionLocalSection (a : M) (z : CR) (x : M) : CR :=
  (cotExtChart a).symm (chartAt E a x,(cotExtChart a z).2)

theorem nativeEulerProjectionLocalSection_target (a : M) (z : CR) (x : M)
    (hx : x ∈ (chartAt E a).source) :
    (chartAt E a x,(cotExtChart a z).2) ∈ (cotExtChart (E := E) a).target := by
  rw [cotExt_toPartialEquiv]
  change (chartAt E a x,(cotExtChart a z).2) ∈ (cotChart a).target
  rw [cotChart_target]
  exact ⟨(chartAt E a).map_source hx, mem_univ _⟩

theorem nativeEulerProjectionLocalSection_projection (a : M) (z : CR) (x : M)
    (hx : x ∈ (chartAt E a).source) :
    (nativeEulerProjectionLocalSection a z x).proj = x := by
  let K := cotExtChart (E := E) a
  let e := chartAt E a
  let y := (e x,(K z).2)
  let w := nativeEulerProjectionLocalSection a z x
  have hy : y ∈ K.target := nativeEulerProjectionLocalSection_target a z x hx
  have hKw : K w = y := K.right_inv hy
  have hws : w ∈ K.source := K.map_target hy
  have hwp : w.proj ∈ e.source := (eulerNativeCotangentChart_source_iff a w).mp hws
  have h₀ : (K w).1 = e w.proj :=
    congrArg Prod.fst ((cotExt_apply a w).trans (cotChart_explicit a w hwp))
  have h₁ : (K w).1 = e x := congrArg Prod.fst hKw
  exact e.injOn hwp hx (h₀.symm.trans h₁)

theorem nativeEulerProjectionLocalSection_through (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) :
    nativeEulerProjectionLocalSection a z z.proj = z := by
  let K := cotExtChart (E := E) a
  let e := chartAt E a
  have hs : z ∈ K.source := nativeEulerStretch_chart_source a hz
  have h₁ : (K z).1 = e z.proj :=
    congrArg Prod.fst ((cotExt_apply a z).trans (cotChart_explicit a z hz))
  have he : (e z.proj,(K z).2) = K z := Prod.ext h₁.symm rfl
  exact (congrArg K.symm he).trans (K.left_inv hs)

theorem nativeEulerProjectionLocalSection_smooth_at (a : M) (z : CR) (x : M)
    (hx : x ∈ (chartAt E a).source) :
    ContMDiffAt IE IC ∞ (nativeEulerProjectionLocalSection a z) x := by
  let e := chartAt E a
  let q := fun y : M => (e y,(cotExtChart a z).2)
  have he : ContMDiffAt IE IE ∞ e x :=
    (contMDiffOn_chart (I := IE) (n := ∞) (x := a)).contMDiffAt (e.open_source.mem_nhds hx)
  have hq : ContMDiffAt IE IP ∞ q x := he.prodMk_space contMDiffAt_const
  have hJ : ContMDiffAt IP IC ∞ (cotExtChart a).symm (q x) :=
    eulerNativeCotangentChart_inverse_contMDiffAt a (nativeEulerProjectionLocalSection_target a z x hx)
  exact hJ.comp x hq

/-- Actual native differentials of the above local section and the
original bundle projection compose to the true identity. -/
theorem nativeEulerProjectionLocalSection_derivative_right_inverse (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) :
    (mfderiv IC IE (fun u : CR => u.proj) z).comp
        (mfderiv IE IC (nativeEulerProjectionLocalSection a z) z.proj) =
      ContinuousLinearMap.id ℝ E := by
  let x : M := z.proj
  let p := fun u : CR => u.proj
  let s : M → CR := nativeEulerProjectionLocalSection a z
  have hsz : s x = z := nativeEulerProjectionLocalSection_through a z hz
  have hs : MDifferentiableAt IE IC s x :=
    (nativeEulerProjectionLocalSection_smooth_at a z x hz).mdifferentiableAt (by simp)
  have hp : ContMDiff IC IE ∞ p :=
    Bundle.contMDiff_proj (fun y : M => CotFiber (E := E) y)
  have hpp : MDifferentiableAt IC IE p (s x) := (hp (s x)).mdifferentiableAt (by simp)
  have he : p ∘ s =ᶠ[𝓝 x] id := by
    filter_upwards [(chartAt E a).open_source.mem_nhds hz] with y hy
    exact nativeEulerProjectionLocalSection_projection a z y hy
  have hE : (mfderiv IE IE (p ∘ s) x : E →L[ℝ] E) = mfderiv IE IE id x := he.mfderiv_eq
  have hI : (mfderiv IE IE id x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := mfderiv_id
  have hP : (mfderiv IC IE p (s x) : P →L[ℝ] E) = mfderiv IC IE p z :=
    mfderiv_congr_point hsz
  exact (congrArg (fun L : P →L[ℝ] E => L.comp (mfderiv IE IC s x)) hP).symm.trans
    ((mfderiv_comp x hpp hs).symm.trans (hE.trans hI))

theorem nativeEulerProjection_derivative_surjective (z : CR) :
    Function.Surjective (mfderiv IC IE (fun u : CR => u.proj) z) := by
  intro v
  let a := z.proj
  have hz : z.proj ∈ (chartAt E a).source := mem_chart_source E z.proj
  refine ⟨mfderiv IE IC (nativeEulerProjectionLocalSection a z) z.proj v,?_⟩
  exact congrArg (fun L : E →L[ℝ] E => L v)
    (nativeEulerProjectionLocalSection_derivative_right_inverse a z hz)

#print axioms nativeEulerProjectionLocalSection_projection
#print axioms nativeEulerProjectionLocalSection_through
#print axioms nativeEulerProjectionLocalSection_smooth_at
#print axioms nativeEulerProjectionLocalSection_derivative_right_inverse
#print axioms nativeEulerProjection_derivative_surjective
end CannasHarness.Smooth.HW03ActualCotangentEuler
