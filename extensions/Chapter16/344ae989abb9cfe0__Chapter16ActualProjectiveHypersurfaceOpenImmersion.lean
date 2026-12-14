import CannasHarness.Chapter16ActualOpenSelfModelDerivative
import CannasHarness.Chapter16ActualProjectiveHypersurfaceCommonNativeKernel

/-! The same actual local complex projective zero-graph, now as a genuine
analytic immersion from its stock open parameter subtype. Its range is only
the true zero slice in the prescribed local chart and inverse window. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
noncomputable section
open Set Function ChartedSpace TopologicalSpace Topology
open scoped Manifold Topology ContDiff
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots
  Ch16ActualOpenSelfModelDerivative
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instHypersurfaceOpenParameterAtlas (d : ℕ) : ChartedSpace (V d) (Q d) :=
  actualOrdinaryProjectiveChartedSpace d
local instance instHypersurfaceOpenParameterManifold (d : ℕ) : IsManifold 𝓘(ℂ,V d) ω (Q d) :=
  actualOrdinaryProjective_isManifold d

variable {n k : ℕ}
local notation "I" => 𝓘(ℂ,V (n+1))
local notation "H" => 𝓘(ℂ,V n)

namespace NativeRegularProjectiveZeroWindow

variable {P : ActualHomogeneousPolynomial (n+2) k} {p : Q (n+1)}
  (A : NativeRegularProjectiveZeroWindow P p)

def localParamOpens : Opens (V n) := ⟨A.slice,A.slice_open⟩

theorem localParamOpens_isManifold : IsManifold H ω A.localParamOpens := inferInstance

def localParamOnOpens : A.localParamOpens → Q (n+1) := fun x => A.localParam x.val

theorem localParamOnOpens_analytic : ContMDiff H I ω A.localParamOnOpens := by
  intro x
  apply contMDiffAt_subtype_iff.mpr
  exact (A.localParam_analytic x.val x.property).contMDiffAt (A.slice_open.mem_nhds x.property)

theorem localParamOnOpens_mfderiv (x : A.localParamOpens) :
    (mfderiv H I A.localParamOnOpens x : V n →L[ℂ] V (n+1)) =
      mfderiv H I A.localParam x.val :=
  selfModel_opens_mfderiv_restrict A.localParamOpens x
    (A.localParam_hasMFDerivAt x.property).mdifferentiableAt

theorem localParamOnOpens_mfderiv_injective (x : A.localParamOpens) :
    Injective (mfderiv H I A.localParamOnOpens x) := by
  rw [A.localParamOnOpens_mfderiv x]
  exact A.localParam_mfderiv_injective x.property

theorem localParamOnOpens_chart (x : A.localParamOpens) :
    A.chart (A.localParamOnOpens x) = (x.val,0) :=
  (A.localParam_exact x.property).2.1

theorem localParamOnOpens_range :
    Set.range A.localParamOnOpens =
      {q | q ∈ A.chart.source ∧ A.chart q ∈ A.inverse_window ∧
        q ∈ actualHomogeneousProjectiveZero P} := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    have h := A.localParam_exact x.property
    have hx : (x.val,0) ∈ A.inverse_window := x.property
    exact ⟨h.1,(A.localParamOnOpens_chart x).symm ▸ hx,h.2.2⟩
  · rintro ⟨hs,ht,hzero⟩
    obtain ⟨x,hx,h⟩ := (A.actual_local_zero_param_iff hs ht).mp hzero
    exact ⟨⟨x,hx⟩,h⟩

theorem localParamOnOpens_injective : Injective A.localParamOnOpens := by
  intro x y h
  apply Subtype.ext
  have hxy := (A.localParamOnOpens_chart x).symm.trans
    ((congrArg A.chart h).trans (A.localParamOnOpens_chart y))
  exact congrArg Prod.fst hxy

private def localParamRangeRecover (q : Set.range A.localParamOnOpens) : A.localParamOpens :=
  ⟨(A.chart q.val).1,by
    obtain ⟨x,hx⟩ := q.property
    change ((A.chart q.val).1,0) ∈ A.inverse_window
    rw [← hx,A.localParamOnOpens_chart]
    exact x.property⟩

/-- The inverse of the exact local graph is the first coordinate of the
same verified ambient chart. This carries only the local relative topology. -/
def localParamOnOpens_homeomorphRange : A.localParamOpens ≃ₜ Set.range A.localParamOnOpens where
  toFun x := ⟨A.localParamOnOpens x,mem_range_self x⟩
  invFun := A.localParamRangeRecover
  left_inv x := Subtype.ext (congrArg Prod.fst (A.localParamOnOpens_chart x))
  right_inv q := by
    apply Subtype.ext
    change A.localParamOnOpens (A.localParamRangeRecover q) = q.val
    obtain ⟨x,hx⟩ := q.property
    rw [← hx]
    apply congrArg A.localParamOnOpens
    apply Subtype.ext
    change (A.chart q.val).1 = x.val
    rw [← hx,A.localParamOnOpens_chart]
  continuous_toFun := A.localParamOnOpens_analytic.continuous.subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun q : Set.range A.localParamOnOpens => A.chart q.val) := by
      refine A.chart.continuousOn.comp_continuous continuous_subtype_val ?_
      intro q
      obtain ⟨x,hx⟩ := q.property
      rw [← hx]
      exact (A.localParam_exact x.property).1
    exact (continuous_fst.comp hc).subtype_mk _

theorem localParamOnOpens_isEmbedding : IsEmbedding A.localParamOnOpens :=
  Topology.IsEmbedding.subtypeVal.comp A.localParamOnOpens_homeomorphRange.isEmbedding

end NativeRegularProjectiveZeroWindow

theorem actualNativeRegularProjectiveZeroWindow_opens_mfderiv_common_native_kernel
    (P : ActualHomogeneousPolynomial (n+2) k) (p : Q (n+1))
    (i : Fin (n+2)) (j : Fin (n+1)) (hp : p ∈ (C i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) (Pi.single j (1 : ℂ)) ≠ 0)
    (x : (actualNativeRegularProjectiveZeroWindow P p i j hp h).localParamOpens)
    (l : Fin (n+2))
    (hl : (actualNativeRegularProjectiveZeroWindow P p i j hp h).localParamOnOpens x ∈ (C l).source) :
    let A := actualNativeRegularProjectiveZeroWindow P p i j hp h
    LinearMap.range (mfderiv H I A.localParamOnOpens x).toLinearMap =
      LinearMap.ker (mfderiv I 𝓘(ℂ,ℂ)
        (actualHomogeneousDehomogenize P l ∘ (C l : Q (n+1) → V (n+1)))
        (A.localParamOnOpens x)).toLinearMap := by
  let A := actualNativeRegularProjectiveZeroWindow P p i j hp h
  dsimp only
  rw [A.localParamOnOpens_mfderiv x]
  exact actualNativeRegularProjectiveZeroWindow_param_mfderiv_common_native_kernel
    P p i j hp h x.val x.property l hl

#print axioms NativeRegularProjectiveZeroWindow.localParamOpens_isManifold
#print axioms NativeRegularProjectiveZeroWindow.localParamOnOpens_analytic
#print axioms NativeRegularProjectiveZeroWindow.localParamOnOpens_mfderiv
#print axioms NativeRegularProjectiveZeroWindow.localParamOnOpens_mfderiv_injective
#print axioms NativeRegularProjectiveZeroWindow.localParamOnOpens_range
#print axioms NativeRegularProjectiveZeroWindow.localParamOnOpens_homeomorphRange
#print axioms NativeRegularProjectiveZeroWindow.localParamOnOpens_isEmbedding
#print axioms actualNativeRegularProjectiveZeroWindow_opens_mfderiv_common_native_kernel
end CannasHarness.Ch16RegularProjectiveHypersurface
