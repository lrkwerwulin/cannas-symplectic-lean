import CannasHarness.Chapter16ActualRegularProjectiveHypersurfaceAtlas

/-! The actual complex native derivative of the literal inclusion of the
everywhere affine regular single-equation zero subtype. The chosen chart
of the constructed atlas supplies exactly the original Opens graph jet.
No new complex structure or form on the subtype is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Filter TopologicalSpace Topology ChartedSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots

local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instActualRegularProjectiveInclusionJetAtlas (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d
local instance instActualRegularProjectiveInclusionJetAmbientManifold (d : ℕ) :
    IsManifold 𝓘(ℂ,V d) ω (Q d) := actualOrdinaryProjective_isManifold d

variable {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k)
local notation "Z" => Subtype (fun q : Q (n+1) => q ∈ actualHomogeneousProjectiveZero P)
local notation "HC" => 𝓘(ℂ,V n)
local notation "IC" => 𝓘(ℂ,V (n+1))

variable (h : ActualProjectiveZeroEverywhereAffineRegular P)

/-- The preferred chart's image of the actual point, in its original Opens
slice rather than a re-centered or independently chosen parameter. -/
def actualRegularProjectiveZeroPreferredParam (x : Z) :
    (actualRegularProjectiveZeroWindowAt P h x).localParamOpens :=
  ⟨actualRegularProjectiveZeroChartAt P h x x,
    (actualRegularProjectiveZeroChartAt P h x).map_source
      (actualRegularProjectiveZeroChartAt_mem_source P h x)⟩

theorem actualRegularProjectiveZeroPreferredParam_hits (x : Z) :
    (actualRegularProjectiveZeroWindowAt P h x).localParamOnOpens
      (actualRegularProjectiveZeroPreferredParam P h x) = x.val := by
  let A := actualRegularProjectiveZeroWindowAt P h x
  let e := actualRegularProjectiveZeroChartAt P h x
  let y := actualRegularProjectiveZeroPreferredParam P h x
  have hL : e.symm (e x) = x := e.left_inv (actualRegularProjectiveZeroChartAt_mem_source P h x)
  have hR : e.symm (e x) = A.localParamIntoZero y :=
    A.localZeroSubtypeChart_inverse_original_param x.property y
  exact congrArg Subtype.val (hR.symm.trans hL)

/-- In the actual chosen chart at its own point, the same inclusion has
the exact already-verified native graph derivative. The preferred inverse
chart derivative really is the identity (stock tangent theorem). -/
theorem actualRegularProjectiveZero_inclusion_mfderiv_preferred (x : Z) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    let A := actualRegularProjectiveZeroWindowAt P h x
    (mfderiv HC IC (Subtype.val : Z → Q (n+1)) x : V n →L[ℂ] V (n+1)) =
      mfderiv HC IC A.localParamOnOpens (actualRegularProjectiveZeroPreferredParam P h x) := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  letI : IsManifold HC ω Z := actualRegularProjectiveZero_isManifold P h
  let A := actualRegularProjectiveZeroWindowAt P h x
  let e := chartAt (V n) x
  let y := actualRegularProjectiveZeroPreferredParam P h x
  have hL : e.symm (e x) = x := e.left_inv (mem_chart_source (V n) x)
  have hId : (mfderiv HC HC e.symm (e x) : V n →L[ℂ] V n) = ContinuousLinearMap.id ℂ (V n) := by
    let ee := extChartAt HC x
    have hf : (⇑ee : Z → V n) = e := rfl
    have hs : (⇑ee.symm : V n → Z) = e.symm := by rw [extChartAt_coe_symm]; rfl
    have hr : Set.range (HC : V n → V n) = (Set.univ : Set (V n)) := by simp
    have hid := mfderivWithin_range_extChartAt_symm (I := HC) (x := x)
    change (mfderivWithin HC HC ee.symm (Set.range (HC : V n → V n)) (ee x) :
      V n →L[ℂ] V n) = ContinuousLinearMap.id ℂ (V n) at hid
    rwa [hr,mfderivWithin_univ,hf,hs] at hid
  have hE : MDifferentiableAt HC HC e.symm (e x) :=
    (mdifferentiable_chart (I := HC) x).mdifferentiableAt_symm (mem_chart_target (V n) x)
  have hInc : MDifferentiableAt HC IC (Subtype.val : Z → Q (n+1)) (e.symm (e x)) := by
    rw [hL]
    exact ((actualRegularProjectiveZero_inclusion_analytic P h) x).mdifferentiableAt (by simp)
  have hChain :
      (mfderiv HC IC ((Subtype.val : Z → Q (n+1)) ∘ e.symm) (e x) : V n →L[ℂ] V (n+1)) =
        mfderiv HC IC (Subtype.val : Z → Q (n+1)) x := by
    rw [mfderiv_comp _ hInc hE,hL,hId]
    let D : V n →L[ℂ] V (n+1) := mfderiv HC IC (Subtype.val : Z → Q (n+1)) x
    change D.comp (ContinuousLinearMap.id ℂ (V n)) = D
    exact ContinuousLinearMap.comp_id D
  have hChart :
      (mfderiv HC IC ((Subtype.val : Z → Q (n+1)) ∘ e.symm) (e x) : V n →L[ℂ] V (n+1)) =
        mfderiv HC IC A.localParamOnOpens y :=
    A.localZeroSubtypeChart_ambient_inverse_mfderiv x.property y
  exact hChain.symm.trans hChart

theorem actualRegularProjectiveZero_inclusion_mfderiv_injective (x : Z) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    Injective (mfderiv HC IC (Subtype.val : Z → Q (n+1)) x) := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  rw [actualRegularProjectiveZero_inclusion_mfderiv_preferred P h x]
  exact (actualRegularProjectiveZeroWindowAt P h x).localParamOnOpens_mfderiv_injective
    (actualRegularProjectiveZeroPreferredParam P h x)

/-- Common native equation kernel in any genuine containing pivot, not
only the pivot whose affine partial was used to construct the atlas. -/
theorem actualRegularProjectiveZero_inclusion_mfderiv_common_kernel
    (x : Z) (l : Fin (n+2)) (hl : x.val ∈ (C l).source) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    LinearMap.range (mfderiv HC IC (Subtype.val : Z → Q (n+1)) x).toLinearMap =
      LinearMap.ker (mfderiv IC 𝓘(ℂ,ℂ)
        (actualHomogeneousDehomogenize P l ∘ (C l : Q (n+1) → V (n+1))) x.val).toLinearMap := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  let i := Classical.choose (h x)
  let j := Classical.choose (Classical.choose_spec (h x))
  have hij := Classical.choose_spec (Classical.choose_spec (h x))
  let A := actualNativeRegularProjectiveZeroWindow P x.val i j hij.1 hij.2
  let y : A.localParamOpens := actualRegularProjectiveZeroPreferredParam P h x
  have hp : A.localParamOnOpens y = x.val := actualRegularProjectiveZeroPreferredParam_hits P h x
  have hL : A.localParamOnOpens y ∈ (C l).source := by rwa [hp]
  have hKer := actualNativeRegularProjectiveZeroWindow_opens_mfderiv_common_native_kernel
    P x.val i j hij.1 hij.2 y l hL
  rw [actualRegularProjectiveZero_inclusion_mfderiv_preferred P h x]
  let K : Q (n+1) → Submodule ℂ (V (n+1)) := fun z =>
    let D : V (n+1) →L[ℂ] ℂ := mfderiv IC 𝓘(ℂ,ℂ)
      (actualHomogeneousDehomogenize P l ∘ (C l : Q (n+1) → V (n+1))) z
    LinearMap.ker D.toLinearMap
  have h' : LinearMap.range (mfderiv HC IC A.localParamOnOpens y).toLinearMap =
      K (A.localParamOnOpens y) := hKer
  exact h'.trans (congrArg K hp)

#print axioms actualRegularProjectiveZeroPreferredParam
#print axioms actualRegularProjectiveZeroPreferredParam_hits
#print axioms actualRegularProjectiveZero_inclusion_mfderiv_preferred
#print axioms actualRegularProjectiveZero_inclusion_mfderiv_injective
#print axioms actualRegularProjectiveZero_inclusion_mfderiv_common_kernel
end CannasHarness.Ch16RegularProjectiveHypersurface
