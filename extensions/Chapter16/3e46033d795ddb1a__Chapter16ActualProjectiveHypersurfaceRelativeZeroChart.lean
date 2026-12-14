import CannasHarness.Chapter16ActualProjectiveHypersurfaceOpenImmersion

/-! One actual open chart of the literal homogeneous zero subtype.
This supplies a genuine chart and its ambient jet on the target; it
does not choose an atlas, assert regularity elsewhere, or import FS. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
noncomputable section
open Set Function Filter TopologicalSpace Topology
open scoped Manifold ContDiff Topology
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots

local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instActualHypersurfaceRelativeZeroChartAtlas (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d
local instance instActualHypersurfaceRelativeZeroChartManifold (d : ℕ) :
    IsManifold 𝓘(ℂ,V d) ω (Q d) := actualOrdinaryProjective_isManifold d

variable {n k : ℕ}
local notation "H" => 𝓘(ℂ,V n)
local notation "I" => 𝓘(ℂ,V (n+1))

namespace NativeRegularProjectiveZeroWindow

variable {P : ActualHomogeneousPolynomial (n+2) k} {p : Q (n+1)}
  (A : NativeRegularProjectiveZeroWindow P p)
local notation "Z" => Subtype (fun z : Q (n+1) => z ∈ actualHomogeneousProjectiveZero P)

/-- In the actual zero subtype, no replacement topology or abstract copy. -/
def relativeZeroChartSource : Set Z :=
  {q | q.val ∈ A.chart.source ∧ A.chart q.val ∈ A.inverse_window}

theorem relativeZeroChartSource_open : IsOpen A.relativeZeroChartSource :=
  (A.chart.isOpen_inter_preimage A.inverse_open).preimage continuous_subtype_val

def localParamIntoZero (x : A.localParamOpens) : Z :=
  ⟨A.localParamOnOpens x,(A.localParam_exact x.property).2.2⟩

theorem localParamIntoZero_continuous : Continuous A.localParamIntoZero :=
  A.localParamOnOpens_analytic.continuous.subtype_mk _

theorem localParamIntoZero_mem_source (x : A.localParamOpens) :
    A.localParamIntoZero x ∈ A.relativeZeroChartSource := by
  refine ⟨(A.localParam_exact x.property).1,?_⟩
  change A.chart (A.localParamOnOpens x) ∈ A.inverse_window
  rw [A.localParamOnOpens_chart]
  exact x.property

theorem localParamIntoZero_range :
    Set.range A.localParamIntoZero = A.relativeZeroChartSource := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact A.localParamIntoZero_mem_source x
  · intro hz
    have hq : z.val ∈ Set.range A.localParamOnOpens := by
      rw [A.localParamOnOpens_range]
      exact ⟨hz.1,hz.2,z.property⟩
    obtain ⟨x,hx⟩ := hq
    exact ⟨x,Subtype.ext hx⟩

/-- A total inverse for the open partial homeomorphism. Only the prescribed
target is geometrically used; the actual center is a value off that set. -/
private def relativeZeroInverse (hp : p ∈ actualHomogeneousProjectiveZero P) (x : V n) : Z := by
  classical
  exact if hx : x ∈ A.slice then A.localParamIntoZero ⟨x,hx⟩ else ⟨p,hp⟩

private theorem relativeZeroInverse_on_param (hp : p ∈ actualHomogeneousProjectiveZero P)
    (x : A.localParamOpens) : A.relativeZeroInverse hp x.val = A.localParamIntoZero x := by
  classical
  have hx : x.val ∈ A.slice := x.property
  simp only [relativeZeroInverse,dif_pos hx]

private theorem relativeZeroInverse_continuousOn (hp : p ∈ actualHomogeneousProjectiveZero P) :
    ContinuousOn (A.relativeZeroInverse hp) A.slice := by
  apply continuousOn_iff_continuous_restrict.mpr
  have h : A.slice.restrict (A.relativeZeroInverse hp) = A.localParamIntoZero := by
    funext x
    exact A.relativeZeroInverse_on_param hp x
  rw [h]
  exact A.localParamIntoZero_continuous

/-- The stock genuine open partial homeomorphism from the literal projective
zero subtype to the original model, on precisely the previously proved slice. -/
def localZeroSubtypeChart (hp : p ∈ actualHomogeneousProjectiveZero P) :
    OpenPartialHomeomorph Z (V n) where
  toPartialEquiv :=
    { toFun := fun z => (A.chart z.val).1
      invFun := A.relativeZeroInverse hp
      source := A.relativeZeroChartSource
      target := A.slice
      map_source' := by
        intro z hz
        rw [← A.localParamIntoZero_range] at hz
        obtain ⟨x,hx⟩ := hz
        rw [← hx]
        change (A.chart (A.localParamOnOpens x)).1 ∈ A.slice
        rw [A.localParamOnOpens_chart]
        exact x.property
      map_target' := by
        intro x hx
        let y : A.localParamOpens := ⟨x,hx⟩
        change A.relativeZeroInverse hp y.val ∈ A.relativeZeroChartSource
        rw [A.relativeZeroInverse_on_param hp y]
        exact A.localParamIntoZero_mem_source y
      left_inv' := by
        intro z hz
        rw [← A.localParamIntoZero_range] at hz
        obtain ⟨x,hx⟩ := hz
        rw [← hx]
        change A.relativeZeroInverse hp (A.chart (A.localParamOnOpens x)).1 = A.localParamIntoZero x
        rw [A.localParamOnOpens_chart]
        exact A.relativeZeroInverse_on_param hp x
      right_inv' := by
        intro x hx
        let y : A.localParamOpens := ⟨x,hx⟩
        change (A.chart (A.relativeZeroInverse hp y.val).val).1 = y.val
        rw [A.relativeZeroInverse_on_param hp y]
        exact congrArg Prod.fst (A.localParamOnOpens_chart y) }
  open_source := A.relativeZeroChartSource_open
  open_target := A.slice_open
  continuousOn_toFun := continuous_fst.comp_continuousOn
    (A.chart.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hz => hz.1))
  continuousOn_invFun := A.relativeZeroInverse_continuousOn hp

theorem localZeroSubtypeChart_source (hp : p ∈ actualHomogeneousProjectiveZero P) :
    (A.localZeroSubtypeChart hp).source = A.relativeZeroChartSource := rfl

theorem localZeroSubtypeChart_target (hp : p ∈ actualHomogeneousProjectiveZero P) :
    (A.localZeroSubtypeChart hp).target = A.slice := rfl

theorem localZeroSubtypeChart_apply (hp : p ∈ actualHomogeneousProjectiveZero P) (z : Z) :
    A.localZeroSubtypeChart hp z = (A.chart z.val).1 := rfl

theorem localZeroSubtypeChart_center (hp : p ∈ actualHomogeneousProjectiveZero P) :
    (⟨p,hp⟩ : Z) ∈ (A.localZeroSubtypeChart hp).source :=
  ⟨A.center_source,A.center_target⟩

theorem localZeroSubtypeChart_inverse_original_param (hp : p ∈ actualHomogeneousProjectiveZero P)
    (x : A.localParamOpens) : (A.localZeroSubtypeChart hp).symm x.val = A.localParamIntoZero x :=
  A.relativeZeroInverse_on_param hp x

theorem localZeroSubtypeChart_ambient_inverse_analytic (hp : p ∈ actualHomogeneousProjectiveZero P) :
    ContMDiffOn H I ω ((Subtype.val : Z → Q (n+1)) ∘ (A.localZeroSubtypeChart hp).symm)
      (A.localZeroSubtypeChart hp).target := by
  apply A.localParam_analytic.congr
  intro x hx
  exact congrArg Subtype.val (A.localZeroSubtypeChart_inverse_original_param hp ⟨x,hx⟩)

theorem localZeroSubtypeChart_ambient_inverse_mfderiv (hp : p ∈ actualHomogeneousProjectiveZero P)
    (x : A.localParamOpens) :
    (mfderiv H I ((Subtype.val : Z → Q (n+1)) ∘ (A.localZeroSubtypeChart hp).symm) x.val :
      V n →L[ℂ] V (n+1)) = mfderiv H I A.localParamOnOpens x := by
  have h : (Subtype.val : Z → Q (n+1)) ∘ (A.localZeroSubtypeChart hp).symm =ᶠ[𝓝 x.val] A.localParam :=
    Filter.mem_of_superset (A.slice_open.mem_nhds x.property) (fun _ hz =>
      congrArg Subtype.val (A.localZeroSubtypeChart_inverse_original_param hp ⟨_,hz⟩))
  have hD : (mfderiv H I ((Subtype.val : Z → Q (n+1)) ∘ (A.localZeroSubtypeChart hp).symm) x.val :
      V n →L[ℂ] V (n+1)) = mfderiv H I A.localParam x.val := h.mfderiv_eq
  exact hD.trans (A.localParamOnOpens_mfderiv x).symm

#print axioms relativeZeroChartSource_open
#print axioms localParamIntoZero_range
#print axioms localZeroSubtypeChart
#print axioms localZeroSubtypeChart_source
#print axioms localZeroSubtypeChart_target
#print axioms localZeroSubtypeChart_apply
#print axioms localZeroSubtypeChart_center
#print axioms localZeroSubtypeChart_inverse_original_param
#print axioms localZeroSubtypeChart_ambient_inverse_analytic
#print axioms localZeroSubtypeChart_ambient_inverse_mfderiv

end NativeRegularProjectiveZeroWindow

/-- The actual chart centered at any original zero with a specified
nonzero affine complex partial, on the original zero subtype itself. -/
def actualRegularProjectiveZeroSubtypeChart
    (P : ActualHomogeneousPolynomial (n+2) k) (p : ↥(actualHomogeneousProjectiveZero P))
    (i : Fin (n+2)) (j : Fin (n+1)) (hp : p.val ∈ (C i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p.val)
      (Pi.single j (1 : ℂ)) ≠ 0) :
    OpenPartialHomeomorph ↥(actualHomogeneousProjectiveZero P) (V n) :=
  (actualNativeRegularProjectiveZeroWindow P p.val i j hp h).localZeroSubtypeChart p.property

theorem actualRegularProjectiveZeroSubtypeChart_mem_source
    (P : ActualHomogeneousPolynomial (n+2) k) (p : ↥(actualHomogeneousProjectiveZero P))
    (i : Fin (n+2)) (j : Fin (n+1)) (hp : p.val ∈ (C i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p.val)
      (Pi.single j (1 : ℂ)) ≠ 0) :
    p ∈ (actualRegularProjectiveZeroSubtypeChart P p i j hp h).source :=
  (actualNativeRegularProjectiveZeroWindow P p.val i j hp h).localZeroSubtypeChart_center p.property

#print axioms actualRegularProjectiveZeroSubtypeChart
#print axioms actualRegularProjectiveZeroSubtypeChart_mem_source
end CannasHarness.Ch16RegularProjectiveHypersurface
