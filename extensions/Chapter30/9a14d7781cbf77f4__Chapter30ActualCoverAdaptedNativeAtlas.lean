import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Use the original local diffeomorphism and the original target
atlas to put genuine common coordinates on the SAME source and
target points. The new charts are compatible with the given
native source model. Neither a global inverse nor symplectic
coordinates on the target are assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCoverLiouville

variable {B H E P N : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace H P]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "IE" => 𝓘(ℝ,E)

/-- The actual stock coordinate chart in the original target. -/
def actualCoverTargetChart (x : N) : PartialDiffeomorph IE IE N E ∞ :=
  { toPartialEquiv := (chartAt E x).toPartialEquiv
    open_source := (chartAt E x).open_source
    open_target := (chartAt E x).open_target
    contMDiffOn_toFun := contMDiffOn_chart (I:=IE)
    contMDiffOn_invFun := contMDiffOn_chart_symm (I:=IE) }

variable (I : ModelWithCorners ℝ B H) (q : P→N) (hq : IsLocalDiffeomorph I 𝓘(ℝ,E) ∞ q)

def actualCoverChosenNativeGerm (p : P) : PartialDiffeomorph I IE P N ∞ :=
  Classical.choose (hq p)

omit [IsManifold IE ∞ N] in
theorem actual_cover_chosen_native_germ_spec (p : P) :
    p∈(actualCoverChosenNativeGerm I q hq p).source ∧
      EqOn q (actualCoverChosenNativeGerm I q hq p) (actualCoverChosenNativeGerm I q hq p).source :=
  Classical.choose_spec (hq p)

/-- Chart of the original cover source, obtained from the true
native branch and the stock target chart. -/
def actualCoverAdaptedNativeChart (p : P) : PartialDiffeomorph I IE P E ∞ :=
  (actualCoverChosenNativeGerm I q hq p).trans (actualCoverTargetChart (q p))

theorem actual_cover_adapted_chart_mem_source (p : P) :
    p∈(actualCoverAdaptedNativeChart I q hq p).source := by
  let A := actualCoverChosenNativeGerm I q hq p
  obtain ⟨hA,hEq⟩ := actual_cover_chosen_native_germ_spec I q hq p
  have hC : A p∈(chartAt E (q p)).source := by
    have h : q p=A p := hEq hA
    exact h ▸ mem_chart_source E (q p)
  exact ⟨hA,hC⟩

/-- Literal original projection of the inverse adapted chart. This
is a germ of the original target chart inverse on the whole
actual open target of the adapted chart. -/
theorem actual_cover_adapted_inverse_projection_eq (p : P) :
    EqOn (q ∘ (actualCoverAdaptedNativeChart I q hq p).symm)
      (chartAt E (q p)).symm (actualCoverAdaptedNativeChart I q hq p).target := by
  intro t ht
  let A := actualCoverChosenNativeGerm I q hq p
  let b := chartAt E (q p)
  have hAt : b.symm t∈A.target := ht.2
  have hAx : A.symm (b.symm t)∈A.source := A.map_target hAt
  have hEq : EqOn q A A.source := (actual_cover_chosen_native_germ_spec I q hq p).2
  change q (A.symm (b.symm t))=b.symm t
  exact (hEq hAx).trans (A.right_inv hAt)

/-- The underlying topological space is unchanged. Its new atlas
is exactly the original-target coordinates on local q branches. -/
@[reducible]
def actualCoverAdaptedChartedSpace : ChartedSpace E P where
  atlas := range (fun p=> (actualCoverAdaptedNativeChart I q hq p).toOpenPartialHomeomorph)
  chartAt p := (actualCoverAdaptedNativeChart I q hq p).toOpenPartialHomeomorph
  mem_chart_source p := actual_cover_adapted_chart_mem_source I q hq p
  chart_mem_atlas p := mem_range_self p

/-- The new transitions are smooth because they are compositions
of native partial diffeomorphisms, not by postulational transport. -/
theorem actual_cover_adapted_isManifold :
    letI := actualCoverAdaptedChartedSpace I q hq
    IsManifold IE ∞ P := by
  letI := actualCoverAdaptedChartedSpace I q hq
  refine isManifold_of_contDiffOn IE ∞ P (fun e f he hf=>?_ )
  obtain ⟨x,rfl⟩ := he
  obtain ⟨y,rfl⟩ := hf
  let C := (actualCoverAdaptedNativeChart I q hq x).symm.trans (actualCoverAdaptedNativeChart I q hq y)
  have hc : ContDiffOn ℝ ∞ C C.source := C.contMDiffOn.contDiffOn
  change ContDiffOn ℝ ∞ C (C.source ∩ range (id : E→E))
  rw [range_id,inter_univ]
  exact hc

/-- The same native chart can be read as a partial diffeomorphism
in adapted coordinates. -/
def actualCoverAdaptedChartInCommonCoordinates (p : P) :
    letI := actualCoverAdaptedChartedSpace I q hq
    PartialDiffeomorph IE IE P E ∞ := by
  letI := actualCoverAdaptedChartedSpace I q hq
  letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
  exact actualCoverTargetChart p

/-- The same literal projection is a local diffeomorphism in the
common target coordinates; no smooth atlas is swapped out unseen. -/
theorem actual_cover_adapted_local_diffeomorph :
    letI := actualCoverAdaptedChartedSpace I q hq
    IsLocalDiffeomorph IE IE ∞ q := by
  letI := actualCoverAdaptedChartedSpace I q hq
  intro p
  let A := actualCoverChosenNativeGerm I q hq p
  let b := actualCoverTargetChart (E:=E) (q p)
  let C := actualCoverAdaptedChartInCommonCoordinates I q hq p
  let D := C.trans b.symm
  have hc : p∈C.source := actual_cover_adapted_chart_mem_source I q hq p
  have ha (x : P) (hx : x∈C.source) : A x∈b.source := hx.2
  have hDst : p∈D.source := ⟨hc,b.map_source (ha p hc)⟩
  have hAq : EqOn q A A.source := (actual_cover_chosen_native_germ_spec I q hq p).2
  refine ⟨D,hDst,?_⟩
  intro x hx
  have hc' : x∈C.source := hx.1
  change q x=b.symm (b (A x))
  exact (hAq hc'.1).trans (b.left_inv (ha x hc')).symm

/-- Chart changes also prove both directions of actual native
compatibility between the old and adapted models on the same
topological space. -/
theorem actual_cover_adapted_identity_smooth_both :
    letI := actualCoverAdaptedChartedSpace I q hq
    ContMDiff I IE ∞ (id : P→P) ∧ ContMDiff IE I ∞ (id : P→P) := by
  letI := actualCoverAdaptedChartedSpace I q hq
  constructor
  · intro p
    let A := actualCoverAdaptedNativeChart I q hq p
    let B := actualCoverAdaptedChartInCommonCoordinates I q hq p
    have hP : p∈A.source := actual_cover_adapted_chart_mem_source I q hq p
    have hC : ContMDiffAt I IE ∞ ((B.symm : E→P) ∘ (A : P→E)) p := by
      have h1 := A.contMDiffOn.contMDiffAt (A.open_source.mem_nhds hP)
      have h2 := B.symm.contMDiffOn.contMDiffAt (B.open_target.mem_nhds (A.map_source hP))
      exact h2.comp p h1
    exact hC.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (A.open_source.mem_nhds hP) (fun _ hx=>(A.left_inv hx).symm))
  · intro p
    let A := actualCoverAdaptedNativeChart I q hq p
    let B := actualCoverAdaptedChartInCommonCoordinates I q hq p
    have hP : p∈B.source := actual_cover_adapted_chart_mem_source I q hq p
    have hC : ContMDiffAt IE I ∞ ((A.symm : E→P) ∘ (B : P→E)) p := by
      have h1 := B.contMDiffOn.contMDiffAt (B.open_source.mem_nhds hP)
      have h2 := A.symm.contMDiffOn.contMDiffAt (A.open_target.mem_nhds (B.map_source hP))
      exact h2.comp p h1
    exact hC.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (B.open_source.mem_nhds hP) (fun _ hx=>(B.left_inv hx).symm))

#print axioms actual_cover_adapted_chart_mem_source
#print axioms actual_cover_adapted_inverse_projection_eq
#print axioms actual_cover_adapted_isManifold
#print axioms actual_cover_adapted_local_diffeomorph
#print axioms actual_cover_adapted_identity_smooth_both
end CannasHarness.Smooth.Ch30ActualCoverLiouville
