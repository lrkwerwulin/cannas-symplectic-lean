import CannasHarness.Chapter16ActualProjectiveHypersurfaceStockChartCompatibility

/-! One original homogeneous equation. If each of its actual projective
zeros supplies a true nonzero affine partial, the same IFT charts cover
the same literal zero subtype and give it an analytic manifold atlas.
This does not prove all smooth projective varieties meet this hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
noncomputable section
open Set Function Filter TopologicalSpace Topology ChartedSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots

local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instActualRegularProjectiveAnalyticAtlasAmbient (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d
local instance instActualRegularProjectiveAnalyticAtlasAmbientManifold (d : ℕ) :
    IsManifold 𝓘(ℂ,V d) ω (Q d) := actualOrdinaryProjective_isManifold d

variable {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k)
local notation "Z" => Subtype (fun q : Q (n+1) => q ∈ actualHomogeneousProjectiveZero P)
local notation "H" => 𝓘(ℂ,V n)
local notation "I" => 𝓘(ℂ,V (n+1))

/-- Explicit affine nondegeneracy at every genuine zero of the single equation.
Not a definition of nonsingularity for general projective algebraic sets. -/
def ActualProjectiveZeroEverywhereAffineRegular : Prop :=
  ∀ x : Z, ∃ (i : Fin (n+2)) (j : Fin (n+1)),
    x.val ∈ (C i).source ∧
      fderiv ℂ (actualHomogeneousDehomogenize P i) (C i x.val) (Pi.single j (1 : ℂ)) ≠ 0

def actualRegularProjectiveZeroWindowAt (h : ActualProjectiveZeroEverywhereAffineRegular P)
    (x : Z) : NativeRegularProjectiveZeroWindow P x.val := by
  have hP : ∃ (i : Fin (n+2)) (j : Fin (n+1)), x.val ∈ (C i).source ∧
      fderiv ℂ (actualHomogeneousDehomogenize P i) (C i x.val) (Pi.single j (1 : ℂ)) ≠ 0 := h x
  let i := Classical.choose hP
  let j := Classical.choose (Classical.choose_spec hP)
  have hij := Classical.choose_spec (Classical.choose_spec hP)
  exact actualNativeRegularProjectiveZeroWindow P x.val i j hij.1 hij.2

def actualRegularProjectiveZeroChartAt (h : ActualProjectiveZeroEverywhereAffineRegular P)
    (x : Z) : OpenPartialHomeomorph Z (V n) :=
  (actualRegularProjectiveZeroWindowAt P h x).localZeroSubtypeChart x.property

theorem actualRegularProjectiveZeroChartAt_mem_source (h : ActualProjectiveZeroEverywhereAffineRegular P)
    (x : Z) : x ∈ (actualRegularProjectiveZeroChartAt P h x).source :=
  (actualRegularProjectiveZeroWindowAt P h x).localZeroSubtypeChart_center x.property

/-- Coverage in the original ambient projective space, intersected with
the true homogeneous zero set, before forgetting the exact domains. -/
theorem actualRegularProjectiveZero_ambientOpenCover (h : ActualProjectiveZeroEverywhereAffineRegular P) :
    (⋃ x : Z, (actualRegularProjectiveZeroWindowAt P h x).localParamAmbientZone) ∩
      actualHomogeneousProjectiveZero P = actualHomogeneousProjectiveZero P := by
  ext q
  constructor
  · exact fun hq => hq.2
  · intro hq
    let x : Z := ⟨q,hq⟩
    let A := actualRegularProjectiveZeroWindowAt P h x
    refine ⟨Set.mem_iUnion.mpr ⟨x,?_⟩,hq⟩
    exact ⟨A.center_source,A.center_target⟩

@[reducible] def actualRegularProjectiveZeroChartedSpace (h : ActualProjectiveZeroEverywhereAffineRegular P) :
    ChartedSpace (V n) Z where
  atlas := Set.range (actualRegularProjectiveZeroChartAt P h)
  chartAt := actualRegularProjectiveZeroChartAt P h
  mem_chart_source := actualRegularProjectiveZeroChartAt_mem_source P h
  chart_mem_atlas := fun x => mem_range_self x

theorem actualRegularProjectiveZero_isManifold (h : ActualProjectiveZeroEverywhereAffineRegular P) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    IsManifold H ω Z := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  refine { compatible := ?_ }
  intro e e' he he'
  change e ∈ Set.range (actualRegularProjectiveZeroChartAt P h) at he
  change e' ∈ Set.range (actualRegularProjectiveZeroChartAt P h) at he'
  obtain ⟨x,rfl⟩ := he
  obtain ⟨y,rfl⟩ := he'
  exact (actualRegularProjectiveZeroWindowAt P h x).localZeroSubtypeStockTransition_mem_analyticGroupoid
    (actualRegularProjectiveZeroWindowAt P h y) x.property y.property

/-- The *literal* inclusion, not only a locally supplied/given immersion,
is analytic on the manifold structure just constructed on the zero subtype. -/
theorem actualRegularProjectiveZero_inclusion_analytic (h : ActualProjectiveZeroEverywhereAffineRegular P) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    ContMDiff H I ω (Subtype.val : Z → Q (n+1)) := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  intro x
  let A := actualRegularProjectiveZeroWindowAt P h x
  let e := A.localZeroSubtypeChart x.property
  have hx : x ∈ e.source := A.localZeroSubtypeChart_center x.property
  have ht : e x ∈ e.target := e.map_source hx
  have ha : ContMDiffAt H I ω ((Subtype.val : Z → Q (n+1)) ∘ e.symm) (e x) :=
    ((A.localZeroSubtypeChart_ambient_inverse_analytic x.property) (e x) ht).contMDiffAt
      (e.open_target.mem_nhds ht)
  apply contMDiffAt_iff_source.mpr
  change ContMDiffWithinAt H I ω ((Subtype.val : Z → Q (n+1)) ∘ e.symm)
    (Set.range (H : V n → V n)) (e x)
  rw [modelWithCornersSelf_coe,Set.range_id,contMDiffWithinAt_univ]
  exact ha

#print axioms ActualProjectiveZeroEverywhereAffineRegular
#print axioms actualRegularProjectiveZeroWindowAt
#print axioms actualRegularProjectiveZeroChartAt
#print axioms actualRegularProjectiveZeroChartAt_mem_source
#print axioms actualRegularProjectiveZero_ambientOpenCover
#print axioms actualRegularProjectiveZeroChartedSpace
#print axioms actualRegularProjectiveZero_isManifold
#print axioms actualRegularProjectiveZero_inclusion_analytic
end CannasHarness.Ch16RegularProjectiveHypersurface
