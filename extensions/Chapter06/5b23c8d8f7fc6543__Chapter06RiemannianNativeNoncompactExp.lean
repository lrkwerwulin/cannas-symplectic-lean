import CannasHarness.Chapter06RiemannianLocallyFiniteSectionGlue
import CannasHarness.Chapter06RiemannianCompactNativeExp
import CannasHarness.Chapter06RiemannianCompactNearest
import Mathlib.Topology.EMetricSpace.Paracompact

/-! The actual geodesic exponential on one open neighborhood of the
entire zero section, without a compactness or completeness hypothesis.
The pinned native geodesic germs glue via a locally finite closed cover. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle IE M

theorem exists_global_native_exponential_near_zero (G : SmoothRiemannianMetric E M) :
    Nonempty (CompactNativeExponential G (univ : Set M)) := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hPC : ParacompactSpace M := by
    letI : PseudoEMetricSpace M := originalRiemannianPseudoEMetric G
    infer_instance
  letI : ParacompactSpace M := hPC
  let A : ∀ p : M, ActualChartSprayGerm G p := fun p => Classical.choice (exists_actualChartSprayGerm G p)
  let V : M → Set TM := fun p => nativeExpPatchDomain (A p)
  let W : M → Set M := fun p => tangentZero ⁻¹' V p
  have hz : Continuous (tangentZero : M → TM) := Bundle.Trivialization.continuous_zeroSection ℝ
  have hV (p : M) : IsOpen (V p) := nativeExpPatchDomain_open (A p)
  have hW (p : M) : IsOpen (W p) := (hV p).preimage hz
  have hp (p : M) : p ∈ W p := nativeExpPatchDomain_zero_center (A p)
  have hK (p : M) : ∃ K : Set M, IsCompact K ∧ p ∈ interior K ∧ K ⊆ W p :=
    exists_compact_subset (hW p) (hp p)
  choose K hKc hKi hKW using hK
  have hCover₀ : ⋃ p, interior (K p) = univ :=
    iUnion_eq_univ_iff.2 fun x => ⟨x,hKi x⟩
  obtain ⟨U,hU,hCover,hLU,hUK⟩ := precise_refinement (fun p => interior (K p))
    (fun _ => isOpen_interior) hCover₀
  let C : M → Set M := fun p => closure (U p)
  let f : M → TM → M := fun p => nativeExpPatch (A p)
  have hC (p : M) : IsClosed (C p) := isClosed_closure
  have hCW (p : M) : C p ⊆ W p :=
    (closure_minimal ((hUK p).trans interior_subset) (hKc p).isClosed).trans (hKW p)
  have hUV (p : M) : MapsTo tangentZero (U p) (V p) := (subset_closure.trans (hCW p))
  have hMeet (p q : M) : ∃ T : Set TM, IsOpen T ∧ MapsTo tangentZero (C p ∩ C q) T ∧ EqOn (f p) (f q) T := by
    have hT0 (x : ↥(C p ∩ C q)) : ∃ T : Set TM, IsOpen T ∧ tangentZero x.val ∈ T ∧
        T ⊆ V p ∩ V q ∧ EqOn (f p) (f q) T :=
      nativeExpPatch_agreement_near_zero G p q x.val (A p) (A q)
        (hCW p x.prop.1) (hCW q x.prop.2)
    choose T hTo hTx hTS hTE using hT0
    refine ⟨⋃ x, T x,isOpen_iUnion hTo,?_,?_⟩
    · intro x hx
      exact mem_iUnion.2 ⟨⟨x,hx⟩,hTx ⟨x,hx⟩⟩
    · intro z hzT
      obtain ⟨x,hx⟩ := mem_iUnion.mp hzT
      exact hTE x hx
  let pr : TM → M := Bundle.TotalSpace.proj
  have hpr : Continuous pr := FiberBundle.continuous_proj E (TangentSpace IE)
  obtain ⟨D,F,hDo,h0,hDcover,hEq⟩ :=
    locallyFinite_glue_near_section hpr (show LeftInverse pr tangentZero from fun _ => rfl)
      (univ : Set M) U C V f pr hU hC hLU.closure (fun _ => subset_closure)
      hV hCover.ge hUV hMeet
  have hBranch (z : TM) (hzD : z ∈ D) :
      ∃ (p : M) (B : ActualChartSprayGerm G p), z ∈ nativeExpPatchDomain B ∧
        F =ᶠ[𝓝 z] nativeExpPatch B := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hDcover hzD)
    have hN := ((hDo.inter (((hU j).preimage hpr).inter (hV j))).mem_nhds (show z ∈ D ∩ _ from ⟨hzD,hj⟩))
    exact ⟨j,A j,hj.2,Filter.mem_of_superset hN (hEq j)⟩
  refine ⟨⟨D,hDo,h0,F,?_,?_,hBranch⟩⟩
  · intro z hzD
    obtain ⟨p,B,hzB,hEqual⟩ := hBranch z hzD
    have hB := (nativeExpPatch_smooth B).contMDiffAt ((nativeExpPatchDomain_open B).mem_nhds hzB)
    exact (hB.congr_of_eventuallyEq hEqual).contMDiffWithinAt
  · intro x hx
    obtain ⟨p,B,hB,hEqual⟩ := hBranch (tangentZero x) (h0 hx)
    exact hEqual.eq_of_nhds.trans (nativeExpPatch_zero B hB)

theorem exists_native_exponential_near_any_section_subset (G : SmoothRiemannianMetric E M) (K : Set M) :
    Nonempty (CompactNativeExponential G K) := by
  obtain ⟨g⟩ := exists_global_native_exponential_near_zero G
  exact ⟨{ domain := g.domain
           domain_open := g.domain_open
           includes_zero := fun _ _ => g.includes_zero (mem_univ _)
           toFun := g.toFun
           smooth := g.smooth
           zero_identity := fun x _ => g.zero_identity x (mem_univ x)
           agrees_with_actual_local_branch := g.agrees_with_actual_local_branch }⟩

#print axioms exists_global_native_exponential_near_zero
#print axioms exists_native_exponential_near_any_section_subset
end CannasHarness.Smooth.Ch06RiemannianCoordinates
