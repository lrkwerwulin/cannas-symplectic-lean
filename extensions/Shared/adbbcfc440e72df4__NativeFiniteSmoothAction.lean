import CannasHarness.NativeFiniteManifoldChartBridge
import CannasHarness.NativeFixedTangentPropagation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Set Filter Bundle
open scoped Topology Manifold ContDiff
noncomputable section

namespace CannasHarness.NativeDelzant

variable {E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  [IsManifold (𝓘(ℝ, E)) 1 M] [Group G] [Fintype G] [MulAction G M]

omit [CompleteSpace E] [T2Space M] [IsManifold (𝓘(ℝ, E)) 1 M] [Fintype G] in
/-- In a boundaryless manifold's native chart, the actual trivial tangent
action gives the identity strict derivative of the action's chart expression. -/
theorem finiteAction_chart_hasStrictFDerivAt {x : M} (g : G)
    (hs : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 (fun y : M => g • y))
    (ht : ∀ v : TangentSpace (𝓘(ℝ, E)) x,
      tangentMap (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun y : M => g • y)
        (⟨x, v⟩ : TangentBundle (𝓘(ℝ, E)) M) = ⟨x, v⟩) :
    HasStrictFDerivAt (finiteCoordinateAction (chartAt E x) g)
      (ContinuousLinearMap.id ℝ E) (chartAt E x x) := by
  let I := 𝓘(ℝ, E)
  let f : M → M := fun y => g • y
  have he : f x = x := congrArg Bundle.TotalSpace.proj (ht 0)
  have hd : mfderiv I I f x = ContinuousLinearMap.id ℝ E := by
    ext v
    exact congrArg (fun z : TangentBundle I M => (z.2 : E)) (ht v)
  have hsa : ContMDiffAt I I 1 f x := hs.contMDiffAt
  have hc := (contMDiffAt_iff.mp hsa).2
  have hf := (hsa.mdifferentiableAt one_ne_zero).hasMFDerivAt.2
  rw [hd] at hf
  rw [he] at hc
  rw [writtenInExtChartAt, he] at hf
  have hRange : Set.range I = Set.univ := ModelWithCorners.range_eq_univ I
  rw [hRange, contDiffWithinAt_univ] at hc
  rw [hRange, hasFDerivWithinAt_univ] at hf
  have hc' : ContDiffAt ℝ 1 (finiteCoordinateAction (chartAt E x) g) (chartAt E x x) := hc
  have hf' : HasFDerivAt (finiteCoordinateAction (chartAt E x) g)
      (ContinuousLinearMap.id ℝ E) (chartAt E x x) := hf
  exact hc'.hasStrictFDerivAt' hf' one_ne_zero

omit [T2Space M] [IsManifold (𝓘(ℝ, E)) 1 M] in
/-- A tangent-trivial smooth finite group action has the identity germ
at a common fixed point, using actual Mathlib manifold derivatives. -/
theorem finiteSmoothAction_eventuallyEq_id {x : M}
    (hs : ∀ g : G, ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 (fun y : M => g • y))
    (ht : ∀ (g : G) (v : TangentSpace (𝓘(ℝ, E)) x),
      tangentMap (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun y : M => g • y)
        (⟨x, v⟩ : TangentBundle (𝓘(ℝ, E)) M) = ⟨x, v⟩) (g : G) :
    (fun y : M => g • y) =ᶠ[𝓝 x] id :=
  finiteManifoldAction_eventuallyEq_id (chartAt E x) (mem_chart_source E x)
    (fun h => congrArg Bundle.TotalSpace.proj (ht h 0)) (fun h => (hs h).continuous.continuousAt)
    (fun h => finiteAction_chart_hasStrictFDerivAt h (hs h) (ht h)) g

/-- For a connected manifold, the entire finite action is trivial if it
acts trivially on the tangent fiber at one point. The clopen set uses
simultaneous germs, so no open fixed-point locus for a single arbitrary
element is presumed. -/
theorem finiteSmoothAction_eq_id [PreconnectedSpace M] {x : M}
    (hs : ∀ g : G, ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 (fun y : M => g • y))
    (ht : ∀ (g : G) (v : TangentSpace (𝓘(ℝ, E)) x),
      tangentMap (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun y : M => g • y)
        (⟨x, v⟩ : TangentBundle (𝓘(ℝ, E)) M) = ⟨x, v⟩) :
    ∀ (g : G) (y : M), g • y = y := by
  let S : Set M := {z | ∀ g : G, (fun y : M => g • y) =ᶠ[𝓝 z] id}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    change ∀ᶠ z in 𝓝 y, ∀ g : G, (fun w : M => g • w) =ᶠ[𝓝 z] id
    exact eventually_all.mpr (fun g => eventually_eventually_nhds.mpr (hy g))
  have hc : IsClosed S := closure_subset_iff_isClosed.mp (fun y hy g =>
    finiteSmoothAction_eventuallyEq_id hs (fun h v =>
      tangent_fixed_over_closure_of_local_identity (hs h)
        (closure_mono (fun z (hz : z ∈ S) => hz h) hy) v) g)
  have hu : S = univ := (show IsClopen S from ⟨hc, ho⟩).eq_univ
    ⟨x, finiteSmoothAction_eventuallyEq_id hs ht⟩
  intro g y
  have hy : y ∈ S := hu ▸ mem_univ y
  exact (hy g).eq_of_nhds

end CannasHarness.NativeDelzant
