import CannasHarness.Chapter27ActualHW21MetricTangentNaturality
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Fixed points and fixed tangent spaces for an arbitrary original subgroup

No closedness, connectedness, Lie structure, or marking is imposed on
the subgroup. The equality on the true tangent bundle is crucial:
the native derivative has a moving target before a parameter is known
to fix the base point.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 65000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27HW21ArbitraryFixed
open Ch27HW21InvariantMetric
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local notation "IT" => 𝓘(ℝ,D)
local notation "TB" => TangentBundle IM M
local instance hw21FixedAtlas : ChartedSpace D T := standardCircleProductChartedSpace K
local instance hw21FixedTorusManifold : IsManifold IT ∞ T := standardCircleProductIsManifold K

/-- Literal common fixed locus for the given original subgroup. -/
def hw21SubgroupFix (ψ : SmoothAction D T E M) (G : Subgroup T) : Set M :=
  {p | ∀ g : G, ψ.action g p = p}

/-- Actual common fixed vectors of the native derivatives of the
original maps at the fixed base point p. -/
def hw21SubgroupFixedTangent (ψ : SmoothAction D T E M) (G : Subgroup T) (p : M) :
    Submodule ℝ E where
  carrier := {v | ∀ g : G, mfderiv IM IM (ψ.action g) p v = v}
  zero_mem' g := map_zero (mfderiv IM IM (ψ.action g) p)
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' a _ hv g := by rw [map_smul, hv g]

private theorem continuous_parameterOrbit (ψ : SmoothAction D T E M) (p : M) :
    Continuous fun g : T => ψ.action g p :=
  ψ.smooth.continuous.comp (continuous_id.prodMk continuous_const)

variable [T2Space M]

theorem hw21SubgroupFix_closed (ψ : SmoothAction D T E M) (G : Subgroup T) :
    IsClosed (hw21SubgroupFix ψ G) := by
  have he : hw21SubgroupFix ψ G = ⋂ g : G, {p : M | ψ.action g p = p} := by
    ext p
    simp only [hw21SubgroupFix,mem_setOf_eq,mem_iInter]
  rw [he]
  exact isClosed_iInter (fun g => isClosed_eq
    (ψ.smooth.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id)

theorem hw21SubgroupFix_closure (ψ : SmoothAction D T E M) (G : Subgroup T) :
    hw21SubgroupFix ψ G.topologicalClosure = hw21SubgroupFix ψ G := by
  ext p
  constructor
  · intro hp g
    exact hp ⟨g.val,G.le_topologicalClosure g.property⟩
  · intro hp g
    have he : IsClosed {a : T | ψ.action a p = p} :=
      isClosed_eq (continuous_parameterOrbit ψ p) continuous_const
    apply closure_minimal (fun a ha => hp ⟨a,ha⟩) he
    exact g.property

omit [T2Space M] in
/-- Being fixed in the whole true tangent bundle simultaneously encodes
both the base condition and the derivative condition. -/
theorem hw21SubgroupFix_tangent_pair (ψ : SmoothAction D T E M) (G : Subgroup T)
    (p : M) (v : E) :
    (∀ g : G, hw21TangentAction ψ ((⟨p,v⟩ : TB),g.val) = ⟨p,v⟩) ↔
      p ∈ hw21SubgroupFix ψ G ∧ v ∈ hw21SubgroupFixedTangent ψ G p := by
  classical
  constructor
  · intro h
    have hp : p ∈ hw21SubgroupFix ψ G := by
      intro g
      have h' := h g
      rw [hw21TangentAction_eq] at h'
      exact congrArg (fun q : TB => q.proj) h'
    refine ⟨hp,?_⟩
    intro g
    have h' := h g
    rw [hw21TangentAction_eq] at h'
    exact congrArg (fun q : TB => (show E from q.2)) h'
  · rintro ⟨hp,hv⟩ g
    rw [hw21TangentAction_eq]
    have h' := hp g
    have h'' := hv g
    exact congrArg₂ (fun (q : M) (w : E) => (⟨q,w⟩ : TB)) h' h''

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Exact equality of the actual tangent fixed subspaces, with closure
proved by continuity of the native lifted action on the whole TM. -/
theorem hw21SubgroupFixedTangent_closure (ψ : SmoothAction D T E M) (G : Subgroup T)
    (p : M) (hp : p ∈ hw21SubgroupFix ψ G) :
    hw21SubgroupFixedTangent ψ G.topologicalClosure p = hw21SubgroupFixedTangent ψ G p := by
  ext v
  constructor
  · intro hv g
    exact hv ⟨g.val,G.le_topologicalClosure g.property⟩
  · intro hv
    let z : TB := ⟨p,v⟩
    let F : T → TB := fun a => hw21TangentAction ψ (z,a)
    have hF : Continuous F :=
      (hw21TangentAction_smooth ψ).continuous.comp (continuous_const.prodMk continuous_id)
    letI : T1Space (TangentSpace IM p) := FiberBundle.t1Space E (TangentSpace IM) p
    have hi := FiberBundle.totalSpaceMk_isClosedEmbedding E (TangentSpace IM) p
    have hz : IsClosed ({z} : Set TB) := by
      have h := hi.isClosedMap ({(show TangentSpace IM p from v)} : Set (TangentSpace IM p))
        isClosed_singleton
      rwa [image_singleton] at h
    have hEq : IsClosed {a : T | F a = z} := hz.preimage hF
    have h (g : G) : F g = z := (hw21SubgroupFix_tangent_pair ψ G p v).2 ⟨hp,hv⟩ g
    have hl (g : G.topologicalClosure) : F g = z :=
      closure_minimal (fun a ha => h ⟨a,ha⟩) hEq g.property
    exact ((hw21SubgroupFix_tangent_pair ψ G.topologicalClosure p v).1 hl).2

#print axioms hw21SubgroupFix_closed
#print axioms hw21SubgroupFix_closure
#print axioms hw21SubgroupFix_tangent_pair
#print axioms hw21SubgroupFixedTangent_closure
end CannasHarness.Smooth.Ch27HW21ArbitraryFixed
