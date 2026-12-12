import CannasHarness.Chapter18ActualJointLevelMaximalHamiltonianFlow

/-! A compact connected component of the exact common level is
enough for existence of the original complete trajectories there,
even when the ambient manifold or other components are noncompact. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7400000
noncomputable section
open Set Filter Function Topology ChartedSpace Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular
open Ch06ActualTimeFlow

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Y" => (Fin n → ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

/-- For points in the actual domain, addition of clocks is allowed
whenever the second native clock is defined at the first endpoint. -/
theorem clock_domain_step (i : Fin n) (x : M) {s t : ℝ} (hs : s ∈ H.domain i x)
    (ht : t ∈ H.domain i (H.clock i s x)) : s + t ∈ H.domain i x := by
  let y := H.clock i s x
  let V := H.stationary i
  obtain ⟨A,hA⟩ := mem_actualMaximalTimeDomain.mp ht
  let γ : ℝ → M := fun r => A.curve (r-s)
  have hV : ActualTimeSolutionOn V (Ioo (s + A.left) (s + A.right)) γ := by
    intro r hr
    have hrA : r-s ∈ Ioo A.left A.right := ⟨by linarith [hr.1],by linarith [hr.2]⟩
    have hu : HasMFDerivAt IR IR (fun v : ℝ => v-s) r (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id r).sub_const s).hasMFDerivAt
    apply ((A.solves (r-s) hrA).comp r hu).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro u
    rfl
  have h0 : γ s = y := by
    change A.curve (s-s) = y
    rw [sub_self]
    exact A.initial
  let B : ActualTimeIVPInterval V s y :=
    ⟨s + A.left,s + A.right,⟨by linarith [A.initial_mem.1],by linarith [A.initial_mem.2]⟩,γ,hV,h0⟩
  have hB : s+t ∈ Ioo B.left B.right := ⟨by dsimp [B]; linarith [hA.1],by dsimp [B]; linarith [hA.2]⟩
  have hr := (actualMaximalTimeDomain_recenter (H.stationary_smooth i) hs).1
  have hb : s+t ∈ actualMaximalTimeDomain (H.stationary i) s (H.clock i s x) :=
    mem_actualMaximalTimeDomain.mpr ⟨B,hB⟩
  change s+t ∈ actualMaximalTimeDomain (H.stationary i) 0 x
  exact hr ▸ hb

def clockOnAdmissibleLevel {c : Y} (i : Fin n) (p : H.level c) (t : H.domain i p.val) :
    H.level c :=
  ⟨H.clock i t.val p.val,funext (fun j => (H.clock_integral i j p.val t.property).trans
    (congrFun p.property j))⟩

/-- Every admissible orbit stays in the exact connected component of
its original starting point, before any completeness result. -/
theorem clockOnAdmissibleLevel_component {c : Y} (i : Fin n) (p : H.level c)
    (t : H.domain i p.val) : H.clockOnAdmissibleLevel i p t ∈ connectedComponent p := by
  let K := H.domain i p.val
  have hK : IsPreconnected K :=
    isPreconnected_iff_ordConnected.mpr (actualMaximalTimeDomain_ordConnected _ _ _)
  letI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  let g : K → H.level c := H.clockOnAdmissibleLevel i p
  have hg : Continuous g := by
    apply continuous_induced_rng.mpr
    exact (actualMaximalTimeEval_smooth (H.stationary_smooth i) 0 p.val).continuousOn.restrict
  have hp : p ∈ range g :=
    ⟨⟨0,(actualMaximalTimeDomain_initial (H.stationary_smooth i) 0 p.val).1⟩,
      Subtype.ext (H.clock_zero i p.val)⟩
  exact (isPreconnected_range hg).subset_connectedComponent hp ⟨t,rfl⟩

theorem compact_component_clock_domain {c : Y} (p : H.level c)
    (hC : IsCompact (connectedComponent p)) (i : Fin n) : H.domain i p.val = univ := by
  let K := (Subtype.val : H.level c → M) '' connectedComponent p
  have hK : IsCompact K := hC.image continuous_subtype_val
  have h0 : ({(0:ℝ)} : Set ℝ) ×ˢ K ⊆ H.domainSet i := by
    rintro ⟨r,q⟩ ⟨hr,hq⟩
    change r ∈ H.domain i q
    have he : r = 0 := mem_singleton_iff.mp hr
    subst r
    exact (actualMaximalTimeDomain_initial (H.stationary_smooth i) 0 q).1
  obtain ⟨U,V,hU,_,h0U,hKV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK (H.clock_open_smooth i).1 h0
  obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.mp hU 0 (h0U (mem_singleton _))
  have hclosed : IsClosed (H.domain i p.val) := by
    apply closure_subset_iff_isClosed.mp
    intro t ht
    obtain ⟨s,hs,hds⟩ := Metric.mem_closure_iff.mp ht δ hδ
    let q := H.clockOnAdmissibleLevel i p ⟨s,hs⟩
    have hq : q.val∈K := ⟨q,H.clockOnAdmissibleLevel_component i p ⟨s,hs⟩,rfl⟩
    have hdt : t-s ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]
      simpa only [Real.dist_eq] using hds
    have hA : t-s ∈ H.domain i q.val := hUV (show (t-s,q.val) ∈ U ×ˢ V from ⟨hδU hdt,hKV hq⟩)
    have hu := H.clock_domain_step i p.val hs hA
    rwa [show s + (t-s) = t from by ring] at hu
  exact IsClopen.eq_univ ⟨hclosed,actualMaximalTimeDomain_open _ _ _⟩
    ⟨0,(actualMaximalTimeDomain_initial (H.stationary_smooth i) 0 p.val).1⟩

/-- The resulting whole-real native integral curve is the actual
maximal solution, not an artificial global extension. -/
theorem compact_component_original_complete {c : Y} (p : H.level c)
    (hC : IsCompact (connectedComponent p)) (i : Fin n) :
    ∃ γ : ℝ → M, γ 0=p.val ∧ IsMIntegralCurve (I:=IM) γ (H.field i).atPoint :=
  ⟨fun t => H.clock i t p.val,H.clock_zero i p.val,
    fun t => H.clock_ode i p.val (H.compact_component_clock_domain p hC i ▸ mem_univ t)⟩

theorem compact_whole_level_original_complete {c : Y} [CompactSpace (H.level c)] :
    H.CompleteOnLevel c := by
  intro i p
  exact H.compact_component_original_complete p isClosed_connectedComponent.isCompact i

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.clock_domain_step
#print axioms ActualJointHamiltonianData.clockOnAdmissibleLevel_component
#print axioms ActualJointHamiltonianData.compact_component_original_complete
#print axioms ActualJointHamiltonianData.compact_whole_level_original_complete
end CannasHarness.Smooth.Ch18JointRegular
