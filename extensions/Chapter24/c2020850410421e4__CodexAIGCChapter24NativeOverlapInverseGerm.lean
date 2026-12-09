import CannasHarness.CodexAIGCChapter24NativeSmoothOverlapLift
import Mathlib.Topology.Algebra.Group.Basic

/-! Near corresponding orbit representatives, the composite of the
two explicit overlap transports lies in the true gauge uniqueness
patch. This proves one inverse identity without any derivative or
new IFT on the transverse models. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
  {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p₁ p₂ : M}
  {P₁ : E →L[ℝ] (CannasHarness.Smooth.Ch23MomentImage.orbitLinear ψ p₁).range}
  {P₂ : E →L[ℝ] (CannasHarness.Smooth.Ch23MomentImage.orbitLinear ψ p₂).range}
  {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂]
  {S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁} {S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂}
  {g h : G} {u₀ : K₁} {v₀ : K₂}

/-- The actual transporting group element used by the smooth overlap
formula, including the selected smooth target gauge correction. -/
abbrev nativeOverlapMove (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁)
    (S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂) (g : G) (u : K₁) : G :=
  S₂.gauge.move (nativeOverlapInput S₁ g u) * g

theorem NativeOverlapLiftPatch.move_at_base
    (Q : NativeOverlapLiftPatch S₁ S₂ g u₀ v₀)
    (hg : ψ.action g (S₁.param u₀) = S₂.param v₀) :
    nativeOverlapMove S₁ S₂ g u₀ = g := by
  have hv : v₀ ∈ S₂.disk := Q.base_lift ▸ (Q.lands_in Q.at_base)
  change S₂.gauge.move (ψ.action g (S₁.param u₀)) * g = g
  rw [hg,S₂.gauge.identity_on_zero _ (S₂.in_gauge v₀ hv)
    (S₂.level_and_zero v₀ hv).2,one_mul]

variable [ContinuousMul G]

theorem NativeOverlapLiftPatch.continuous_move
    (Q : NativeOverlapLiftPatch S₁ S₂ g u₀ v₀) :
    ContinuousOn (nativeOverlapMove S₁ S₂ g) Q.domain := by
  have hg : Continuous (ψ.action g) := (fixedElement_contMDiff ψ g).continuous
  have hi : ContinuousOn (nativeOverlapInput S₁ g) Q.domain :=
    hg.comp_continuousOn (S₁.smooth_param.continuousOn.mono Q.in_source)
  have hc : ContinuousOn (S₂.gauge.move ∘ nativeOverlapInput S₁ g) Q.domain :=
    S₂.gauge.smooth_move.continuousOn.comp hi Q.in_gauge
  exact hc.mul continuousOn_const

/-- If the forward and backward base transporters are inverse, the
composition is literally identity on a genuine open smaller domain.
Its actual composite move lies in the original gauge uniqueness
patch by continuity and is therefore equal to the identity group
element, rather than merely equivalent in the quotient. -/
theorem NativeOverlapLiftPatch.exists_open_leftInverse
    (Q : NativeOverlapLiftPatch S₁ S₂ g u₀ v₀)
    (R : NativeOverlapLiftPatch S₂ S₁ h v₀ u₀)
    (hg : ψ.action g (S₁.param u₀) = S₂.param v₀)
    (hh : ψ.action h (S₂.param v₀) = S₁.param u₀)
    (hinv : h * g = 1) :
    ∃ U : Set K₁, IsOpen U ∧ u₀ ∈ U ∧ U ⊆ Q.domain ∧
      MapsTo (nativeOverlapLift S₁ S₂ g) U R.domain ∧
      LeftInvOn (nativeOverlapLift S₂ S₁ h) (nativeOverlapLift S₁ S₂ g) U := by
  let f := nativeOverlapLift S₁ S₂ g
  let b := nativeOverlapLift S₂ S₁ h
  let m := nativeOverlapMove S₁ S₂ g
  let n := nativeOverlapMove S₂ S₁ h
  let V := Q.domain ∩ f ⁻¹' R.domain
  have hV : IsOpen V := Q.smooth_lift.continuousOn.isOpen_inter_preimage Q.open_domain R.open_domain
  have huV : u₀ ∈ V := by
    refine ⟨Q.at_base,?_⟩
    change f u₀ ∈ R.domain
    rw [show f u₀ = v₀ from Q.base_lift]
    exact R.at_base
  let a := fun u : K₁ ↦ n (f u) * m u
  have hnc : ContinuousOn (n ∘ f) V :=
    R.continuous_move.comp (Q.smooth_lift.continuousOn.mono inter_subset_left) inter_subset_right
  have ha : ContinuousOn a V := hnc.mul (Q.continuous_move.mono inter_subset_left)
  have ha0 : a u₀ = 1 := by
    change n (f u₀) * m u₀ = 1
    rw [show f u₀ = v₀ from Q.base_lift,
      show n v₀ = h from R.move_at_base hh,show m u₀ = g from Q.move_at_base hg,hinv]
  let U := V ∩ a ⁻¹' S₁.gauge.unitPatch
  have hU : IsOpen U := ha.isOpen_inter_preimage hV S₁.gauge.open_unitPatch
  have huU : u₀ ∈ U := by
    refine ⟨huV,?_⟩
    change a u₀ ∈ S₁.gauge.unitPatch
    rw [ha0]
    exact S₁.gauge.mem_unitPatch
  refine ⟨U,hU,huU,fun _ hu ↦ hu.1.1,fun _ hu ↦ hu.1.2,?_⟩
  intro u hu
  have hQu : u ∈ Q.domain := hu.1.1
  have hRu : f u ∈ R.domain := hu.1.2
  have huS : u ∈ S₁.disk := Q.in_source hQu
  have hbu : b (f u) ∈ S₁.disk := R.lands_in hRu
  have he1 : S₂.param (f u) = ψ.action (m u) (S₁.param u) := Q.lifted u hQu
  have he2 : S₁.param (b (f u)) = ψ.action (n (f u)) (S₂.param (f u)) :=
    R.lifted (f u) hRu
  have hOrbit : S₁.param (b (f u)) = ψ.action (a u) (S₁.param u) := by
    rw [he2,he1,← ψ.mul]
  have hG : a u = 1 := by
    have hz : P₁ (S₁.C.map (ψ.action (a u) (S₁.param u))) = 0 := by
      rw [← hOrbit]
      exact (S₁.level_and_zero _ hbu).2
    exact (S₁.gauge.unique _ (S₁.in_gauge u huS) _ hu.2 hz).trans
      (S₁.gauge.identity_on_zero _ (S₁.in_gauge u huS) (S₁.level_and_zero u huS).2)
  apply S₁.param_injective hbu huS
  rw [hOrbit,hG,ψ.one]

end CannasHarness.Smooth.Ch24FiniteSlice
