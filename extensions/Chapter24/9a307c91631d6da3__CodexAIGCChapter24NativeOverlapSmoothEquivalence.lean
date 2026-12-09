import CannasHarness.CodexAIGCChapter24NativeOverlapInverseGerm

/-! The forward and reverse native lift formulas become actual smooth
partial equivalences of open transverse neighborhoods, not just maps
which induce inverse quotient transitions. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

section Assemble

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Mutually inverse formulas on open neighborhoods give an actual
partial homeomorphism on their mutually admissible restrictions. -/
def twoOpenInversesPartialHomeomorph (f : X → Y) (b : Y → X)
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContinuousOn f U) (hb : ContinuousOn b V)
    (hL : LeftInvOn b f U) (hR : LeftInvOn f b V) : OpenPartialHomeomorph X Y where
  toFun := f
  invFun := b
  source := U ∩ f ⁻¹' V
  target := V ∩ b ⁻¹' U
  map_source' := by
    intro x hx
    exact ⟨hx.2,show b (f x) ∈ U from (hL hx.1).symm ▸ hx.1⟩
  map_target' := by
    intro y hy
    exact ⟨hy.2,show f (b y) ∈ V from (hR hy.1).symm ▸ hy.1⟩
  left_inv' := fun _ hx ↦ hL hx.1
  right_inv' := fun _ hy ↦ hR hy.1
  open_source := hf.isOpen_inter_preimage hU hV
  open_target := hb.isOpen_inter_preimage hV hU
  continuousOn_toFun := hf.mono inter_subset_left
  continuousOn_invFun := hb.mono inter_subset_left

end Assemble

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
  {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p₁ p₂ : M}
  {P₁ : E →L[ℝ] (orbitLinear ψ p₁).range} {P₂ : E →L[ℝ] (orbitLinear ψ p₂).range}
  {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂]
  {S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁} {S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂}
  {g : G} {u₀ : K₁} {v₀ : K₂}

/-- The genuine local equivalence of the open pieces of the two disk
models. Its two total formulas are exactly the fixed-transporter
lift and the reverse lift, with two-sided smoothness on the domains. -/
structure NativeOverlapSmoothEquivalence
    (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁)
    (S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂) (g : G) (u₀ : K₁) (v₀ : K₂) where
  map : OpenPartialHomeomorph K₁ K₂
  in_source : map.source ⊆ S₁.disk
  in_target : map.target ⊆ S₂.disk
  source_center : u₀ ∈ map.source
  target_center : v₀ ∈ map.target
  forward : (map : K₁ → K₂) = nativeOverlapLift S₁ S₂ g
  backward : (map.symm : K₂ → K₁) = nativeOverlapLift S₂ S₁ g⁻¹
  center : map u₀ = v₀
  smooth_map : ContMDiffOn 𝓘(ℝ,K₁) 𝓘(ℝ,K₂) ∞ map map.source
  smooth_inv : ContMDiffOn 𝓘(ℝ,K₂) 𝓘(ℝ,K₁) ∞ map.symm map.target

variable [ContinuousMul G]

/-- Starting with any two certified lift patches with inverse choices
of base transporter, retain smaller genuine open domains on both
sides on which the displayed lifts are smooth inverses. -/
theorem exists_nativeOverlapSmoothEquivalence_of_patches
    (Q : NativeOverlapLiftPatch S₁ S₂ g u₀ v₀)
    (R : NativeOverlapLiftPatch S₂ S₁ g⁻¹ v₀ u₀)
    (hg : ψ.action g (S₁.param u₀) = S₂.param v₀) :
    ∃ T : NativeOverlapSmoothEquivalence S₁ S₂ g u₀ v₀,
      T.map.source ⊆ Q.domain ∧ T.map.target ⊆ R.domain := by
  have hh : ψ.action g⁻¹ (S₂.param v₀) = S₁.param u₀ := by
    rw [← hg,← ψ.mul,inv_mul_cancel,ψ.one]
  obtain ⟨U,hU,hu,hUQ,_,hUL⟩ := Q.exists_open_leftInverse R hg hh (inv_mul_cancel g)
  obtain ⟨V,hV,hv,hVR,_,hVRi⟩ := R.exists_open_leftInverse Q hh hg (mul_inv_cancel g)
  let f := nativeOverlapLift S₁ S₂ g
  let b := nativeOverlapLift S₂ S₁ g⁻¹
  let e := twoOpenInversesPartialHomeomorph f b U V hU hV
    (Q.smooth_lift.continuousOn.mono hUQ) (R.smooth_lift.continuousOn.mono hVR) hUL hVRi
  have hS : e.source ⊆ Q.domain := fun _ hx ↦ hUQ hx.1
  have hT : e.target ⊆ R.domain := fun _ hy ↦ hVR hy.1
  have huE : u₀ ∈ e.source := by
    refine ⟨hu,?_⟩
    change f u₀ ∈ V
    rw [show f u₀ = v₀ from Q.base_lift]
    exact hv
  have hvE : v₀ ∈ e.target := by
    refine ⟨hv,?_⟩
    change b v₀ ∈ U
    rw [show b v₀ = u₀ from R.base_lift]
    exact hu
  exact ⟨⟨e,hS.trans Q.in_source,hT.trans R.in_source,huE,hvE,rfl,rfl,Q.base_lift,
    Q.smooth_lift.mono hS,R.smooth_lift.mono hT⟩,hS,hT⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- At any actual pair of corresponding disk representatives, construct
the reverse lift with the actual inverse transporter and obtain a
genuine local smooth equivalence. -/
theorem exists_nativeOverlapSmoothEquivalence
    {η : SymplecticForm E M} (hμ : IsMomentMap ψ η μ)
    (hu₀ : u₀ ∈ S₁.disk) (hv₀ : v₀ ∈ S₂.disk)
    (hg : ψ.action g (S₁.param u₀) = S₂.param v₀) :
    Nonempty (NativeOverlapSmoothEquivalence S₁ S₂ g u₀ v₀) := by
  have hh : ψ.action g⁻¹ (S₂.param v₀) = S₁.param u₀ := by
    rw [← hg,← ψ.mul,inv_mul_cancel,ψ.one]
  obtain ⟨Q⟩ := exists_nativeOverlapLiftPatch S₁ S₂ hμ u₀ hu₀ v₀ hv₀ g hg
  obtain ⟨R⟩ := exists_nativeOverlapLiftPatch S₂ S₁ hμ v₀ hv₀ u₀ hu₀ g⁻¹ hh
  obtain ⟨T,_⟩ := exists_nativeOverlapSmoothEquivalence_of_patches Q R hg
  exact ⟨T⟩

end CannasHarness.Smooth.Ch24FiniteSlice
