import CannasHarness.HW03ActualNativeCotangentLiftCharacterization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.HW03ActualCotangentEuler
open CannasHarness.Smooth.Ch18ActualCotangentLift
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "DF" => (CR ≃ₘ⟮IC,IC⟯ CR)
local notation "BF" => (M ≃ₘ⟮IE,IE⟯ M)

theorem raw_actual_projection_has_local_section_and_differential_split (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) :
    ∃ s : M → CR, s z.proj = z ∧ ContMDiffAt IE IC ∞ s z.proj ∧
      (∀ᶠ y in 𝓝 z.proj, (s y).proj = y) ∧
      (mfderiv IC IE (fun u : CR => u.proj) z).comp (mfderiv IE IC s z.proj) =
        ContinuousLinearMap.id ℝ E := by
  refine ⟨nativeEulerProjectionLocalSection a z,nativeEulerProjectionLocalSection_through a z hz,
    nativeEulerProjectionLocalSection_smooth_at a z z.proj hz,?_,
    nativeEulerProjectionLocalSection_derivative_right_inverse a z hz⟩
  filter_upwards [(chartAt E a).open_source.mem_nhds hz] with y hy
  exact nativeEulerProjectionLocalSection_projection a z y hy

def rawConverseOriginalTautological (G : DF) : Prop :=
  ∀ (z : CR) (v : TangentSpace IC z),
    @Eq ℝ ((G z).snd (mfderiv IC IE (fun u : CR => u.proj) (G z) (mfderiv IC IC G z v)))
      (z.snd (mfderiv IC IE (fun u : CR => u.proj) z v))

private theorem rawConverseOriginalTautological_implies (G : DF)
    (h : rawConverseOriginalTautological G) : NativeEulerPreservesTautological G := by
  intro z
  ext v
  exact h z v

theorem raw_hw03_original_actual_unique_base_and_literal_lift
    [FiniteDimensional ℝ E] [T2Space M] (G : DF) (h : rawConverseOriginalTautological G) :
    ∃! f : BF, ∀ z : CR, (G z).proj = f z.proj ∧
      G z = (⟨f z.proj,z.snd.comp (mfderiv IE IE f.symm (f z.proj))⟩ : CR) := by
  let hα := rawConverseOriginalTautological_implies G h
  let f := nativeEulerBaseDownDiffeomorph G hα
  refine ⟨f,?_,?_⟩
  · intro z
    exact ⟨(nativeEulerBaseDown_projection G hα z).symm,nativeEulerActualCotangentLift_of_alpha G hα z⟩
  · intro g hg
    exact nativeEulerActualBaseCotangentLift_base_unique g f
      (fun z => (hg z).2.symm.trans (nativeEulerActualCotangentLift_of_alpha G hα z))

theorem raw_hw03_original_literal_homogeneity_at_every_real_scalar
    [FiniteDimensional ℝ E] [T2Space M] (G : DF) (h : rawConverseOriginalTautological G)
    (z : CR) (r : ℝ) :
    let p : Fiber E := z.snd
    let q : Fiber E := (G z).snd
    G (⟨z.proj,r • p⟩ : CR) = (⟨(G z).proj,r • q⟩ : CR) :=
  nativeEulerFiberScale_commutes_all G (rawConverseOriginalTautological_implies G h) r z

#print axioms raw_actual_projection_has_local_section_and_differential_split
#print axioms raw_hw03_original_actual_unique_base_and_literal_lift
#print axioms raw_hw03_original_literal_homogeneity_at_every_real_scalar
