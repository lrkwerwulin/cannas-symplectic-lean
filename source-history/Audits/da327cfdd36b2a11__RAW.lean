import CannasHarness.Chapter24ActualFirstLevelNormalAction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch24ActualFirstLevel
open CannasHarness.Smooth.Ch24ActualFirstLevelSubgroup
open CannasHarness.Smooth.Ch24ActualFirstLevelNormal
open CannasHarness.Smooth.Ch24NativeNormalResidualDual

namespace CannasRaw24FirstLevelActions

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]

theorem literalFirstLevelSubgroup
    (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (Subtype.val : N → G)) (hN : IsClosed (N : Set G)) :
    let dN : C →L[ℝ] D := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) (Subtype.val : N → G) (1 : N)
    let fN : M → C →L[ℝ] ℝ := fun x ↦ (μ x).comp dN
    let U := actualFirstWindowOpen ψ w μ hm
    let Z := {x : U // fN x.val = 0}
    let S := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (C →L[ℝ] ℝ)))
    let i : Z → M := fun p ↦ p.val.val
    letI : ChartedSpace S Z := actualFirstWindowLevelAtlas ψ w μ hm N hi
    ∃ a : SmoothAction C N S Z,
      (∀ n p, i (a.action n p) = ψ.action n.val (i p)) ∧
      (∀ n p, a.action n p = p → n = 1) ∧
      IsProperMap (fun p : N × Z ↦ (a.action p.1 p.2,p.2)) ∧
      (∀ n p v, (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,E) i (a.action n p))
          (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,S) (a.action n) p v) =
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action n.val) (i p)) (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,E) i p v)) ∧
      (∀ X p, (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,E) i p) (a.fundamental X p) =
        ψ.fundamental (dN X) (i p)) :=
  ⟨actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi,
    actual_firstLevel_subgroup_action_ambient ψ w μ hm N hi,
    actual_firstLevel_subgroup_action_free ψ w μ hm N hi,
    actual_firstLevel_subgroup_proper ψ w μ hm N hi hN,
    actual_firstLevel_subgroup_fixed_tangent ψ w μ hm N hi,
    actual_firstLevel_subgroup_generator ψ w μ hm N hi⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [N.Normal] [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]

theorem literalFirstLevelNormalFull (e : NativeNormalExactDifferential N C D F) :
    let dN : C →L[ℝ] D := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) (Subtype.val : N → G) (1 : N)
    let U := actualFirstWindowOpen ψ w μ hm
    let Z := {x : U // (μ x.val).comp dN = 0}
    let S := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (C →L[ℝ] ℝ)))
    let i : Z → M := fun p ↦ p.val.val
    letI : ChartedSpace S Z := actualFirstWindowLevelAtlas ψ w μ hm N e.smoothInclusion
    let aN : SmoothAction C N S Z := actualFirstLevelSubgroupSmoothAction ψ w μ hm N e.smoothInclusion
    ∃ a : SmoothAction D G S Z,
      (∀ g p, i (a.action g p) = ψ.action g (i p)) ∧
      (∀ n p, a.action (n : N).val p =
        aN.action n p) ∧
      (∀ g p, a.action g p = p → g = 1) ∧
      IsProperMap (fun p : G × Z ↦ (a.action p.1 p.2,p.2)) ∧
      (∀ g p v, (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,E) i (a.action g p))
          (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,S) (a.action g) p v) =
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) (i p)) (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,E) i p v)) ∧
      (∀ X p, (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,E) i p) (a.fundamental X p) =
        ψ.fundamental X (i p)) :=
  ⟨actualFirstLevelFullSmoothAction ψ w μ hm N e,
    actual_firstLevel_full_action_ambient ψ w μ hm N e,
    actual_firstLevel_full_restrict_subgroup ψ w μ hm N e,
    actual_firstLevel_full_action_free ψ w μ hm N e,
    actual_firstLevel_full_action_proper ψ w μ hm N e,
    actual_firstLevel_full_fixed_tangent ψ w μ hm N e,
    actual_firstLevel_full_generator ψ w μ hm N e⟩

#print axioms literalFirstLevelSubgroup
#print axioms literalFirstLevelNormalFull
end CannasRaw24FirstLevelActions
