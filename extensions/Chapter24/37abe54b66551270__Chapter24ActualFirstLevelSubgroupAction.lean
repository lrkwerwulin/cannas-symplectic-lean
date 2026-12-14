import CannasHarness.Chapter24ActualEmbeddedActionLift
import CannasHarness.Chapter24ActualEquivariantGeneratorDerivative

/-! Cannas §24.3 b010: the actual subgroup acts natively smoothly,
freely and, when closed in compact G, properly on the same first level
with its previously constructed atlas. No quotient is installed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelSubgroup

open Ch24ActualFirstLevel Ch24ActualFirstRegular Ch24ActualCompactFreeRegular
open Ch24ActualOpenLevel Ch24NativeMomentRestriction Ch24ActualEmbeddedAction
open Ch24ActualEquivariantGenerator Ch30ActualSliceLevelAtlas

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)

local notation "W" => actualFirstWindowOpen ψ w μ hm
local notation "IC" => 𝓘(ℝ,C)
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)

theorem actual_firstWindow_preserved (g : G) (x : W) : ψ.action g x.val ∈ (W : Set M) :=
  ⟨originalMoment_regular_translate ψ w μ hm g x.val x.property.1,
    actualFreeLocus_translate ψ g x.val x.property.2⟩

variable (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))

local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "μN" => restrictedMoment (C := C) N.subtype μ
local notation "j" => actualOpenLevelInclusion W μN 0
local notation "ψN" => restrictedSmoothAction (C := C) N.subtype hi ψ

/-- Literal point action: apply the original action by the actual
subgroup element and keep the verified original window and zero proofs. -/
def actualFirstLevelSubgroupPoint (n : N) (p : L) : L := by
  let x := p.val.val
  have h₀ : μN (ψ.action n.val x) = 0 := by
    ext X
    have hmN := restrictedMoment_isMomentMap N.subtype ψ μ hi w hm
    have h : μN (ψ.action n.val x) X = μN x (adjointAtOne (D := C) n⁻¹ X) :=
      hmN.equivariant n x X
    rw [show μN x = 0 from p.property] at h
    exact h
  exact ⟨⟨ψ.action n.val x,actual_firstWindow_preserved ψ w μ hm n.val p.val⟩,h₀⟩

local notation "α₀" => actualFirstLevelSubgroupPoint ψ w μ hm N hi

omit [FiniteDimensional ℝ C] in
theorem actual_firstLevel_subgroup_point_ambient (n : N) (p : L) :
    j (α₀ n p) = ψ.action n.val (j p) := rfl

local notation "GEO" => actual_firstWindowLevel_geometry ψ w μ hm N hi
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi

/-- The same literal point action with the jointly smooth structure
on the same atlas. Normality or quotient differential is not required. -/
def actualFirstLevelSubgroupSmoothAction :
    letI := A
    SmoothAction C N K L := by
  letI := A
  letI : IsManifold IK ∞ L := (GEO).1
  exact actual_embeddedSmoothActionLift j (GEO).2.2.1 (GEO).2.1
    (fun p ↦ ((GEO).2.2.2.2 p).1) ψN α₀
    (actual_firstLevel_subgroup_point_ambient ψ w μ hm N hi)

local notation "α" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi

theorem actual_firstLevel_subgroup_action_ambient (n : N) (p : L) :
    letI := A
    j ((α).action n p) = ψ.action n.val (j p) := rfl

theorem actual_firstLevel_subgroup_action_free (n : N) (p : L) :
    letI := A
    (α).action n p = p → n = 1 := by
  letI := A
  intro h
  have hFix : ψ.action n.val (j p) = j p := congrArg j h
  exact Subtype.ext (p.val.property.2 n.val hFix)

/-- The genuine base-tangent derivative is compatible with inclusion. -/
theorem actual_firstLevel_subgroup_fixed_tangent (n : N) (p : L) (v : K) :
    letI := A
    (mfderiv IK IE j ((α).action n p)) (mfderiv IK IK ((α).action n) p v) =
      (mfderiv IE IE (ψ.action n.val) (j p)) (mfderiv IK IE j p v) := by
  letI := A
  exact actual_embeddedAction_fixed_tangent j (GEO).2.2.1 α ψN
    (actual_firstLevel_subgroup_action_ambient ψ w μ hm N hi) n p v

/-- The actual lifted generator is related by the true di of the
original subgroup inclusion, on the same regular level. -/
theorem actual_firstLevel_subgroup_generator (X : C) (p : L) :
    letI := A
    (mfderiv IK IE j p) ((α).fundamental X p) =
      ψ.fundamental ((mfderiv IC ID (Subtype.val : N → G) (1 : N)) X) (j p) := by
  letI := A
  exact generatorDerivativeAlongEquivariantHom N.subtype hi α ψ j (GEO).2.2.1
    (actual_firstLevel_subgroup_action_ambient ψ w μ hm N hi) X p

/-- The literal action graph into L×L is proper; neither the level
nor a prospective quotient is assumed compact. -/
theorem actual_firstLevel_subgroup_proper (hN : IsClosed (N : Set G)) :
    letI := A
    IsProperMap (fun p : N × L ↦ ((α).action p.1 p.2,p.2)) := by
  letI := A
  letI : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  exact compact_parameter_actionGraph_proper (fun p : N × L ↦ (α).action p.1 p.2) (α).smooth.continuous

#print axioms actual_firstWindow_preserved
#print axioms actual_firstLevel_subgroup_action_ambient
#print axioms actual_firstLevel_subgroup_action_free
#print axioms actual_firstLevel_subgroup_fixed_tangent
#print axioms actual_firstLevel_subgroup_generator
#print axioms actual_firstLevel_subgroup_proper
end CannasHarness.Smooth.Ch24ActualFirstLevelSubgroup
