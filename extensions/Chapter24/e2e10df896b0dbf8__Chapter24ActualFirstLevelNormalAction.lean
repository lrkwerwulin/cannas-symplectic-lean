import CannasHarness.Chapter24ActualFirstLevelSubgroupAction

/-! Cannas §24.3 b010: the full group acts on the same actual first
level under the verified native normal moment-zero preservation.
Its restriction to the actual subgroup is the already lifted action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelNormal

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup
open Ch24ActualOpenLevel Ch24NativeMomentRestriction Ch24ActualEmbeddedAction
open Ch24ActualEquivariantGenerator Ch30ActualSliceLevelAtlas
open Ch24NativeNormalResidualDual

variable {C D E F G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [N.Normal] [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D F)

local notation "W" => actualFirstWindowOpen ψ w μ hm
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "μN" => restrictedMoment (C := C) N.subtype μ
local notation "j" => actualOpenLevelInclusion W μN 0
local notation "hI" => e.smoothInclusion

/-- True point action by the original full group. The invariant
original window and normal first-zero invariant set are unchanged. -/
def actualFirstLevelFullPoint (g : G) (p : L) : L :=
  ⟨⟨ψ.action g p.val.val,actual_firstWindow_preserved ψ w μ hm g p.val⟩,
    firstMomentZero_preserved N e ψ w μ hm g p.val.val p.property⟩

local notation "α₀" => actualFirstLevelFullPoint ψ w μ hm N e

omit [FiniteDimensional ℝ C] [LieGroup 𝓘(ℝ,C) ∞ N] in
theorem actual_firstLevel_full_point_ambient (g : G) (p : L) :
    j (α₀ g p) = ψ.action g (j p) := rfl

local notation "GEO" => actual_firstWindowLevel_geometry ψ w μ hm N hI
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hI

/-- Joint smoothness on the SAME previously installed level atlas,
deduced by true ambient corestriction. -/
def actualFirstLevelFullSmoothAction :
    letI := A
    SmoothAction D G K L := by
  letI := A
  letI : IsManifold IK ∞ L := (GEO).1
  exact actual_embeddedSmoothActionLift j (GEO).2.2.1 (GEO).2.1
    (fun p ↦ ((GEO).2.2.2.2 p).1) ψ α₀
    (actual_firstLevel_full_point_ambient ψ w μ hm N e)

local notation "α" => actualFirstLevelFullSmoothAction ψ w μ hm N e
local notation "β" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hI

theorem actual_firstLevel_full_action_ambient (g : G) (p : L) :
    letI := A
    j ((α).action g p) = ψ.action g (j p) := rfl

/-- Exact match with the already lifted actual subgroup action. -/
theorem actual_firstLevel_full_restrict_subgroup (n : N) (p : L) :
    letI := A
    (α).action n.val p = (β).action n p :=
  (GEO).2.1.injective rfl

theorem actual_firstLevel_full_action_free (g : G) (p : L) :
    letI := A
    (α).action g p = p → g = 1 :=
  fun h ↦ p.val.property.2 g (congrArg j h)

theorem actual_firstLevel_full_action_proper :
    letI := A
    IsProperMap (fun p : G × L ↦ ((α).action p.1 p.2,p.2)) := by
  letI := A
  exact compact_parameter_actionGraph_proper (fun p : G × L ↦ (α).action p.1 p.2) (α).smooth.continuous

theorem actual_firstLevel_full_fixed_tangent (g : G) (p : L) (v : K) :
    letI := A
    (mfderiv IK IE j ((α).action g p)) (mfderiv IK IK ((α).action g) p v) =
      (mfderiv IE IE (ψ.action g) (j p)) (mfderiv IK IE j p v) := by
  letI := A
  exact actual_embeddedAction_fixed_tangent j (GEO).2.2.1 α ψ
    (actual_firstLevel_full_action_ambient ψ w μ hm N e) g p v

theorem actual_firstLevel_full_generator (X : D) (p : L) :
    letI := A
    (mfderiv IK IE j p) ((α).fundamental X p) = ψ.fundamental X (j p) := by
  letI := A
  have h := generatorDerivativeAlongEquivariantHom (MonoidHom.id G)
    (show ContMDiff ID ID ∞ id from contMDiff_id) α ψ j (GEO).2.2.1
    (actual_firstLevel_full_action_ambient ψ w μ hm N e) X p
  change (mfderiv IK IE j p) ((α).fundamental X p) =
    ψ.fundamental (mfderiv ID ID id (1 : G) X) (j p) at h
  rw [mfderiv_id] at h
  exact h

#print axioms actual_firstLevel_full_action_ambient
#print axioms actual_firstLevel_full_restrict_subgroup
#print axioms actual_firstLevel_full_action_free
#print axioms actual_firstLevel_full_action_proper
#print axioms actual_firstLevel_full_fixed_tangent
#print axioms actual_firstLevel_full_generator
end CannasHarness.Smooth.Ch24ActualFirstLevelNormal
