import CannasHarness.Chapter24ActualDirectZeroLevel
import CannasHarness.Chapter24ActualEmbeddedActionLift
import CannasHarness.Chapter24ActualEquivariantGeneratorDerivative

/-! The original compact G acts genuinely, smoothly, freely and
properly on the exact original zero level of μ. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectZeroLevelAction
open Ch24ActualDirectZeroLevel Ch24ActualEmbeddedAction Ch24ActualEquivariantGenerator

variable {D E G M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (hFree : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)

local notation "P" => NativeDirectZeroLevel μ
local notation "S" => NativeDirectZeroLevelModel D E
local notation "j₀" => (Subtype.val : P → M)
local notation "IS" => 𝓘(ℝ,S)
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "A" => actualDirectZeroLevelAtlas ψ w μ hm hFree
local notation "geo" => actual_directZeroLevel_inclusion_geometry ψ w μ hm hFree

/-- The original point action, restricted by exact coadjoint
equivariance to the literal zero level of the original μ. -/
def actualDirectZeroLevelPoint (g : G) (p : P) : P := by
  refine ⟨ψ.action g p.val,?_⟩
  ext X
  have h := hm.equivariant g p.val X
  rw [p.property] at h
  exact h

local notation "a₀" => actualDirectZeroLevelPoint ψ w μ hm

/-- Through the actual embedded zero inclusion the actual action is
jointly C∞ in the already constructed native atlas. -/
def actualDirectZeroLevelSmoothAction :
    letI := A
    SmoothAction D G S P := by
  letI := A
  letI : IsManifold IS ∞ P := actual_directZeroLevel_isManifold ψ w μ hm hFree
  exact actual_embeddedSmoothActionLift j₀ (geo).2.1 (geo).1
    (fun p ↦ ((geo).2.2.2 p).1) ψ a₀ (fun _ _ ↦ rfl)

local notation "a" => actualDirectZeroLevelSmoothAction ψ w μ hm hFree

omit [CompactSpace G] [T2Space M] in
theorem actual_directZeroLevelAction_inclusion (g : G) (p : P) :
    letI := A
    j₀ ((a).action g p) = ψ.action g (j₀ p) := rfl

omit [CompactSpace G] [T2Space M] in
theorem actual_directZeroLevelAction_free (g : G) (p : P) :
    letI := A
    (a).action g p = p → g = 1 := by
  letI := A
  intro h
  exact hFree p.val p.property g (congrArg j₀ h)

omit [CompactSpace G] [T2Space M] in
theorem actual_directZeroLevelAction_fixed_tangent (g : G) (p : P) (v : S) :
    letI := A
    (mfderiv IS IE j₀ ((a).action g p)) (mfderiv IS IS ((a).action g) p v) =
      (mfderiv IE IE (ψ.action g) (j₀ p)) (mfderiv IS IE j₀ p v) := by
  letI := A
  exact actual_embeddedAction_fixed_tangent j₀ (geo).2.1 a ψ
    (actual_directZeroLevelAction_inclusion ψ w μ hm hFree) g p v

omit [CompactSpace G] [T2Space M] in
theorem actual_directZeroLevelAction_generator (X : D) (p : P) :
    letI := A
    (mfderiv IS IE j₀ p) ((a).fundamental X p) = ψ.fundamental X (j₀ p) := by
  letI := A
  have h := generatorDerivativeAlongEquivariantHom (MonoidHom.id G)
    (show ContMDiff ID ID ∞ id from contMDiff_id) a ψ j₀ (geo).2.1
    (actual_directZeroLevelAction_inclusion ψ w μ hm hFree) X p
  change (mfderiv IS IE j₀ p) ((a).fundamental X p) =
    ψ.fundamental (mfderiv ID ID id (1 : G) X) (j₀ p) at h
  rw [mfderiv_id] at h
  exact h

/-- Properness of the actual original action graph without
compactness of the original level or any second-countability. -/
theorem actual_directZeroLevelAction_proper :
    letI := A
    IsProperMap (fun z : G × P ↦ ((a).action z.1 z.2,z.2)) := by
  letI := A
  exact compact_parameter_actionGraph_proper (fun z : G × P ↦ (a).action z.1 z.2)
    (a).smooth.continuous

#print axioms actualDirectZeroLevelPoint
#print axioms actualDirectZeroLevelSmoothAction
#print axioms actual_directZeroLevelAction_inclusion
#print axioms actual_directZeroLevelAction_free
#print axioms actual_directZeroLevelAction_fixed_tangent
#print axioms actual_directZeroLevelAction_generator
#print axioms actual_directZeroLevelAction_proper
end CannasHarness.Smooth.Ch24ActualDirectZeroLevelAction

