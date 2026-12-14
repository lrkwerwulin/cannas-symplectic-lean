import CannasHarness.Chapter24ActualSecondWindowLevel
import CannasHarness.Chapter24ActualFirstOrbitHausdorff

/-! Lift the same genuine residual group action to the literal
second zero level with its actual native atlas, using coadjoint
equivariance and the actual embedding. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSecondWindowResidualAction
open Ch24ActualFirstLevelOrbitChart Ch24ActualFirstOrbitSmoothAtlas Ch24NativeNormalResidualDual
open Ch24ActualFirstWindowResidualMomentFactor Ch24ActualFirstWindowResidualSmoothAction
open Ch24ActualFirstWindowResidualFreeRegular Ch24ActualSecondWindowLevel
open Ch24ActualEmbeddedAction Ch24ActualEquivariantGenerator Ch24ActualFirstOrbitHausdorff

variable {C D E H G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [N.Normal] [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  [ChartedSpace H (G ⧸ N)] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D H) (hN : IsClosed (N : Set G))

local notation "QG" => G ⧸ N
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N e.smoothInclusion
local notation "ν" => actualFirstWindowResidualMoment ψ w μ hm N e
local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "P" => NativeSecondWindowLevel ψ w μ hm N e
local notation "K₂" => NativeSecondWindowLevelModel C E H
local notation "IK₂" => 𝓘(ℝ,K₂)
local notation "i" => (Subtype.val : P → Q)
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N e.smoothInclusion hN
local notation "AM" => actualFirstOrbitIsManifold ψ w μ hm N e.smoothInclusion hN
local notation "γ" => actualFirstWindowResidualSmoothAction ψ w μ hm N e hN

/-- The point action is the genuine residual action on the same
class, and the zero proof follows from true coadjoint equivariance. -/
def actualSecondWindowResidualPoint (g : QG) (p : P) : P := by
  letI := AQ
  refine ⟨(γ).action g p.val,?_⟩
  ext X
  have h := actual_firstWindowResidualMoment_coadjoint_smoothAction ψ w μ hm N e hN g p.val X
  rw [p.property] at h
  exact h

local notation "a₀" => actualSecondWindowResidualPoint ψ w μ hm N e hN

variable (hψ : ψ.IsSymplectic w)

local notation "A₂" => actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
local notation "M₂" => actual_secondWindowLevel_isManifold ψ w μ hm N e hN hψ
local notation "geo" => actual_secondWindowLevel_inclusion_geometry ψ w μ hm N e hN hψ

/-- The original residual action lifted, jointly smooth in the
actual second level's previously constructed charts. -/
def actualSecondWindowResidualSmoothAction :
    letI := A₂
    SmoothAction H QG K₂ P := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  letI := A₂
  letI : IsManifold IK₂ ∞ P := M₂
  exact actual_embeddedSmoothActionLift i (geo).2.1 (geo).1 (fun p ↦ ((geo).2.2.2 p).1)
    γ a₀ (fun _ _ ↦ rfl)

local notation "δ" => actualSecondWindowResidualSmoothAction ψ w μ hm N e hN hψ

theorem actual_secondWindowResidualAction_inclusion (g : QG) (p : P) :
    letI := AQ
    letI := A₂
    i ((δ).action g p) = (γ).action g (i p) := rfl

theorem actual_secondWindowResidualAction_free (g : QG) (p : P) :
    letI := A₂
    (δ).action g p = p → g = 1 := by
  letI := AQ
  letI := A₂
  intro h
  exact actual_firstWindowResidualAction_free ψ w μ hm N e hN g p.val (congrArg i h)

theorem actual_secondWindowResidualAction_fixed_tangent (g : QG) (p : P) (u : K₂) :
    letI := AQ
    letI := A₂
    (mfderiv IK₂ IF i ((δ).action g p)) (mfderiv IK₂ IK₂ ((δ).action g) p u) =
      (mfderiv IF IF ((γ).action g) (i p)) (mfderiv IK₂ IF i p u) := by
  letI := AQ
  letI := A₂
  exact actual_embeddedAction_fixed_tangent i (geo).2.1 δ γ
    (actual_secondWindowResidualAction_inclusion ψ w μ hm N e hN hψ) g p u

/-- The same actual fundamental tangent, under the true differential
of the literal inclusion. -/
theorem actual_secondWindowResidualAction_generator (X : H) (p : P) :
    letI := AQ
    letI := A₂
    (mfderiv IK₂ IF i p) ((δ).fundamental X p) = (γ).fundamental X (i p) := by
  letI := AQ
  letI := A₂
  let φ : QG →* QG := MonoidHom.id QG
  have hφ : ContMDiff IH IH ∞ (φ : QG → QG) := contMDiff_id
  have hh := generatorDerivativeAlongEquivariantHom φ hφ δ γ i (geo).2.1
    (actual_secondWindowResidualAction_inclusion ψ w μ hm N e hN hψ) X p
  change _ = (γ).fundamental ((mfderiv IH IH (id : QG → QG) 1) X) (i p) at hh
  rw [mfderiv_id] at hh
  exact hh

/-- Proper graph of the genuine lifted action, without compactness
of the zero level or second countability of the ambient manifold. -/
theorem actual_secondWindowResidualAction_proper :
    letI := A₂
    IsProperMap (fun z : QG × P ↦ ((δ).action z.1 z.2,z.2)) := by
  letI := A₂
  letI : T2Space Q := actual_firstWindowOrbitQuotient_t2 ψ w μ hm N e.smoothInclusion hN
  letI : CompactSpace QG := inferInstance
  exact compact_parameter_actionGraph_proper (fun z : QG × P ↦ (δ).action z.1 z.2)
    (δ).smooth.continuous

#print axioms actualSecondWindowResidualPoint
#print axioms actualSecondWindowResidualSmoothAction
#print axioms actual_secondWindowResidualAction_inclusion
#print axioms actual_secondWindowResidualAction_free
#print axioms actual_secondWindowResidualAction_fixed_tangent
#print axioms actual_secondWindowResidualAction_generator
#print axioms actual_secondWindowResidualAction_proper
end CannasHarness.Smooth.Ch24ActualSecondWindowResidualAction

