import CannasHarness.Chapter24ActualFirstOrbitEventualSection
import CannasHarness.Chapter24ActualNormalGroupQuotientSection

/-! The actual residual action on the same restricted first
quotient is jointly smooth, by the two genuine local sections. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstWindowResidualSmoothAction

open Ch24ActualFirstOrbitEventualSection Ch24ActualNormalGroupQuotientSection
open Ch24ActualFirstOrbitProjectionSmooth

open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualFirstOrbitLocalSection

open Ch24ActualFirstOrbitResidualAction

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelNormal
open Ch24ActualFirstLevelOrbitChart Ch24ActualOrbitPatchProjection Ch24NativeNormalResidualDual
open Ch22OrbitStabilizer Ch30ActualSliceLevelAtlas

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
  (e : NativeNormalExactDifferential N C D H)

local notation "hi" => e.smoothInclusion
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "α" => actualFirstLevelFullSmoothAction ψ w μ hm N e
local notation "β" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "q" => actualFirstLevelOrbitProjection ψ w μ hm N hi

variable (hN : IsClosed (N : Set G))

local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN
local notation "O" => actualFirstOrbitSectionDomain ψ w μ hm N hi hN

local notation "ID" => 𝓘(ℝ,D)
local notation "IH" => 𝓘(ℝ,H)
local notation "QG" => G ⧸ N
local notation "pG" => (QuotientGroup.mk : G → QG)
local notation "act" => actualFirstWindowResidualOrbitAction ψ w μ hm N e

/-- At an arbitrary pair in the genuine product of quotient spaces,
lift both variables via their true local sections. The actual given
upstairs action is already jointly smooth on the actual first window. -/
theorem actual_firstWindowResidualOrbitAction_smooth :
    letI := AQ
    letI : MulAction QG Q := act
    ContMDiff (ModelWithCorners.prod IH IF) IF ∞ (fun z : QG × Q ↦ z.1 • z.2) := by
  letI := A
  letI := AQ
  letI : MulAction QG Q := act
  intro z
  obtain ⟨sG,hsG,hG⟩ := actual_normalGroupQuotient_localSection N e z.1
  obtain ⟨sL,hsL,hL⟩ := actual_firstWindowOrbitProjection_eventualSection ψ w μ hm N hi hN z.2
  let S : QG × Q → G × L := Prod.map sG sL
  have hS : ContMDiffAt (ModelWithCorners.prod IH IF) (ModelWithCorners.prod ID IK) ∞ S z :=
    (hsG.comp z contMDiffAt_fst).prodMk (hsL.comp z contMDiffAt_snd)
  let f : G × L → L := fun a ↦ (α).action a.1 a.2
  have hf : ContMDiff (ModelWithCorners.prod ID IK) IK ∞ f := (α).smooth
  have hq := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  have hcomp : ContMDiffAt (ModelWithCorners.prod IH IF) IF ∞ (q ∘ f ∘ S) z :=
    hq.contMDiffAt.comp z (hf.contMDiffAt.comp z hS)
  apply hcomp.congr_of_eventuallyEq
  have hgT : Tendsto (Prod.fst : QG × Q → QG) (𝓝 z) (𝓝 z.1) :=
    continuous_fst.continuousAt
  have hlT : Tendsto (Prod.snd : QG × Q → Q) (𝓝 z) (𝓝 z.2) :=
    continuous_snd.continuousAt
  filter_upwards [hgT.eventually hG,hlT.eventually hL] with x hxG hxL
  have hgEq : pG (sG x.1) = x.1 := hxG
  have hlEq : q (sL x.2) = x.2 := hxL
  have hρ := actual_firstWindowResidualOrbitAction_mk ψ w μ hm N e (sG x.1) (sL x.2)
  rw [hgEq,hlEq] at hρ
  exact hρ

/-- Package the already defined actual residual action without
changing either model, action values, or quotient carrier. -/
def actualFirstWindowResidualSmoothAction :
    letI := AQ
    SmoothAction H QG F Q := by
  letI := AQ
  letI : MulAction QG Q := act
  exact ⟨fun a x ↦ a • x,one_smul QG,mul_smul,
    actual_firstWindowResidualOrbitAction_smooth ψ w μ hm N e hN⟩

theorem actual_firstWindowResidualSmoothAction_mk (g : G) (x : L) :
    letI := A
    letI := AQ
    (actualFirstWindowResidualSmoothAction ψ w μ hm N e hN).action (pG g) (q x) =
      q ((α).action g x) :=
  actual_firstWindowResidualOrbitAction_mk ψ w μ hm N e g x

#print axioms actual_firstWindowResidualOrbitAction_smooth
#print axioms actualFirstWindowResidualSmoothAction
#print axioms actual_firstWindowResidualSmoothAction_mk
end CannasHarness.Smooth.Ch24ActualFirstWindowResidualSmoothAction
