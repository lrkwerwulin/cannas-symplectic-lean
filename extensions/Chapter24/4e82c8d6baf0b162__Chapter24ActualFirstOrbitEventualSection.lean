import CannasHarness.Chapter24ActualFirstOrbitLocalSection
import CannasHarness.Chapter24ActualFirstOrbitResidualContinuous

/-! Totalize the real level quotient's actual sections only so they
may be used in a smooth-at descent argument. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitEventualSection

open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualFirstOrbitLocalSection

open Ch24ActualFirstOrbitResidualAction

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelNormal
open Ch24ActualFirstLevelOrbitChart Ch24ActualOrbitPatchProjection Ch24NativeNormalResidualDual
open Ch22OrbitStabilizer Ch30ActualSliceLevelAtlas

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))

local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "β" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "q" => actualFirstLevelOrbitProjection ψ w μ hm N hi

variable (hN : IsClosed (N : Set G))

local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN
local notation "O" => actualFirstOrbitSectionDomain ψ w μ hm N hi hN

/-- The actual first projection's smooth local section on its
original source is smoothly totalized at the basepoint, without
any global smoothness claim. -/
theorem actual_firstWindowOrbitProjection_eventualSectionThrough (x : L) :
    letI := A
    letI := AQ
    ∃ s : Q → L, s (q x) = x ∧ ContMDiffAt IF IK ∞ s (q x) ∧
      q ∘ s =ᶠ[𝓝 (q x)] id := by
  letI := A
  letI := AQ
  obtain ⟨z,s,hz,hz₀,hsEq,hs⟩ := actual_firstOrbitProjection_localSectionThrough ψ w μ hm N hi hN x
  let i : O x → Q := Subtype.val
  have hiO : Injective i := Subtype.val_injective
  let t : Q → L := Function.extend i s (fun _ ↦ x)
  have hval : t ∘ i = s := funext (hiO.extend_apply s (fun _ ↦ x))
  have hsm : ContMDiff IF IK ∞ (t ∘ i) := hval.symm ▸ hs
  have hAt : ContMDiffAt IF IK ∞ t z.val := contMDiffAt_subtype_iff.mp (hsm z)
  have hT : t z.val = s z := hiO.extend_apply s (fun _ ↦ x) z
  have hmem : q x ∈ (O x : Set Q) := hz ▸ z.property
  refine ⟨t,hz ▸ hT.trans hz₀,hz ▸ hAt,?_⟩
  filter_upwards [(O x).isOpen.mem_nhds hmem] with y hy
  have hTy : t y = s (⟨y,hy⟩ : O x) := hiO.extend_apply s (fun _ ↦ x) (⟨y,hy⟩ : O x)
  change q (t y) = y
  rw [hTy]
  exact hsEq ⟨y,hy⟩

theorem actual_firstWindowOrbitProjection_eventualSection (y : Q) :
    letI := A
    letI := AQ
    ∃ s : Q → L, ContMDiffAt IF IK ∞ s y ∧ q ∘ s =ᶠ[𝓝 y] id := by
  letI := A
  letI := AQ
  obtain ⟨x,rfl⟩ := (actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective y
  obtain ⟨s,_,hs,hq⟩ := actual_firstWindowOrbitProjection_eventualSectionThrough ψ w μ hm N hi hN x
  exact ⟨s,hs,hq⟩

#print axioms actual_firstWindowOrbitProjection_eventualSectionThrough
#print axioms actual_firstWindowOrbitProjection_eventualSection
end CannasHarness.Smooth.Ch24ActualFirstOrbitEventualSection
