import CannasHarness.Chapter24ActualDirectZeroLevel
import CannasHarness.Chapter24ActualSecondWindowLevel
import CannasHarness.Chapter30ActualNativeEmbeddedCorestriction

/-! The actual original zero level embeds in the existing first
window level and maps smoothly onto the same residual zero subtype
via the actual first orbit projection. No comparison of orbit
quotients or supplied whole-level reduction is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectToResidualZero
open Ch24ActualDirectZeroLevel Ch24ActualFirstLevel Ch24ActualOpenLevel Ch24NativeMomentRestriction
open Ch24ActualFirstLevelOrbitChart Ch24ActualFirstOrbitSmoothAtlas Ch24NativeNormalResidualDual
open Ch24ActualFirstWindowResidualMomentFactor Ch24ActualSecondWindowLevel
open Ch24ActualFirstOrbitProjectionSmooth Ch30ActualSliceLevelAtlas Ch30NativeChern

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
  (hFree : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)

local notation "Z₀" => NativeDirectZeroLevel μ
local notation "S" => NativeDirectZeroLevelModel D E
local notation "IS" => 𝓘(ℝ,S)
local notation "IE" => 𝓘(ℝ,E)
local notation "j₀" => (Subtype.val : Z₀ → M)
local notation "A₀" => actualDirectZeroLevelAtlas ψ w μ hm hFree
local notation "G₀" => actual_directZeroLevel_inclusion_geometry ψ w μ hm hFree

local notation "hi" => e.smoothInclusion
local notation "W" => actualFirstWindowOpen ψ w μ hm
local notation "μN" => restrictedMoment (C := C) N.subtype μ
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "A₁" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "G₁" => actual_firstWindowLevel_geometry ψ w μ hm N hi
local notation "j₁" => actualOpenLevelInclusion W μN 0

/-- Send the original point to the very same point in the first
level. Its two actual subtype proofs are derived from original
freeness and the zero equation. -/
def actualDirectToFirstWindowLevel (p : Z₀) : L := by
  have hpW : p.val ∈ (W : Set M) :=
    ⟨actual_directZeroLevel_rank ψ w μ hm hFree p,hFree p.val p.property⟩
  have hN₀ : μN p.val = 0 := by
    change (μ p.val).comp (restrictionIdentityDerivative (C := C) (D := D) N.subtype) = 0
    rw [p.property,ContinuousLinearMap.zero_comp]
  exact ⟨⟨p.val,hpW⟩,hN₀⟩

local notation "k" => actualDirectToFirstWindowLevel (C := C) ψ w μ hm N hFree

omit [FiniteDimensional ℝ C] [N.Normal] [LieGroup 𝓘(ℝ,C) ∞ N] in
theorem actual_directToFirstWindowLevel_ambient : j₁ ∘ k = j₀ := rfl

omit [FiniteDimensional ℝ C] [N.Normal] [LieGroup 𝓘(ℝ,C) ∞ N] in
theorem actual_directToFirstWindowLevel_embedding : IsEmbedding k := by
  exact (IsEmbedding.of_comp_iff (actual_openLevel_inclusion_embedding W μN 0)).mp
    (show IsEmbedding (j₁ ∘ k) from IsEmbedding.subtypeVal)

omit [FiniteDimensional ℝ H] [N.Normal] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)] in
theorem actual_directToFirstWindowLevel_smooth :
    letI := A₀
    letI := A₁
    ContMDiff IS IK ∞ k := by
  letI := A₀
  letI := A₁
  letI : IsManifold IK ∞ L := (G₁).1
  have hr : range j₀ ⊆ range j₁ := by
    rintro _ ⟨p,rfl⟩
    exact ⟨k p,rfl⟩
  obtain ⟨f,hf,he⟩ := book_native_embedded_corestriction j₁ (G₁).2.2.1
    (fun p ↦ ((G₁).2.2.2.2 p).1) (G₁).2.1 j₀ (G₀).2.1 hr
  have hk : f = k := funext (fun p ↦ (G₁).2.1.injective (he p))
  exact hk ▸ hf

omit [FiniteDimensional ℝ H] [N.Normal] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)] in
theorem actual_directToFirstWindowLevel_tangent (p : Z₀) :
    letI := A₀
    letI := A₁
    ((mfderiv IK IE j₁ (k p) : K →L[ℝ] E).comp (mfderiv IS IK k p)) =
      (mfderiv IS IE j₀ p : S →L[ℝ] E) := by
  letI := A₀
  letI := A₁
  have hk := actual_directToFirstWindowLevel_smooth ψ w μ hm N e hFree
  have H₀ := mfderiv_comp (I := IS) (I' := IK) (I'' := IE) p
    ((G₁).2.2.1.mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp))
  rw [actual_directToFirstWindowLevel_ambient (C := C) ψ w μ hm N hFree] at H₀
  exact H₀.symm

variable (hN : IsClosed (N : Set G)) (hψ : ψ.IsSymplectic w)

local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN
local notation "AM" => actualFirstOrbitIsManifold ψ w μ hm N hi hN
local notation "q" => actualFirstLevelOrbitProjection ψ w μ hm N hi
local notation "ν" => actualFirstWindowResidualMoment ψ w μ hm N e

local notation "Z" => NativeSecondWindowLevel ψ w μ hm N e
local notation "K₂" => NativeSecondWindowLevelModel C E H
local notation "IK₂" => 𝓘(ℝ,K₂)
local notation "A₂" => actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
local notation "G₂" => actual_secondWindowLevel_inclusion_geometry ψ w μ hm N e hN hψ
local notation "i" => (Subtype.val : Z → Q)

/-- Literally the original first quotient on the same point, with
its actual residual-zero certificate. -/
def actualDirectToResidualZero (p : Z₀) : Z :=
  ⟨q (k p),(actual_firstWindowResidualMoment_zero_iff ψ w μ hm N e (k p)).mpr p.property⟩

local notation "t" => actualDirectToResidualZero ψ w μ hm N e hFree

theorem actual_directToResidualZero_projection : i ∘ t = q ∘ k := rfl

theorem actual_directToResidualZero_surjective : Surjective t := by
  letI := A₁
  intro z
  obtain ⟨x,hx⟩ := (actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective z.val
  have hν : ν (q x) = 0 := by rw [hx]; exact z.property
  have hμ : μ (j₁ x) = 0 := (actual_firstWindowResidualMoment_zero_iff ψ w μ hm N e x).mp hν
  let p : Z₀ := ⟨j₁ x,hμ⟩
  have he : k p = x := (G₁).2.1.injective rfl
  refine ⟨p,Subtype.ext ?_⟩
  change q (k p) = z.val
  exact (congrArg q he).trans hx

/-- Corestriction of the smooth actual first projection through the
actual second-level embedded immersion. No smoothness assumption
about this comparison map is inserted. -/
theorem actual_directToResidualZero_smooth :
    letI := A₀
    letI := A₂
    ContMDiff IS IK₂ ∞ t := by
  letI := A₀
  letI := A₁
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  letI := A₂
  letI : IsManifold IK₂ ∞ Z := actual_secondWindowLevel_isManifold ψ w μ hm N e hN hψ
  have hq := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  have hk := actual_directToFirstWindowLevel_smooth ψ w μ hm N e hFree
  have hqk : ContMDiff IS IF ∞ (q ∘ k) := hq.comp hk
  have hR : range (q ∘ k) ⊆ range i := by
    rintro _ ⟨p,rfl⟩
    exact ⟨t p,rfl⟩
  obtain ⟨f,hf,he⟩ := book_native_embedded_corestriction i (G₂).2.1
    (fun p ↦ ((G₂).2.2.2 p).1) (G₂).1 (q ∘ k) hqk hR
  have ht : f = t := funext (fun p ↦ (G₂).1.injective (he p))
  exact ht ▸ hf

#print axioms actualDirectToFirstWindowLevel
#print axioms actual_directToFirstWindowLevel_ambient
#print axioms actual_directToFirstWindowLevel_embedding
#print axioms actual_directToFirstWindowLevel_smooth
#print axioms actual_directToFirstWindowLevel_tangent
#print axioms actualDirectToResidualZero
#print axioms actual_directToResidualZero_projection
#print axioms actual_directToResidualZero_surjective
#print axioms actual_directToResidualZero_smooth
end CannasHarness.Smooth.Ch24ActualDirectToResidualZero

