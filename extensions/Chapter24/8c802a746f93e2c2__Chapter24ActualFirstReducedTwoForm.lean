import CannasHarness.Chapter24ActualFirstOrbitBasicComparisons

/-! A genuine continuous alternating two-tensor at each point of
the original quotient, uniquely characterized by true pullback. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstReducedTwoForm

open Ch24ActualFirstOrbitProjectionSurjective Ch24ActualFirstOrbitBasicComparisons

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstLevelOrbitChart
open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualOrbitProjectionCoordinates Ch30ActualSliceLevelAtlas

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
  (hN : IsClosed (N : Set G))

local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "aN" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "π₀" => actualFirstLevelOrbitProjection ψ w μ hm N hi
local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "c" => actualFirstOrbitCommonChart ψ w μ hm N hi hN
local notation "AP" => actualFirstOrbitAtlasPatch ψ w μ hm N hi hN
local notation "Euc" => actualFirstOrbitEuclideanEquiv ψ w μ hm N hi
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN

local notation "Ω" => actualFirstLevelForm ψ w μ hm N hi
local notation "dp" => actualFirstOrbitDifferential ψ w μ hm N hi hN

def actualFirstOrbitRepresentative (y : Q) : L :=
  Classical.choose ((actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective y)

local notation "r" => actualFirstOrbitRepresentative ψ w μ hm N hi

theorem actual_firstOrbitRepresentative_projection (y : Q) : π₀ (r y) = y :=
  Classical.choose_spec ((actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective y)

theorem actual_firstOrbitDifferential_rightInverse_exists (p : L) :
    ∃ t : F →L[ℝ] K, (dp p).comp t = ContinuousLinearMap.id ℝ F :=
  (dp p).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (actual_firstOrbitProjection_mfderiv_surjective ψ w μ hm N hi hN p))

def actualFirstOrbitTangentLift (p : L) : F →L[ℝ] K :=
  Classical.choose (actual_firstOrbitDifferential_rightInverse_exists ψ w μ hm N hi hN p)

local notation "T" => actualFirstOrbitTangentLift ψ w μ hm N hi hN

theorem actual_firstOrbitTangentLift_rightInverse (p : L) (v : F) : dp p (T p v) = v := by
  have h := Classical.choose_spec (actual_firstOrbitDifferential_rightInverse_exists ψ w μ hm N hi hN p)
  exact DFunLike.congr_fun h v

/-- Define the tensor without postulating any descent. Although
the chosen right inverse need not be smooth, the algebraic value
is independent of all choices by the preceding original-orbit comparison. -/
def actualFirstReducedTwoForm :
    letI := AQ
    Form F Q 2 := by
  letI := A
  letI := AQ
  exact fun y ↦ (Ω (r y)).compContinuousLinearMap (T (r y))

local notation "ω₁" => actualFirstReducedTwoForm ψ w μ hm N hi hN

theorem actual_firstReducedTwoForm_value_onRepresentative (hψ : ψ.IsSymplectic w)
    (y : Q) (p : L) (hy : π₀ p = y) (U V : F) (u v : K)
    (hu : dp p u = U) (hv : dp p v = V) :
    letI := A
    letI := AQ
    ω₁ y ![U,V] = Ω p ![u,v] := by
  letI := A
  letI := AQ
  let p₀ := r y
  have hp₀ : π₀ p₀ = y := actual_firstOrbitRepresentative_projection ψ w μ hm N hi y
  have h₁ : dp p₀ (T p₀ U) = dp p u :=
    (actual_firstOrbitTangentLift_rightInverse ψ w μ hm N hi hN p₀ U).trans hu.symm
  have h₂ : dp p₀ (T p₀ V) = dp p v :=
    (actual_firstOrbitTangentLift_rightInverse ψ w μ hm N hi hN p₀ V).trans hv.symm
  change Ω p₀ (fun i ↦ T p₀ (![U,V] i)) = Ω p ![u,v]
  have hh : (fun i ↦ T p₀ (![U,V] i)) = ![T p₀ U,T p₀ V] := by
    funext i
    fin_cases i <;> rfl
  rw [hh]
  exact actual_firstOrbit_originalTwoTensor_lifts_eq ψ w μ hm N hi hN hψ p₀ p
    (hp₀.trans hy.symm) (T p₀ U) (T p₀ V) u v h₁ h₂

/-- Literal tensor pullback by the actual quotient constructor. -/
theorem actual_firstReducedTwoForm_pullback (hψ : ψ.IsSymplectic w) :
    letI := A
    letI := AQ
    Form.pullback π₀ ω₁ = Ω := by
  letI := A
  letI := AQ
  funext p
  apply ContinuousAlternatingMap.ext
  intro vs
  have h := actual_firstReducedTwoForm_value_onRepresentative ψ w μ hm N hi hN hψ
    (π₀ p) p rfl (dp p (vs 0)) (dp p (vs 1)) (vs 0) (vs 1) rfl rfl
  change ω₁ (π₀ p) (fun i ↦ dp p (vs i)) = Ω p vs
  have hx : (fun i ↦ dp p (vs i)) = ![dp p (vs 0),dp p (vs 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hx,h]
  exact congrArg (Ω p) (Ch24ActualBasicTwoTensorLinear.native_twoVector_pair_eta vs)

/-- Pullback by the original quotient detects equality of two-tensors.
This is actual representative surjectivity and actual tangent surjectivity. -/
theorem actual_firstOrbit_pullback_twoForms_injective :
    letI := A
    letI := AQ
    Injective (Form.pullback π₀ : Form F Q 2 → Form K L 2) := by
  letI := A
  letI := AQ
  intro ξ ζ h
  funext y
  apply ContinuousAlternatingMap.ext
  intro vs
  let p := r y
  have hp : π₀ p = y := actual_firstOrbitRepresentative_projection ψ w μ hm N hi y
  have h' := congrArg (fun η : Form K L 2 ↦ η p (fun i ↦ T p (vs i))) h
  change ξ (π₀ p) (fun i ↦ dp p (T p (vs i))) = ζ (π₀ p) (fun i ↦ dp p (T p (vs i))) at h'
  have hv : (fun i ↦ dp p (T p (vs i))) = vs :=
    funext (fun i ↦ actual_firstOrbitTangentLift_rightInverse ψ w μ hm N hi hN p (vs i))
  rwa [hv,hp] at h'

/-- No assumption of quotient tensor existence or smoothness:
the exact equation has a unique solution on the original quotient. -/
theorem actual_firstReducedTwoForm_existsUnique (hψ : ψ.IsSymplectic w) :
    letI := A
    letI := AQ
    ∃! η : Form F Q 2, Form.pullback π₀ η = Ω := by
  letI := A
  letI := AQ
  have h := actual_firstReducedTwoForm_pullback ψ w μ hm N hi hN hψ
  exact ⟨ω₁,h,fun η hη ↦ (actual_firstOrbit_pullback_twoForms_injective ψ w μ hm N hi hN)
    (hη.trans h.symm)⟩

#print axioms actual_firstOrbitRepresentative_projection
#print axioms actual_firstOrbitTangentLift_rightInverse
#print axioms actual_firstReducedTwoForm_value_onRepresentative
#print axioms actual_firstReducedTwoForm_pullback
#print axioms actual_firstOrbit_pullback_twoForms_injective
#print axioms actual_firstReducedTwoForm_existsUnique
end CannasHarness.Smooth.Ch24ActualFirstReducedTwoForm
