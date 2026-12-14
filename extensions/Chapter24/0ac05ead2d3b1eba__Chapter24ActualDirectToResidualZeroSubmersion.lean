import CannasHarness.Chapter24ActualDirectToResidualZero
import CannasHarness.Chapter24ActualFirstWindowResidualMomentSmooth
import CannasHarness.Chapter24ActualFirstOrbitProjectionSurjective

/-! The true original zero-to-residual-zero map is a submersion.
Lifting by the actual first quotient differential, then using the
native moment-factor differential and original zero tangent kernel,
produces a genuine preimage tangent. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectToResidualZeroSubmersion
open Ch24ActualDirectZeroLevel Ch24ActualFirstLevel Ch24ActualOpenLevel Ch24NativeMomentRestriction
open Ch24ActualFirstLevelOrbitChart Ch24ActualFirstOrbitSmoothAtlas Ch24NativeNormalResidualDual
open Ch24ActualFirstWindowResidualMomentFactor Ch24ActualSecondWindowLevel
open Ch24ActualFirstOrbitProjectionSmooth Ch30ActualSliceLevelAtlas
open Ch24ActualDirectToResidualZero Ch24ActualFirstOrbitProjectionSurjective
open Ch24ActualFirstWindowResidualMomentSmooth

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


local notation "k" => actualDirectToFirstWindowLevel (C := C) ψ w μ hm N hFree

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


local notation "t" => actualDirectToResidualZero ψ w μ hm N e hFree


local notation "IDR" => 𝓘(ℝ,D →L[ℝ] ℝ)
local notation "IHR" => 𝓘(ℝ,H →L[ℝ] ℝ)

/-- The continuous linear pullback of covectors along the derivative
of the actual Lie group quotient projection. -/
def nativeResidualDualPullback : (H →L[ℝ] ℝ) →L[ℝ] (D →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ D H ℝ).flip (quotientIdentityDerivative N)

local notation "B" => (nativeResidualDualPullback (D := D) (H := H) N)

/-- Differentiate the exact underlying identity μ∘j₁ = i*ν∘q₁
with all three maps on the actual earlier atlases. -/
theorem actual_firstWindowMoment_tangent_factor (x : L) :
    letI := A₁
    letI := AQ
    ((mfderiv IE IDR μ (j₁ x) : E →L[ℝ] (D →L[ℝ] ℝ)).comp
      (mfderiv IK IE j₁ x)) =
      (B).comp ((mfderiv IF IHR ν (q x) : F →L[ℝ] (H →L[ℝ] ℝ)).comp
        (mfderiv IK IF q x)) := by
  letI := A₁
  letI := AQ
  let b : (H →L[ℝ] ℝ) →L[ℝ] (D →L[ℝ] ℝ) := B
  let f : Q → D →L[ℝ] ℝ := b ∘ ν
  have he : μ ∘ j₁ = f ∘ q := funext fun y ↦
    (actual_firstWindowResidualMoment_factor ψ w μ hm N e y).symm
  have hν := actual_firstWindowResidualMoment_smooth ψ w μ hm N e hN
  have hf : ContMDiff IF IDR ∞ f := b.contMDiff.comp hν
  have hq := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  have hj : ContMDiff IK IE ∞ j₁ := (G₁).2.2.1
  have h₁ := mfderiv_comp (I := IK) (I' := IE) (I'' := IDR) x
    (hm.smooth.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp (I := IF) (I' := IHR) (I'' := IDR) (q x)
    ((b.contMDiff : ContMDiff IHR IDR ∞ b).mdifferentiableAt (by simp))
    (hν.mdifferentiableAt (by simp))
  rw [b.mfderiv_eq] at h₂
  have h₃ := mfderiv_comp (I := IK) (I' := IF) (I'' := IDR) x
    (hf.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
  rw [he] at h₁
  have hh : (mfderiv IF IDR f (q x) : F →L[ℝ] (D →L[ℝ] ℝ)) =
      b.comp (mfderiv IF IHR ν (q x)) := h₂
  rw [hh] at h₃
  exact h₁.symm.trans h₃

/-- The same underlying comparison square, differentiated on the
same native atlases, not an abstract tangent lift. -/
theorem actual_directToResidualZero_tangent (p : Z₀) :
    letI := A₀
    letI := A₁
    letI := AQ
    letI := A₂
    ((mfderiv IK₂ IF i (t p) : K₂ →L[ℝ] F).comp (mfderiv IS IK₂ t p)) =
      ((mfderiv IK IF q (k p) : K →L[ℝ] F).comp (mfderiv IS IK k p)) := by
  letI := A₀
  letI := A₁
  letI := AQ
  letI := A₂
  have hk := actual_directToFirstWindowLevel_smooth ψ w μ hm N e hFree
  have ht := actual_directToResidualZero_smooth ψ w μ hm N e hFree hN hψ
  have hq := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  have H₁ := mfderiv_comp (I := IS) (I' := IK₂) (I'' := IF) p
    ((G₂).2.1.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))
  have H₂ := mfderiv_comp (I := IS) (I' := IK) (I'' := IF) p
    (hq.mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp))
  rw [actual_directToResidualZero_projection ψ w μ hm N e hFree] at H₁
  exact H₁.symm.trans H₂

/-- Lift v through dq₁, use the exact native dual factor to place
that lift inside ker dμ, then use the genuine original kernel
identification and two injective inclusion differentials. -/
theorem actual_directToResidualZero_mfderiv_surjective (p : Z₀) :
    letI := A₀
    letI := A₂
    Surjective (mfderiv IS IK₂ t p) := by
  letI := A₀
  letI := A₁
  letI := AQ
  letI := A₂
  let x : L := k p
  let y : Z := t p
  let jD : S →L[ℝ] E := mfderiv IS IE j₀ p
  let jF : K →L[ℝ] E := mfderiv IK IE j₁ x
  let di : K₂ →L[ℝ] F := mfderiv IK₂ IF i y
  let dμ : E →L[ℝ] (D →L[ℝ] ℝ) := mfderiv IE IDR μ p.val
  let dν : F →L[ℝ] (H →L[ℝ] ℝ) := mfderiv IF IHR ν (q x)
  let dq : K →L[ℝ] F := mfderiv IK IF q x
  let dk : S →L[ℝ] K := mfderiv IS IK k p
  let dt : S →L[ℝ] K₂ := mfderiv IS IK₂ t p
  have hJ : Injective jF := ((G₁).2.2.2.2 x).1
  have hI : Injective di := ((G₂).2.2.2 y).1
  have hiKer : di.toLinearMap.range = dν.toLinearMap.ker := ((G₂).2.2.2 y).2
  have hKer : jD.toLinearMap.range = dμ.toLinearMap.ker := ((G₀).2.2.2 p).2
  have hdq : Surjective dq := actual_firstOrbitProjection_mfderiv_surjective ψ w μ hm N hi hN x
  have hfactor : dμ.comp jF = (B).comp (dν.comp dq) :=
    actual_firstWindowMoment_tangent_factor ψ w μ hm N e hN x
  have hk : jF.comp dk = jD := actual_directToFirstWindowLevel_tangent ψ w μ hm N e hFree p
  have ht : di.comp dt = dq.comp dk := actual_directToResidualZero_tangent ψ w μ hm N e hFree hN hψ p
  intro v
  obtain ⟨u,hu⟩ := hdq (di v)
  have hv : dν (di v) = 0 :=
    show di v ∈ dν.toLinearMap.ker from hiKer ▸ (show di v ∈ di.toLinearMap.range from ⟨v,rfl⟩)
  have hmU : jF u ∈ dμ.toLinearMap.ker := by
    change dμ (jF u) = 0
    have h : dμ (jF u) = B (dν (dq u)) := DFunLike.congr_fun hfactor u
    rw [h,hu,hv,map_zero]
  have hR : jF u ∈ jD.toLinearMap.range := hKer.symm ▸ hmU
  obtain ⟨v₀,hv₀⟩ := hR
  have hdk : dk v₀ = u := hJ ((DFunLike.congr_fun hk v₀).trans hv₀)
  refine ⟨v₀,hI ?_⟩
  have hh : di (dt v₀) = dq (dk v₀) := DFunLike.congr_fun ht v₀
  exact hh.trans ((congrArg dq hdk).trans hu)

#print axioms nativeResidualDualPullback
#print axioms actual_firstWindowMoment_tangent_factor
#print axioms actual_directToResidualZero_tangent
#print axioms actual_directToResidualZero_mfderiv_surjective
end CannasHarness.Smooth.Ch24ActualDirectToResidualZeroSubmersion

