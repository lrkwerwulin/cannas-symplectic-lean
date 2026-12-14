import CannasHarness.Chapter24ActualDirectStagedSmoothPullback
import CannasHarness.Chapter24ActualDirectZeroRadical
import CannasHarness.Chapter24ActualDirectToResidualZeroSubmersion

/-! The actual representative comparison derivative is an isomorphism,
without assuming a direct quotient symplectic structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectStagedDerivative
open Ch24ActualDirectZeroLevel Ch24ActualDirectOrbitAtlas Ch24ActualDirectZeroRadical
open Ch24ActualDirectToResidualZero Ch24ActualDirectToResidualZeroSubmersion
open Ch24ActualDirectStagedOrbitBijection Ch24ActualDirectStagedSmoothPullback
open Ch24NativeNormalResidualDual Ch24ActualSecondWindowLevel
open Ch24ActualSecondWindowOrbitAtlas Ch24ActualSecondWindowOrbitProjection
open Ch24ActualSecondWindowSymplecticForm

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
  (hN : IsClosed (N : Set G)) (hψ : ψ.IsSymplectic w)

local notation "P" => NativeDirectZeroLevel μ
local notation "S" => NativeDirectZeroLevelModel D E
local notation "IS" => 𝓘(ℝ,S)
local notation "A₀" => actualDirectZeroLevelAtlas ψ w μ hm hFree
local notation "QD" => NativeDirectOrbitQuotient ψ w μ hm hFree
local notation "FD" => NativeDirectOrbitModel D E
local notation "IFD" => 𝓘(ℝ,FD)
local notation "AD" => actualDirectOrbitChartedSpace ψ w μ hm hFree
local notation "qD" => actualDirectOrbitProjection ψ w μ hm hFree
local notation "Z" => NativeSecondWindowLevel ψ w μ hm N e
local notation "K₂" => NativeSecondWindowLevelModel C E H
local notation "IK₂" => 𝓘(ℝ,K₂)
local notation "A₂" => actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
local notation "Q₂" => NativeSecondWindowOrbitQuotient ψ w μ hm N e hN hψ
local notation "F₂" => NativeSecondWindowOrbitModel C E H
local notation "IF₂" => 𝓘(ℝ,F₂)
local notation "AQ₂" => actualSecondWindowOrbitChartedSpace ψ w μ hm N e hN hψ
local notation "MQ₂" => actualSecondWindowOrbitIsManifold ψ w μ hm N e hN hψ
local notation "q₂" => actualSecondWindowOrbitProjection ψ w μ hm N e hN hψ
local notation "η₂" => actualSecondWindowSymplecticForm ψ w μ hm N e hN hψ
local notation "t" => actualDirectToResidualZero ψ w μ hm N e hFree
local notation "f" => actualDirectStagedOrbitMap ψ w μ hm N e hFree hN hψ
local notation "ζ" => actualDirectFormCandidate ψ w μ hm N e hFree hN hψ
local notation "Ω" => actualDirectZeroForm ψ w μ hm hFree

theorem actual_directStagedOrbitMap_tangent_square (p : P) :
    letI := A₀
    letI := AD
    letI := A₂
    letI := AQ₂
    (mfderiv IFD IF₂ f (qD p) : FD →L[ℝ] F₂).comp (mfderiv IS IFD qD p) =
      (mfderiv IK₂ IF₂ q₂ (t p) : K₂ →L[ℝ] F₂).comp (mfderiv IS IK₂ t p) := by
  letI := A₀
  letI := AD
  letI := A₂
  letI := AQ₂
  have hf := actual_directStagedOrbitMap_smooth ψ w μ hm N e hFree hN hψ
  have hqD := actual_directOrbitProjection_smooth ψ w μ hm hFree
  have ht := actual_directToResidualZero_smooth ψ w μ hm N e hFree hN hψ
  have hq₂ := actual_secondWindowOrbitProjection_smooth ψ w μ hm N e hN hψ
  calc
    _ = mfderiv IS IF₂ (f ∘ qD) p := (mfderiv_comp p
      (hf.mdifferentiableAt (by simp)) (hqD.mdifferentiableAt (by simp))).symm
    _ = mfderiv IS IF₂ (q₂ ∘ t) p := by
      rw [actual_directStagedOrbitMap_projection ψ w μ hm N e hFree hN hψ]
    _ = _ := mfderiv_comp p (hq₂.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))

theorem actual_directStagedOrbitMap_mfderiv_bijective (x : QD) :
    letI := AD
    letI := AQ₂
    Bijective (mfderiv IFD IF₂ f x : FD →L[ℝ] F₂) := by
  letI := A₀
  letI := AD
  letI := A₂
  letI := AQ₂
  letI := MQ₂
  obtain ⟨p,rfl⟩ := (actual_directOrbitProjection_openQuotient ψ w μ hm hFree).surjective x
  let df : FD →L[ℝ] F₂ := mfderiv IFD IF₂ f (qD p)
  let dD : S →L[ℝ] FD := mfderiv IS IFD qD p
  let d₂ : K₂ →L[ℝ] F₂ := mfderiv IK₂ IF₂ q₂ (t p)
  let dt : S →L[ℝ] K₂ := mfderiv IS IK₂ t p
  have hsq : df.comp dD = d₂.comp dt :=
    actual_directStagedOrbitMap_tangent_square ψ w μ hm N e hFree hN hψ p
  have hD : Surjective dD := actual_directOrbitProjection_mfderiv_surjective ψ w μ hm hFree p
  have h₂ : Surjective d₂ := actual_secondWindowOrbitProjection_mfderiv_surjective ψ w μ hm N e hN hψ (t p)
  have ht : Surjective dt := actual_directToResidualZero_mfderiv_surjective ψ w μ hm N e hFree hN hψ p
  refine ⟨(injective_iff_map_eq_zero df).mpr ?_,?_⟩
  · intro x hx
    obtain ⟨u,rfl⟩ := hD x
    have hpb : Form.pullback qD ζ = Ω :=
      actual_directFormCandidate_pullback ψ w μ hm N e hFree hN hψ
    have hr : u ∈ {v : S | ∀ v' : S, Form.eval₂ Ω p v v' = 0} := by
      intro v
      rw [← hpb]
      change ((η₂).form (f (qD p))) (fun i : Fin 2 ↦ df (dD (![u,v] i))) = 0
      apply ((η₂).form (f (qD p))).toAlternatingMap.map_coord_zero (0 : Fin 2)
      exact hx
    rw [actual_directOrbitProjection_radical_eq_vertical ψ w μ hm hFree p] at hr
    exact hr
  · intro v
    obtain ⟨u,hu⟩ := (h₂.comp ht) v
    exact ⟨dD u,(DFunLike.congr_fun hsq u).trans hu⟩

/-- In the existing source and target models the actual differential
is a continuous linear equivalence, with the original differential as
its forward function. -/
def actualDirectStagedOrbitDerivativeEquiv (x : QD) : FD ≃L[ℝ] F₂ := by
  letI := AD
  letI := AQ₂
  let B : FD →L[ℝ] F₂ := mfderiv IFD IF₂ f x
  exact (LinearEquiv.ofBijective B.toLinearMap
    (actual_directStagedOrbitMap_mfderiv_bijective ψ w μ hm N e hFree hN hψ x)).toContinuousLinearEquiv

theorem actual_directStagedOrbitDerivativeEquiv_coe (x : QD) :
    letI := AD
    letI := AQ₂
    (actualDirectStagedOrbitDerivativeEquiv ψ w μ hm N e hFree hN hψ x : FD →L[ℝ] F₂) =
      mfderiv IFD IF₂ f x := rfl

#print axioms actual_directStagedOrbitMap_tangent_square
#print axioms actual_directStagedOrbitMap_mfderiv_bijective
#print axioms actualDirectStagedOrbitDerivativeEquiv
#print axioms actual_directStagedOrbitDerivativeEquiv_coe
end CannasHarness.Smooth.Ch24ActualDirectStagedDerivative
