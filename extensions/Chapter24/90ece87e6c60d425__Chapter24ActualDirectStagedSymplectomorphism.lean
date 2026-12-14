import CannasHarness.Chapter24ActualDirectStagedDiffeomorph
import CannasHarness.Chapter24NativeGlobalPullbackSmoothClosed
import CannasHarness.Chapter24NativeCompactFreeBasicTwoForm
import CannasHarness.Chapter24ActualSecondWindowOrbitHausdorff

/-! The actual direct reduction form on the unchanged original direct
orbit quotient is the pullback of the true staged form. It is the
unique tensor with the original pullback, and the same original
representative diffeomorphism preserves it. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectStagedSymplectomorphism
open Ch24ActualDirectZeroLevel Ch24ActualDirectZeroLevelAction Ch24ActualDirectOrbitAtlas
open Ch24ActualDirectStagedOrbitBijection Ch24ActualDirectStagedSmoothPullback
open Ch24ActualDirectStagedDerivative Ch24ActualDirectStagedDiffeomorph
open Ch24NativeNormalResidualDual Ch24NativeGlobalPullback Ch24NativeCompactFreeBasicTwoForm
open Ch24ActualSecondWindowOrbitAtlas Ch24ActualSecondWindowOrbitHausdorff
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
local notation "MP" => actual_directZeroLevel_isManifold ψ w μ hm hFree
local notation "j₀" => (Subtype.val : P → M)
local notation "QD" => NativeDirectOrbitQuotient ψ w μ hm hFree
local notation "FD" => NativeDirectOrbitModel D E
local notation "IFD" => 𝓘(ℝ,FD)
local notation "AD" => actualDirectOrbitChartedSpace ψ w μ hm hFree
local notation "MD" => actualDirectOrbitIsManifold ψ w μ hm hFree
local notation "qD" => actualDirectOrbitProjection ψ w μ hm hFree
local notation "Q₂" => NativeSecondWindowOrbitQuotient ψ w μ hm N e hN hψ
local notation "F₂" => NativeSecondWindowOrbitModel C E H
local notation "IF₂" => 𝓘(ℝ,F₂)
local notation "AQ₂" => actualSecondWindowOrbitChartedSpace ψ w μ hm N e hN hψ
local notation "MQ₂" => actualSecondWindowOrbitIsManifold ψ w μ hm N e hN hψ
local notation "η₂" => actualSecondWindowSymplecticForm ψ w μ hm N e hN hψ
local notation "f" => actualDirectStagedOrbitMap ψ w μ hm N e hFree hN hψ
local notation "d" => actualDirectStagedOrbitDiffeomorph ψ w μ hm N e hFree hN hψ
local notation "ζ" => actualDirectFormCandidate ψ w μ hm N e hFree hN hψ

/-- Exterior derivative naturality applies on the actual quotient chart
atlases. No new basic-form descent data are needed. -/
theorem actual_directFormCandidate_smooth_closed :
    letI := AD
    (ζ).IsSmooth ∧ (ζ).IsClosed := by
  letI := AD
  letI := MD
  letI := AQ₂
  letI := MQ₂
  have hf := actual_directStagedOrbitMap_smooth ψ w μ hm N e hFree hN hψ
  let η : Form F₂ Q₂ 2 := (η₂).form
  have hη := (η₂).isSymplectic
  exact ⟨native_globalPullback_smooth f hf η hη.1,
    native_globalPullback_closed f hf η hη.1 hη.2.1⟩

/-- The actual derivative of the already verified comparison
isomorphism transfers nondegeneracy to the same tensor. -/
theorem actual_directFormCandidate_nondegenerate :
    letI := AD
    (ζ).IsNondegenerate := by
  letI := AD
  letI := AQ₂
  letI := MQ₂
  intro y u hu
  let J : FD →L[ℝ] F₂ := mfderiv IFD IF₂ f y
  have hJ : Bijective J := actual_directStagedOrbitMap_mfderiv_bijective ψ w μ hm N e hFree hN hψ y
  have hz : J u = 0 := by
    apply (η₂).isSymplectic.2.2 (f y) (J u)
    intro v
    obtain ⟨z,rfl⟩ := hJ.2 v
    have h := hu z
    change ((η₂).form (f y)) (fun i : Fin 2 ↦ J (![u,z] i)) = 0 at h
    change ((η₂).form (f y)) ![J u,J z] = 0
    have hc : (fun i : Fin 2 ↦ J (![u,z] i)) = ![J u,J z] := by
      funext i
      fin_cases i <;> rfl
    rwa [hc] at h
  exact hJ.1 (hz.trans J.map_zero.symm)

theorem actual_directOrbitProjection_pullback_twoForms_injective :
    letI := A₀
    letI := AD
    Injective (Form.pullback qD : Form FD QD 2 → Form S P 2) := by
  letI := A₀
  letI := MP
  exact native_compactFreeOrbit_pullback_twoForms_injective
    (actualDirectZeroLevelSmoothAction ψ w μ hm hFree) (actual_directZeroLevelAction_free ψ w μ hm hFree)

include e hN hψ in
/-- Existence and uniqueness among all tensors, not just among
those already known to be symplectic. -/
theorem actual_directReducedTwoForm_existsUnique :
    letI := A₀
    letI := AD
    ∃! b : Form FD QD 2, Form.pullback qD b = Form.pullback (E := S) j₀ w.form := by
  letI := A₀
  letI := AD
  have h := actual_directFormCandidate_pullback ψ w μ hm N e hFree hN hψ
  exact ⟨ζ,h,fun b hb ↦
    (actual_directOrbitProjection_pullback_twoForms_injective ψ w μ hm hFree) (hb.trans h.symm)⟩

/-- The directly reduced symplectic form actually lives on the original
orbit quotient and its own original smooth structure. -/
def actualDirectReducedSymplecticForm :
    letI := AD
    letI := MD
    SymplecticForm FD QD := by
  letI := AD
  letI := MD
  have h := actual_directFormCandidate_smooth_closed ψ w μ hm N e hFree hN hψ
  exact ⟨ζ,h.1,h.2,actual_directFormCandidate_nondegenerate ψ w μ hm N e hFree hN hψ⟩

local notation "ηD" => actualDirectReducedSymplecticForm ψ w μ hm N e hFree hN hψ

theorem actual_directReducedSymplecticForm_pullback :
    letI := A₀
    letI := AD
    letI := MD
    Form.pullback qD (ηD).form = Form.pullback (E := S) j₀ w.form :=
  actual_directFormCandidate_pullback ψ w μ hm N e hFree hN hψ

include e hN hψ in
theorem actual_directReducedSymplecticForm_existsUnique :
    letI := A₀
    letI := AD
    letI := MD
    ∃! a : SymplecticForm FD QD, Form.pullback qD a.form = Form.pullback (E := S) j₀ w.form := by
  letI := A₀
  letI := AD
  letI := MD
  have h := actual_directReducedSymplecticForm_pullback ψ w μ hm N e hFree hN hψ
  refine ⟨ηD,h,?_⟩
  intro a ha
  have he : a.form = (ηD).form :=
    (actual_directOrbitProjection_pullback_twoForms_injective ψ w μ hm hFree) (ha.trans h.symm)
  obtain ⟨b,hb⟩ := a
  change b = ζ at he
  subst b
  rfl

/-- This is the actual same-representative symplectomorphism, with
no quotient set, smooth structure, or comparison map transported. -/
theorem actual_directStagedOrbitDiffeomorph_symplectic :
    letI := AD
    letI := MD
    letI := AQ₂
    letI := MQ₂
    IsSymplectomorphism ηD η₂ d := rfl

include e hN hψ in
theorem actual_directOrbitQuotient_t2 : T2Space QD := by
  letI := AD
  letI := AQ₂
  letI := actual_secondWindowOrbitQuotient_t2 ψ w μ hm N e hN hψ
  exact (d).toHomeomorph.symm.t2Space

#print axioms actual_directFormCandidate_smooth_closed
#print axioms actual_directFormCandidate_nondegenerate
#print axioms actual_directOrbitProjection_pullback_twoForms_injective
#print axioms actual_directReducedTwoForm_existsUnique
#print axioms actualDirectReducedSymplecticForm
#print axioms actual_directReducedSymplecticForm_pullback
#print axioms actual_directReducedSymplecticForm_existsUnique
#print axioms actual_directStagedOrbitDiffeomorph_symplectic
#print axioms actual_directOrbitQuotient_t2
end CannasHarness.Smooth.Ch24ActualDirectStagedSymplectomorphism
