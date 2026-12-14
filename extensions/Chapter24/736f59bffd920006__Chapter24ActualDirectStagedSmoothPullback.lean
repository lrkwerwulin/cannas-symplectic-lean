import CannasHarness.Chapter24ActualDirectStagedOrbitBijection
import CannasHarness.Chapter24ActualSecondWindowSymplecticForm
import CannasHarness.Chapter24ActualSmoothQuotientDescent

/-! Smoothness of the same representative map from the original direct
quotient, and its actual pullback identity, before any directly reduced
symplectic form or inverse is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectStagedSmoothPullback
open Ch24ActualDirectZeroLevel Ch24ActualDirectOrbitAtlas Ch24ActualDirectToResidualZero
open Ch24ActualDirectStagedOrbitBijection Ch24ActualFirstLevel Ch24ActualOpenLevel
open Ch24NativeMomentRestriction Ch24NativeNormalResidualDual Ch24ActualFirstLevelOrbitChart
open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualFirstOrbitProjectionSmooth
open Ch24ActualFirstOrbitSymplecticForm Ch24ActualSecondWindowLevel
open Ch24ActualSecondWindowOrbitAtlas Ch24ActualSecondWindowOrbitProjection
open Ch24ActualSecondWindowSymplecticForm Ch24ActualSmoothQuotientDescent
open Ch30ActualSliceLevelAtlas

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
local notation "j₀" => (Subtype.val : P → M)
local notation "A₀" => actualDirectZeroLevelAtlas ψ w μ hm hFree
local notation "QD" => NativeDirectOrbitQuotient ψ w μ hm hFree
local notation "FD" => NativeDirectOrbitModel D E
local notation "IFD" => 𝓘(ℝ,FD)
local notation "AD" => actualDirectOrbitChartedSpace ψ w μ hm hFree
local notation "qD" => actualDirectOrbitProjection ψ w μ hm hFree
local notation "hi" => e.smoothInclusion
local notation "W" => actualFirstWindowOpen ψ w μ hm
local notation "μN" => restrictedMoment (C := C) N.subtype μ
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "A₁" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "j₁" => actualOpenLevelInclusion W μN 0
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "F₁" => NativeFirstOrbitModel C E
local notation "AQ₁" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN
local notation "MQ₁" => actualFirstOrbitIsManifold ψ w μ hm N hi hN
local notation "q₁" => actualFirstLevelOrbitProjection ψ w μ hm N hi
local notation "η₁" => actualFirstOrbitSymplecticForm ψ w μ hm N hi hN hψ
local notation "Z" => NativeSecondWindowLevel ψ w μ hm N e
local notation "i" => (Subtype.val : Z → Q)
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
local notation "k" => actualDirectToFirstWindowLevel (C := C) ψ w μ hm N hFree
local notation "t" => actualDirectToResidualZero ψ w μ hm N e hFree
local notation "f" => actualDirectStagedOrbitMap ψ w μ hm N e hFree hN hψ

theorem actual_directStagedOrbitMap_smooth :
    letI := AD
    letI := AQ₂
    ContMDiff IFD IF₂ ∞ f := by
  letI := A₀
  letI := A₂
  letI := AD
  letI := AQ₂
  have hq₂ := actual_secondWindowOrbitProjection_smooth ψ w μ hm N e hN hψ
  have ht := actual_directToResidualZero_smooth ψ w μ hm N e hFree hN hψ
  have hqt := hq₂.comp ht
  intro x
  obtain ⟨p,rfl⟩ := (actual_directOrbitProjection_openQuotient ψ w μ hm hFree).surjective x
  obtain ⟨b,s,hb,_,hs,hsmooth⟩ := actual_directOrbitProjection_localSectionThrough ψ w μ hm hFree p
  let U := actualDirectOrbitSectionDomain ψ w μ hm hFree p
  have he : f ∘ (Subtype.val : U → QD) = (q₂ ∘ t) ∘ s := by
    funext z
    change f z.val = q₂ (t (s z))
    rw [← hs z]
    rfl
  have hsm : ContMDiff IFD IF₂ ∞ (f ∘ (Subtype.val : U → QD)) := he.symm ▸ hqt.comp hsmooth
  exact hb ▸ contMDiffAt_subtype_iff.mp (hsm b)

/-- A genuine tensor on the actual direct quotient, still only a
candidate for the bundled symplectic form. -/
def actualDirectFormCandidate :
    letI := AD
    Form FD QD 2 := by
  letI := AD
  letI := AQ₂
  letI := MQ₂
  exact Form.pullback (E := FD) f (η₂).form

local notation "ζ" => actualDirectFormCandidate ψ w μ hm N e hFree hN hψ

theorem actual_directFormCandidate_pullback :
    letI := A₀
    letI := AD
    Form.pullback qD ζ = Form.pullback (E := S) j₀ w.form := by
  letI := A₀
  letI := A₁
  letI := AQ₁
  letI := MQ₁
  letI := A₂
  letI := AQ₂
  letI := MQ₂
  letI := AD
  have hqD := actual_directOrbitProjection_smooth ψ w μ hm hFree
  have hf := actual_directStagedOrbitMap_smooth ψ w μ hm N e hFree hN hψ
  have ht := actual_directToResidualZero_smooth ψ w μ hm N e hFree hN hψ
  have hq₂ := actual_secondWindowOrbitProjection_smooth ψ w μ hm N e hN hψ
  have hiZ := (actual_secondWindowLevel_inclusion_geometry ψ w μ hm N e hN hψ).2.1
  have hk := actual_directToFirstWindowLevel_smooth ψ w μ hm N e hFree
  have hq₁ := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  have hj₁ := (actual_firstWindowLevel_geometry ψ w μ hm N hi).2.2.1
  let b₂ : Form F₂ Q₂ 2 := (η₂).form
  let b₁ : Form F₁ Q 2 := (η₁).form
  calc
    Form.pullback qD ζ = Form.pullback (E := S) (f ∘ qD) b₂ :=
      (stage_form_pullback_comp qD f hqD hf b₂).symm
    _ = Form.pullback (E := S) (q₂ ∘ t) b₂ := by
      rw [actual_directStagedOrbitMap_projection ψ w μ hm N e hFree hN hψ]
    _ = Form.pullback (E := S) t (Form.pullback (E := K₂) q₂ b₂) :=
      stage_form_pullback_comp t q₂ ht hq₂ b₂
    _ = Form.pullback (E := S) t (Form.pullback (E := K₂) i b₁) :=
      congrArg (fun X : Form K₂ Z 2 ↦ Form.pullback (E := S) t X)
        (actual_secondWindowSymplecticForm_pullback ψ w μ hm N e hN hψ)
    _ = Form.pullback (E := S) (i ∘ t) b₁ :=
      (stage_form_pullback_comp t i ht hiZ b₁).symm
    _ = Form.pullback (E := S) (q₁ ∘ k) b₁ := by
      rw [actual_directToResidualZero_projection ψ w μ hm N e hFree]
    _ = Form.pullback (E := S) k (Form.pullback (E := K) q₁ b₁) :=
      stage_form_pullback_comp k q₁ hk hq₁ b₁
    _ = Form.pullback (E := S) k (Form.pullback (E := K) j₁ w.form) :=
      congrArg (fun X : Form K L 2 ↦ Form.pullback (E := S) k X)
        (actual_firstOrbitSymplecticForm_pullback ψ w μ hm N hi hN hψ)
    _ = Form.pullback (E := S) (j₁ ∘ k) w.form :=
      (stage_form_pullback_comp k j₁ hk hj₁ w.form).symm
    _ = Form.pullback (E := S) j₀ w.form := by
      rw [actual_directToFirstWindowLevel_ambient (C := C) ψ w μ hm N hFree]

#print axioms actual_directStagedOrbitMap_smooth
#print axioms actualDirectFormCandidate
#print axioms actual_directFormCandidate_pullback
end CannasHarness.Smooth.Ch24ActualDirectStagedSmoothPullback
