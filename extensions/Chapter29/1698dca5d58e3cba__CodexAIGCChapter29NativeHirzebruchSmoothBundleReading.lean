import CannasHarness.CodexAIGCChapter29NativeHirzebruchSmoothTwist
import CannasHarness.CodexAIGCChapter29NativeHirzebruchBundle

/-! Smoothness of the actual two projective coordinate readings
along an arbitrary smooth eligible family upstairs. Values are
the already verified bundle chart, not new affine coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

open scoped Manifold ContDiff
open Set TopologicalSpace
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth

local notation "S₃" => ReebUnitSphere 1
local notation "CP₁" => HopfProjective 1
local notation "πₕ" => hopfProjectivization 1
local notation "Iₛ" => 𝓡 3
local notation "Iₕ" => 𝓘(ℝ,HopfAffine 1)
local notation "I𝔸" => 𝓘(ℝ,HirzAmbient)

def hirzBundleAbsoluteRead (n : ℕ) (i : Fin 2) (q : hirzRawOpen n i) : CP₁ × CP₁ :=
  ((hirzBundleForwardRaw n i q).1.val,(hirzBundleForwardRaw n i q).2)

section SmoothFamily

variable {H E M : Type*} [TopologicalSpace H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hirzBundleAbsoluteRead_contMDiff (n : ℕ) (i : Fin 2) (q : M → hirzRawOpen n i)
    (hq : ContMDiff I I𝔸 ∞ (fun x ↦ (q x).val.val)) :
    ContMDiff I ((Iₕ).prod Iₕ) ∞ (fun x ↦ hirzBundleAbsoluteRead n i (q x)) := by
  let A : M → S₃ := fun x ↦ ((hirzLevelSpheresHomeomorph n) (q x).val).1
  let B : M → S₃ := fun x ↦ ((hirzLevelSpheresHomeomorph n) (q x).val).2
  let B₀ : M → hopfTotalOpen 1 i := fun x ↦ hirzRawBaseSphere n i (q x)
  have ha : ContMDiff I Iₛ ∞ A := hirzNormalizedFirst_contMDiff n (fun x ↦ (q x).val) hq
  have hb : ContMDiff I Iₛ ∞ B := hirzNormalizedSecond_contMDiff n (fun x ↦ (q x).val) hq
  have hb₀ : ContMDiff I Iₛ ∞ B₀ :=
    (ContMDiff.subtypeVal_comp_iff (I := I) (I' := Iₛ) (hopfTotalOpen 1 i) B₀).mp hb
  let g : M → Circle := fun x ↦ (hirzRawPhase n i (q x))⁻¹
  have hg : ContMDiff I (𝓡 1) ∞ g := ((hopfPhase_contMDiff 1 i).comp hb₀).inv
  have ht : ContMDiff I Iₛ ∞ (fun x ↦ hirzTwist n (g x) (A x)) :=
    hirzTwist_contMDiff_of_components n g A hg ha
  have hp₁ : ContMDiff I Iₕ ∞ (fun x ↦ πₕ (B x)) :=
    (hopfProjectivization_contMDiff 1).comp hb
  have hp₂ : ContMDiff I Iₕ ∞ (fun x ↦ πₕ (hirzTwist n (g x) (A x))) :=
    (hopfProjectivization_contMDiff 1).comp ht
  exact hp₁.prodMk hp₂

end SmoothFamily
end CannasHarness.Delzant.Ch29Hirzebruch
