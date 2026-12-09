import CannasHarness.CodexAIGCChapter29NativeHirzebruchNormalize
import CannasHarness.CodexAIGCChapter29NativeHirzebruchRegular
import CannasHarness.CodexAIGCChapter25NativeHopfPhase
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual smooth dependence of the already verified radial
normalization on any genuine smooth family of points of the
original level. No manifold instance on the level is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfComplexMul
local notation "S₃" => ReebUnitSphere 1
local notation "A₃" => ReebSphereAmbient 1
local notation "Iₛ" => 𝓡 3
local notation "Iℂ" => 𝓘(ℝ,ℂ)
local notation "I𝔸" => 𝓘(ℝ,HirzAmbient)
local notation "Iₚ" => 𝓘(ℝ,HirzPair)
local notation "Iℝ" => 𝓘(ℝ,ℝ)
local instance hirzS3Dim : Fact (Module.finrank ℝ A₃ = 3+1) := ⟨by simp⟩

def hirzAmbientWidth (n : ℕ) (z : HirzAmbient) : ℝ :=
  (n:ℝ)+1-(n:ℝ)*Complex.normSq (z.1 0)

theorem hirzAmbientWidth_contDiff (n : ℕ) : ContDiff ℝ ∞ (hirzAmbientWidth n) := by
  let r := Complex.reCLM.comp (firstCoord 0)
  let i := Complex.imCLM.comp (firstCoord 0)
  have h : ContDiff ℝ ∞ (fun z ↦ r z*r z+i z*i z) :=
    (r.contDiff.mul r.contDiff).add (i.contDiff.mul i.contDiff)
  have hc : ContDiff ℝ ∞ (fun _ : HirzAmbient ↦ (n:ℝ)) := contDiff_const
  have hc₁ : ContDiff ℝ ∞ (fun _ : HirzAmbient ↦ (n:ℝ)+1) := contDiff_const
  exact hc₁.sub (hc.mul h)

theorem hirzUnitSphereHomeomorph_val (q : HirzUnitPair) :
    (hirzUnitSphereHomeomorph q).val = realifyHopfCoordsCLM 1 q.val := by
  change realifyHopfCoords 1 ![q.val 0,q.val 1] = realifyHopfCoordsCLM 1 q.val
  rw [realifyHopfCoordsCLM_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

section SmoothFamily

variable {H E M : Type*} [TopologicalSpace H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hirzUnitSphere_contMDiff_of_ambient (q : M → HirzUnitPair)
    (hq : ContMDiff I Iₚ ∞ (fun x ↦ (q x).val)) :
    ContMDiff I Iₛ ∞ (fun x ↦ hirzUnitSphereHomeomorph (q x)) := by
  let F : M → A₃ := fun x ↦ realifyHopfCoordsCLM 1 (q x).val
  have hF : ContMDiff I 𝓘(ℝ,A₃) ∞ F := (realifyHopfCoordsCLM 1).contDiff.contMDiff.comp hq
  have hm (x : M) : F x ∈ Metric.sphere (0 : A₃) 1 := by
    change realifyHopfCoordsCLM 1 (q x).val ∈ Metric.sphere (0 : A₃) 1
    rw [← hirzUnitSphereHomeomorph_val]
    exact (hirzUnitSphereHomeomorph (q x)).property
  have he : (fun x ↦ hirzUnitSphereHomeomorph (q x)) = fun x ↦ (⟨F x,hm x⟩ : S₃) :=
    funext (fun x ↦ Subtype.ext (hirzUnitSphereHomeomorph_val (q x)))
  rw [he]
  exact hF.codRestrict_sphere hm

omit [IsManifold I ∞ M] in
theorem hirzLevelRadius_contMDiff_of_ambient (n : ℕ) (q : M → HirzLevel n)
    (hq : ContMDiff I I𝔸 ∞ (fun x ↦ (q x).val)) :
    ContMDiff I Iℝ ∞ (fun x ↦ hirzRadius n (hirzFirstUnit n (q x))) := by
  let g : M → ℝ := fun x ↦ hirzAmbientWidth n (q x).val
  have hg : ContMDiff I Iℝ ∞ g := (hirzAmbientWidth_contDiff n).contMDiff.comp hq
  intro x
  have hx : g x ≠ 0 := (hirzWidth_pos n (hirzFirstUnit n (q x))).ne'
  have hs : ContDiffAt ℝ ∞ Real.sqrt (g x) := Real.contDiffAt_sqrt hx
  exact hs.contMDiffAt.comp x (hg x)

omit [IsManifold I ∞ M] in
private theorem hirzNormSecondPair_contMDiff (n : ℕ) (q : M → HirzLevel n)
    (hq : ContMDiff I I𝔸 ∞ (fun x ↦ (q x).val)) :
    ContMDiff I Iₚ ∞ (fun x ↦ (hirzSecondUnit n (q x)).val) := by
  let r : M → ℝ := fun x ↦ hirzRadius n (hirzFirstUnit n (q x))
  have hr : ContMDiff I Iℝ ∞ r := hirzLevelRadius_contMDiff_of_ambient n q hq
  have hri : ContMDiff I Iℝ ∞ (fun x ↦ (r x)⁻¹) := by
    intro x
    have h : ContDiffAt ℝ ∞ Inv.inv (r x) :=
      contDiffAt_inv ℝ (hirzRadius_pos n (hirzFirstUnit n (q x))).ne'
    exact h.contMDiffAt.comp x (hr x)
  have hc : ContMDiff I Iℂ ∞ (fun x ↦ (↑((r x)⁻¹) : ℂ)) := Complex.ofRealCLM.contDiff.contMDiff.comp hri
  apply contMDiff_pi_space.2
  intro i
  have hv : ContMDiff I Iℂ ∞ (fun x ↦ (q x).val.2 i) :=
    (secondCoord i).contDiff.contMDiff.comp hq
  exact hc.mul hv

theorem hirzNormalizedFirst_contMDiff (n : ℕ) (q : M → HirzLevel n)
    (hq : ContMDiff I I𝔸 ∞ (fun x ↦ (q x).val)) :
    ContMDiff I Iₛ ∞ (fun x ↦ ((hirzLevelSpheresHomeomorph n) (q x)).1) :=
  hirzUnitSphere_contMDiff_of_ambient (fun x ↦ hirzFirstUnit n (q x))
    (contDiff_fst.contMDiff.comp hq)

theorem hirzNormalizedSecond_contMDiff (n : ℕ) (q : M → HirzLevel n)
    (hq : ContMDiff I I𝔸 ∞ (fun x ↦ (q x).val)) :
    ContMDiff I Iₛ ∞ (fun x ↦ ((hirzLevelSpheresHomeomorph n) (q x)).2) :=
  hirzUnitSphere_contMDiff_of_ambient (fun x ↦ hirzSecondUnit n (q x))
    (hirzNormSecondPair_contMDiff n q hq)

end SmoothFamily
end CannasHarness.Delzant.Ch29Hirzebruch
