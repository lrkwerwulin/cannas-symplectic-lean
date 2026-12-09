import CannasHarness.CodexAIGCChapter29NativeHirzebruchSmoothNormalization
import CannasHarness.CodexAIGCChapter29NativeHirzebruchTwist
import CannasHarness.CodexAIGCChapter29NativeHirzebruchLieAction

/-! Genuine smoothness of the actual diagonal phase twist of the
verified Hirzebruch atlas, on any smooth input family of the native
sphere and circles. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfComplexMul
local notation "S₃" => ReebUnitSphere 1
local notation "A₃" => ReebSphereAmbient 1
local notation "Iₛ" => 𝓡 3
local notation "Iℂ" => 𝓘(ℝ,ℂ)
local instance hirzS3DimTwist : Fact (Module.finrank ℝ A₃ = 3+1) := ⟨by simp⟩

/-- The genuine real-linear identification yielding all named
complex coordinates of the exact earlier sphere. -/
def hirzComplexCoordinateEquiv : HirzPair ≃L[ℝ] A₃ :=
  (LinearEquiv.ofBijective (realifyHopfCoordsCLM 1).toLinearMap (by
    constructor
    · intro x y h
      have he : realifyHopfCoords 1 x = realifyHopfCoords 1 y := by
        simpa only [ContinuousLinearMap.coe_coe,realifyHopfCoordsCLM_apply] using h
      exact (complexCoordinates_realify 1 x).symm.trans
        ((congrArg (complexCoordinates 1) he).trans (complexCoordinates_realify 1 y))
    · intro p
      exact ⟨complexCoordinates 1 p,realifyHopfCoords_complexCoordinates 1 p⟩)).toContinuousLinearEquiv

theorem hirzComplexCoordinateEquiv_symm_apply (p : A₃) :
    hirzComplexCoordinateEquiv.symm p = complexCoordinates 1 p := by
  apply hirzComplexCoordinateEquiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (realifyHopfCoords_complexCoordinates 1 p).symm

theorem hirzSphereCoordinate_contMDiff (i : Fin 2) :
    ContMDiff Iₛ Iℂ ∞ (fun p : S₃ ↦ complexCoordinates 1 p.val i) := by
  let L : A₃ →L[ℝ] ℂ := (ContinuousLinearMap.proj i).comp
    hirzComplexCoordinateEquiv.symm.toContinuousLinearMap
  have h : ContMDiff Iₛ Iℂ ∞ (fun p : S₃ ↦ L p.val) :=
    L.contDiff.contMDiff.comp contMDiff_coe_sphere
  have he : (fun p : S₃ ↦ L p.val) = fun p : S₃ ↦ complexCoordinates 1 p.val i := by
    funext p
    change hirzComplexCoordinateEquiv.symm p.val i = _
    rw [hirzComplexCoordinateEquiv_symm_apply]
  rw [← he]
  exact h

section SmoothFamily

variable {H E M : Type*} [TopologicalSpace H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hirzDiagonalSphere_contMDiff_of_components (g h : M → Circle) (p : M → S₃)
    (hg : ContMDiff I (𝓡 1) ∞ g) (hh : ContMDiff I (𝓡 1) ∞ h)
    (hp : ContMDiff I Iₛ ∞ p) :
    ContMDiff I Iₛ ∞ (fun x ↦ hirzDiagonalSphere (g x) (h x) (p x)) := by
  let q : M → HirzUnitPair := fun x ↦ ⟨complexCoordinates 1
    (hirzDiagonalSphere (g x) (h x) (p x)).val,hopfUnitNormSq _⟩
  have hq : ContMDiff I 𝓘(ℝ,HirzPair) ∞ (fun x ↦ (q x).val) := by
    apply contMDiff_pi_space.2
    intro i
    fin_cases i
    · have he : (fun x ↦ (q x).val (0:Fin 2)) =
          fun x ↦ (g x:ℂ)*hopfCoord0 (p x) :=
        funext (fun x ↦ hirzDiagonalSphere_0 _ _ _)
      change ContMDiff I Iℂ ∞ (fun x ↦ (q x).val (0:Fin 2))
      rw [he]
      exact (hirzCircleCoe_contMDiff.comp hg).mul ((hirzSphereCoordinate_contMDiff 0).comp hp)
    · have he : (fun x ↦ (q x).val (1:Fin 2)) =
          fun x ↦ (h x:ℂ)*hopfCoord1 (p x) :=
        funext (fun x ↦ hirzDiagonalSphere_1 _ _ _)
      change ContMDiff I Iℂ ∞ (fun x ↦ (q x).val (1:Fin 2))
      rw [he]
      exact (hirzCircleCoe_contMDiff.comp hh).mul ((hirzSphereCoordinate_contMDiff 1).comp hp)
  have ho := hirzUnitSphere_contMDiff_of_ambient q hq
  have he : (fun x ↦ hirzUnitSphereHomeomorph (q x)) =
      fun x ↦ hirzDiagonalSphere (g x) (h x) (p x) := by
    funext x
    exact hirzUnitSphereHomeomorph.apply_symm_apply _
  rw [he] at ho
  exact ho

theorem hirzTwist_contMDiff_of_components (n : ℕ) (g : M → Circle) (p : M → S₃)
    (hg : ContMDiff I (𝓡 1) ∞ g) (hp : ContMDiff I Iₛ ∞ p) :
    ContMDiff I Iₛ ∞ (fun x ↦ hirzTwist n (g x) (p x)) :=
  hirzDiagonalSphere_contMDiff_of_components (fun x ↦ g x ^ n) (fun _ ↦ 1) p
    (hg.pow n) contMDiff_const hp

end SmoothFamily
end CannasHarness.Delzant.Ch29Hirzebruch
