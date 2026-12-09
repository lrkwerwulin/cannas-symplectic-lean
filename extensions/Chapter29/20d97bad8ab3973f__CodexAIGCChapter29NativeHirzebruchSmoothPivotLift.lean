import CannasHarness.CodexAIGCChapter29NativeHirzebruchSmoothBundleReading

/-! Smooth upstairs representatives of the previously verified
explicit Hopf-bundle inverse in each of its four affine pivots.
Their literal quotient class is the old inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 825000
noncomputable section

open scoped Manifold ContDiff
open Set TopologicalSpace
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth
attribute [local instance] hopfComplexMul

local notation "S₃" => ReebUnitSphere 1
local notation "Iₛ" => 𝓡 3
local notation "Iₕ" => 𝓘(ℝ,HopfAffine 1)
local notation "I𝔸" => 𝓘(ℝ,HirzAmbient)
local notation "Iₚ" => 𝓘(ℝ,HirzPair)
local notation "Iℂ" => 𝓘(ℝ,ℂ)
local notation "Iℝ" => 𝓘(ℝ,ℝ)

section SmoothFamilies

variable {H E M : Type*} [TopologicalSpace H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem hirzSphereCoordinates_contMDiff (p : M → S₃) (hp : ContMDiff I Iₛ ∞ p) :
    ContMDiff I Iₚ ∞ (fun x ↦ complexCoordinates 1 (p x).val) := by
  apply contMDiff_pi_space.2
  intro i
  exact (hirzSphereCoordinate_contMDiff i).comp hp

private theorem hirzRadiusOfSphere_contMDiff (n : ℕ) (p : M → S₃)
    (hp : ContMDiff I Iₛ ∞ p) :
    ContMDiff I Iℝ ∞ (fun x ↦ hirzRadius n ⟨complexCoordinates 1 (p x).val,hopfUnitNormSq _⟩) := by
  let f : M → HirzAmbient := fun x ↦ (complexCoordinates 1 (p x).val,0)
  let g : M → ℝ := fun x ↦ hirzAmbientWidth n (f x)
  have hf : ContMDiff I I𝔸 ∞ f :=
    (hirzSphereCoordinates_contMDiff p hp).prodMk_space contMDiff_const
  have hg : ContMDiff I Iℝ ∞ g := (hirzAmbientWidth_contDiff n).contMDiff.comp hf
  intro x
  have hx : g x ≠ 0 := (hirzWidth_pos n ⟨complexCoordinates 1 (p x).val,hopfUnitNormSq _⟩).ne'
  have h : ContDiffAt ℝ ∞ Real.sqrt (g x) := Real.contDiffAt_sqrt hx
  exact h.contMDiffAt.comp x (hg x)

theorem hirzDenormalizedLevel_contMDiff (n : ℕ) (p q : M → S₃)
    (hp : ContMDiff I Iₛ ∞ p) (hq : ContMDiff I Iₛ ∞ q) :
    ContMDiff I I𝔸 ∞ (fun x ↦ ((hirzLevelSpheresHomeomorph n).symm (p x,q x)).val) := by
  let r : M → ℝ := fun x ↦ hirzRadius n ⟨complexCoordinates 1 (p x).val,hopfUnitNormSq _⟩
  let a : M → HirzPair := fun x ↦ complexCoordinates 1 (p x).val
  let b : M → HirzPair := fun x ↦ complexCoordinates 1 (q x).val
  have hr : ContMDiff I Iℝ ∞ r := hirzRadiusOfSphere_contMDiff n p hp
  have hrc : ContMDiff I Iℂ ∞ (fun x ↦ (r x:ℂ)) := Complex.ofRealCLM.contDiff.contMDiff.comp hr
  have hb : ContMDiff I Iₚ ∞ (fun x ↦ hirzRadial (r x) (b x)) := by
    apply contMDiff_pi_space.2
    intro i
    have hi : ContMDiff I Iℂ ∞ (fun x ↦ b x i) := (hirzSphereCoordinate_contMDiff i).comp hq
    exact hrc.mul hi
  have ha : ContMDiff I Iₚ ∞ a := hirzSphereCoordinates_contMDiff p hp
  exact ha.prodMk_space hb

end SmoothFamilies

abbrev HirzPivotParams := HopfAffine 1 × HopfAffine 1

def hirzPivotBase (i : Fin 2) (z : HopfAffine 1) : hopfAffineDomain 1 i :=
  ⟨hopfFromAffine 1 i z,hopfFromAffine_mem 1 i z⟩

def hirzPivotLevel (n : ℕ) (i j : Fin 2) (u : HirzPivotParams) : HirzLevel n :=
  (hirzLevelSpheresHomeomorph n).symm (hopfAffineSection 1 j u.2,hopfAffineSection 1 i u.1)

theorem hirzPivotLevel_contMDiff (n : ℕ) (i j : Fin 2) :
    ContMDiff 𝓘(ℝ,HirzPivotParams) I𝔸 ∞ (fun u ↦ (hirzPivotLevel n i j u).val) :=
  hirzDenormalizedLevel_contMDiff n (fun u : HirzPivotParams ↦ hopfAffineSection 1 j u.2)
    (fun u ↦ hopfAffineSection 1 i u.1)
    ((hopfAffineSection_contMDiff 1 j).comp contDiff_snd.contMDiff)
    ((hopfAffineSection_contMDiff 1 i).comp contDiff_fst.contMDiff)

theorem hirzPivotBase_section (i : Fin 2) (z : HopfAffine 1) :
    hirzBaseSection i (hirzPivotBase i z) = hopfAffineSection 1 i z := by
  change hopfAffineSection 1 i (hopfAffineCoordinates 1 i (hopfFromAffine 1 i z)) = _
  rw [hopfAffineCoordinates_fromAffine]

/-- Actual class identity with the inverse of the old bundle chart. -/
theorem hirzPivotLevel_class (n : ℕ) (i j : Fin 2) (u : HirzPivotParams) :
    hirzClass n (hirzPivotLevel n i j u) =
      (hirzBundleBack n i (hirzPivotBase i u.1,hopfFromAffine 1 j u.2)).val := by
  let a := hirzPivotBase i u.1
  let s := hopfAffineSection 1 j u.2
  have h := congrArg Subtype.val (hirzBundleBack_proj n i (a,s))
  have h₁ : hopfProjectivization 1 s = hopfFromAffine 1 j u.2 :=
    hopfAffineSection_projects 1 j u.2
  change (hirzBundleBack n i (a,hopfProjectivization 1 s)).val =
    hirzClass n ((hirzLevelSpheresHomeomorph n).symm (s,hirzBaseSection i a)) at h
  rw [h₁,hirzPivotBase_section] at h
  exact h.symm

end CannasHarness.Delzant.Ch29Hirzebruch
