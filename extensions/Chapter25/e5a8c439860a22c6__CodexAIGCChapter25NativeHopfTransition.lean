import CannasHarness.CodexAIGCChapter25NativeHopfTrivialization

/-! The actual chart transition is changing the projective affine
ratios and multiplying the circle coordinate by a smooth change of
unit pivot. It is computed on the literal overlap, not stipulated. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

attribute [local instance] hopfProjectiveTopology

variable (n : ℕ)
local notation "S" => ReebUnitSphere n
local notation "Iₛ" => 𝓡 (2*n+1)
local notation "Iₕ" => 𝓘(ℝ,HopfAffine n)
local notation "Iₜ" => ModelWithCorners.prod Iₕ (𝓡 1)
attribute [local instance] hopfComplexInv hopfComplexMul
local instance dimSphereHopfTrans :
    Fact (Module.finrank ℝ (ReebSphereAmbient n) = (2*n+1)+1) := ⟨by simp⟩

/-- The true overlap seen in the first set of affine coordinates. -/
def hopfOverlap (i j : Fin (n+1)) : Opens (HopfAffine n) :=
  ⟨(hopfFromAffine n i) ⁻¹' hopfAffineDomain n j,
    (hopfAffineDomain_open n j).preimage (hopfFromAffine_continuous n i)⟩

theorem hopfOverlap_hom_ne_zero {i j : Fin (n+1)} (z : hopfOverlap n i j) :
    hopfAffineHom n i z.val j ≠ 0 :=
  (hopfAffineDomain_mk n j (hopfAffineRaw n i z.val)).1 z.property

def hopfOverlapSection (i j : Fin (n+1)) (z : hopfOverlap n i j) : hopfTotalOpen n j :=
  ⟨hopfAffineSection n i z.val,by
    apply (hopfAffineDomain_proj n j _).1
    rw [hopfAffineSection_projects]
    exact z.property⟩

def hopfTransitionBase (i j : Fin (n+1)) (z : hopfOverlap n i j) : HopfAffine n :=
  hopfAffineRatios n j (hopfAffineHom n i z.val)

def hopfTransitionPhase (i j : Fin (n+1)) (z : hopfOverlap n i j) : Circle :=
  hopfPhase n j (hopfOverlapSection n i j z)

theorem hopfTransitionBase_contMDiff (i j : Fin (n+1)) :
    ContMDiff Iₕ Iₕ ∞ (hopfTransitionBase n i j) := by
  apply contMDiff_pi_space.2
  intro a
  have h₁ : ContMDiff Iₕ 𝓘(ℝ,ℂ) ∞ (fun z : hopfOverlap n i j ↦
      hopfAffineHom n i z.val (j.succAbove a)) :=
    ((contDiff_pi.1 (hopfAffineHom_contDiff n i) (j.succAbove a)).contMDiff).comp contMDiff_subtype_val
  have h₂ : ContMDiff Iₕ 𝓘(ℝ,ℂ) ∞ (fun z : hopfOverlap n i j ↦ hopfAffineHom n i z.val j) :=
    ((contDiff_pi.1 (hopfAffineHom_contDiff n i) j).contMDiff).comp contMDiff_subtype_val
  exact h₁.div₀ h₂ (hopfOverlap_hom_ne_zero n)

theorem hopfTransitionPhase_contMDiff (i j : Fin (n+1)) :
    ContMDiff Iₕ (𝓡 1) ∞ (hopfTransitionPhase n i j) := by
  apply (hopfPhase_contMDiff n j).comp
  apply (ContMDiff.subtypeVal_comp_iff (I := Iₕ) (I' := Iₛ) (hopfTotalOpen n j) _).mp
  exact (hopfAffineSection_contMDiff n i).comp contMDiff_subtype_val

/-- The normalized homogeneous coordinate formula for the actual
circle change-of-section. The positive real normalization cancels. -/
theorem hopfTransitionPhase_formula (i j : Fin (n+1)) (z : hopfOverlap n i j) :
    (hopfTransitionPhase n i j z : ℂ) =
      hopfAffineHom n i z.val j / (‖hopfAffineHom n i z.val j‖ : ℂ) := by
  let a := ‖realifyHopfCoords n (hopfAffineRaw n i z.val).val‖⁻¹
  have ha : 0 < a := inv_pos.mpr
    (norm_pos_iff.2 (realifyHopfCoords_ne_zero n (hopfAffineRaw n i z.val)))
  let v := hopfAffineHom n i z.val j
  let w := complexCoordinates n (hopfAffineSection n i z.val).val j
  have hw : w = (a : ℂ) * v :=
    congrFun (normalizeHopfRaw_complexCoords n (hopfAffineRaw n i z.val)) j
  change w / (‖w‖ : ℂ) = v / (‖v‖ : ℂ)
  rw [hw,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ha.ne')

/-- The actual point obtained in the other chart, using the original
circle action and the actual overlap condition. -/
def hopfChartOverlapPoint (i j : Fin (n+1)) (z : hopfOverlap n i j) (g : Circle) :
    hopfTotalOpen n j :=
  hopfScaleOnOpen n j g (hopfOverlapSection n i j z)

theorem hopfChartOverlapPoint_is_original (i j : Fin (n+1))
    (z : hopfOverlap n i j) (g : Circle) :
    (hopfChartOverlapPoint n i j z g).val = (hopfChartInverse n i (z.val,g)).val := rfl

/-- The true change of the two native smooth charts on every genuine
overlap, for every circle coordinate, including both directions
through exchange of i and j. -/
theorem hopfChartTransition_formula (i j : Fin (n+1)) (z : hopfOverlap n i j) (g : Circle) :
    hopfSmoothChart n j (hopfChartOverlapPoint n i j z g) =
      (hopfTransitionBase n i j z,g * hopfTransitionPhase n i j z) := by
  apply Prod.ext
  · change hopfAffineCoordinates n j
      (hopfProjectivization n (hopfChartOverlapPoint n i j z g).val) = _
    rw [hopfChartOverlapPoint_is_original,hopfChartInverse_projects]
    rfl
  · exact hopfPhase_scale n j g (hopfOverlapSection n i j z)

theorem hopfChartTransition_contMDiff (i j : Fin (n+1)) :
    ContMDiff Iₜ Iₜ ∞ (fun x : hopfOverlap n i j × Circle ↦
      (hopfTransitionBase n i j x.1,x.2 * hopfTransitionPhase n i j x.1)) := by
  exact ((hopfTransitionBase_contMDiff n i j).comp contMDiff_fst).prodMk
    (contMDiff_snd.mul ((hopfTransitionPhase_contMDiff n i j).comp contMDiff_fst))

end CannasHarness.Smooth.Ch25Hopf
