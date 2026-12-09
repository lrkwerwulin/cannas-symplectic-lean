import CannasHarness.CodexAIGCUnnumbered29RealPadding
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The explicit positive square-root Delzant vertex chart

Cannas da Silva §29.1. Use the moment convention λ - π‖z‖², solve for
the dual variable from the retained components, and choose positive
real radii on the omitted components.
-/

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Smooth

open scoped ContDiff

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (I : ι → Prop) [DecidablePred I]

local notation "C₀" => ({i : ι // I i} → ℂ)
local notation "R₀" => ({i : ι // I i} → ℝ)

/-- The retained components of the ambient moment map, in the convention
λᵢ − π‖zᵢ‖². -/
def delzantRetainedMoment (lam : ι → ℝ) (q : C₀) : R₀ :=
  fun i ↦ lam i - Real.pi * Complex.normSq (q i)

/-- The real squared radius to reconstruct in a complementary coordinate. -/
def delzantVertexSquaredRadius (lam : ι → ℝ) (solve : R₀ →L[ℝ] X)
    (dual : ι → X →L[ℝ] ℝ) (j : {i : ι // ¬ I i}) (q : C₀) : ℝ :=
  (lam j - dual j (solve (delzantRetainedMoment I lam q))) / Real.pi

/-- Open chart domain: all complementary coordinates have strictly
positive squared radius. -/
def delzantVertexRadiusDomain (lam : ι → ℝ) (solve : R₀ →L[ℝ] X)
    (dual : ι → X →L[ℝ] ℝ) : Set C₀ :=
  {q | ∀ j, 0 < delzantVertexSquaredRadius I lam solve dual j q}

def delzantVertexRadius (lam : ι → ℝ) (solve : R₀ →L[ℝ] X)
    (dual : ι → X →L[ℝ] ℝ) (j : {i : ι // ¬ I i}) (q : C₀) : ℝ :=
  Real.sqrt (delzantVertexSquaredRadius I lam solve dual j q)

theorem delzantRetainedMoment_smooth (lam : ι → ℝ) :
    ContDiff ℝ ∞ (delzantRetainedMoment I lam) := by
  apply contDiff_pi.mpr
  intro i
  have he : ContDiff ℝ ∞ (fun q : C₀ ↦ (q i).re) :=
    Complex.reCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) i : C₀ →L[ℝ] ℂ).contDiff
  have hi : ContDiff ℝ ∞ (fun q : C₀ ↦ (q i).im) :=
    Complex.imCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) i : C₀ →L[ℝ] ℂ).contDiff
  simp only [delzantRetainedMoment, Complex.normSq_apply]
  exact contDiff_const.sub (contDiff_const.mul ((he.mul he).add (hi.mul hi)))

theorem delzantVertexSquaredRadius_smooth (lam : ι → ℝ) (solve : R₀ →L[ℝ] X)
    (dual : ι → X →L[ℝ] ℝ) (j : {i : ι // ¬ I i}) :
    ContDiff ℝ ∞ (delzantVertexSquaredRadius I lam solve dual j) := by
  have hd := (dual j).contDiff.comp (solve.contDiff.comp (delzantRetainedMoment_smooth I lam))
  exact (contDiff_const.sub hd).div_const Real.pi

theorem delzantVertexRadiusDomain_isOpen (lam : ι → ℝ) (solve : R₀ →L[ℝ] X)
    (dual : ι → X →L[ℝ] ℝ) :
    IsOpen (delzantVertexRadiusDomain I lam solve dual) := by
  rw [show delzantVertexRadiusDomain I lam solve dual =
    ⋂ j : {i : ι // ¬ I i}, delzantVertexSquaredRadius I lam solve dual j ⁻¹' Set.Ioi 0 by
      ext q
      simp [delzantVertexRadiusDomain]]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_Ioi.preimage (delzantVertexSquaredRadius_smooth I lam solve dual j).continuous

theorem delzantVertexRadius_smoothOn (lam : ι → ℝ) (solve : R₀ →L[ℝ] X)
    (dual : ι → X →L[ℝ] ℝ) (j : {i : ι // ¬ I i}) :
    ContDiffOn ℝ ∞ (delzantVertexRadius I lam solve dual j)
      (delzantVertexRadiusDomain I lam solve dual) :=
  (delzantVertexSquaredRadius_smooth I lam solve dual j).contDiffOn.sqrt
    (fun _ hq ↦ (hq j).ne')

/-- The explicit square-root Delzant chart is smooth and its real derivative
pulls the ambient standard form back to the retained standard form. -/
theorem delzantVertexPadding_smoothOn_and_pullback (lam : ι → ℝ) (solve : R₀ →L[ℝ] X)
    (dual : ι → X →L[ℝ] ℝ) :
    let j := delzantRealPadding I (delzantVertexRadius I lam solve dual)
    let D := delzantVertexRadiusDomain I lam solve dual
    ContDiffOn ℝ ∞ j D ∧
      ∀ q ∈ D, (delzantCoordinateStdForm ι).compContinuousLinearMap (fderiv ℝ j q) =
        delzantCoordinateStdForm {i : ι // I i} :=
  delzantRealPadding_smoothOn_and_pullback I _ (delzantVertexRadiusDomain_isOpen I lam solve dual)
    (delzantVertexRadius_smoothOn I lam solve dual)

/-- The same padding realizes the exact ambient moment identities when the
chosen linear solver recovers the retained dual components. -/
theorem delzantVertexPadding_moment_coordinates
    (lam : ι → ℝ) (solve : R₀ →L[ℝ] X) (dual : ι → X →L[ℝ] ℝ)
    (hsolve : ∀ m : R₀, ∀ i : {i : ι // I i}, dual i (solve m) = m i)
    (q : C₀) (hq : q ∈ delzantVertexRadiusDomain I lam solve dual) (i : ι) :
    lam i - Real.pi * Complex.normSq
      (delzantRealPadding I (delzantVertexRadius I lam solve dual) q i) =
      dual i (solve (delzantRetainedMoment I lam q)) := by
  by_cases hi : I i
  · rw [show dual i (solve (delzantRetainedMoment I lam q)) =
      delzantRetainedMoment I lam q ⟨i, hi⟩ from hsolve _ ⟨i, hi⟩]
    simp only [delzantRealPadding, dif_pos hi, delzantRetainedMoment]
  · simp only [delzantRealPadding, dif_neg hi, delzantVertexRadius,
      Complex.normSq_ofReal]
    rw [← pow_two, Real.sq_sqrt (hq ⟨i, hi⟩).le]
    unfold delzantVertexSquaredRadius
    field_simp [Real.pi_ne_zero] <;> ring

#print axioms delzantVertexRadiusDomain_isOpen
#print axioms delzantVertexRadius_smoothOn
#print axioms delzantVertexPadding_smoothOn_and_pullback
#print axioms delzantVertexPadding_moment_coordinates

end CannasHarness.Smooth
