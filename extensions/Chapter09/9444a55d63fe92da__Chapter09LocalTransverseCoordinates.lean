import CannasHarness.Chapter09OpenSetInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09LocalTransverseCoordinates
variable {F E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Complement splitting of an actual injective derivative. -/
def splitEquiv (A : F →L[ℝ] E) (hA : Function.Injective A)
    (C : Submodule ℝ E) (hC : IsCompl A.toLinearMap.range C) :
    (F×C) ≃L[ℝ] E :=
  (((LinearEquiv.ofInjective A.toLinearMap hA).prodCongr (LinearEquiv.refl ℝ C)).trans
    (Submodule.prodEquivOfIsCompl A.toLinearMap.range C hC)).toContinuousLinearEquiv

theorem splitEquiv_apply (A : F →L[ℝ] E) (hA : Function.Injective A)
    (C : Submodule ℝ E) (hC : IsCompl A.toLinearMap.range C) (z : F×C) :
    splitEquiv A hA C hC z=A z.1+(z.2:E) := rfl

/-- The chart thickening is an ACTUAL smooth local diffeomorphism.
The complement and the inverse are constructed. This is the local
transverse-coordinate step, not a global tubular-neighborhood theorem. -/
theorem exists_transverse_partialDiffeomorph {s : Set F} (hs : IsOpen s)
    (f : F→E) (hf : ContDiffOn ℝ ∞ f s) (a : F) (ha : a∈s)
    (hA : Function.Injective (fderiv ℝ f a)) :
    ∃ C : Submodule ℝ E, IsCompl (fderiv ℝ f a).toLinearMap.range C ∧
      ∃ e : PartialDiffeomorph 𝓘(ℝ,F×C) 𝓘(ℝ,E) (F×C) E ∞,
        (a,0)∈e.source ∧ (∀ z∈e.source,z.1∈s) ∧
          (∀ z : F×C,e z=f z.1+(z.2:E)) := by
  obtain ⟨C,hC⟩ := Submodule.exists_isCompl (fderiv ℝ f a).toLinearMap.range
  letI : CompleteSpace (F×C) := FiniteDimensional.complete ℝ (F×C)
  let A := fderiv ℝ f a
  let L := splitEquiv A hA C hC
  let H : F×C→E := fun z=>f z.1+(z.2:E)
  have hH : ContDiffOn ℝ ∞ H (s×ˢuniv) :=
    (hf.comp contDiffOn_fst (fun _ hz=>hz.1)).add
      ((C.subtypeL : C→L[ℝ] E).contDiff.contDiffOn.comp
        contDiffOn_snd (fun _ _=>mem_univ _))
  have hDf : HasFDerivAt f A a :=
    (hf.contDiffAt (hs.mem_nhds ha)).differentiableAt (by simp) |>.hasFDerivAt
  have hDH : HasFDerivAt H (L : (F×C)→L[ℝ]E) (a,0) := by
    have hh := (hDf.comp (a,(0:C)) hasFDerivAt_fst).add
      ((C.subtypeL : C→L[ℝ] E).hasFDerivAt.comp (a,(0:C)) hasFDerivAt_snd)
    have hL : (L : (F×C)→L[ℝ]E)=
        A.comp (ContinuousLinearMap.fst ℝ F C)+C.subtypeL.comp (ContinuousLinearMap.snd ℝ F C) := by
      apply ContinuousLinearMap.ext
      intro z
      exact splitEquiv_apply A hA C hC z
    rw [hL]
    exact hh
  obtain ⟨e,he,hes,heq⟩ := Ch09OpenSetInverse.exists_partialDiffeomorph
    (hs.prod isOpen_univ) H hH (a,0) ⟨ha,mem_univ _⟩ L hDH
  exact ⟨C,hC,e,he,fun z hz=>(hes hz).1,heq⟩

#print axioms splitEquiv_apply
#print axioms exists_transverse_partialDiffeomorph
end CannasHarness.Smooth.Ch09LocalTransverseCoordinates
