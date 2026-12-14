import CannasHarness.Chapter16ActualProjectivePivotRelabel

/-! For a fixed complex-linear coordinate map the genuine real
d^c and its differentiated pullback intertwine. Permutations
preserve the literal logarithmic potential, so they preserve
the already normalized ambient Fubini--Study pairing. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1560000
noncomputable section

open Set Function
open scoped ContDiff BigOperators
namespace CannasHarness.Ch16HW12Log

open Ch16ActualPotential Ch17ActualKahlerChart Ch17ActualKahlerProduct

variable {n : ℕ}
local notation "V" => HW12ChartCoord n
local notation "Cov" => V →L[ℝ] ℝ
local notation "ρ" => hw12OriginalAffinePotential (n := n)
local notation "J" => modelJ V

theorem hw12PotentialDC_pull_complex_linear (L : V →L[ℂ] V) (f : V → ℝ)
    (hf : ContDiff ℝ ∞ f) (z : V) :
    potentialTrueDC (f ∘ L) z = (potentialTrueDC f (L z)).comp (L.restrictScalars ℝ) := by
  let A := L.restrictScalars ℝ
  have hF : DifferentiableAt ℝ f (A z) := hf.differentiable (by simp) (A z)
  have he : fderiv ℝ (f ∘ L) z = (fderiv ℝ f (A z)).comp A := by
    change fderiv ℝ (f ∘ A) z = _
    rw [fderiv_comp z hF A.differentiableAt,A.fderiv]
  have hJ (u : V) : A (J u) = J (A u) := map_smul L Complex.I u
  apply ContinuousLinearMap.ext
  intro u
  change potentialTrueDC (f ∘ L) z u = potentialTrueDC f (A z) (A u)
  rw [potentialTrueDC_value,potentialTrueDC_value,he,ContinuousLinearMap.comp_apply,hJ]

theorem hw12Potential_two_form_pull_complex_linear (L : V →L[ℂ] V) (f : V → ℝ)
    (hf : ContDiff ℝ ∞ f) (z : V) :
    hw12ActualPotentialAltTwo (f ∘ L) z =
      (hw12ActualPotentialAltTwo f (L z)).compContinuousLinearMap (L.restrictScalars ℝ) := by
  let A := L.restrictScalars ℝ
  let P : Cov →L[ℝ] Cov := (ContinuousLinearMap.compL ℝ V V ℝ).flip A
  let G := potentialTrueDC f
  have hS : ContDiff ℝ ∞ G := contDiffOn_univ.mp (potentialTrueDC_smooth isOpen_univ hf.contDiffOn)
  have hD : DifferentiableAt ℝ G (A z) := hS.differentiable (by simp) (A z)
  have h := P.hasFDerivAt.comp z (hD.hasFDerivAt.comp z A.hasFDerivAt)
  have he : (fun y => P (G (A y))) = potentialTrueDC (f ∘ L) :=
    funext (fun y => (hw12PotentialDC_pull_complex_linear L f hf y).symm)
  change HasFDerivAt (fun y => P (G (A y))) (P.comp ((fderiv ℝ G (A z)).comp A)) z at h
  rw [he] at h
  have hD₂ : fderiv ℝ (potentialTrueDC (f ∘ L)) z =
      P.comp ((fderiv ℝ G (A z)).comp A) := h.fderiv
  have hc : ContDiff ℝ ∞ (f ∘ L) := hf.comp A.contDiff
  apply ContinuousAlternatingMap.ext
  intro w
  let u := w 0
  let v := w 1
  have hslots : (![u,v] : Fin 2 → V) = w := by
    funext j
    fin_cases j <;> rfl
  have hDslots : (A ∘ ![u,v]) = (![A u,A v] : Fin 2 → V) := by
    funext j
    fin_cases j <;> rfl
  rw [← hslots,ContinuousAlternatingMap.compContinuousLinearMap_apply,hDslots,
    hw12ActualPotentialAltTwo_readout isOpen_univ hc.contDiffOn (mem_univ _) u v,
    hw12ActualPotentialAltTwo_readout isOpen_univ hf.contDiffOn (mem_univ (L z)) (A u) (A v),
    potentialTrueRealTwoForm_value,potentialTrueRealTwoForm_value,hD₂]
  rfl

theorem hw12FSPotential_coordinate_permutation (s : Equiv.Perm (Fin (n+1))) :
    (ρ ∘ (hw12CoordPermutationCLM s : V → V)) = ρ := by
  funext z
  change Real.log ((∑ i, Complex.normSq (z (s i))) + 1) =
    Real.log ((∑ i, Complex.normSq (z i)) + 1)
  exact congrArg (fun k : ℝ => Real.log (k+1)) (Equiv.sum_comp (s : Fin (n+1) ≃ Fin (n+1)) (fun i => Complex.normSq (z i)))

theorem hw12AmbientFS_coordinate_permutation (s : Equiv.Perm (Fin (n+1))) (z : V) :
    (hw12ActualAmbientFS (hw12CoordPermutationCLM s z)).compContinuousLinearMap
      ((hw12CoordPermutationCLM s).restrictScalars ℝ) = hw12ActualAmbientFS z := by
  change (hw12ActualPotentialAltTwo ρ (hw12CoordPermutationCLM s z)).compContinuousLinearMap
    ((hw12CoordPermutationCLM s).restrictScalars ℝ) = hw12ActualPotentialAltTwo ρ z
  rw [← hw12Potential_two_form_pull_complex_linear _ _ hw12OriginalAffinePotential_smooth,
    hw12FSPotential_coordinate_permutation s]

#print axioms hw12PotentialDC_pull_complex_linear
#print axioms hw12Potential_two_form_pull_complex_linear
#print axioms hw12FSPotential_coordinate_permutation
#print axioms hw12AmbientFS_coordinate_permutation

end CannasHarness.Ch16HW12Log
