import CannasHarness.Chapter28MomentGaugeLaw

/-! The ACTUAL base one-form alpha |-> alpha(k(xi)) of a Lie-algebra log.
Native continuous alternating forms, native Frechet derivative and native
extDeriv are used; closedness is proved rather than encoded as a field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Chapter28VectorLogOneForm
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Actual evaluation pairing as a bounded linear one-form-valued map.
No bidual inverse or finite-dimensional choice is needed for this direction. -/
def vectorToOneForm : D →L[ℝ] ((D →L[ℝ] ℝ) [⋀^Fin 1]→L[ℝ] ℝ) :=
  let E : D →L[ℝ] ((D →L[ℝ] ℝ) →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ (D →L[ℝ] ℝ)).flip
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := D →L[ℝ] ℝ)
    (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).comp E

@[simp] theorem vectorToOneForm_apply (X : D) (α : D →L[ℝ] ℝ) :
    vectorToOneForm X ![α] = α X := rfl

def logOneForm (k : (D →L[ℝ] ℝ) → D) (ξ : D →L[ℝ] ℝ) :
    (D →L[ℝ] ℝ) [⋀^Fin 1]→L[ℝ] ℝ := vectorToOneForm (k ξ)

@[simp] theorem logOneForm_apply (k : (D →L[ℝ] ℝ) → D) (ξ α : D →L[ℝ] ℝ) :
    logOneForm k ξ ![α] = α (k ξ) := rfl

theorem logOneForm_contDiffOn (k : (D →L[ℝ] ℝ) → D) {U : Set (D →L[ℝ] ℝ)}
    (hk : ContDiffOn ℝ ∞ k U) : ContDiffOn ℝ ∞ (logOneForm k) U := by
  change ContDiffOn ℝ ∞ ((fun X : D ↦ vectorToOneForm (D := D) X) ∘ k) U
  exact ContDiff.comp_contDiffOn (𝕜 := ℝ) (E := D →L[ℝ] ℝ) (F := D)
    (G := (D →L[ℝ] ℝ) [⋀^Fin 1]→L[ℝ] ℝ)
    (g := fun X : D ↦ vectorToOneForm (D := D) X) (f := k)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := D)
      (F := (D →L[ℝ] ℝ) [⋀^Fin 1]→L[ℝ] ℝ) (vectorToOneForm (D := D))) hk

theorem logOneForm_fderiv (k : (D →L[ℝ] ℝ) → D) {ξ : D →L[ℝ] ℝ}
    (hk : DifferentiableAt ℝ k ξ) (α β : D →L[ℝ] ℝ) :
    (fderiv ℝ (logOneForm k) ξ α) ![β] = β (fderiv ℝ k ξ α) := by
  have ht : HasFDerivAt (vectorToOneForm (D := D)) (vectorToOneForm (D := D)) (k ξ) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := D)
      (F := (D →L[ℝ] ℝ) [⋀^Fin 1]→L[ℝ] ℝ) (vectorToOneForm (D := D))
  have H := HasFDerivAt.comp (𝕜 := ℝ) (E := D →L[ℝ] ℝ) (F := D)
    (G := (D →L[ℝ] ℝ) [⋀^Fin 1]→L[ℝ] ℝ) ξ ht hk.hasFDerivAt
  exact congrArg (fun T : (D →L[ℝ] ℝ) →L[ℝ] ((D →L[ℝ] ℝ) [⋀^Fin 1]→L[ℝ] ℝ) ↦ (T α) ![β]) H.fderiv

/-- Symmetry of the ACTUAL log derivative forces the ACTUAL native exterior
derivative of its base one-form to vanish. -/
theorem logOneForm_extDeriv_zero (k : (D →L[ℝ] ℝ) → D) {ξ : D →L[ℝ] ℝ}
    (hk : DifferentiableAt ℝ k ξ)
    (hs : ∀ α β : D →L[ℝ] ℝ, β (fderiv ℝ k ξ α) = α (fderiv ℝ k ξ β)) :
    extDeriv (logOneForm k) ξ = 0 := by
  ext v
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (logOneForm k) ξ) v = 0
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth v = ![v 1] := by funext i; fin_cases i; rfl
  have h1 : (1 : Fin 2).removeNth v = ![v 0] := by funext i; fin_cases i; rfl
  simp only [h0,h1,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul]
  rw [logOneForm_fderiv k hk,logOneForm_fderiv k hk]
  linarith [hs (v 0) (v 1)]

end CannasHarness.Chapter28VectorLogOneForm
