import CannasHarness.CodexAIGCHamiltonian
import CannasHarness.CodexAIGCUnnumbered04MixedHessianOmega
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The gradient and the Hamiltonian vector field
Cannas da Silva §18.2, physical PDF 115:b006. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch18Gradient

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Phase (n : ℕ) := DarbouxModel n

/-- The actual standard complex operator in the book's `(q,p)` convention. -/
def standardJ {n : ℕ} (v : Phase n) : Phase n := (-v.2, v.1)

/-- The Euclidean inner product in the two vector coordinate blocks. -/
def coordinatePairing {n : ℕ} (u v : Phase n) : ℝ :=
  innerSL ℝ u.1 v.1 + innerSL ℝ u.2 v.2

/-- The Euclidean gradient is defined by its pairing with all displacements. -/
def IsCoordinateGradient {n : ℕ} (H : Phase n → ℝ) (x G : Phase n) : Prop :=
  ∀ u : Phase n, coordinatePairing G u = fderiv ℝ H x u

private theorem canonicalValue_eq_pairing {n : ℕ} (u v : Phase n) :
    standardFormValue u v = coordinatePairing (standardJ u) v := by
  unfold standardFormValue coordinatePairing standardJ
  simp only [innerSL_apply_apply, inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, star_trivial]
  rw [Finset.sum_sub_distrib]
  rw [sub_eq_neg_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- With the literal canonical form values at `x`, the canonical
Hamiltonian field yields the Euclidean gradient by applying standard `J`. -/
theorem standardJ_hamiltonianVector_isGradient {n : ℕ}
    (w : SymplecticForm (Phase n) (Phase n)) (H : Phase n → ℝ) (x : Phase n)
    (hw : ∀ u v : Phase n, Form.eval₂ w.form x u v = standardFormValue u v) :
    IsCoordinateGradient H x (standardJ (hamiltonianVector w H x)) := by
  intro u
  rw [← canonicalValue_eq_pairing, ← hw]
  let d := ContinuousAlternatingMap.ofSubsingleton ℝ (Phase n) ℝ (0 : Fin 1)
    (mfderiv 𝓘(ℝ, Phase n) 𝓘(ℝ, ℝ) H x)
  have he := (contractionEquiv w x).apply_symm_apply d
  have hu := congrArg (fun f : Phase n [⋀^Fin 1]→L[ℝ] ℝ ↦ f ![u]) he
  change Form.eval₂ w.form x (hamiltonianVector w H x) u =
    mfderiv 𝓘(ℝ, Phase n) 𝓘(ℝ, ℝ) H x u at hu
  rwa [mfderiv_eq_fderiv] at hu

private def momentumCovectorMap (n : ℕ) : Phase n →L[ℝ] CotangentModel (Coordinates n) :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((innerSL ℝ).comp (ContinuousLinearMap.snd ℝ _ _))

private def omegaTensor (n : ℕ) : Phase n [⋀^Fin 2]→L[ℝ] ℝ :=
  (generatingCoordinateOmega (Coordinates n)).compContinuousLinearMap (momentumCovectorMap n)

/-- Constant canonical form on the whole standard Euclidean phase space. -/
def canonicalEuclideanForm (n : ℕ) : Form (Phase n) (Phase n) 2 :=
  fun _ ↦ omegaTensor n

theorem canonicalEuclideanForm_eval {n : ℕ} (x u v : Phase n) :
    Form.eval₂ (canonicalEuclideanForm n) x u v = standardFormValue u v := by
  change omegaTensor n (![u,v] : Fin 2 → Phase n) = _
  rw [omegaTensor, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : (momentumCovectorMap n : Phase n → CotangentModel (Coordinates n)) ∘ ![u,v] =
      ![(u.1, innerSL ℝ u.2), (v.1, innerSL ℝ v.2)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  rw [generatingCoordinateOmega_eval, canonicalValue_eq_pairing]
  simp [coordinatePairing, standardJ, real_inner_comm v.2 u.1]
  ring

/-- The constant form is symplectic, not just a coordinate two-tensor. -/
def canonicalEuclideanSymplectic (n : ℕ) : SymplecticForm (Phase n) (Phase n) :=
  ⟨canonicalEuclideanForm n, by
    have hchart (p : Phase n) : Form.inChart (canonicalEuclideanForm n) p =
        canonicalEuclideanForm n := by
      funext z
      unfold Form.inChart Form.pullback
      simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
      change (canonicalEuclideanForm n z).compContinuousLinearMap
        (mfderiv 𝓘(ℝ,Phase n) 𝓘(ℝ,Phase n) (id : Phase n → Phase n) z) = _
      rw [mfderiv_id]
      ext v
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro p
      rw [hchart]
      exact contDiffOn_const (c := omegaTensor n)
    · intro p z _
      rw [hchart]
      change extDerivWithin (fun _ : Phase n ↦ omegaTensor n) _ z = 0
      ext v
      simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    · intro p u hu
      have h := hu (standardJ u)
      rw [canonicalEuclideanForm_eval, canonicalValue_eq_pairing] at h
      have h1 : 0 ≤ @inner ℝ (Coordinates n) _ (-u.2) (-u.2) := real_inner_self_nonneg
      have h2 : 0 ≤ @inner ℝ (Coordinates n) _ u.1 u.1 := real_inner_self_nonneg
      change @inner ℝ (Coordinates n) _ (-u.2) (-u.2) +
        @inner ℝ (Coordinates n) _ u.1 u.1 = 0 at h
      have hq : u.1 = 0 := inner_self_eq_zero.mp (by linarith : @inner ℝ (Coordinates n) _ u.1 u.1 = 0)
      have hp : -u.2 = 0 := inner_self_eq_zero.mp
        (by linarith : @inner ℝ (Coordinates n) _ (-u.2) (-u.2) = 0)
      exact Prod.ext hq (neg_eq_zero.mp hp)⟩

/-- The exact printed relation on the constructed canonical Euclidean phase space. -/
theorem canonical_standardJ_hamiltonianVector_isGradient {n : ℕ}
    (H : Phase n → ℝ) (x : Phase n) :
    IsCoordinateGradient H x (standardJ (hamiltonianVector (canonicalEuclideanSymplectic n) H x)) :=
  standardJ_hamiltonianVector_isGradient _ H x (canonicalEuclideanForm_eval x)

/-- The pairing characterization is unique, so the construction is
the Euclidean gradient, not merely a choice of vector satisfying one test. -/
theorem coordinateGradient_existsUnique {n : ℕ} (H : Phase n → ℝ) (x : Phase n) :
    ∃! G : Phase n, IsCoordinateGradient H x G := by
  let g := standardJ (hamiltonianVector (canonicalEuclideanSymplectic n) H x)
  have hg : IsCoordinateGradient H x g := canonical_standardJ_hamiltonianVector_isGradient H x
  refine ⟨g, hg, fun y hy ↦ ?_⟩
  apply Prod.ext
  · apply sub_eq_zero.mp
    let d := y.1 - g.1
    have he := (hy (d, 0)).trans (hg (d, 0)).symm
    simp [coordinatePairing] at he
    have hz : @inner ℝ (Coordinates n) _ d d = 0 := by
      change @inner ℝ (Coordinates n) _ (y.1 - g.1) d = 0
      rw [inner_sub_left, he, sub_self]
    exact inner_self_eq_zero.mp hz
  · apply sub_eq_zero.mp
    let d := y.2 - g.2
    have he := (hy (0, d)).trans (hg (0, d)).symm
    simp [coordinatePairing] at he
    have hz : @inner ℝ (Coordinates n) _ d d = 0 := by
      change @inner ℝ (Coordinates n) _ (y.2 - g.2) d = 0
      rw [inner_sub_left, he, sub_self]
    exact inner_self_eq_zero.mp hz

#print axioms coordinateGradient_existsUnique
#print axioms canonicalEuclideanForm_eval
#print axioms canonicalEuclideanSymplectic
#print axioms canonical_standardJ_hamiltonianVector_isGradient
#print axioms standardJ
#print axioms coordinatePairing
#print axioms IsCoordinateGradient
#print axioms standardJ_hamiltonianVector_isGradient
end CannasHarness.Smooth.Ch18Gradient
