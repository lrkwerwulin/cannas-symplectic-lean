import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The real chart Euler–Lagrange equation for a velocity-affine
Lagrangian. Its true second velocity derivative vanishes; the first-order
equation uses the skew position differential of the velocity covector. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff
namespace CannasHarness.Smooth.Ch19ActualAffine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def bookLagrangian (P : E → ℝ) (A : E → Dual E) (x v : E) : ℝ :=
  P x + A x v

def bookMomentum (P : E → ℝ) (A : E → Dual E) (x v : E) : Dual E :=
  fderiv ℝ (bookLagrangian P A x) v

def bookPosition (P : E → ℝ) (A : E → Dual E) (x v : E) : Dual E :=
  fderiv ℝ (fun y : E => bookLagrangian P A y v) x

theorem bookMomentum_eq (P : E → ℝ) (A : E → Dual E) (x v : E) :
    bookMomentum P A x v = A x := by
  change fderiv ℝ (fun w : E => P x + A x w) v = A x
  have h : HasFDerivAt (fun w : E => P x + A x w) (0 + A x) v :=
    (hasFDerivAt_const (P x) v).add (A x).hasFDerivAt
  simpa only [zero_add] using h.fderiv

theorem book_velocity_hessian_eq_zero (P : E → ℝ) (A : E → Dual E) (x v : E) :
    fderiv ℝ (bookMomentum P A x) v = 0 := by
  have h : bookMomentum P A x = fun _ => A x := funext (bookMomentum_eq P A x)
  rw [h]
  exact (hasFDerivAt_const (A x) v).fderiv

theorem bookPosition_apply {P : E → ℝ} {A : E → Dual E} {x : E}
    (hP : DifferentiableAt ℝ P x) (hA : DifferentiableAt ℝ A x) (v u : E) :
    bookPosition P A x v u = fderiv ℝ P x u + fderiv ℝ A x u v := by
  have hv : HasFDerivAt (fun y => A y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ A x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hA.hasFDerivAt
  have he := (hP.hasFDerivAt.add hv).fderiv
  exact congrArg (fun L : Dual E => L u) he

def bookSkew (A : E → Dual E) (x : E) : E →L[ℝ] Dual E :=
  fderiv ℝ A x - (fderiv ℝ A x).flip

theorem bookSkew_apply (A : E → Dual E) (x v u : E) :
    bookSkew A x v u = fderiv ℝ A x v u - fderiv ℝ A x u v := rfl

theorem bookSkew_alternating (A : E → Dual E) (x v : E) :
    bookSkew A x v v = 0 := by rw [bookSkew_apply, sub_self]

theorem bookSkew_contDiffOn [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U)
    {A : E → Dual E} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (bookSkew A) U := by
  have hd := hA.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hf : ContDiffOn ℝ ∞ (fun x => (fderiv ℝ A x).flip) U := by
    apply contDiffOn_clm_apply.mpr
    intro y
    apply contDiffOn_clm_apply.mpr
    intro z
    change ContDiffOn ℝ ∞ (fun x => fderiv ℝ A x z y) U
    exact (hd.clm_apply (contDiffOn_const (c := z))).clm_apply
      (contDiffOn_const (c := y))
  exact hd.sub hf

def Nonsingular (U : Set E) (A : E → Dual E) : Prop :=
  ∀ x ∈ U, Bijective (bookSkew A x)

theorem bookSkew_invertible [FiniteDimensional ℝ E]
    {A : E → Dual E} {x : E} (h : Bijective (bookSkew A x)) :
    (bookSkew A x).IsInvertible := by
  let e := LinearEquiv.ofBijective (bookSkew A x).toLinearMap h
  exact ⟨e.toContinuousLinearEquiv, by ext v; rfl⟩

def bookField (P : E → ℝ) (A : E → Dual E) (x : E) : E :=
  (bookSkew A x).inverse (fderiv ℝ P x)

theorem bookField_contDiffOn [FiniteDimensional ℝ E]
    {P : E → ℝ} {A : E → Dual E} {U : Set E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ ∞ P U) (hA : ContDiffOn ℝ ∞ A U)
    (hK : Nonsingular U A) :
    ContDiffOn ℝ ∞ (bookField P A) U := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hM := bookSkew_contDiffOn hU hA
  have hI : ContDiffOn ℝ ∞ (fun x => (bookSkew A x).inverse) U :=
    fun x hx => (bookSkew_invertible (hK x hx)).contDiffAt_map_inverse.comp_contDiffWithinAt x (hM x hx)
  exact hI.clm_apply (hP.fderiv_of_isOpen hU (by simp))

/-- The author’s sign: the row i, column j is dⱼ Aᵢ minus dᵢ Aⱼ.
No invertibility is needed for this equation before solving it. -/
theorem book_eulerLagrangeWithin_iff_skew
    {P : E → ℝ} {A : E → Dual E} {γ : ℝ → E} {v : ℝ → E}
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hP : DifferentiableAt ℝ P (γ t)) (hA : DifferentiableAt ℝ A (γ t))
    (hγ : HasDerivWithinAt γ (v t) I t) :
    HasDerivWithinAt (fun s => bookMomentum P A (γ s) (v s))
      (bookPosition P A (γ t) (v t)) I t ↔
        bookSkew A (γ t) (v t) = fderiv ℝ P (γ t) := by
  have hq := hA.hasFDerivAt.comp_hasDerivWithinAt t hγ
  have hh : HasDerivWithinAt (fun s => bookMomentum P A (γ s) (v s))
      (fderiv ℝ A (γ t) (v t)) I t :=
    hq.congr_of_mem (fun s _ => bookMomentum_eq P A (γ s) (v s)) ht
  constructor
  · intro h
    have he := hh.derivWithin hI |>.symm.trans (h.derivWithin hI)
    ext u
    have heval := congrArg (fun L : Dual E => L u) he
    rw [bookPosition_apply hP hA] at heval
    exact sub_eq_iff_eq_add.mpr heval
  · intro h
    apply hh.congr_deriv
    ext u
    have heval := congrArg (fun L : Dual E => L u) h
    change fderiv ℝ A (γ t) (v t) u - fderiv ℝ A (γ t) u (v t) = _ at heval
    rw [bookPosition_apply hP hA]
    exact sub_eq_iff_eq_add.mp heval

theorem book_eulerLagrangeWithin_iff_field [FiniteDimensional ℝ E]
    {P : E → ℝ} {A : E → Dual E} {γ : ℝ → E} {v : ℝ → E}
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hP : DifferentiableAt ℝ P (γ t)) (hA : DifferentiableAt ℝ A (γ t))
    (hK : Bijective (bookSkew A (γ t))) (hγ : HasDerivWithinAt γ (v t) I t) :
    HasDerivWithinAt (fun s => bookMomentum P A (γ s) (v s))
      (bookPosition P A (γ t) (v t)) I t ↔
        v t = bookField P A (γ t) := by
  rw [book_eulerLagrangeWithin_iff_skew ht hI hP hA hγ]
  unfold bookField
  rw [eq_comm (a := v t), (bookSkew_invertible hK).inverse_apply_eq, eq_comm]

#print axioms book_velocity_hessian_eq_zero
#print axioms bookPosition_apply
#print axioms bookField_contDiffOn
#print axioms book_eulerLagrangeWithin_iff_skew
#print axioms book_eulerLagrangeWithin_iff_field

end CannasHarness.Smooth.Ch19ActualAffine
