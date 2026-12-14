import CannasHarness.Chapter20ActualStabilityRange
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Cannas da Silva Proposition 20.7/HW15 #4(b): the genuine gradient is
a smooth diffeomorphism from the original vector space onto the exact
open stable image. Definition 20.8 and Theorem 20.9 give the actual
attained supremum dual and its evaluation derivative there.
No quadratic growth and no full-dual surjectivity.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CannasHarness.Chapter20ActualStableLegendreInverse

open CannasHarness.Chapter20ActualAffineStabilitySet
open CannasHarness.Chapter20ActualStabilityRange

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "D" => (V →L[ℝ] ℝ)

/-- The Hessian is a linear isomorphism to the actual continuous dual
because positivity kills its kernel, and the two finite dimensions agree. -/
private theorem hessian_equiv (F : V → ℝ)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) (p : V) :
    ∃ A : V ≃L[ℝ] D, (A : V →L[ℝ] D) = fderiv ℝ (fderiv ℝ F) p := by
  let L : V →L[ℝ] D := fderiv ℝ (fderiv ℝ F) p
  have hI : Function.Injective L := by
    intro x y he
    by_contra h
    have hn := hpos p (x - y) (sub_ne_zero.mpr h)
    have hz : L (x - y) = 0 := (L.map_sub x y).trans (sub_eq_zero.mpr he)
    change 0 < L (x - y) (x - y) at hn
    rw [hz] at hn
    simp at hn
  let J : Module.Dual ℝ V ≃ₗ[ℝ] D := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ D := Module.Finite.of_surjective J.toLinearMap J.surjective
  have hr : Module.finrank ℝ V = Module.finrank ℝ D :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm.trans J.finrank_eq
  let A := LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hI hr
  exact ⟨A.toContinuousLinearEquiv,ContinuousLinearMap.coe_injective rfl⟩

/-- Inverse value on the literal stable image, selected at the true
unique minimizing point. Its default outside the image is not used. -/
def stableInverse (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) (l : D) : V := by
  classical
  exact if hl : l ∈ stableSet F then
    (actual_stable_covector_unique_momentum_and_minimum F hF hpos l hl).choose
  else 0

theorem stableInverse_has_momentum (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v)
    (l : D) (hl : l ∈ stableSet F) :
    fderiv ℝ F (stableInverse F hF hpos l) = l := by
  classical
  rw [stableInverse,dif_pos hl]
  exact (actual_stable_covector_unique_momentum_and_minimum F hF hpos l hl).choose_spec.1

theorem stableInverse_strict_minimizer (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v)
    (l : D) (hl : l ∈ stableSet F) (q : V) (hq : q ≠ stableInverse F hF hpos l) :
    tilt F l (stableInverse F hF hpos l) < tilt F l q := by
  classical
  rw [stableInverse,dif_pos hl] at hq ⊢
  exact (actual_stable_covector_unique_momentum_and_minimum F hF hpos l hl).choose_spec.2.1 q hq

/-- The literal inverse agrees with the original point at every real
gradient covector; it need not be an inverse outside the exact image. -/
theorem stableInverse_left_inverse (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) (p : V) :
    stableInverse F hF hpos (fderiv ℝ F p) = p := by
  classical
  have hl := actual_gradient_is_stable F hF hpos p
  rw [stableInverse,dif_pos hl]
  let m := actual_stable_covector_unique_momentum_and_minimum F hF hpos (fderiv ℝ F p) hl
  exact ((m.choose_spec.2.2 p).mp rfl).symm

/-- The actual selected inverse has inverse-Hessian derivative at the
true stable covector, not merely a derivative in a nominal surrogate. -/
theorem stableInverse_actual_derivative (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v)
    (l : D) (hl : l ∈ stableSet F) :
    ∃ A : V ≃L[ℝ] D,
      (A : V →L[ℝ] D) = fderiv ℝ (fderiv ℝ F) (stableInverse F hF hpos l) ∧
      HasFDerivAt (stableInverse F hF hpos) (A.symm : D →L[ℝ] V) l := by
  let p := stableInverse F hF hpos l
  let g := fderiv ℝ F
  have hr : g p = l := stableInverse_has_momentum F hF hpos l hl
  obtain ⟨A,hA⟩ := hessian_equiv F hpos p
  have hg : ContDiff ℝ ∞ g := hF.fderiv_right (by simp)
  have hfd : HasFDerivAt g (A : V →L[ℝ] D) p := by
    rw [hA]
    exact (hg.differentiable (by simp) p).hasFDerivAt
  have hc : ContDiffAt ℝ ∞ g p := hg.contDiffAt
  have hstrict := hc.hasStrictFDerivAt' hfd (by simp)
  have hi := hstrict.to_local_left_inverse (g := stableInverse F hF hpos)
    (Filter.Eventually.of_forall (stableInverse_left_inverse F hF hpos))
  rw [hr] at hi
  exact ⟨A,hA,hi.hasFDerivAt⟩

/-- The chosen minimizing point agrees with the smooth IFT branch
near every point of the actual stable image. -/
theorem stableInverse_smooth_on_exact_image (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) :
    ContDiffOn ℝ ∞ (stableInverse F hF hpos) (stableSet F) := by
  intro l hl
  let p := stableInverse F hF hpos l
  let g := fderiv ℝ F
  have hr : g p = l := stableInverse_has_momentum F hF hpos l hl
  obtain ⟨A,hA⟩ := hessian_equiv F hpos p
  have hg : ContDiff ℝ ∞ g := hF.fderiv_right (by simp)
  have hd : HasFDerivAt g (A : V →L[ℝ] D) p := by
    rw [hA]
    exact (hg.differentiable (by simp) p).hasFDerivAt
  have hc : ContDiffAt ℝ ∞ g p := hg.contDiffAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have he := (hc.hasStrictFDerivAt' hd hn).localInverse_unique
    (Filter.Eventually.of_forall (stableInverse_left_inverse F hF hpos))
  have h := (hc.to_localInverse hd hn).congr_of_eventuallyEq he
  rw [hr] at h
  exact h.contDiffWithinAt

/-- The original gradient is a genuine partial diffeomorphism with
full original domain and target exactly the stable open image. -/
def actualStableLegendre (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) :
    OpenPartialHomeomorph V D where
  toPartialEquiv :=
    { toFun := fderiv ℝ F
      invFun := stableInverse F hF hpos
      source := univ
      target := stableSet F
      map_source' := fun p _ => actual_gradient_is_stable F hF hpos p
      map_target' := fun _ _ => trivial
      left_inv' := fun p _ => stableInverse_left_inverse F hF hpos p
      right_inv' := fun l hl => stableInverse_has_momentum F hF hpos l hl }
  open_source := isOpen_univ
  open_target := (original_prop20_5 F hF hpos).1
  continuousOn_toFun := (show ContDiff ℝ ∞ (fderiv ℝ F) from
    hF.fderiv_right (by simp)).continuous.continuousOn
  continuousOn_invFun := (stableInverse_smooth_on_exact_image F hF hpos).continuousOn

theorem original_prop20_7_stable_diffeomorphism (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) :
    let e := actualStableLegendre F hF hpos
    e.source = univ ∧ e.target = stableSet F ∧ (e : V → D) = fderiv ℝ F ∧
      ContDiff ℝ ∞ (e : V → D) ∧ ContDiffOn ℝ ∞ (e.symm : D → V) e.target :=
  ⟨rfl,rfl,rfl,hF.fderiv_right (by simp),stableInverse_smooth_on_exact_image F hF hpos⟩

#print axioms stableInverse_has_momentum
#print axioms stableInverse_strict_minimizer
#print axioms stableInverse_left_inverse
#print axioms stableInverse_actual_derivative
#print axioms stableInverse_smooth_on_exact_image
#print axioms original_prop20_7_stable_diffeomorphism

end CannasHarness.Chapter20ActualStableLegendreInverse

namespace CannasHarness.Chapter20ActualStableConvexDual

open CannasHarness.Chapter20ActualAffineStabilitySet
open CannasHarness.Chapter20ActualStableLegendreInverse

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => (V →L[ℝ] ℝ)

def actualConvexDual (F : V → ℝ) (l : D) : ℝ :=
  sSup (Set.range fun x : V => l x - F x)

theorem envelope_hasFDerivAt (F : V → ℝ) (l : D) (I : D → V)
    (B : D →L[ℝ] V) (hI : HasFDerivAt I B l)
    (hF : DifferentiableAt ℝ F (I l)) (hL : fderiv ℝ F (I l) = l) :
    HasFDerivAt (fun k : D => k (I k) - F (I k)) (ContinuousLinearMap.apply ℝ ℝ (I l)) l := by
  have hPair := (hasFDerivAt_id l).clm_apply hI
  have hComp := hF.hasFDerivAt.comp l hI
  have hSub := hPair.sub hComp
  have hD : l.comp B + (ContinuousLinearMap.id ℝ D).flip (I l) -
      (fderiv ℝ F (I l)).comp B = ContinuousLinearMap.apply ℝ ℝ (I l) := by
    ext k
    change l (B k) + k (I l) - (fderiv ℝ F (I l)) (B k) = k (I l)
    rw [hL]
    abel
  rw [← hD]
  exact hSub

variable [FiniteDimensional ℝ V]

theorem actualConvexDual_attained_value (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ x v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    (l : D) (hl : l ∈ stableSet F) :
    actualConvexDual F l = l (stableInverse F hF hpos l) - F (stableInverse F hF hpos l) := by
  let p := stableInverse F hF hpos l
  have hg : IsGreatest (Set.range fun x : V => l x - F x) (l p - F p) := by
    refine ⟨⟨p,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    by_cases he : x = p
    · subst x
      exact le_rfl
    · have hm := stableInverse_strict_minimizer F hF hpos l hl x he
      change F p - l p < F x - l x at hm
      linarith only [hm]
  exact hg.isLUB.csSup_eq (Set.range_nonempty _)

theorem actualConvexDual_derivative_on_stable (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ x v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    (l : D) (hl : l ∈ stableSet F) :
    HasFDerivAt (actualConvexDual F) (ContinuousLinearMap.apply ℝ ℝ (stableInverse F hF hpos l)) l := by
  let I := stableInverse F hF hpos
  obtain ⟨A,_,hI⟩ := stableInverse_actual_derivative F hF hpos l hl
  have hDer := envelope_hasFDerivAt F l I (A.symm : D →L[ℝ] V) hI
    (hF.differentiable (by simp) (I l)) (stableInverse_has_momentum F hF hpos l hl)
  apply hDer.congr_of_eventuallyEq
  filter_upwards [((original_prop20_5 F hF hpos).1).mem_nhds hl] with k hk
  exact actualConvexDual_attained_value F hF hpos k hk

theorem actualConvexDual_smooth_on_stable (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ x v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v) :
    ContDiffOn ℝ ∞ (actualConvexDual F) (stableSet F) := by
  have hI := stableInverse_smooth_on_exact_image F hF hpos
  have hId : ContDiffOn ℝ ∞ (id : D → D) (stableSet F) := contDiff_id.contDiffOn
  have h := (hId.clm_apply hI).sub (hF.comp_contDiffOn hI)
  exact h.congr (fun l hl => actualConvexDual_attained_value F hF hpos l hl)

theorem original_theorem20_9_evaluation (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ x v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    (l : D) (hl : l ∈ stableSet F) (k : D) :
    fderiv ℝ (actualConvexDual F) l k = k (stableInverse F hF hpos l) := by
  calc
    fderiv ℝ (actualConvexDual F) l k =
        (ContinuousLinearMap.apply ℝ ℝ (stableInverse F hF hpos l)) k :=
      congrArg (fun A : D →L[ℝ] ℝ => A k)
        (actualConvexDual_derivative_on_stable F hF hpos l hl).fderiv
    _ = k (stableInverse F hF hpos l) := rfl

#print axioms actualConvexDual_attained_value
#print axioms actualConvexDual_derivative_on_stable
#print axioms actualConvexDual_smooth_on_stable
#print axioms original_theorem20_9_evaluation

end CannasHarness.Chapter20ActualStableConvexDual
