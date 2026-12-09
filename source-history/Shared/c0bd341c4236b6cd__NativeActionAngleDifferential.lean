import CannasHarness.NativeActionAngle

noncomputable section
open scoped BigOperators

namespace CannasHarness.NativeDelzant

abbrev RealAngleLift (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

def positiveLift (n : ℕ) : Set (RealAngleLift n) := {x | ∀ i, 0 < x.1 i}

theorem positiveLift_isOpen (n : ℕ) : IsOpen (positiveLift n) := by
  rw [show positiveLift n = ⋂ i, {x : RealAngleLift n | 0 < x.1 i} by ext; simp [positiveLift]]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const
      ((continuous_apply i).comp continuous_fst))

def actionAngleLift {n : ℕ} (x : RealAngleLift n) : Fin n → ℂ :=
  fun i => actionAnglePoint (x.1 i) (x.2 i)

private theorem differentiableAt_of_translated {f : ℝ → ℂ} {a : ℝ}
    (h : DifferentiableAt ℝ (fun t : ℝ => f (a + t)) 0) : DifferentiableAt ℝ f a := by
  let g : ℝ → ℝ := fun y => y - a
  have hg : DifferentiableAt ℝ g a := differentiableAt_id.sub_const a
  have h' : DifferentiableAt ℝ (fun t : ℝ => f (a + t)) (g a) := by
    simpa only [g, sub_self] using h
  have hEq : (fun t : ℝ => f (a + t)) ∘ g = f := by
    funext y
    change f (a + (y - a)) = f y
    rw [show a + (y - a) = y by ring]
  rw [← hEq]
  exact h'.comp a hg

private theorem momentRadius_differentiableAt {b : ℝ} (hb : 0 < b) :
    DifferentiableAt ℝ (fun y : ℝ => (momentRadius y : ℂ)) b := by
  apply differentiableAt_of_translated
  simpa only [mul_one] using ((momentRadius_line hb 1).ofReal_comp).differentiableAt

private theorem periodOnePhase_differentiableAt (a : ℝ) :
    DifferentiableAt ℝ (fun y : ℝ => (periodOnePhase y : ℂ)) a := by
  apply differentiableAt_of_translated
  simpa only [mul_one] using (periodOnePhase_line a 1).differentiableAt

theorem actionAngleLift_differentiableAt {n : ℕ} {x : RealAngleLift n} (hx : x ∈ positiveLift n) :
    DifferentiableAt ℝ actionAngleLift x := by
  apply differentiableAt_pi.mpr
  intro i
  have hb : DifferentiableAt ℝ (fun y : RealAngleLift n => y.1 i) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).differentiableAt).comp x
      differentiableAt_fst
  have ha : DifferentiableAt ℝ (fun y : RealAngleLift n => y.2 i) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).differentiableAt).comp x
      differentiableAt_snd
  exact ((periodOnePhase_differentiableAt _).comp x ha).mul
    ((momentRadius_differentiableAt (hx i)).comp x hb)

theorem actionAngleLift_fderiv_apply {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) (v : RealAngleLift n) :
    fderiv ℝ actionAngleLift x v = fun i => actionAngleVelocity (x.1 i) (x.2 i) (v.1 i) (v.2 i) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h := (actionAngleLift_differentiableAt hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
    (by simp : x = x + (0 : ℝ) • v)
  have hv := standardActionAngle_line x.1 x.2 v.1 v.2 hx
  exact h.unique hv

theorem standardOmega_fderiv_actionAngle {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) (v u : RealAngleLift n) :
    standardOmega (fderiv ℝ actionAngleLift x v) (fderiv ℝ actionAngleLift x u) =
      ∑ i, (v.1 i * u.2 i - v.2 i * u.1 i) := by
  rw [actionAngleLift_fderiv_apply hx, actionAngleLift_fderiv_apply hx]
  exact standardOmega_actionAngle _ _ _ _ _ _ hx

theorem periodOnePhase_int_shift (a : ℝ) (k : ℤ) :
    periodOnePhase (a + (k : ℝ)) = periodOnePhase a := by
  have hz : (((k : ℝ) : AddCircle (1 : ℝ))) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨k, by simp⟩
  simp only [periodOnePhase, AddCircle.coe_add (1 : ℝ), hz, add_zero]

theorem actionAngleLift_int_shift {n : ℕ} (x : RealAngleLift n) (k : Fin n → ℤ) :
    actionAngleLift (x.1, fun i => x.2 i + (k i : ℝ)) = actionAngleLift x := by
  funext i
  simp only [actionAngleLift, actionAnglePoint, periodOnePhase_int_shift]

theorem actionAngleLift_fderiv_int_shift {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) (k : Fin n → ℤ) :
    fderiv ℝ actionAngleLift (x.1, fun i => x.2 i + (k i : ℝ)) =
      fderiv ℝ actionAngleLift x := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  rw [actionAngleLift_fderiv_apply (show (x.1, fun i => x.2 i + (k i : ℝ)) ∈ positiveLift n from hx),
    actionAngleLift_fderiv_apply hx]
  simp only [actionAngleVelocity, periodOnePhase_int_shift]

end CannasHarness.NativeDelzant
