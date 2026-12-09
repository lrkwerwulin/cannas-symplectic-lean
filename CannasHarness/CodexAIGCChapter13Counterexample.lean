import CannasHarness.CodexAIGCChapter13Deformation
import CannasHarness.CodexAIGCUnnumbered10ContactSplitting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! §13.3, PDF 84 b002: the literal counterexample to the converse. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

abbrev Ch13R4 := Fin 4 → ℝ

private def ch13Cov (i : Fin 4) : Ch13R4 →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- The wedge of the indicated two coordinate covectors, in that order. -/
def ch13CoordinateWedge (i j : Fin 4) : Ch13R4 [⋀^Fin 2]→L[ℝ] ℝ :=
  ch10WedgeCovector (ch13Cov i)
    (ContinuousAlternatingMap.ofSubsingleton ℝ Ch13R4 ℝ (0 : Fin 1) (ch13Cov j))

theorem ch13CoordinateWedge_eval (i j : Fin 4) (u v : Ch13R4) :
    ch13CoordinateWedge i j ![u,v] = u i * v j - v i * u j := by
  unfold ch13CoordinateWedge ch10WedgeCovector
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h : Fin.removeNth (1 : Fin 2) ![u,v] (0 : Fin 1) = u := rfl
  simp [ch13Cov, sub_eq_add_neg, h]

/-- Coordinate order is x₁,y₁,x₂,y₂; the third term is +s dy₁∧dx₂. -/
def ch13CounterexampleFiber (t : ℝ) : Ch13R4 [⋀^Fin 2]→L[ℝ] ℝ :=
  Real.cos (Real.pi * t) • (ch13CoordinateWedge 0 1 + ch13CoordinateWedge 2 3) +
  Real.sin (Real.pi * t) • (ch13CoordinateWedge 0 3 + ch13CoordinateWedge 1 2)

def ch13CounterexampleFamily (t : ℝ) : Form Ch13R4 Ch13R4 2 :=
  fun _ => ch13CounterexampleFiber t

private theorem ch13Counterexample_eval (t : ℝ) (u v : Ch13R4) :
    ch13CounterexampleFiber t ![u,v] =
      Real.cos (Real.pi*t) * (u 0*v 1-v 0*u 1 + (u 2*v 3-v 2*u 3)) +
      Real.sin (Real.pi*t) * (u 0*v 3-v 0*u 3 + (u 1*v 2-v 1*u 2)) := by
  simp only [ch13CounterexampleFiber, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ch13CoordinateWedge_eval]

/-- Nondegeneracy: the two coordinate blocks are rotations. -/
theorem ch13Counterexample_nondegenerate (t : ℝ) :
    (ch13CounterexampleFamily t).IsNondegenerate := by
  intro p u hu
  let U : Ch13R4 := u
  let c := Real.cos (Real.pi*t)
  let s := Real.sin (Real.pi*t)
  have htest (v : Ch13R4) : c * (U 0*v 1-v 0*U 1 + (U 2*v 3-v 2*U 3)) +
      s * (U 0*v 3-v 0*U 3 + (U 1*v 2-v 1*U 2)) = 0 :=
    (ch13Counterexample_eval t U v).symm.trans (hu v)
  have e0 : -c * U 1 - s * U 3 = 0 := by
    have h := htest ![1,0,0,0]
    simp at h
    linarith
  have e1 : c * U 0 - s * U 2 = 0 := by
    have h := htest ![0,1,0,0]
    simp at h
    linarith
  have e2 : -c * U 3 + s * U 1 = 0 := by
    have h := htest ![0,0,1,0]
    simp at h
    linarith
  have e3 : c * U 2 + s * U 0 = 0 := by
    have h := htest ![0,0,0,1]
    simp at h
    linarith
  have hc : c^2 + s^2 = 1 := by
    simpa only [add_comm] using Real.sin_sq_add_cos_sq (Real.pi*t)
  have h0 : U 0 = 0 := by linear_combination c*e1+s*e3-U 0*hc
  have h1 : U 1 = 0 := by linear_combination -c*e0+s*e2-U 1*hc
  have h2 : U 2 = 0 := by linear_combination -s*e1+c*e3-U 2*hc
  have h3 : U 3 = 0 := by linear_combination -s*e0-c*e2-U 3*hc
  change U = 0
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem ch13Counterexample_inChart (t : ℝ) (p : Ch13R4) :
    (ch13CounterexampleFamily t).inChart p = fun _ => ch13CounterexampleFiber t := by
  funext y
  unfold Form.inChart Form.pullback
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, ch13CounterexampleFamily]
  change (ch13CounterexampleFiber t).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,Ch13R4) 𝓘(ℝ,Ch13R4) (id : Ch13R4 → Ch13R4) y) = _
  rw [mfderiv_id]
  ext v
  rfl

theorem ch13Counterexample_symplectic (t : ℝ) : (ch13CounterexampleFamily t).IsSymplectic := by
  refine ⟨?_,?_,ch13Counterexample_nondegenerate t⟩
  · intro p
    rw [ch13Counterexample_inChart]
    exact contDiffOn_const
  · intro p y hy
    rw [ch13Counterexample_inChart]
    simp only [extDerivWithin]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem ch13Counterexample_joint_smooth : Form.IsSmoothFamily ch13CounterexampleFamily Set.univ := by
  intro p
  let A := ch13CoordinateWedge 0 1 + ch13CoordinateWedge 2 3
  let B := ch13CoordinateWedge 0 3 + ch13CoordinateWedge 1 2
  have ht : ContDiff ℝ ∞ (fun z : ℝ × Ch13R4 => Real.pi * z.1) :=
    contDiff_const.mul contDiff_fst
  have h := ((Real.contDiff_cos.comp ht).smul (contDiff_const (c := A))).add
    ((Real.contDiff_sin.comp ht).smul (contDiff_const (c := B)))
  refine h.contDiffOn.congr ?_
  intro z hz
  rw [ch13Counterexample_inChart]
  rfl

theorem ch13Counterexample_opposite_endpoints :
    ch13CounterexampleFamily 1 = -ch13CounterexampleFamily 0 := by
  funext p
  change ch13CounterexampleFiber 1 = -ch13CounterexampleFiber 0
  simp [ch13CounterexampleFiber, Real.cos_pi, Real.sin_pi, add_comm]

/-- The original path shows deformation equivalence but no shared compatible J. -/
theorem ch13_deformation_without_common_compatible
    : let w₀ : SymplecticForm Ch13R4 Ch13R4 :=
        ⟨ch13CounterexampleFamily 0, ch13Counterexample_symplectic 0⟩
      let w₁ : SymplecticForm Ch13R4 Ch13R4 :=
        ⟨ch13CounterexampleFamily 1, ch13Counterexample_symplectic 1⟩
      DeformationEquivalent w₀ w₁ ∧
        ¬ ∃ J : AlmostComplexStructure Ch13R4 Ch13R4, J.IsCompatible w₀ ∧ J.IsCompatible w₁ := by
  dsimp only
  refine ⟨⟨ch13CounterexampleFamily,rfl,rfl,
    fun p => (ch13Counterexample_joint_smooth p).mono (by intro x hx; exact ⟨Set.mem_univ _,hx.2⟩),
    fun t _ => ch13Counterexample_symplectic t⟩,?_⟩
  rintro ⟨J,⟨g₀,h₀⟩,⟨g₁,h₁⟩⟩
  let p : Ch13R4 := 0
  let v : Ch13R4 := ![1,0,0,0]
  have hv : v ≠ 0 := by
    intro h
    have hh := congrArg (fun q : Ch13R4 => q 0) h
    norm_num [v] at hh
  have hp₀ := (g₀.metric p).positive v hv
  have hp₁ := (g₁.metric p).positive v hv
  rw [h₀ p v v] at hp₀
  rw [h₁ p v v] at hp₁
  change 0 < Form.eval₂ (ch13CounterexampleFamily 0) p v (J.endomorphism p v) at hp₀
  change 0 < Form.eval₂ (ch13CounterexampleFamily 1) p v (J.endomorphism p v) at hp₁
  rw [ch13Counterexample_opposite_endpoints] at hp₁
  change 0 < -(Form.eval₂ (ch13CounterexampleFamily 0) p v (J.endomorphism p v)) at hp₁
  linarith

#print axioms ch13CoordinateWedge_eval
#print axioms ch13Counterexample_nondegenerate
#print axioms ch13Counterexample_symplectic
#print axioms ch13Counterexample_joint_smooth
#print axioms ch13Counterexample_opposite_endpoints
#print axioms ch13_deformation_without_common_compatible
end CannasHarness.Smooth
