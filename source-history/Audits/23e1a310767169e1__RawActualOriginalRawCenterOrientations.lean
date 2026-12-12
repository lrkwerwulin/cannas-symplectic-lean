import CannasHarness.Chapter28ActualOriginalRawCenterOrientations

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace CannasHarness.RawActualOriginalRawCenterOrientations
open CannasHarness.Chapter28ActualRawSliceAxisWeights

abbrev V := ((Fin 0→ℝ) × (Unit→ℂ))
def negativePlane (x y:V) : ℝ := (x.2 ()).im*(y.2 ()).re-(x.2 ()).re*(y.2 ()).im

def literalNegativeCenter : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ negativePlane
    (by intro u v w; simp only [negativePlane,Prod.snd_add,Pi.add_apply,Complex.add_re,Complex.add_im]; ring)
    (by
      intro r u v
      change (r•u.2 ()).im*(v.2 ()).re-(r•u.2 ()).re*(v.2 ()).im=
        r*((u.2 ()).im*(v.2 ()).re-(u.2 ()).re*(v.2 ()).im)
      rw [Complex.smul_im,Complex.smul_re]
      simp only [smul_eq_mul]
      ring)
    (by intro u v w; simp only [negativePlane,Prod.snd_add,Pi.add_apply,Complex.add_re,Complex.add_im]; ring)
    (by
      intro r u v
      change (u.2 ()).im*(r•v.2 ()).re-(u.2 ()).re*(r•v.2 ()).im=
        r*((u.2 ()).im*(v.2 ()).re-(u.2 ()).re*(v.2 ()).im)
      rw [Complex.smul_im,Complex.smul_re]
      simp only [smul_eq_mul]
      ring)

theorem literalNegativeCenter_alt : literalNegativeCenter.IsAlt := by
  intro x
  change negativePlane x x=0
  unfold negativePlane
  ring

theorem literalNegativeCenter_nd : literalNegativeCenter.Nondegenerate := by
  have hl (u:V) (h:∀v:V,literalNegativeCenter u v=0) : u=0 := by
    have h₁ := h (actualRawCenterAxis () 1)
    have hI := h (actualRawCenterAxis () Complex.I)
    change negativePlane u (actualRawCenterAxis () 1)=0 at h₁
    change negativePlane u (actualRawCenterAxis () Complex.I)=0 at hI
    simp [negativePlane,actualRawCenterAxis_apply] at h₁ hI
    refine Prod.ext (funext fun i↦Fin.elim0 i) (funext fun j↦?_ )
    cases j
    apply Complex.ext
    · change (u.2 ()).re=0
      linarith only [hI]
    · change (u.2 ()).im=0
      exact h₁
  refine ⟨hl,fun u h↦hl u (fun v↦?_)⟩
  have he := literalNegativeCenter_alt.neg_eq u v
  rw [h v] at he
  exact neg_eq_zero.mp he

theorem literalNegativeCenter_halfTurn (i:Unit) (v w:V) :
    literalNegativeCenter (actualRawCenterSingleFlip i v) (actualRawCenterSingleFlip i w)=
      literalNegativeCenter v w := by
  cases i
  change negativePlane (actualRawCenterSingleFlip () v) (actualRawCenterSingleFlip () w)=negativePlane v w
  change (-v.2 ()).im*(-w.2 ()).re-(-v.2 ()).re*(-w.2 ()).im=
    (v.2 ()).im*(w.2 ()).re-(v.2 ()).re*(w.2 ()).im
  simp only [Complex.neg_im,Complex.neg_re]
  ring

/-- A true negatively oriented native complex plane does not pass
off the old imaginary axis as positive. The computed orientation
must reverse it, and the actual resulting area is +1. -/
theorem literal_negative_slice_needs_conjugation :
    ∃ s:Unit→Bool,s ()=true ∧
      literalNegativeCenter (actualRawCenterAxis () 1)
        (actualRawCenterAxis () (if s () then -Complex.I else Complex.I))=1 := by
  obtain ⟨s,hs⟩ := actualRawCenterAxis_positive_orientation literalNegativeCenter
    literalNegativeCenter_alt literalNegativeCenter_nd literalNegativeCenter_halfTurn
  have hh := hs ()
  change 0<negativePlane (actualRawCenterAxis () 1)
    (actualRawCenterAxis () (if s () then -Complex.I else Complex.I)) at hh
  cases h:s () with
  | false => norm_num [h,negativePlane,actualRawCenterAxis_apply] at hh
  | true =>
    refine ⟨s,h,?_⟩
    change negativePlane (actualRawCenterAxis () 1)
      (actualRawCenterAxis () (if s () then -Complex.I else Complex.I))=1
    simp [h,negativePlane,actualRawCenterAxis_apply]

#print axioms literal_negative_slice_needs_conjugation
end CannasHarness.RawActualOriginalRawCenterOrientations
