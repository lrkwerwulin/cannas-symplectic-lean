import CannasHarness.Chapter28ActualRegularBookShearTransfer
import CannasHarness.Chapter28FiniteComplexBoundaryPhase
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Chapter28LiteralEuclideanTransitionPhase
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter28FiniteComplexRealSlice
open CannasHarness.Chapter28FiniteComplexBoundaryPhase

variable {ι : Type}

/-- Actual open product of complex disks in the marked coordinates. -/
def actualComplexPolydisk (r : ℝ) : Set (ι→ℂ) :=
  Set.pi univ (fun _ : ι ↦ {z : ℂ | ‖z‖<r})

def actualComplexMomentRadii (z : ι→ℂ) : ι→ℝ := fun i ↦ ‖z i‖^2

variable [Fintype ι]

theorem actualComplexPolydisk_isOpen (r : ℝ) : IsOpen (actualComplexPolydisk (ι:=ι) r) :=
  isOpen_set_pi finite_univ fun _ _↦isOpen_lt continuous_norm continuous_const

variable [DecidableEq ι]

/-- Actual complex phase coefficient of the literal given map f,
obtained by evaluating the verified finite phase at the constant
real parameter zero. No independent choice of phase is used. -/
def euclideanTransitionPhase (F : (ι→ℂ)→(ι→ℂ)) (q : ι→ℝ) : ι→ℂ :=
  finiteComplexPhaseCoefficient (fun p : ComplexRadiusProduct ι ℝ ↦ F p.2) (0,q)

variable (F : (ι→ℂ)→(ι→ℂ)) (r : ℝ) (hr : 0<r)
  (hF : ContDiffOn ℝ ∞ F (actualComplexPolydisk r))
  (hN : ∀z∈actualComplexPolydisk r,∀i : ι,‖F z i‖=‖z i‖)
  (hEq : ∀z∈actualComplexPolydisk r,∀t : ι→Circle,F (finiteCircleRotate t z)=finiteCircleRotate t (F z))

omit [DecidableEq ι] in
include hF in
private theorem aux_contDiff :
    ContDiffOn ℝ ∞ (fun p : ComplexRadiusProduct ι ℝ ↦ F p.2)
      (finiteComplexDiskBox (univ:Set ℝ) r) :=
  hF.comp contDiff_snd.contDiffOn (fun _ hp↦hp.2)

omit [Fintype ι] [DecidableEq ι] in
include hN in
private theorem aux_norm :
    ∀p∈finiteComplexDiskBox (univ:Set ℝ) r,∀i,‖F p.2 i‖=‖p.2 i‖ :=
  fun p hp i ↦ hN p.2 hp.2 i

omit [Fintype ι] [DecidableEq ι] in
include hEq in
private theorem aux_equiv :
    ∀p∈finiteComplexDiskBox (univ:Set ℝ) r,∀t : ι→Circle,
      F (finiteCircleRotate t p.2)=finiteCircleRotate t (F p.2) :=
  fun p hp t ↦ hEq p.2 hp.2 t

include hr hF hEq in
theorem euclideanTransitionPhase_contDiff :
    ContDiffOn ℝ ∞ (euclideanTransitionPhase F) (finiteHalfMomentCorner (r^2)) := by
  let G := fun p : ComplexRadiusProduct ι ℝ ↦ F p.2
  let j := fun q : ι→ℝ ↦ ((0:ℝ),q)
  have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  have h := finiteComplexPhaseCoefficient_smooth G univ r (aux_contDiff F r hF)
    (aux_equiv F r hEq) isOpen_univ hr
  exact h.comp hj.contDiffOn (fun q hq↦⟨mem_univ _,hq⟩)

include hr hF hN in
theorem euclideanTransitionPhase_unit (q : ι→ℝ) (hq : q∈finiteHalfMomentCorner (r^2)) (i : ι) :
    ‖euclideanTransitionPhase F q i‖=1 :=
  finiteComplexPhaseCoefficient_unit (fun p : ComplexRadiusProduct ι ℝ ↦ F p.2) univ r
    isOpen_univ hr (aux_contDiff F r hF) (aux_norm F r hN)
    (0,q) ⟨mem_univ _,hq⟩ i

include hr hF hN hEq in
theorem euclideanTransitionPhase_reconstruct (z : ι→ℂ) (hz : z∈actualComplexPolydisk r) (i : ι) :
    F z i=euclideanTransitionPhase F (actualComplexMomentRadii z) i*z i :=
  finiteComplexPhaseCoefficient_reconstruct (fun p : ComplexRadiusProduct ι ℝ ↦ F p.2) univ r
    isOpen_univ hr (aux_contDiff F r hF) (aux_norm F r hN) (aux_equiv F r hEq)
    (0,z) ⟨mem_univ _,hz⟩ i
end CannasHarness.Chapter28LiteralEuclideanTransitionPhase
