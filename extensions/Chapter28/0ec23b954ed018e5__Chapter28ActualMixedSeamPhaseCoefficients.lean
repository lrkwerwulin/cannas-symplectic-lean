import CannasHarness.Chapter28ActualInvariantSquaredRadiusDescent
import CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 27000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
open CannasHarness.Chapter28ActualInvariantSquaredRadiusDescent
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter28FiniteComplexBoundaryPhase
open CannasHarness.Chapter28FiniteComplexRealSlice
open CannasHarness.Chapter28FiniteSquaredRadiusBox

variable {I J : Type}
local notation "X" => (J→ℝ)
local notation "C₀" => StockMixedCell I J
local notation "G₀" => StockMixedGroup I J
local notation "P₀" => ComplexRadiusProduct I X
local notation "D₀" => RadiusProduct I X

def actualMixedSeamWindow (U : Set X) (r : ℝ) : Set C₀ :=
  univ×ˢfiniteComplexDiskBox U r

def actualMixedSeamFreeSlice (F : C₀→C₀) (p : P₀) : J→Circle := (F (1,p)).1

def actualMixedSeamCollapsedSlice (F : C₀→C₀) (p : P₀) : I→ℂ := (F (1,p)).2.2

theorem actualMixedSeamWindow_momentComponents
    (F : C₀→C₀) (U : Set X) (r : ℝ)
    (hMom : ∀ p∈actualMixedSeamWindow U r,actualMixedMoment (F p)=actualMixedMoment p)
    (p : C₀) (hp : p∈actualMixedSeamWindow U r) :
    (F p).2.1=p.2.1 ∧ ∀i : I,‖(F p).2.2 i‖=‖p.2.2 i‖ := by
  have hm := hMom p hp
  refine ⟨congrArg (fun q : StockMixedMomentBase I J↦q.1) hm,?_⟩
  intro i
  have he := congrArg (fun q : StockMixedMomentBase I J↦(q.2 i:ℝ)) hm
  change ‖(F p).2.2 i‖^2=‖p.2.2 i‖^2 at he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim id (fun h↦by
    have hNon1 := norm_nonneg ((F p).2.2 i)
    have hNon2 := norm_nonneg (p.2.2 i)
    linarith)

variable [Fintype I] [DecidableEq I] [Fintype J]

/-- Extract genuine relative smooth torus phases from the actual
equivariant seam on the marked mixed box. Free-phase components
descend as even invariants; collapsed-phase components use actual
division at vanishing coordinates, not merely ordinary radial division. -/
theorem exists_actualMixedSeamRelativePhase
    (F : C₀→C₀) (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0<r)
    (hFree : ∀j,ContDiffOn ℝ ∞ (fun p=>(actualMixedSeamFreeSlice F p j:ℂ)) (finiteComplexDiskBox U r))
    (hCollapsed : ContDiffOn ℝ ∞ (actualMixedSeamCollapsedSlice F) (finiteComplexDiskBox U r))
    (hMom : ∀ p∈actualMixedSeamWindow U r,actualMixedMoment (F p)=actualMixedMoment p)
    (hEq : ∀p∈actualMixedSeamWindow U r,∀t : G₀,F (stockMixedAct t p)=stockMixedAct t (F p)) :
    ∃ a : D₀→G₀,
      (∀ j,ContDiffOn ℝ ∞ (fun z=>(a z).1 j |>.val) (finiteHalfSquaredRadiusBox U r)) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun z=>(a z).2 i |>.val) (finiteHalfSquaredRadiusBox U r)) ∧
      (∀p∈actualMixedSeamWindow U r,F p=stockMixedAct (a (finiteComplexSquaredRadius p.2)) p) := by
  classical
  let f := actualMixedSeamFreeSlice F
  let z := actualMixedSeamCollapsedSlice F
  let B := finiteHalfSquaredRadiusBox (ι:=I) U r
  have hLift (p : P₀) (t : I→Circle) :
      stockMixedAct (1,t) (1,p)=(1,(p.1,finiteCircleRotate t p.2)) := by
    apply Prod.ext
    · change (1:J→Circle)*1=1
      rw [one_mul]
    · rfl
  have hZEq (p : P₀) (hp : p∈finiteComplexDiskBox U r) (t : I→Circle) :
      z (p.1,finiteCircleRotate t p.2)=finiteCircleRotate t (z p) := by
    have ht := hEq (1,p) ⟨mem_univ _,hp⟩ (1,t)
    rw [hLift] at ht
    exact congrArg (fun q : C₀↦q.2.2) ht
  have hFInv (p : P₀) (hp : p∈finiteComplexDiskBox U r) (t : I→Circle) :
      f (p.1,finiteCircleRotate t p.2)=f p := by
    have ht := hEq (1,p) ⟨mem_univ _,hp⟩ (1,t)
    rw [hLift] at ht
    have h := congrArg (fun q : C₀↦q.1) ht
    change f (p.1,finiteCircleRotate t p.2)=1*f p at h
    rwa [one_mul] at h
  have hZN (p : P₀) (hp : p∈finiteComplexDiskBox U r) (i : I) : ‖z p i‖=‖p.2 i‖ :=
    (actualMixedSeamWindow_momentComponents F U r hMom (1,p) ⟨mem_univ _,hp⟩).2 i
  let aF : D₀→(J→Circle) := fun q↦f (finiteComplexRealEmbed (finiteSignedSqrt q))
  let aZ : D₀→(I→Circle) := fun q i↦if hq:q∈B then
    finiteActualCirclePhase z U r hU hr hCollapsed hZN ⟨q,hq⟩ i else 1
  refine ⟨fun q↦(aF q,aZ q),?_,?_,?_⟩
  · intro j
    exact actualInvariantSquaredRadiusDescent_contDiffOn (fun p=>(f p j:ℂ)) U hU r hr (hFree j)
      (fun p hp t↦congrArg (fun a : J→Circle=>(a j:ℂ)) (hFInv p hp t))
  · intro i
    refine ((contDiffOn_pi.mp
      (finiteComplexPhaseCoefficient_smooth z U r hCollapsed hZEq hU hr)) i).congr ?_
    intro q hq
    change (aZ q i:ℂ)=finiteComplexPhaseCoefficient z q i
    unfold aZ
    rw [dif_pos hq]
    rfl
  · intro p hp
    have hpD : finiteComplexSquaredRadius p.2∈B :=
      finiteComplexSquaredRadius_mem U r hr p.2 hp.2
    have hAF : aF (finiteComplexSquaredRadius p.2)=f p.2 :=
      actualInvariantSquaredRadiusDescent_reconstruct f U r hr hFInv p.2 hp.2
    have hAZ (i : I) : (aZ (finiteComplexSquaredRadius p.2) i:ℂ)=
        finiteComplexPhaseCoefficient z (finiteComplexSquaredRadius p.2) i := by
      unfold aZ
      rw [dif_pos hpD]
      rfl
    have hP : stockMixedAct (p.1,1) (1,p.2)=p := by
      apply Prod.ext
      · change p.1*1=p.1
        rw [mul_one]
      · apply Prod.ext
        · rfl
        · funext i
          change ((1:Circle):ℂ)*p.2.2 i=p.2.2 i
          rw [Circle.coe_one,one_mul]
    have hE := hEq (1,p.2) ⟨mem_univ _,hp.2⟩ (p.1,1)
    rw [hP] at hE
    apply Prod.ext
    · have h := congrArg (fun q : C₀↦q.1) hE
      change (F p).1 =p.1*f p.2 at h
      change (F p).1=aF (finiteComplexSquaredRadius p.2)*p.1
      rw [h,hAF,mul_comm]
    · apply Prod.ext
      · exact (actualMixedSeamWindow_momentComponents F U r hMom p hp).1
      · funext i
        have h := congrArg (fun q : C₀↦q.2.2 i) hE
        change (F p).2.2 i=((1:Circle):ℂ)*z p.2 i at h
        rw [Circle.coe_one,one_mul] at h
        change (F p).2.2 i=(aZ (finiteComplexSquaredRadius p.2) i:ℂ)*p.2.2 i
        rw [h,hAZ]
        exact finiteComplexPhaseCoefficient_reconstruct z U r hU hr hCollapsed hZN hZEq p.2 hp.2 i
end CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
