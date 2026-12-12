import CannasHarness.Chapter28ActualFiniteEvenSquaredRadius

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Metric
open scoped ContDiff
namespace CannasHarness.Chapter28ActualNamedJointSquaredRadius
open CannasHarness.Chapter28ActualFiniteRadiusBoxes
open CannasHarness.Chapter28ActualFiniteEvenSquaredRadius

variable {I P V:Type}

def actualJointSignedBox (I:Type) (C:Set P) (r:ℝ) : Set (P×(I→ℝ)) :=
  C×ˢactualIntervalProduct I (-r) r

def actualJointSquaredBox (I:Type) (C:Set P) (r:ℝ) : Set (P×(I→ℝ)) :=
  C×ˢactualIntervalProduct I 0 (r^2)

def actualJointRootRead (x:P×(I→ℝ)) : P×(I→ℝ) :=
  (x.1,fun i↦Real.sqrt (x.2 i))

def actualJointEvenSquareRead (f:P×(I→ℝ)→V) : P×(I→ℝ)→V :=
  f∘actualJointRootRead

def actualJointFlip [DecidableEq I] (i:I) (x:P×(I→ℝ)) : P×(I→ℝ) :=
  (x.1,Function.update x.2 i (-(x.2 i)))

theorem actualJointRootRead_mapsTo (C:Set P) (r:ℝ) (hr:0≤r) :
    MapsTo (actualJointRootRead (I:=I)) (actualJointSquaredBox I C r) (actualJointSignedBox I C r) := by
  intro x hx
  refine ⟨hx.1,(actualIntervalProduct_mem _ _ _).mpr ?_⟩
  intro i
  have hi := (actualIntervalProduct_mem _ _ _).mp hx.2 i
  exact ⟨(neg_nonpos.mpr hr).trans (Real.sqrt_nonneg _),(Real.sqrt_le_left hr).mpr hi.2⟩

theorem actualJointFlip_signed [DecidableEq I] (i:I) (C:Set P) (r:ℝ) :
    MapsTo (actualJointFlip i) (actualJointSignedBox I C r) (actualJointSignedBox I C r) := by
  intro x hx
  refine ⟨hx.1,(actualIntervalProduct_mem _ _ _).mpr ?_⟩
  intro j
  have hj := (actualIntervalProduct_mem _ _ _).mp hx.2 j
  change Function.update x.2 i (-(x.2 i)) j∈Icc (-r) r
  by_cases he:j=i
  · subst j
    rw [Function.update_self]
    exact ⟨by linarith only [hj.2],by linarith only [hj.1]⟩
  · rw [Function.update_of_ne he]
    exact hj

variable [Fintype I] [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
theorem actualJointSignedBox_closedBall (p:P) (r:ℝ) (hr:0≤r) :
    actualJointSignedBox I (closedBall p r) r=closedBall (p,(0:I→ℝ)) r := by
  have hE : actualIntervalProduct I (-r) r=closedBall (0:I→ℝ) r := by
    rw [closedBall_pi _ hr]
    ext w
    rw [actualIntervalProduct_mem]
    constructor
    · intro hw i hi
      exact mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact abs_le.mpr (hw i))
    · intro hw i
      have hi := mem_closedBall_zero_iff.mp (hw i (mem_univ i))
      rw [Real.norm_eq_abs] at hi
      exact abs_le.mp hi
  change closedBall p r×ˢactualIntervalProduct I (-r) r=closedBall (p,(0:I→ℝ)) r
  rw [hE,closedBall_prod_same]

omit [NormedSpace ℝ P] in
/-- A genuine open ambient neighborhood at the all-zero selected
square vector. Intersecting it with the nonnegative quadrant
fits inside the closed squared-radius box. -/
theorem exists_actualJointSquaredBox_relativeNeighborhood (p:P) (r:ℝ) (hr:0<r) :
    ∃U:Set (P×(I→ℝ)),IsOpen U ∧ (p,(0:I→ℝ))∈U ∧
      U∩{x:P×(I→ℝ) | ∀i:I,0≤x.2 i}⊆actualJointSquaredBox I (closedBall p r) r := by
  let U := ball p r×ˢball (0:I→ℝ) (r^2)
  refine ⟨U,isOpen_ball.prod isOpen_ball,⟨mem_ball_self hr,mem_ball_self (pow_pos hr 2)⟩,?_⟩
  intro x hx
  refine ⟨ball_subset_closedBall hx.1.1,(actualIntervalProduct_mem _ _ _).mpr (fun i↦⟨hx.2 i,?_⟩)⟩
  have hh := (dist_pi_lt_iff (pow_pos hr 2)).mp hx.1.2 i
  have he : x.2 i≤dist (x.2 i) 0 := by rw [Real.dist_eq,sub_zero,abs_of_nonneg (hx.2 i)]
  exact he.trans hh.le

variable [DecidableEq I]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The finite theorem in the exact chosen coordinate labels. The
temporary enumeration and its inverse are shown to preserve the
boxes, the actual axis flips, and the simultaneous roots. -/
theorem actualJointEvenSquareRead_smooth (C:Set P) (r:ℝ) (hr:0<r)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (f:P×(I→ℝ)→V) (hf:ContDiffOn ℝ ∞ f (actualJointSignedBox I C r))
    (hEven:∀x∈actualJointSignedBox I C r,∀i:I,f (actualJointFlip i x)=f x) :
    ContDiffOn ℝ ∞ (actualJointEvenSquareRead f) (actualJointSquaredBox I C r) := by
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  let A : P×(I→ℝ)→P×(Fin n→ℝ) := fun x↦(x.1,fun j↦x.2 (e.symm j))
  let B : P×(Fin n→ℝ)→P×(I→ℝ) := fun x↦(x.1,fun j↦x.2 (e j))
  have hA : ContDiff ℝ ∞ A := contDiff_fst.prodMk (contDiff_pi.mpr (fun j↦
    (contDiff_apply ℝ ℝ (e.symm j)).comp contDiff_snd))
  have hB : ContDiff ℝ ∞ B := contDiff_fst.prodMk (contDiff_pi.mpr (fun j↦
    (contDiff_apply ℝ ℝ (e j)).comp contDiff_snd))
  have hBS : MapsTo B (actualFinSignedBox n C r) (actualJointSignedBox I C r) :=
    fun _ hx↦⟨hx.1,(actualIntervalProduct_mem _ _ _).mpr (fun i↦
      (actualIntervalProduct_mem _ _ _).mp hx.2 (e i))⟩
  have hAS : MapsTo A (actualJointSquaredBox I C r) (actualFinSquaredBox n C r) :=
    fun _ hx↦⟨hx.1,(actualIntervalProduct_mem _ _ _).mpr (fun j↦
      (actualIntervalProduct_mem _ _ _).mp hx.2 (e.symm j))⟩
  have hFlip (x:P×(Fin n→ℝ)) (j:Fin n) :
      B (actualFinFlip n j x)=actualJointFlip (e.symm j) (B x) := by
    refine Prod.ext rfl (funext ?_)
    intro i
    change Function.update x.2 j (-(x.2 j)) (e i)=
      Function.update (fun k↦x.2 (e k)) (e.symm j) (-(x.2 (e (e.symm j)))) i
    by_cases hi:i=e.symm j
    · subst i
      rw [e.apply_symm_apply,Function.update_self,Function.update_self]
    · have he : e i≠j := fun h↦hi (e.injective (h.trans (e.apply_symm_apply j).symm))
      rw [Function.update_of_ne hi,Function.update_of_ne he]
  have hE (x:P×(Fin n→ℝ)) (hx:x∈actualFinSignedBox n C r) (i:Fin n) :
      (f∘B) (actualFinFlip n i x)=(f∘B) x :=
    (congrArg f (hFlip x i)).trans (hEven (B x) (hBS hx) (e.symm i))
  have H := actualFinEvenSquareRead_smooth n C r hr hCl hCv hInt (f∘B)
    (hf.comp hB.contDiffOn hBS) hE
  apply (H.comp hA.contDiffOn hAS).congr
  intro x hx
  change f (x.1,fun i↦Real.sqrt (x.2 i))=f (x.1,fun i↦Real.sqrt (x.2 (e.symm (e i))))
  simp only [e.symm_apply_apply]

#print axioms actualJointSignedBox_closedBall
#print axioms exists_actualJointSquaredBox_relativeNeighborhood
#print axioms actualJointEvenSquareRead_smooth
end CannasHarness.Chapter28ActualNamedJointSquaredRadius
