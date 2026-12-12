import CannasHarness.Chapter28ActualEvenSquaredRadius

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualFiniteRadiusBoxes
open CannasHarness.Chapter28ActualClosedStripHadamard
open CannasHarness.Chapter28ActualEvenSquaredRadius

/-- Ordinary native finite product of real intervals, with each
original coordinate retained. The empty family is allowed. -/
def actualIntervalProduct (I:Type) (a b:ℝ) : Set (I→ℝ) :=
  (univ:Set I).pi fun _↦Icc a b

@[simp] theorem actualIntervalProduct_mem {I:Type} (a b:ℝ) (w:I→ℝ) :
    w∈actualIntervalProduct I a b ↔ ∀i:I,w i∈Icc a b := by
  simp only [actualIntervalProduct,mem_pi,mem_univ,true_implies]

theorem actualIntervalProduct_closed (I:Type) (a b:ℝ) :
    IsClosed (actualIntervalProduct I a b) := isClosed_set_pi (fun _ _↦isClosed_Icc)

theorem actualIntervalProduct_convex (I:Type) (a b:ℝ) :
    Convex ℝ (actualIntervalProduct I a b) := convex_pi (fun _ _↦convex_Icc a b)

theorem actualIntervalProduct_interior (I:Type) [Finite I] (a b:ℝ) (h:a<b) :
    (interior (actualIntervalProduct I a b)).Nonempty := by
  let U := (univ:Set I).pi fun _↦Ioo a b
  have hO : IsOpen U := isOpen_set_pi finite_univ (fun _ _↦isOpen_Ioo)
  have hS : U⊆actualIntervalProduct I a b :=
    fun _ hx↦(actualIntervalProduct_mem a b _).mpr (fun i↦⟨(hx i (mem_univ i)).1.le,(hx i (mem_univ i)).2.le⟩)
  exact ⟨fun _↦(a+b)/2,interior_maximal hS hO (fun _ _↦⟨by linarith,by linarith⟩)⟩

variable {P V:Type}

def actualFinSignedBox (n:ℕ) (C:Set P) (r:ℝ) : Set (P×(Fin n→ℝ)) :=
  C×ˢactualIntervalProduct (Fin n) (-r) r

def actualFinSquaredBox (n:ℕ) (C:Set P) (r:ℝ) : Set (P×(Fin n→ℝ)) :=
  C×ˢactualIntervalProduct (Fin n) 0 (r^2)

def actualFinRootRead (n:ℕ) (x:P×(Fin n→ℝ)) : P×(Fin n→ℝ) :=
  (x.1,fun i↦Real.sqrt (x.2 i))

def actualFinSquareRead (n:ℕ) (x:P×(Fin n→ℝ)) : P×(Fin n→ℝ) :=
  (x.1,fun i↦(x.2 i)^2)

def actualFinEvenSquareRead (n:ℕ) (f:P×(Fin n→ℝ)→V) : P×(Fin n→ℝ)→V :=
  f∘actualFinRootRead n

def actualFinFlip (n:ℕ) (i:Fin n) (x:P×(Fin n→ℝ)) : P×(Fin n→ℝ) :=
  (x.1,Function.update x.2 i (-(x.2 i)))

theorem actualFinFlip_signed (n:ℕ) (i:Fin n) (C:Set P) (r:ℝ) :
    MapsTo (actualFinFlip n i) (actualFinSignedBox n C r) (actualFinSignedBox n C r) := by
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

theorem actualFinRootRead_mapsTo (n:ℕ) (C:Set P) (r:ℝ) (hr:0≤r) :
    MapsTo (actualFinRootRead n) (actualFinSquaredBox n C r) (actualFinSignedBox n C r) := by
  intro x hx
  refine ⟨hx.1,(actualIntervalProduct_mem _ _ _).mpr ?_⟩
  intro i
  have hi := (actualIntervalProduct_mem _ _ _).mp hx.2 i
  exact ⟨(neg_nonpos.mpr hr).trans (Real.sqrt_nonneg _),(Real.sqrt_le_left hr).mpr hi.2⟩

theorem actualFinSquareRead_mapsTo (n:ℕ) (C:Set P) (r:ℝ) (hr:0≤r) :
    MapsTo (actualFinSquareRead n) (actualFinSignedBox n C r) (actualFinSquaredBox n C r) := by
  intro x hx
  refine ⟨hx.1,(actualIntervalProduct_mem _ _ _).mpr ?_⟩
  intro i
  have hi := (actualIntervalProduct_mem _ _ _).mp hx.2 i
  have hs := (sq_le_sq₀ (abs_nonneg _) hr).mpr (abs_le.mpr hi)
  change (x.2 i)^2∈Icc 0 (r^2)
  exact ⟨sq_nonneg _,by simpa only [sq_abs] using hs⟩

/-- Early split/reorder operations are only changes of a real
finite product, with no geometry or regularity hypotheses. -/
def actualFinHeadJoin (n:ℕ) (u:(P×(Fin n→ℝ))×ℝ) : P×(Fin (n+1)→ℝ) :=
  (u.1.1,Fin.cons u.2 u.1.2)

def actualFinHeadShuffle (n:ℕ) (u:(P×ℝ)×(Fin n→ℝ)) : (P×(Fin n→ℝ))×ℝ :=
  ((u.1.1,u.2),u.1.2)

def actualFinHeadSplit (n:ℕ) (u:P×(Fin (n+1)→ℝ)) : (P×ℝ)×(Fin n→ℝ) :=
  ((u.1,u.2 0),Fin.tail u.2)

theorem actualFinHeadJoin_mapsTo (n:ℕ) (C:Set P) (r:ℝ) :
    MapsTo (actualFinHeadJoin n) (signedRadiusBox (actualFinSignedBox n C r) r)
      (actualFinSignedBox (n+1) C r) := by
  rintro ⟨⟨p,w⟩,s⟩ ⟨⟨hp,hw⟩,hs⟩
  refine ⟨hp,(actualIntervalProduct_mem _ _ _).mpr ?_⟩
  intro i
  refine Fin.cases ?_ (fun j↦?_) i
  · simpa only [actualFinHeadJoin,Fin.cons_zero] using hs
  · simpa only [actualFinHeadJoin,Fin.cons_succ] using (actualIntervalProduct_mem _ _ _).mp hw j

theorem actualFinHeadShuffle_mapsTo (n:ℕ) (C:Set P) (r:ℝ) :
    MapsTo (actualFinHeadShuffle n) (actualFinSignedBox n (squaredRadiusBox C r) r)
      (squaredRadiusBox (actualFinSignedBox n C r) r) :=
  fun _ hx↦⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩

theorem actualFinHeadSplit_mapsTo (n:ℕ) (C:Set P) (r:ℝ) :
    MapsTo (actualFinHeadSplit n) (actualFinSquaredBox (n+1) C r)
      (actualFinSquaredBox n (squaredRadiusBox C r) r) := by
  intro x hx
  have h := (actualIntervalProduct_mem _ _ _).mp hx.2
  exact ⟨⟨hx.1,h 0⟩,(actualIntervalProduct_mem _ _ _).mpr (fun i↦h i.succ)⟩

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem actualFinHeadJoin_smooth (n:ℕ) :
    ContDiff ℝ ∞ (actualFinHeadJoin (P:=P) n) := by
  let E := (P×(Fin n→ℝ))×ℝ
  have hp : ContDiff ℝ ∞ (fun x:E↦x.1.1) := by fun_prop
  have hs : ContDiff ℝ ∞ (fun x:E↦(x.2,x.1.2)) := by fun_prop
  exact hp.prodMk ((Fin.consEquivL ℝ (fun _:Fin (n+1)↦ℝ)).contDiff.comp hs)

theorem actualFinHeadShuffle_smooth (n:ℕ) :
    ContDiff ℝ ∞ (actualFinHeadShuffle (P:=P) n) := by
  unfold actualFinHeadShuffle
  fun_prop

theorem actualFinHeadSplit_smooth (n:ℕ) :
    ContDiff ℝ ∞ (actualFinHeadSplit (P:=P) n) := by
  let E := P×(Fin (n+1)→ℝ)
  have hh : ContDiff ℝ ∞ (fun x:E↦x.2 0) := (contDiff_apply ℝ ℝ 0).comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun x:E↦Fin.tail x.2) :=
    contDiff_pi.mpr (fun i↦(contDiff_apply ℝ ℝ i.succ).comp contDiff_snd)
  exact (contDiff_fst.prodMk hh).prodMk ht

#print axioms actualIntervalProduct_interior
#print axioms actualFinFlip_signed
#print axioms actualFinRootRead_mapsTo
#print axioms actualFinHeadJoin_smooth
#print axioms actualFinHeadSplit_smooth
end CannasHarness.Chapter28ActualFiniteRadiusBoxes
