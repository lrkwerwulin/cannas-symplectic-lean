import CannasHarness.Chapter28ConvexLocalHalfspaceGlobal
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Actual FINITE supporting-halfspace presentation from compact
convex GLOBAL set and true finite local halfspace germs. Compactness
selects finitely many germs; global support and a genuine last-point
argument prove equality, not merely containment. Normal certificates
are preserved through the finite selection and reindexing. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization
open CannasHarness.Chapter28ConvexLocalHalfspaceGlobal
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

structure FiniteHalfspacePresentation (P : Set (D→L[ℝ]ℝ)) (Good : D→Prop) where
  count : ℕ
  normal : Fin count→D
  bound : Fin count→ℝ
  normal_good : ∀i,Good (normal i)
  carrier_eq : P={v : D→L[ℝ]ℝ | ∀i,v (normal i)≤bound i}

/-- H-description only: compactness plus a genuine finite real
halfspace intersection. Ambient lattice/unimodularity and the V-hull
presentation are not built into this definition. -/
def CompactHalfspacePolytope (P : Set (D→L[ℝ]ℝ)) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ Nonempty (FiniteHalfspacePresentation P (fun _ ↦ True))

/-- All normals retain the actually achieved property Good; no
integrality or primitive/basis property is silently appended. -/
theorem exists_actual_finite_halfspace_presentation
    (P : Set (D→L[ℝ]ℝ)) (hP : IsCompact P) (hConv : Convex ℝ P) (hne : P.Nonempty)
    (Good : D→Prop)
    (hLocal : ∀x : D→L[ℝ]ℝ,x∈P→∃(n : ℕ)(Y : Fin n→D)(r : ℝ),0<r ∧ (∀i,Good (Y i)) ∧
      P∩Metric.ball x r={v : D→L[ℝ]ℝ | ∀i,(v-x) (Y i)≤0}∩Metric.ball x r) :
    Nonempty (FiniteHalfspacePresentation P Good) := by
  classical
  choose n Y r hr hGood hGerm using (fun x : P ↦ hLocal x.val x.property)
  let C : P→Set (D→L[ℝ]ℝ) := fun x ↦ {v | ∀i,v (Y x i)≤x.val (Y x i)}
  let U : P→Set (D→L[ℝ]ℝ) := fun x ↦ Metric.ball x.val (r x)
  have hC (x : P) : Convex ℝ (C x) := by
    intro a ha b hb s t hs ht hab i
    change (s•a+t•b) (Y x i)≤x.val (Y x i)
    simp only [add_apply,smul_apply,smul_eq_mul]
    have h1 := mul_nonneg hs (sub_nonneg.mpr (ha i))
    have h2 := mul_nonneg ht (sub_nonneg.mpr (hb i))
    have he : s*x.val (Y x i)+t*x.val (Y x i)=x.val (Y x i) := by rw [← add_mul,hab,one_mul]
    nlinarith
  have hSupport (x : P) : P⊆C x := by
    intro v hv i
    have hLocalI (z : D→L[ℝ]ℝ) (hz : z∈P) (hzBall : z∈Metric.ball x.val (r x)) :
        (ContinuousLinearMap.apply ℝ ℝ (Y x i)) (z-x.val)≤0 := by
      have hz' : z∈{w : D→L[ℝ]ℝ | ∀j,(w-x.val) (Y x j)≤0}∩Metric.ball x.val (r x) :=
        hGerm x ▸ And.intro hz hzBall
      exact hz'.1 i
    have h := actual_convex_local_halfspace_supports_global P hConv x.val x.property
      (ContinuousLinearMap.apply ℝ ℝ (Y x i)) (r x) (hr x) hLocalI v hv
    exact sub_nonpos.mp h
  have hLocalC (x : P) : C x∩U x⊆P := by
    intro v hv
    have hv' : v∈{w : D→L[ℝ]ℝ | ∀j,(w-x.val) (Y x j)≤0}∩Metric.ball x.val (r x) := by
      refine ⟨?_,hv.2⟩
      intro j
      exact sub_nonpos.mpr (hv.1 j)
    exact ((hGerm x).symm ▸ hv').1
  have hCover : P⊆⋃x : P,U x := by
    intro v hv
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball_self (hr ⟨v,hv⟩)⟩
  obtain ⟨s,hs⟩ := hP.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball) hCover
  have hCoverS : P⊆⋃i : s,U i.val := by
    intro v hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hv)
    obtain ⟨his,hiv⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,his⟩,hiv⟩
  have hEq : P=⋂i : s,C i.val := actual_closed_set_eq_inter_supporting_pieces
    P hP.isClosed hne (fun i : s ↦ C i.val) (fun i : s ↦ U i.val)
    (fun i ↦ hC i.val) (fun i ↦ by change IsOpen (Metric.ball i.val.val (r i.val));exact Metric.isOpen_ball) (fun i ↦ hSupport i.val)
    (fun i ↦ hLocalC i.val) hCoverS
  let J := Σi : s,Fin (n i.val)
  let ee : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  refine ⟨{count := Fintype.card J
           normal := fun j ↦ Y (ee.symm j).1.val (ee.symm j).2
           bound := fun j ↦ (ee.symm j).1.val.val (Y (ee.symm j).1.val (ee.symm j).2)
           normal_good := fun j ↦ hGood (ee.symm j).1.val (ee.symm j).2
           carrier_eq := ?_}⟩
  ext v
  constructor
  · intro hv j
    have hvC : v∈⋂i : s,C i.val := Eq.mp (congrArg (fun T : Set (D→L[ℝ]ℝ) ↦ v∈T) hEq) hv
    exact (mem_iInter.mp hvC (ee.symm j).1) (ee.symm j).2
  · intro hv
    have hvC : v∈⋂i : s,C i.val := by
      apply mem_iInter.mpr
      intro i k
      let T : J→Prop := fun j ↦ v (Y j.1.val j.2)≤j.1.val.val (Y j.1.val j.2)
      have h : T (ee.symm (ee ⟨i,k⟩)) := hv (ee ⟨i,k⟩)
      exact Eq.mp (congrArg T (ee.symm_apply_apply ⟨i,k⟩)) h
    exact Eq.mpr (congrArg (fun T : Set (D→L[ℝ]ℝ) ↦ v∈T) hEq) hvC

end CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization
