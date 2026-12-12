import CannasHarness.Chapter28ActualStockSaturatedMomentCone

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Metric
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualMomentGermControlsSupport

section Germ
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In any actual open zero neighborhood, every original direction
has a genuine short strictly positive segment. -/
theorem actualMomentSmallPositiveScale {O:Set E} (hO:IsOpen O) (h0:(0:E)∈O) (v:E) :
    ∃ t:ℝ,0<t ∧ t≤1 ∧ t•v∈O := by
  let f : ℝ→E := fun t↦t•v
  have hf : Continuous f := continuous_id.smul continuous_const
  have hF0 : (0:ℝ)∈f ⁻¹' O := by change (0:ℝ)•v∈O; rwa [zero_smul]
  obtain ⟨e,he,hF⟩ := Metric.isOpen_iff.mp (hO.preimage hf) 0 hF0
  let t := min (e/2) 1
  have ht : 0<t := lt_min (half_pos he) zero_lt_one
  have hte : t<e := (min_le_left _ _).trans_lt (half_lt_self he)
  refine ⟨t,ht,min_le_right _ _,hF ?_⟩
  rwa [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]

end Germ

variable {I J E:Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "B" => (E→L[ℝ]ℝ)

def actualMomentGermCoordinateAtom (b:Basis (I⊕J) ℝ E) (i:I⊕J) : B :=
  (b.coord i).toContinuousLinearMap

omit [Fintype I] [Fintype J] in
theorem actualMomentGermCoordinateAtom_at_basis [DecidableEq (I⊕J)]
    (b:Basis (I⊕J) ℝ E) (i j:I⊕J) :
    actualMomentGermCoordinateAtom b i (b j)=if j=i then 1 else 0 := by
  change b.coord i (b j)=_
  rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]

/-- From the exact signed moment germ and convexity of the ACTUAL full
moment image, derive the full set of globally supporting native tangent
directions. Free coefficients vanish and active coefficients are all
nonnegative. There is no need to assume extremizing values for any
separate scalar Hamiltonian, or to assume lattice/ray matching. -/
theorem actualMomentGlobalSupport_iff_signedGermCoordinates
    (b:Basis (I⊕J) ℝ E) (P:Set B) (c:B) (hP:Convex ℝ P) (hc:c∈P)
    (O:Set B) (hO:IsOpen O) (h0:(0:B)∈O)
    (hgerm:∀u∈O,c+u∈P ↔ ∀i:I,u (b (Sum.inl i))≤0)
    (v:E) :
    (∀ p∈P,p v≤c v) ↔ (∀j:J,b.repr v (Sum.inr j)=0) ∧ ∀i:I,0≤b.repr v (Sum.inl i) := by
  classical
  constructor
  · intro hs
    have test (u:B) (hu:∀i:I,u (b (Sum.inl i))≤0) : u v≤0 := by
      obtain ⟨t,ht,_,hU⟩ := actualMomentSmallPositiveScale hO h0 u
      have ha (i:I) : (t•u) (b (Sum.inl i))≤0 :=
        mul_nonpos_of_nonneg_of_nonpos ht.le (hu i)
      have hp := (hgerm (t•u) hU).mpr ha
      have h := hs (c+t•u) hp
      change c v+t*u v≤c v at h
      exact nonpos_of_mul_nonpos_right (by linarith only [h]) ht
    constructor
    · intro j
      let a := actualMomentGermCoordinateAtom b (Sum.inr j)
      have ha (i:I) : a (b (Sum.inl i))=0 := by
        simp [a,actualMomentGermCoordinateAtom_at_basis]
      have hpos := test a (fun i↦(ha i).le)
      have hneg := test (-a) (fun i↦by change -a (b (Sum.inl i))≤0; rw [ha,neg_zero])
      change b.repr v (Sum.inr j)≤0 at hpos
      change -(b.repr v (Sum.inr j))≤0 at hneg
      linarith only [hpos,hneg]
    · intro i
      let a := actualMomentGermCoordinateAtom b (Sum.inl i)
      have hu (j:I) : (-a) (b (Sum.inl j))≤0 := by
        change -a (b (Sum.inl j))≤0
        by_cases h:i=j
        · subst j; simp [a,actualMomentGermCoordinateAtom_at_basis]
        · simp [a,actualMomentGermCoordinateAtom_at_basis,Ne.symm h]
      have hneg := test (-a) hu
      change -(b.repr v (Sum.inl i))≤0 at hneg
      linarith only [hneg]
  · rintro ⟨hF,hI⟩ p hp
    obtain ⟨t,ht,h1,hU⟩ := actualMomentSmallPositiveScale hO h0 (p-c)
    have hP' : c+t•(p-c)∈P := hP.add_smul_sub_mem hc hp ⟨ht.le,h1⟩
    have hn := (hgerm (t•(p-c)) hU).mp hP'
    let d := p-c
    have hi (i:I) : d (b (Sum.inl i))≤0 := by
      have h := hn i
      change t*d (b (Sum.inl i))≤0 at h
      exact nonpos_of_mul_nonpos_right h ht
    have hv : d v = ∑ k:I⊕J, b.repr v k*d (b k) := by
      calc
        d v=d (∑ k:I⊕J,b.repr v k•b k) := congrArg d (b.sum_repr v).symm
        _=_ := by rw [map_sum]; simp only [map_smul,smul_eq_mul]
    have hV : d v≤0 := by
      rw [hv]
      apply Finset.sum_nonpos
      intro s _
      cases s with
      | inl i => exact mul_nonpos_of_nonneg_of_nonpos (hI i) (hi i)
      | inr j => rw [hF,zero_mul]
    exact sub_nonpos.mp hV

#print axioms actualMomentSmallPositiveScale
#print axioms actualMomentGlobalSupport_iff_signedGermCoordinates
end CannasHarness.Chapter28ActualMomentGermControlsSupport
