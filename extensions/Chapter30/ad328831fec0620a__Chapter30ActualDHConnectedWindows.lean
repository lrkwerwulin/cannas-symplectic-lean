import CannasHarness.Chapter30ActualDHPolynomialOverlap
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.LocallyConstant.Basic

/-! Actual gluing of the same real measure across a connected
open regular chamber. A local polynomial at every point enough:
overlap equality is proved, and a genuine countable disjoint
measurable refinement glues restrictions of the measures. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
noncomputable section
open Set MeasureTheory Filter Topology Function
open scoped Polynomial ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

private theorem actual_restrict_eq_from_countable_cover {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (U : Set X) (V : ℕ→Set X)
    (hV : ∀ i, MeasurableSet (V i)) (hCov : ⋃ i,V i=U)
    (hEQ : ∀ i, μ.restrict (V i)=ν.restrict (V i)) :
    μ.restrict U=ν.restrict U := by
  let D := disjointed V
  have hD (i : ℕ) : MeasurableSet (D i) := MeasurableSet.disjointed hV i
  have hDC : ⋃ i,D i=U := iUnion_disjointed.trans hCov
  refine Measure.ext (fun T hT => ?_)
  have hParts : ⋃ i, T∩D i=T∩U := by rw [←inter_iUnion,hDC]
  have hMeas : ∀ i, MeasurableSet (T∩D i) := fun i => hT.inter (hD i)
  have hDisj : Pairwise (Disjoint on (fun i => T∩D i)) :=
    pairwise_disjoint_mono (disjoint_disjointed V) (fun _ => inter_subset_right)
  have hi (i : ℕ) : μ (T∩D i)=ν (T∩D i) := by
    have h := congrArg (fun τ : Measure X => τ (T∩D i)) (hEQ i)
    rw [Measure.restrict_apply (hMeas i),Measure.restrict_apply (hMeas i),
      inter_eq_left.mpr (inter_subset_right.trans (disjointed_le V i))] at h
    exact h
  rw [Measure.restrict_apply hT,Measure.restrict_apply hT,←hParts,
    measure_iUnion hDisj hMeas,measure_iUnion hDisj hMeas]
  exact tsum_congr hi

theorem actual_book_DH_one_polynomial_on_connected_open_region
    (ν : Measure ℝ) (U : Set ℝ) (hU : IsOpen U) (hCon : IsPreconnected U) (d : ℕ)
    (hLocal : ∀ x∈U, ∃ V : Set ℝ, IsOpen V ∧ x∈V ∧ V⊆U ∧
      ∃ P : ℝ[X], P.natDegree≤d ∧ BookDHOnWindow ν V P) :
    ∃ P : ℝ[X], P.natDegree≤d ∧ BookDHOnWindow ν U P := by
  classical
  by_cases hn : U.Nonempty
  · letI : Nonempty U := nonempty_subtype.mpr hn
    letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hCon
    choose V hV hLoc hSub P hpDeg hP using (fun x : U => hLocal x.1 x.2)
    let x₀ : U := Classical.choice inferInstance
    let Q := P x₀
    have hLocConst : IsLocallyConstant P := by
      rw [IsLocallyConstant.iff_exists_open]
      intro x
      refine ⟨Subtype.val ⁻¹' V x,(hV x).preimage continuous_subtype_val,hLoc x,?_⟩
      intro y hy
      exact actual_book_DH_polynomials_agree_on_overlap ν (V y) (V x) (P y) (P x)
        (hV y) (hV x) ⟨y.1,hLoc y,hy⟩ (hP y) (hP x)
    have hAll (x : U) : P x=Q := hLocConst.apply_eq_of_preconnectedSpace x x₀
    refine ⟨Q,hpDeg x₀,fun x hx => ?_,?_⟩
    · let y : U := ⟨x,hx⟩
      rw [←hAll y]
      exact (hP y).1 x (hLoc y)
    · let τ : Measure ℝ := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (Q.eval x))
      have hAllEq (x : U) : ν.restrict (V x)=τ.restrict (V x) := by
        rw [show τ=volume.withDensity (fun t => ENNReal.ofReal (Q.eval t)) from rfl,
          restrict_withDensity (hV x).measurableSet,←hAll x]
        exact (hP x).2
      have hCov : U⊆⋃ x : U,V x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hLoc ⟨x,hx⟩⟩
      obtain ⟨g,hg⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover V hV hCov
      have hUnion : ⋃ i,V (g i)=U :=
        Subset.antisymm (iUnion_subset (fun i => hSub (g i))) hg
      rw [←restrict_withDensity hU.measurableSet]
      exact actual_restrict_eq_from_countable_cover ν τ U _ (fun i => (hV (g i)).measurableSet)
        hUnion (fun i => hAllEq (g i))
  · have hu : U=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    subst U
    refine ⟨0,by simp,?_,?_⟩
    · intro x hx
      exact (Set.notMem_empty x hx).elim
    · simp

#print axioms actual_book_DH_one_polynomial_on_connected_open_region
end CannasHarness.Smooth.Ch30BookCircle
