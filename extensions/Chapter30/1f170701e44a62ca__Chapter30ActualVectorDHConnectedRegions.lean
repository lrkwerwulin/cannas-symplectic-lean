import CannasHarness.Chapter30ActualVectorDHPolynomialOverlap
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.LocallyConstant.Basic

/-! Compatible polynomials of the same physical pushforward
glue on a genuine connected open regular region. A concrete
countable Borel disjoint refinement gives measure equality,
not merely equality of pointwise polynomial candidates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

theorem book_native_DH_restrict_eq_of_countable_cover {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (U : Set X) (V : ℕ→Set X)
    (hV : ∀ i,MeasurableSet (V i)) (hCov : ⋃ i,V i=U)
    (hEQ : ∀ i,μ.restrict (V i)=ν.restrict (V i)) : μ.restrict U=ν.restrict U := by
  let D := disjointed V
  have hD (i : ℕ) : MeasurableSet (D i) := MeasurableSet.disjointed hV i
  have hDC : ⋃ i,D i=U := iUnion_disjointed.trans hCov
  refine Measure.ext (fun T hT => ?_)
  have hParts : ⋃ i,T∩D i=T∩U := by rw [←inter_iUnion,hDC]
  have hMeas : ∀ i,MeasurableSet (T∩D i) := fun i => hT.inter (hD i)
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

variable {I : Type} [Fintype I]
local notation "Y" => I→ℝ

theorem actual_book_native_vector_DH_one_polynomial_on_connected_open_region
    (ν : Measure Y) (U : Set Y) (hU : IsOpen U) (hCon : IsPreconnected U) (d : ℕ)
    (hLocal : ∀ x∈U,∃ V : Set Y,IsOpen V ∧ x∈V ∧ V⊆U ∧
      ∃ P : MvPolynomial I ℝ,P.totalDegree≤d ∧ BookNativeVectorDHOnWindow ν V P) :
    ∃ P : MvPolynomial I ℝ,P.totalDegree≤d ∧ BookNativeVectorDHOnWindow ν U P := by
  classical
  by_cases hn : U.Nonempty
  · letI : Nonempty U := nonempty_subtype.mpr hn
    letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hCon
    choose V hV hLoc hSub P hpDeg hP using (fun x : U => hLocal x.1 x.2)
    let x₀ : U := Classical.choice inferInstance
    let Q := P x₀
    let A : U→Y→ℝ := fun x t => MvPolynomial.eval t (P x)
    have hLocConst : IsLocallyConstant A := by
      rw [IsLocallyConstant.iff_exists_open]
      intro x
      refine ⟨Subtype.val ⁻¹' V x,(hV x).preimage continuous_subtype_val,hLoc x,?_⟩
      intro y hy
      exact funext (actual_book_native_vector_DH_polynomials_agree_on_open_overlap ν (V y) (V x) (P y) (P x)
        (hV y) (hV x) ⟨y.1,hLoc y,hy⟩ (hP y) (hP x))
    have hAll (x : U) (t : Y) : MvPolynomial.eval t (P x)=MvPolynomial.eval t Q :=
      congrFun (hLocConst.apply_eq_of_preconnectedSpace x x₀) t
    refine ⟨Q,hpDeg x₀,fun x hx => ?_,?_⟩
    · let y : U := ⟨x,hx⟩
      rw [←hAll y x]
      exact (hP y).1 x (hLoc y)
    · let τ : Measure Y := (volume : Measure Y).withDensity (fun t => ENNReal.ofReal (MvPolynomial.eval t Q))
      have hAllEq (x : U) : ν.restrict (V x)=τ.restrict (V x) := by
        rw [show τ=volume.withDensity (fun t => ENNReal.ofReal (MvPolynomial.eval t Q)) from rfl,
          restrict_withDensity (hV x).measurableSet]
        simp_rw [←hAll x]
        exact (hP x).2
      have hCov : U⊆⋃ x : U,V x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hLoc ⟨x,hx⟩⟩
      obtain ⟨g,hg⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover V hV hCov
      have hUnion : ⋃ i,V (g i)=U := Subset.antisymm (iUnion_subset (fun i => hSub (g i))) hg
      rw [←restrict_withDensity hU.measurableSet]
      exact book_native_DH_restrict_eq_of_countable_cover ν τ U _ (fun i => (hV (g i)).measurableSet)
        hUnion (fun i => hAllEq (g i))
  · have hu : U=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    subst U
    refine ⟨0,by simp,?_,?_⟩
    · intro x hx
      exact (Set.notMem_empty x hx).elim
    · simp

#print axioms book_native_DH_restrict_eq_of_countable_cover
#print axioms actual_book_native_vector_DH_one_polynomial_on_connected_open_region
end CannasHarness.Smooth.Ch30BookCircle
