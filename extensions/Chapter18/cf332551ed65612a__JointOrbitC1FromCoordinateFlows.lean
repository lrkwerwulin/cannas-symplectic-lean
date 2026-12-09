import CannasHarness.CannasSix.Ch18.JointHamiltonianOrbitLocalInverse
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! The joint orbit C¹ input in Lemma 18.11 follows from just the
first-order parameter dependence of each genuine separate time flow
at time zero and its starting point. All composed trajectories are
the previously verified native maps, not newly postulated functions. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

noncomputable section
open Set Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch18RegularCoordinateFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] {n : ℕ}

local notation "Vn" => IntegralCoordinates n
local notation "IV" => 𝓘(ℝ,Vn)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Only local joint regularity in time and initial point, and only
at time zero, for the original complete coordinate flows. -/
def ActualCoordinateFlowsC1AtZero
    (sys : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : Vn)
    (hc : CompleteCoordinateFamily sys f c) (hi : IsIntegrableFamily sys f)
    [ChartedSpace Vn (integralLevel f c)] : Prop :=
  ∀ i : Fin n, ∀ q : integralLevel f c,
    ContMDiffAt (𝓘(ℝ,ℝ).prod IV) IV 1
      (fun z : ℝ × integralLevel f c => completeCoordinateFlow sys f c hc hi i z.1 z.2)
      (0,q)

/-- The actual finite joint flow map is C¹ at zero when the actual
coordinate maps have first-order local dependence on initial points. -/
theorem actualJointOrbitC1AtZero_of_coordinateC1
    (sys : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : Vn)
    (hc : CompleteCoordinateFamily sys f c) (hi : IsIntegrableFamily sys f)
    (hcomm : ActualCoordinateFlowsCommute sys f c hc hi)
    [ChartedSpace Vn (integralLevel f c)]
    (hEach : ActualCoordinateFlowsC1AtZero sys f c hc hi) :
    ActualJointOrbitC1AtZero sys f c hc hi hcomm := by
  classical
  intro p
  let P (v : Vn) (i : Fin n) : Equiv.Perm (integralLevel f c) :=
    coordinateTimePerm sys f c hc hi i (v i)
  have hP (v : Vn) : Pairwise (Commute on P v) :=
    fun i j hij => Equiv.ext (hcomm hij (v i) (v j))
  let A (s : Finset (Fin n)) (v : Vn) : integralLevel f c :=
    (s.noncommProd (P v) (fun i _ j _ hij => hP v hij)) p
  have hI (s : Finset (Fin n)) :
      A s 0 = p ∧ ContMDiffAt IV IV 1 (A s) (0 : Vn) := by
    induction s using Finset.induction_on with
    | empty =>
        have he : A ∅ = fun _ : Vn => p := by funext v; simp [A]
        rw [he]
        exact ⟨rfl,contMDiffAt_const⟩
    | insert i s hiS ih =>
        let Fi : ℝ × integralLevel f c → integralLevel f c :=
          fun z => completeCoordinateFlow sys f c hc hi i z.1 z.2
        let C : Vn → ℝ × integralLevel f c := fun v => (v i,A s v)
        have he : A (insert i s) = Fi ∘ C := by
          funext v
          unfold A
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hiS]
          rfl
        have hz : C 0 = (0,p) := Prod.ext (by simp [C]) ih.1
        have hcomp : ContMDiffAt IV (𝓘(ℝ,ℝ).prod IV) 1 C 0 :=
          (((EuclideanSpace.proj i : Vn →L[ℝ] ℝ).contDiff.contMDiff :
              ContMDiff IV IR 1 (EuclideanSpace.proj i)).contMDiffAt).prodMk ih.2
        rw [he]
        refine ⟨?_,(hEach i p).comp_of_eq hcomp hz⟩
        change Fi (C 0) = p
        rw [hz]
        exact completeCoordinateFlow_zero sys f c hc hi i p
  change ContMDiffAt IV IV 1 (A Finset.univ) (0 : Vn)
  exact (hI Finset.univ).2

end CannasHarness.Smooth.Ch18RegularCoordinateFlow
