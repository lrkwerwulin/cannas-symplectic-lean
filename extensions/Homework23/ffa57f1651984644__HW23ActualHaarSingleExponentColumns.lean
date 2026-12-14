import CannasHarness.HW23ActualQuotientFiniteColumns
import Mathlib.Algebra.Group.Finsupp

/-! A genuinely single original polynomial exponent goes to two single
finitely supported columns, with the same exact quotient coefficients. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)

def hw23ActualHaarExponentIncl
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n j : ℕ) :
    hw23ActualHaarCoordBlock act G free n j →ₗ[ℝ] totalDegree IM M n :=
  Submodule.inclusion (hw23ActualHaarCoordBlock_le_degree act G free n j)

theorem hw23ActualHaarFiniteColumns_single
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (j : Fin (n+1)) (a : hw23ActualHaarCoordBlock act G free n j.val) :
    let e := hw23ActualHaarTotalToFiniteColumns act G free n
    let q := hw23ActualHaarBlockGradedIso act G free n j.val a
    (e (hw23ActualHaarExponentIncl act G free n j.val a)).val =
      (Finsupp.single j.val q.1.val,Finsupp.single j.val q.2.val) := by
  dsimp only
  let t := hw23ActualHaarExponentIncl act G free n j.val a
  let q := hw23ActualHaarBlockGradedIso act G free n j.val a
  let f := hw23ActualHaarTotalToFiniteColumns act G free n t
  have h (k : ℕ) : (f.val.1 k,f.val.2 k) =
      (Finsupp.single j.val q.1.val k,Finsupp.single j.val q.2.val k) := by
    by_cases hk : k<n+1
    · let m : Fin (n+1) := ⟨k,hk⟩
      by_cases em : m=j
      · have ek : k=j.val := congrArg Fin.val em
        have h0 := hw23ActualHaarTotalToFiniteColumns_exact_at act G free n t j
        dsimp only at h0
        have h1 : hw23ActualHaarOriginalCoordinates act G free n t j = a := by
          apply Subtype.ext
          rw [hw23ActualHaarOriginalCoordinates_val]
          exact (hw23ActualHaarExponentProj_block_exact act G free j.val a.property).trans (if_pos rfl)
        rw [h1] at h0
        simpa only [ek,Finsupp.single_eq_same] using h0
      · let e := hw23ActualHaarBlockGradedIso act G free n k
        have h0 := hw23ActualHaarTotalToFiniteColumns_exact_at act G free n t m
        dsimp only at h0
        have h1 : hw23ActualHaarOriginalCoordinates act G free n t m = 0 := by
          apply Subtype.ext
          rw [hw23ActualHaarOriginalCoordinates_val]
          exact (hw23ActualHaarExponentProj_block_exact act G free k a.property).trans
            (if_neg (fun e0 => em (Fin.ext e0)))
        rw [h1] at h0
        change (f.val.1 k,f.val.2 k) = ((e 0).1.val,(e 0).2.val) at h0
        have hE : e 0 = 0 := e.map_zero
        rw [hE] at h0
        have en : k ≠ j.val := fun h' => em (Fin.ext h')
        rw [Finsupp.single_eq_of_ne en,Finsupp.single_eq_of_ne en]
        exact h0
    · have ha := hw23ActualQuotientColumn_vanish act free (n:ℤ)
        ⟨f.val.1,f.property.1⟩ k (by omega)
      have hb := hw23ActualQuotientColumn_vanish act free ((n:ℤ)-1)
        ⟨f.val.2,f.property.2⟩ k (by omega)
      have en : k ≠ j.val := by omega
      change f.val.1 k = 0 at ha
      change f.val.2 k = 0 at hb
      rw [ha,hb,Finsupp.single_eq_of_ne en,Finsupp.single_eq_of_ne en]
  change f.val = _
  apply Prod.ext <;> apply Finsupp.ext <;> intro k
  · exact congrArg Prod.fst (h k)
  · exact congrArg Prod.snd (h k)

#print axioms hw23ActualHaarFiniteColumns_single

end CannasHarness.HW23
