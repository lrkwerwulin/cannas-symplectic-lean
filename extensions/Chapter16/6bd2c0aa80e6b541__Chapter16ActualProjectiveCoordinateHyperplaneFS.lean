import CannasHarness.Chapter16ActualProjectiveCoordinateHyperplaneNative
import CannasHarness.Chapter16ActualNativeProjectiveFSTensor

/-! The canonical homogeneous hyperplane inclusion pulls the ambient
normalized Fubini–Study form back to exactly the independently constructed
lower-dimensional normalized native Fubini–Study tensor. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
noncomputable section
open Set Function ChartedSpace ContinuousAlternatingMap
open scoped Topology ContDiff Manifold BigOperators ComplexConjugate
namespace CannasHarness.Ch16ProjectiveHyperplane
open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas
  Ch16HW12Log Ch17ActualKahlerProduct

variable {d : ℕ}
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "F" => actualProjectiveCoordinateHyperplane
local notation "IR" => fun d : ℕ => 𝓘(ℝ,V d)
local notation "K" => hw12ActualNativeProjectiveFSTensor
local notation "I₁" => (IR (d+1))
local notation "I₂" => (IR (d+1+1))
local notation "L" => coordinateZeroInsert (d+1)

@[reducible] local instance instHyperplaneFSCharts (n : ℕ) : ChartedSpace (V n) (Q n) :=
  actualOrdinaryProjectiveChartedSpace n

theorem coordinateZeroInsert_FSFiniteHermitian (z u : V (d+1)) :
    hw12FSFiniteHermitian (L z) (L u) = hw12FSFiniteHermitian z u := by
  unfold hw12FSFiniteHermitian
  rw [Fin.sum_univ_succ]
  simp only [coordinateZeroInsert_zero, coordinateZeroInsert_succ, mul_zero, zero_add]

theorem coordinateZeroInsert_FSSquareSum (z : V (d+1)) :
    hw12OriginalAffineSquareSum (L z) = hw12OriginalAffineSquareSum z := by
  unfold hw12OriginalAffineSquareSum
  rw [Fin.sum_univ_succ]
  simp only [coordinateZeroInsert_zero, coordinateZeroInsert_succ, Complex.normSq_zero, zero_add]

theorem coordinateZeroInsert_FSPotential (z : V (d+1)) :
    hw12OriginalAffinePotential (L z) = hw12OriginalAffinePotential z := by
  unfold hw12OriginalAffinePotential
  exact congrArg (fun x : ℝ => Real.log (x+1)) (coordinateZeroInsert_FSSquareSum z)

theorem coordinateZeroInsert_FSAffineDenominator (z : V (d+1)) :
    hw12FSAffineDenominator (L z) = hw12FSAffineDenominator z :=
  congrArg (fun x : ℝ => x+1) (coordinateZeroInsert_FSSquareSum z)

theorem coordinateZeroInsert_modelJ (u : V (d+1)) :
    L (modelJ (V (d+1)) u) = modelJ (V (d+1+1)) (L u) :=
  map_smul (L) Complex.I u

/-- Pointwise affine form comparison uses the printed signed Hessian
expression and exact finite Hermitian sums, so it preserves normalization. -/
theorem coordinateZeroInsert_ambientFS_eval (z u v : V (d+1)) :
    hw12ActualAmbientFS (L z) ![L u,L v] = hw12ActualAmbientFS z ![u,v] := by
  simp only [hw12ActualAmbientFS_Hessian_value, ← coordinateZeroInsert_modelJ,
    hw12FSAffinePotential_Hessian, coordinateZeroInsert_FSFiniteHermitian,
    coordinateZeroInsert_FSAffineDenominator]

theorem coordinateZeroInsert_ambientFS (z : V (d+1)) :
    (hw12ActualAmbientFS (L z)).compContinuousLinearMap ((L).restrictScalars ℝ) =
      hw12ActualAmbientFS z := by
  apply ContinuousAlternatingMap.ext
  intro w
  let u := w 0
  let v := w 1
  have he : (![u,v] : Fin 2 → V (d+1)) = w := by
    funext j
    fin_cases j <;> rfl
  rw [← he, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hs : ((L).restrictScalars ℝ : V (d+1) → V (d+1+1)) ∘ ![u,v] = ![L u,L v] := by
    funext j
    fin_cases j <;> rfl
  rw [hs]
  exact coordinateZeroInsert_ambientFS_eval z u v

/-- The tensor evaluation in the actual chosen inverse pivot chart,
for arbitrary positive projective dimension, uses the same CI tensor. -/
theorem actualProjectiveFS_inverse_pivot_eval (i : Fin (d+1+1)) (z u v : V (d+1)) :
    let e := ordinaryStdChart i
    let D : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ (e.symm : V (d+1) → Q (d+1)) z
    (K d).omega (e.symm z) (D u) (D v) = hw12ActualAmbientFS z ![u,v] := by
  let e := ordinaryStdChart i
  let D : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ (e.symm : V (d+1) → Q (d+1)) z
  change (K d).omega (e.symm z) (D u) (D v) = _
  rw [hw12ActualNativeProjectiveFSTensor_omega_eval]
  have hc := DFunLike.congr_fun (hw12ActualProjective_global_FS_inverse_pivot_readout i z)
    (![u,v] : Fin 2 → V (d+1))
  change ((hw12ActualProjectiveGlobalPointwiseFS d (e.symm z)).compContinuousLinearMap D)
    ![u,v] = hw12ActualAmbientFS z ![u,v] at hc
  have hs : D ∘ (![u,v] : Fin 2 → V (d+1)) = ![D u,D v] := by
    funext j
    fin_cases j <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hc
  exact (congrArg (fun w : Fin 2 → V (d+1) => hw12ActualProjectiveGlobalPointwiseFS d (e.symm z) w)
    hs).symm.trans hc

theorem actualProjectiveCoordinateHyperplane_normalizedFS_chartInverse
    (i : Fin (d+1+1)) (z u v : V (d+1)) :
    let e := ordinaryStdChart i
    let q := e.symm z
    let D : V (d+1) →L[ℝ] V (d+1+1) := mfderiv I₁ I₂ (F (d+1)) q
    let A : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ (e.symm : V (d+1) → Q (d+1)) z
    (K (d+1)).omega (F (d+1) q) (D (A u)) (D (A v)) = (K d).omega q (A u) (A v) := by
  let e := ordinaryStdChart i
  let E := ordinaryStdChart i.succ
  let q := e.symm z
  let D : V (d+1) →L[ℝ] V (d+1+1) := mfderiv I₁ I₂ (F (d+1)) q
  let A : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ (e.symm : V (d+1) → Q (d+1)) z
  let B : V (d+1+1) →L[ℝ] V (d+1+1) := mfderiv I₂ I₂ (E.symm : V (d+1+1) → Q (d+1+1)) (L z)
  have hp : F (d+1) q = E.symm (L z) :=
    congrFun (actualProjectiveCoordinateHyperplane_chartInverse i) z
  have hD (w : V (d+1)) : D (A w) = B (L w) := by
    exact DFunLike.congr_fun (actualProjectiveCoordinateHyperplane_mfderiv_chartInverse i z) w
  change (K (d+1)).omega (F (d+1) q) (D (A u)) (D (A v)) =
    (K d).omega q (A u) (A v)
  calc
    _ = (K (d+1)).omega (E.symm (L z)) (B (L u)) (B (L v)) := by
      have hf := congrArg (fun p : Q (d+1+1) =>
        (K (d+1)).omega p (D (A u)) (D (A v))) hp
      exact hf.trans (congrArg₂ (fun (x y : V (d+1+1)) => (K (d+1)).omega (E.symm (L z)) x y)
        (hD u) (hD v))
    _ = hw12ActualAmbientFS (L z) ![L u,L v] :=
      actualProjectiveFS_inverse_pivot_eval i.succ (L z) (L u) (L v)
    _ = hw12ActualAmbientFS z ![u,v] := coordinateZeroInsert_ambientFS_eval z u v
    _ = _ := (actualProjectiveFS_inverse_pivot_eval i z u v).symm

/-- The exact genuine real mfderiv pulls the ambient normalized tensor
back to the same native Fubini–Study form on every smaller-projective tangent. -/
theorem actualProjectiveCoordinateHyperplane_normalizedFS
    (q : Q (d+1)) (u v : TangentSpace I₁ q) :
    let D : V (d+1) →L[ℝ] V (d+1+1) := mfderiv I₁ I₂ (F (d+1)) q
    (K (d+1)).omega (F (d+1) q) (D u) (D v) = (K d).omega q u v := by
  obtain ⟨i,hi⟩ := ordinaryStdChart_covers q
  let e := ordinaryStdChart i
  let z := e q
  let p := e.symm z
  let D : V (d+1) →L[ℝ] V (d+1+1) := mfderiv I₁ I₂ (F (d+1)) q
  let A : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ (e.symm : V (d+1) → Q (d+1)) z
  let T : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ (e : Q (d+1) → V (d+1)) q
  have hp : p = q := e.left_inv hi
  have hAT : A.comp T = ContinuousLinearMap.id ℝ (V (d+1)) :=
    hw12ActualProjectivePivot_inverse_comp_forward_mfderiv i q hi
  have gu : A (T u) = u := DFunLike.congr_fun hAT u
  have gv : A (T v) = v := DFunLike.congr_fun hAT v
  have h := actualProjectiveCoordinateHyperplane_normalizedFS_chartInverse i z (T u) (T v)
  change (K (d+1)).omega (F (d+1) p)
      (mfderiv I₁ I₂ (F (d+1)) p (A (T u))) (mfderiv I₁ I₂ (F (d+1)) p (A (T v))) =
    (K d).omega p (A (T u)) (A (T v)) at h
  exact Eq.mp (congrArg (fun y : Q (d+1) =>
    ((K (d+1)).omega (F (d+1) y) (mfderiv I₁ I₂ (F (d+1)) y u)
      (mfderiv I₁ I₂ (F (d+1)) y v) = (K d).omega y u v)) hp)
    (by simpa only [gu,gv] using h)

theorem actualProjectiveCoordinateHyperplane_mfderiv_injective (q : Q (d+1)) :
    Injective (mfderiv I₁ I₂ (F (d+1)) q) := by
  let D : V (d+1) →L[ℝ] V (d+1+1) := mfderiv I₁ I₂ (F (d+1)) q
  have hker (u : V (d+1)) (hu : D u = 0) : u = 0 := by
    apply (K d).nondegenerate q u
    intro v
    have h := actualProjectiveCoordinateHyperplane_normalizedFS q u v
    change (K (d+1)).omega (F (d+1) q) (D u) (D v) = (K d).omega q u v at h
    rw [← h,hu]
    exact congrArg (fun l : V (d+1+1) →L[ℝ] ℝ => l (D v)) (map_zero ((K (d+1)).omega (F (d+1) q)))
  intro u v h
  change D u = D v at h
  apply sub_eq_zero.mp (hker (u-v) ?_)
  rw [map_sub,h,sub_self]

#print axioms coordinateZeroInsert_FSFiniteHermitian
#print axioms coordinateZeroInsert_FSSquareSum
#print axioms coordinateZeroInsert_FSPotential
#print axioms coordinateZeroInsert_ambientFS_eval
#print axioms coordinateZeroInsert_ambientFS
#print axioms actualProjectiveFS_inverse_pivot_eval
#print axioms actualProjectiveCoordinateHyperplane_normalizedFS_chartInverse
#print axioms actualProjectiveCoordinateHyperplane_normalizedFS
#print axioms actualProjectiveCoordinateHyperplane_mfderiv_injective
end CannasHarness.Ch16ProjectiveHyperplane
