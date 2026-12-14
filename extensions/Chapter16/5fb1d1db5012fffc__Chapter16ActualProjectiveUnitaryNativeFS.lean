import CannasHarness.Chapter16ActualProjectiveUnitaryPivotDerivative
import CannasHarness.Chapter16ActualProjectiveLinearHyperplaneNative
import CannasHarness.Chapter16ActualProjectiveCoordinateHyperplaneFS

/-! Genuine native projective unitary invariance, followed by the pullback
of the same normalized tensors along every arbitrary linear hyperplane
constructed with its own true unitary normal completion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
noncomputable section
open Set Function ChartedSpace
open scoped Topology ContDiff Manifold
namespace CannasHarness.Ch16ProjectiveLinearHyperplane
open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas
  Ch16HW12Log Ch16ProjectiveHyperplane Ch17ActualKahlerProduct

variable {d : ℕ}
local notation "V" => OrdinaryProjectiveModel
local notation "Q" => ActualOrdinaryProjective
local notation "T" => actualProjectiveLinearChart
local notation "Dom" => actualProjectiveLinearChartDomain
local notation "I₁" => 𝓘(ℝ,V (d+1))
local notation "I₂" => 𝓘(ℝ,V (d+1+1))
local notation "K" => hw12ActualNativeProjectiveFSTensor

@[reducible] local instance instActualNativeUnitaryFSCharts (n : ℕ) : ChartedSpace (V n) (Q n) :=
  actualOrdinaryProjectiveChartedSpace n

theorem actualProjectiveUnitary_normalizedFS_chartInverse
    (U : V (d+1+1) ≃L[ℂ] V (d+1+1)) (hU : PreservesHomogeneousHermitian U)
    (i j : Fin (d+1+1)) (z u v : V (d+1)) (hz : z ∈ Dom U i j) :
    let e := ordinaryStdChart i
    let q := e.symm z
    let F := actualProjectiveLinearMap U
    let A : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ (e.symm : V (d+1) → Q (d+1)) z
    let B : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ F q
    (K d).omega (F q) (B (A u)) (B (A v)) = (K d).omega q (A u) (A v) := by
  let e := ordinaryStdChart i
  let E := ordinaryStdChart j
  let F := actualProjectiveLinearMap U
  let q := e.symm z
  let C := T U i j
  let A : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ (e.symm : V (d+1) → Q (d+1)) z
  let B : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ F q
  let A' : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ (E.symm : V (d+1) → Q (d+1)) (C z)
  let D := fderiv ℝ C z
  have he : F q = E.symm (C z) := (actualProjectiveLinearChart_inverse_eq U i j z hz).symm
  have hv (w : V (d+1)) : B (A w) = A' (D w) :=
    DFunLike.congr_fun (actualProjectiveLinearMap_mfderiv_chartInverse U i j z hz) w
  change (K d).omega (F q) (B (A u)) (B (A v)) = (K d).omega q (A u) (A v)
  calc
    _ = (K d).omega (E.symm (C z)) (A' (D u)) (A' (D v)) :=
      (congrArg (fun p : Q (d+1) => (K d).omega p (B (A u)) (B (A v))) he).trans
        (congrArg₂ (fun (x y : V (d+1)) => (K d).omega (E.symm (C z)) x y) (hv u) (hv v))
    _ = hw12ActualAmbientFS (C z) ![D u,D v] :=
      actualProjectiveFS_inverse_pivot_eval j (C z) (D u) (D v)
    _ = hw12ActualAmbientFS z ![u,v] := actualProjectiveUnitary_preserves_affineFS U hU i j z u v hz
    _ = _ := (actualProjectiveFS_inverse_pivot_eval i z u v).symm

/-- All tangent arguments are the actual model tangent of the same
ordinary projective manifold. The normalization is the original CI tensor. -/
theorem actualProjectiveUnitary_normalizedFS
    (U : V (d+1+1) ≃L[ℂ] V (d+1+1)) (hU : PreservesHomogeneousHermitian U)
    (q : Q (d+1)) (u v : TangentSpace I₁ q) :
    let F := actualProjectiveLinearMap U
    let D : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ F q
    (K d).omega (F q) (D u) (D v) = (K d).omega q u v := by
  let F := actualProjectiveLinearMap U
  obtain ⟨i,hi⟩ := ordinaryStdChart_covers q
  obtain ⟨j,hj⟩ := ordinaryStdChart_covers (F q)
  let e := ordinaryStdChart i
  let z := e q
  let p := e.symm z
  have hp : p = q := e.left_inv hi
  have htarget : F p ∈ (ordinaryStdChart j).source := by
    rw [hp]
    exact hj
  have hz : z ∈ Dom U i j := (actualProjectiveLinearChart_domain_iff U i j z).mpr htarget
  let A : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ (e.symm : V (d+1) → Q (d+1)) z
  let T₀ : V (d+1) →L[ℝ] V (d+1) := mfderiv I₁ I₁ (e : Q (d+1) → V (d+1)) q
  have hc : A.comp T₀ = ContinuousLinearMap.id ℝ (V (d+1)) :=
    hw12ActualProjectivePivot_inverse_comp_forward_mfderiv i q hi
  have hu : A (T₀ u) = u := DFunLike.congr_fun hc u
  have hv : A (T₀ v) = v := DFunLike.congr_fun hc v
  have h := actualProjectiveUnitary_normalizedFS_chartInverse U hU i j z (T₀ u) (T₀ v) hz
  change (K d).omega (F p) (mfderiv I₁ I₁ F p (A (T₀ u))) (mfderiv I₁ I₁ F p (A (T₀ v))) =
    (K d).omega p (A (T₀ u)) (A (T₀ v)) at h
  exact Eq.mp (congrArg (fun x : Q (d+1) =>
    ((K d).omega (F x) (mfderiv I₁ I₁ F x u) (mfderiv I₁ I₁ F x v) = (K d).omega x u v)) hp)
    (by simpa only [hu,hv] using h)

theorem actualProjectiveLinearHyperplane_normalizedFS
    (c : V (d+1+1+1)) (hc : c ≠ 0) (q : Q (d+1)) (u v : TangentSpace I₁ q) :
    let F := actualProjectiveLinearHyperplaneInclusion c hc
    let D : V (d+1) →L[ℝ] V (d+1+1) := mfderiv I₁ I₂ F q
    (K (d+1)).omega (F q) (D u) (D v) = (K d).omega q u v := by
  let U := actualNormalUnitary c hc
  let P := actualProjectiveLinearMap U
  let C := actualProjectiveCoordinateHyperplane (d+1)
  let F := actualProjectiveLinearHyperplaneInclusion c hc
  let A : V (d+1) →L[ℝ] V (d+1+1) := mfderiv I₁ I₂ C q
  let B : V (d+1+1) →L[ℝ] V (d+1+1) := mfderiv I₂ I₂ P (C q)
  let D : V (d+1) →L[ℝ] V (d+1+1) := mfderiv I₁ I₂ F q
  have hcD := (actualProjectiveCoordinateHyperplane_real_smooth d).mdifferentiable (by simp) q
  have hpD := (actualProjectiveLinearMap_real_smooth U).mdifferentiable (by simp) (C q)
  have hD : D = B.comp A := mfderiv_comp q hpD hcD
  change (K (d+1)).omega (P (C q)) (D u) (D v) = _
  rw [hD]
  change (K (d+1)).omega (P (C q)) (B (A u)) (B (A v)) = _
  exact (actualProjectiveUnitary_normalizedFS U (actualNormalUnitary_preserves c hc) (C q) (A u) (A v)).trans
    (actualProjectiveCoordinateHyperplane_normalizedFS q u v)

#print axioms actualProjectiveUnitary_normalizedFS_chartInverse
#print axioms actualProjectiveUnitary_normalizedFS
#print axioms actualProjectiveLinearHyperplane_normalizedFS
end CannasHarness.Ch16ProjectiveLinearHyperplane
