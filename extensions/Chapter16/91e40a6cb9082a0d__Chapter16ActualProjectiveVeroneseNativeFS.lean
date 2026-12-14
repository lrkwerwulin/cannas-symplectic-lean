import CannasHarness.Chapter16ActualProjectiveVeroneseAffineFS
import CannasHarness.Chapter16ActualProjectiveCoordinateHyperplaneFS

/-! The original normalized native form on CP² pulls back along the
same actual Veronese embedding to twice that on CP¹. This uses the true
real manifold derivative, with both pivot charts accounted for. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Function Topology ChartedSpace IsManifold
open scoped Topology ContDiff Manifold
namespace CannasHarness.Ch16ProjectiveVeronese
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots
  Ch16HW12Log Ch16ProjectiveHyperplane Ch17ActualKahlerProduct
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "F" => actualProjectiveVeronese
local notation "K" => hw12ActualNativeProjectiveFSTensor
local notation "I₁" => 𝓘(ℝ,V 1)
local notation "I₂" => 𝓘(ℝ,V 2)

@[reducible] local instance instVeroneseFubiniStudyProjectiveAtlas (n : ℕ) :
    ChartedSpace (V n) (Q n) := actualOrdinaryProjectiveChartedSpace n
local instance (n : ℕ) : IsManifold 𝓘(ℝ,V (n+1)) ∞ (Q (n+1)) :=
  hw12Projective_same_atlas_isManifold_real n

/-- True differential of a map between the original projective manifolds,
on the same opposite normalized affine source/target chart inverses. -/
theorem actualProjectiveVeronese_mfderiv_chartInverse (b : Bool) (z : V 1) :
    let e := ordinaryStdChart (veroneseSourcePivot b)
    let E := ordinaryStdChart (veroneseTargetPivot b)
    (mfderiv I₁ I₂ F (e.symm z)).comp (mfderiv I₁ I₁ (e.symm : V 1 → Q 1) z) =
      (mfderiv I₂ I₂ (E.symm : V 2 → Q 2) (veroneseAffine b z)).comp
        (fderiv ℝ (veroneseAffine b) z) := by
  let e := ordinaryStdChart (veroneseSourcePivot b)
  let E := ordinaryStdChart (veroneseTargetPivot b)
  let C := veroneseAffine b
  let df (f : V 1 → Q 2) : V 1 →L[ℝ] V 2 := mfderiv I₁ I₂ f z
  have hF := actualProjectiveVeronese_real_smooth.mdifferentiable (by simp) (e.symm z)
  have he := (hw12ActualProjectivePivot_inverse_contMDiff (veroneseSourcePivot b)).mdifferentiable (by simp) z
  have hE := (hw12ActualProjectivePivot_inverse_contMDiff (veroneseTargetPivot b)).mdifferentiable (by simp) (C z)
  have hCd : DifferentiableAt ℝ C z := (veroneseAffine_real_smooth b).differentiable (by simp) z
  have hC : MDifferentiableAt I₁ I₂ C z := hCd.mdifferentiableAt
  have h₁ : df (F ∘ (e.symm : V 1 → Q 1)) =
    (mfderiv I₁ I₂ F (e.symm z)).comp (mfderiv I₁ I₁ (e.symm : V 1 → Q 1) z) :=
    mfderiv_comp z hF he
  have h₂ : df ((E.symm : V 2 → Q 2) ∘ C) =
    (mfderiv I₂ I₂ (E.symm : V 2 → Q 2) (C z)).comp (fderiv ℝ C z) :=
    (mfderiv_comp z hE hC).trans (congrArg (fun A : V 1 →L[ℝ] V 2 =>
      (mfderiv I₂ I₂ (E.symm : V 2 → Q 2) (C z)).comp A) mfderiv_eq_fderiv)
  exact h₁.symm.trans ((congrArg df (actualProjectiveVeronese_chartInverse b)).trans h₂)

theorem actualProjectiveVeronese_nativeFS_chartInverse (b : Bool) (z u v : V 1) :
    let e := ordinaryStdChart (veroneseSourcePivot b)
    let q := e.symm z
    let A : V 1 →L[ℝ] V 1 := mfderiv I₁ I₁ (e.symm : V 1 → Q 1) z
    let B : V 1 →L[ℝ] V 2 := mfderiv I₁ I₂ F q
    (K 1).omega (F q) (B (A u)) (B (A v)) = 2 * (K 0).omega q (A u) (A v) := by
  let e := ordinaryStdChart (veroneseSourcePivot b)
  let E := ordinaryStdChart (veroneseTargetPivot b)
  let q := e.symm z
  let C := veroneseAffine b
  let A : V 1 →L[ℝ] V 1 := mfderiv I₁ I₁ (e.symm : V 1 → Q 1) z
  let B : V 1 →L[ℝ] V 2 := mfderiv I₁ I₂ F q
  let A' : V 2 →L[ℝ] V 2 := mfderiv I₂ I₂ (E.symm : V 2 → Q 2) (C z)
  let D := fderiv ℝ C z
  have hp : F q = E.symm (C z) := congrFun (actualProjectiveVeronese_chartInverse b) z
  have hD (w : V 1) : B (A w) = A' (D w) :=
    DFunLike.congr_fun (actualProjectiveVeronese_mfderiv_chartInverse b z) w
  change (K 1).omega (F q) (B (A u)) (B (A v)) = 2 * (K 0).omega q (A u) (A v)
  calc
    _ = (K 1).omega (E.symm (C z)) (A' (D u)) (A' (D v)) :=
      (congrArg (fun p : Q 2 => (K 1).omega p (B (A u)) (B (A v))) hp).trans
        (congrArg₂ (fun (x y : V 2) => (K 1).omega (E.symm (C z)) x y) (hD u) (hD v))
    _ = hw12ActualAmbientFS (C z) ![D u,D v] :=
      actualProjectiveFS_inverse_pivot_eval (veroneseTargetPivot b) (C z) (D u) (D v)
    _ = 2 * hw12ActualAmbientFS z ![u,v] := actualVeroneseAffine_fs_factor_two b z u v
    _ = _ := congrArg (fun r : ℝ => 2*r)
      (actualProjectiveFS_inverse_pivot_eval (veroneseSourcePivot b) z u v).symm

/-- Factor two, on the exact existing normalized native tensors. -/
theorem actualProjectiveVeronese_nativeFS (q : Q 1) (u v : TangentSpace I₁ q) :
    let D : V 1 →L[ℝ] V 2 := mfderiv I₁ I₂ F q
    (K 1).omega (F q) (D u) (D v) = 2 * (K 0).omega q u v := by
  obtain ⟨b,hb⟩ := veroneseSourcePivot_covers q
  let e := ordinaryStdChart (veroneseSourcePivot b)
  let z := e q
  let p := e.symm z
  let A : V 1 →L[ℝ] V 1 := mfderiv I₁ I₁ (e.symm : V 1 → Q 1) z
  let T : V 1 →L[ℝ] V 1 := mfderiv I₁ I₁ (e : Q 1 → V 1) q
  have hp : p = q := e.left_inv hb
  have hAT : A.comp T = ContinuousLinearMap.id ℝ (V 1) :=
    hw12ActualProjectivePivot_inverse_comp_forward_mfderiv (veroneseSourcePivot b) q hb
  have hu : A (T u) = u := DFunLike.congr_fun hAT u
  have hv : A (T v) = v := DFunLike.congr_fun hAT v
  have H := actualProjectiveVeronese_nativeFS_chartInverse b z (T u) (T v)
  change (K 1).omega (F p) (mfderiv I₁ I₂ F p (A (T u))) (mfderiv I₁ I₂ F p (A (T v))) =
    2 * (K 0).omega p (A (T u)) (A (T v)) at H
  exact Eq.mp (congrArg (fun y : Q 1 =>
    ((K 1).omega (F y) (mfderiv I₁ I₂ F y u) (mfderiv I₁ I₂ F y v) =
      2 * (K 0).omega y u v)) hp)
    (by simpa only [hu,hv] using H)

theorem actualProjectiveVeronese_mfderiv_injective (q : Q 1) :
    Injective (mfderiv I₁ I₂ F q) := by
  let D : V 1 →L[ℝ] V 2 := mfderiv I₁ I₂ F q
  have hker (u : V 1) (hu : D u = 0) : u = 0 := by
    apply (K 0).nondegenerate q u
    intro v
    have h := actualProjectiveVeronese_nativeFS q u v
    change (K 1).omega (F q) (D u) (D v) = 2 * (K 0).omega q u v at h
    have hzero : (K 1).omega (F q) (D u) (D v) = 0 := by
      rw [hu]
      exact congrArg (fun l : V 2 →L[ℝ] ℝ => l (D v)) (map_zero ((K 1).omega (F q)))
    exact (mul_eq_zero.mp (h.symm.trans hzero)).resolve_left (by norm_num)
  intro u v hu
  change D u = D v at hu
  apply sub_eq_zero.mp (hker (u-v) ?_)
  rw [map_sub,hu,sub_self]

#print axioms actualProjectiveVeronese_mfderiv_chartInverse
#print axioms actualProjectiveVeronese_nativeFS_chartInverse
#print axioms actualProjectiveVeronese_nativeFS
#print axioms actualProjectiveVeronese_mfderiv_injective
end CannasHarness.Ch16ProjectiveVeronese
