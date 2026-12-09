import CannasHarness.CodexAIGCChapter30NativeCartanMovingMetric
import CannasHarness.CodexAIGCChapter30NativeCartanLeibnizRealCochains
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Actual horizontal identities and finite-dimensional vanishing, used in
Cannas Homework 23(4a). No localization theorem is assumed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000

noncomputable section
open scoped Manifold ContDiff Topology
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem horizontal_wedgeTwo {k : ℕ} (ξ : E) (F : NativeAlt E 2) (β : NativeAlt E k)
    (hF : HorizontalAt ξ F) (hβ : HorizontalAt ξ β) :
    HorizontalAt ξ (wedgeTwo F β) := by
  intro v z hz
  rw [wedgeTwo_apply]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro j _
  apply mul_eq_zero_of_right
  by_cases hi : z = i
  · apply mul_eq_zero_of_left
    exact hF _ 0 (by simpa [hi] using hz)
  · obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq (y := i) hi
    have hz' : i.removeNth v u = ξ := by simpa [Fin.removeNth, hu] using hz
    by_cases hj : u = j
    · apply mul_eq_zero_of_left
      exact hF _ 1 (by simpa [hj] using hz')
    · obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq (y := j) hj
      apply mul_eq_zero_of_right
      exact hβ _ r (by simpa [Fin.removeNth, hr] using hz')

theorem horizontal_formWedgeTwo {a : NativeCircleAction E M} {k : ℕ}
    (F : Form E M 2) (β : Form E M k) (hF : a.Horizontal F) (hβ : a.Horizontal β) :
    a.Horizontal (formWedgeTwo F β) := fun p =>
  horizontal_wedgeTwo (a.generator p) (F p) (β p) (hF p) (hβ p)

theorem horizontal_iff_insert_zero {a : NativeCircleAction E M} {k : ℕ}
    (α : Form E M (k+1)) : a.Horizontal α ↔ a.insert α = 0 := by
  constructor
  · intro h
    funext p
    exact (horizontal_succ_iff _ _).mp (h p)
  · intro h p
    exact (horizontal_succ_iff _ _).mpr (congrFun h p)

theorem horizontal_zero_degree {a : NativeCircleAction E M} (α : Form E M 0) :
    a.Horizontal α := fun _ _ i => Fin.elim0 i

/-- A top-degree alternating covariant tensor vanishes if it kills
a nonzero direction. A linearly independent input tuple is a full basis,
so replacing a slot by ξ isolates a nonzero coordinate times the value. -/
theorem nativeHorizontal_top_tensor_zero [FiniteDimensional ℝ E]
    {k : ℕ} (hdim : Module.finrank ℝ E = k) {ξ : E} (hξ : ξ ≠ 0)
    (α : NativeAlt E k) (hα : HorizontalAt ξ α) : α = 0 := by
  classical
  apply ContinuousAlternatingMap.ext
  intro v
  by_cases hv : LinearIndependent ℝ v
  · let B := basisOfLinearIndependentOfCardEqFinrank' v hv (by simpa using hdim.symm)
    have hB : (B : Fin k → E) = v :=
      coe_basisOfLinearIndependentOfCardEqFinrank' v hv _
    let c := B.repr ξ
    have hsum : (∑ i : Fin k, c i • v i) = ξ := by
      simpa only [← hB] using B.sum_repr ξ
    obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! hn
      exact hξ (by simpa [hn] using hsum.symm)
    let A := α.toAlternatingMap
    have H : A (Function.update v i ξ) = 0 := by
      exact hα _ i (Function.update_self i ξ v)
    rw [← hsum, A.map_update_sum] at H
    rw [Finset.sum_eq_single i] at H
    · rw [A.map_update_smul, Function.update_eq_self, smul_eq_mul] at H
      exact (mul_eq_zero.mp H).resolve_left hi
    · intro j _ hj
      rw [A.map_update_smul, A.map_update_self v hj.symm, smul_zero]
    · simp
  · exact α.toAlternatingMap.map_linearDependent v hv

theorem nativeHorizontal_top_form_zero [FiniteDimensional ℝ E] {k : ℕ}
    {a : NativeCircleAction E M} (hdim : Module.finrank ℝ E = k)
    (hne : ∀ p, a.generator p ≠ 0) (α : Form E M k) (hα : a.Horizontal α) : α = 0 := by
  funext p
  exact nativeHorizontal_top_tensor_zero hdim (hne p) (α p) (hα p)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem invariantSmoothD_squared (a : NativeCircleAction E M) {k : ℕ}
    (α : nativeInvariantSmoothForms a k) :
    invariantSmoothD (k+1) (invariantSmoothD k α) = 0 :=
  Subtype.ext (nativeExteriorDerivative_squared α.val α.property.1)

namespace NativeCircleConnection

variable {a : NativeCircleAction E M} (θ : NativeCircleConnection a)

def invariantWedge {k : ℕ} (β : nativeInvariantSmoothForms a k) :
    nativeInvariantSmoothForms a (k+1) :=
  ⟨θ.wedge β.val, nativeWedgeOne_isSmooth _ _ θ.smooth β.property.1,
    θ.wedge_invariant β.val β.property.2⟩

/-- The corrected candidate −θ∧β has derivative whose contraction is dβ,
whenever both β and dβ are horizontal. This is the exact geometric step
of the top-degree downward contraction recursion. -/
theorem insert_d_negativeWedge {k : ℕ} (β : nativeInvariantSmoothForms a k)
    (hβ : a.Horizontal β.val) (hD : a.Horizontal (invariantSmoothD k β).val) :
    invariantSmoothInsertion (k+1) (invariantSmoothD (k+1) (-θ.invariantWedge β)) =
      invariantSmoothD k β := by
  apply Subtype.ext
  have hd := _root_.map_neg (invariantSmoothD (a := a) (k+1)) (θ.invariantWedge β)
  have hi := _root_.map_neg (invariantSmoothInsertion (a := a) (k+1))
    (invariantSmoothD (a := a) (k+1) (θ.invariantWedge β))
  rw [hd, hi]
  rw [Submodule.coe_neg]
  have hW := nativeWedgeOne_exteriorDerivative θ.oneForm β.val θ.smooth β.property.1
  have hF := horizontal_formWedgeTwo θ.oneForm.exteriorDerivative β.val θ.curvature_horizontal hβ
  have hI := (horizontal_iff_insert_zero _).mp hF
  have hL := θ.wedge_insert_horizontal (invariantSmoothD k β).val hD
  change -(a.insert (θ.wedge β.val).exteriorDerivative) = β.val.exteriorDerivative
  change (θ.wedge β.val).exteriorDerivative =
    formWedgeTwo θ.oneForm.exteriorDerivative β.val - θ.wedge β.val.exteriorDerivative at hW
  have hSub (A B : Form E M (k+2)) : a.insert (A-B) = a.insert A - a.insert B := by
    funext p
    let X : NativeAlt E (k+2) := A p
    let Y : NativeAlt E (k+2) := B p
    let x := a.generator p
    change (X-Y).curryLeft x = X.curryLeft x - Y.curryLeft x
    apply ContinuousAlternatingMap.ext
    intro v
    rw [ContinuousAlternatingMap.sub_apply, curryLeft_apply_apply, curryLeft_apply_apply,
      curryLeft_apply_apply, ContinuousAlternatingMap.sub_apply]
  rw [hW, hSub, hI]
  change -((0 : Form E M (k+1)) - a.insert (θ.wedge (invariantSmoothD k β).val)) = _
  rw [hL, zero_sub, neg_neg]
  rfl

end NativeCircleConnection
end CannasHarness.Smooth.Ch30CartanPrincipal
