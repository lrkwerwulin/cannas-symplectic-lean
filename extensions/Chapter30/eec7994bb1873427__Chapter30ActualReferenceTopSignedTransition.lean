import CannasHarness.Chapter30ActualReferenceChartTopPolynomial
import Mathlib.LinearAlgebra.Determinant

/-! Compare the signed polynomials on two *actual* reference
charts. The transition is their true overlap derivative, and the
factor is its determinant, never its absolute determinant. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators

section ChartAndDeterminant
variable {H X J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace H X]

/-- True source/target chart transition on the native field,
with the exact Fréchet derivative on the actual overlap. -/
theorem book_actual_native_chart_two_true_transition [IsManifold 𝓘(ℝ,H) ∞ X]
    (Ω : BookNativeTwoForm H X) (b b' : X) (y : H)
    (hy : y ∈ (chartAt H b).target)
    (hy' : (chartAt H b).symm y ∈ (chartAt H b').source) :
    let T := (chartAt H b' : X → H) ∘ ((chartAt H b).symm : H → X)
    bookActualNativeTwoInChart Ω b y =
      (bookActualNativeTwoInChart Ω b' (T y)).compContinuousLinearMap (fderiv ℝ T y) := by
  let c := chartAt H b
  obtain ⟨_,_,hEq⟩ := book_actual_native_two_model_pullback_coordinates Ω (c.symm : H → X)
    c.target c.open_target (contMDiffOn_chart_symm (I:=𝓘(ℝ,H)) (n:=∞) (x:=b)) y hy b' hy'
  exact hEq.eq_of_nhds

variable {n : ℕ}
local notation "Slots" => (BookTopPairSlots n)

/-- Evaluating an actual top alternating tensor on a moved ordered
basis has the signed determinant factor, at actual top dimension. -/
theorem book_actual_normalized_top_fixed_basis_determinant
    (A : H [⋀^Slots]→L[ℝ] ℝ) (e : Module.Basis Slots ℝ H) (L : H →L[ℝ] H) :
    (A.compContinuousLinearMap L) e =
      LinearMap.det L.toLinearMap * A e := by
  have h : A.toAlternatingMap = A e • e.det :=
    AlternatingMap.eq_smul_basis_det e A.toAlternatingMap
  have hE := congrArg (fun B : H [⋀^Slots]→ₗ[ℝ] ℝ => B (L ∘ e)) h
  change (A.compContinuousLinearMap L) e =
    (A e • e.det) (L.toLinearMap ∘ e) at hE
  calc
    _ = (A e • e.det) (L.toLinearMap ∘ e) := hE
    _ = A e * (LinearMap.det L.toLinearMap * 1) := by
      rw [AlternatingMap.smul_apply,Module.Basis.det_comp,Module.Basis.det_self,smul_eq_mul]
    _ = _ := by rw [mul_one,mul_comm]

/-- Exact polynomial equality of the entire signed coefficient
readout, by the real determinant on the same ordered basis.
This is not merely equality after squaring or evaluating at a clock. -/
theorem book_actual_signed_top_frame_polynomial_linear_change [Fintype J]
    (B : Option J → H [⋀^Fin 2]→L[ℝ] ℝ) (L : H →L[ℝ] H) (e : Module.Basis Slots ℝ H) :
    bookActualSignedTopFramePolynomial (fun j => (B j).compContinuousLinearMap L) e =
      MvPolynomial.C (LinearMap.det L.toLinearMap) * bookActualSignedTopFramePolynomial B e := by
  unfold bookActualSignedTopFramePolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  have h :=
    book_actual_mixed_normalized_top_exterior_pullback (fun i : Fin n => B (f i)) L
  have hE := congrArg (fun A : H [⋀^Slots]→L[ℝ] ℝ => A e) h
  have hD := book_actual_normalized_top_fixed_basis_determinant
    (bookActualMixedNormalizedTopExterior (fun i : Fin n => B (f i))) e L
  rw [hE,hD,map_mul,mul_assoc]

end ChartAndDeterminant

section Physical
variable {ι G E F H M : Type*} [Fintype ι] [DecidableEq ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)

/-- Signed transition for the actual canonical coefficient
polynomial on two original reference charts. In particular a
positive transition uses the same orientation; no sign choice is
made depending on the clock. -/
theorem book_actual_canonical_reference_top_polynomial_true_transition {n : ℕ}
    (Ω : BookNativeTwoForm E M) (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (a : ℝ) (ha : |a| < r) (b b' : Q₀) (y : H)
    (hy : y ∈ (chartAt H b).target)
    (hy' : (chartAt H b).symm y ∈ (chartAt H b').source)
    (e : Module.Basis (BookTopPairSlots n) ℝ H) :
    let T := (chartAt H b' : Q₀ → H) ∘ ((chartAt H b).symm : H → Q₀)
    let L := fderiv ℝ T y
    bookActualCanonicalReferenceTopChartPolynomial P Ω A₀ a ha b y e =
      MvPolynomial.C (LinearMap.det L.toLinearMap) *
        bookActualCanonicalReferenceTopChartPolynomial P Ω A₀ a ha b' (T y) e := by
  let T := (chartAt H b' : Q₀ → H) ∘ ((chartAt H b).symm : H → Q₀)
  let L := fderiv ℝ T y
  let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b' (T y)
  have hB : bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y =
      fun j => (B j).compContinuousLinearMap L := by
    funext j
    cases j with
    | none =>
      exact book_actual_native_chart_two_true_transition _ b b' y hy hy'
    | some i =>
      exact book_actual_native_chart_two_true_transition _ b b' y hy hy'
  change bookActualSignedTopFramePolynomial (bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y) e =
    MvPolynomial.C (LinearMap.det L.toLinearMap) * bookActualSignedTopFramePolynomial B e
  rw [hB]
  exact book_actual_signed_top_frame_polynomial_linear_change B L e

end Physical
end Cannas.ActualBookNearbyFree
