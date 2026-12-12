import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.LocalDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeMarkedTransitionTransport

variable {D D' E E' X X' M M':Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace X] [ChartedSpace D X] [TopologicalSpace X'] [ChartedSpace D' X']
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M']
local notation "I₀" => 𝓘(ℝ,D)
local notation "I₁" => 𝓘(ℝ,D')
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₘ'" => 𝓘(ℝ,E')

/-- The literal original chart, comparison, inverse original chart
composition. Its source is the actual open overlap, not a supplied
or artificially enlarged invariant neighborhood. -/
def actualNativeMarkedTransition
    (e:PartialDiffeomorph I₀ Iₘ X M ∞) (b:PartialDiffeomorph Iₘ Iₘ' M M' ∞)
    (e':PartialDiffeomorph I₁ Iₘ' X' M' ∞) : PartialDiffeomorph I₀ I₁ X X' ∞ :=
  e.trans (b.trans e'.symm)

theorem actualNativeMarkedTransition_source
    (e:PartialDiffeomorph I₀ Iₘ X M ∞) (b:PartialDiffeomorph Iₘ Iₘ' M M' ∞)
    (e':PartialDiffeomorph I₁ Iₘ' X' M' ∞) (x:X) :
    x∈(actualNativeMarkedTransition e b e').source ↔
      x∈e.source ∧ e x∈b.source ∧ b (e x)∈e'.target := Iff.rfl

/-- Two actual marked charts and an equivariant original comparison
force the rotation law on their genuine overlap. Neither stability
of the overlap nor equivariance of the transition is assumed. -/
theorem actualNativeMarkedTransition_intertwines
    (e:PartialDiffeomorph I₀ Iₘ X M ∞) (b:PartialDiffeomorph Iₘ Iₘ' M M' ∞)
    (e':PartialDiffeomorph I₁ Iₘ' X' M' ∞)
    (R:Circle→X→X) (R':Circle→X'→X') (A:Circle→M→M) (A':Circle→M'→M')
    (hE:∀g x,x∈e.source→R g x∈e.source ∧ e (R g x)=A g (e x))
    (hE':∀g x,x∈e'.source→R' g x∈e'.source ∧ e' (R' g x)=A' g (e' x))
    (hB:∀g q,q∈b.source→A g q∈b.source ∧ b (A g q)=A' g (b q))
    (g:Circle) (x:X) (hx:x∈(actualNativeMarkedTransition e b e').source) :
    let δ := actualNativeMarkedTransition e b e'
    R g x∈δ.source ∧ δ (R g x)=R' g (δ x) := by
  obtain ⟨hx₀,hx₁,hx₂⟩ := (actualNativeMarkedTransition_source e b e' x).mp hx
  let y := e'.symm (b (e x))
  have hy : y∈e'.source := e'.map_target hx₂
  have hyv : e' y=b (e x) := e'.right_inv hx₂
  obtain ⟨hs,he⟩ := hE g x hx₀
  obtain ⟨hb,hb'⟩ := hB g (e x) hx₁
  obtain ⟨hy',hyv'⟩ := hE' g y hy
  have hEq : b (e (R g x))=e' (R' g y) := by rw [he,hb',hyv',hyv]
  refine ⟨(actualNativeMarkedTransition_source e b e' (R g x)).mpr ⟨hs,he.symm ▸ hb,?_⟩,?_⟩
  · rw [hEq]
    exact e'.map_source hy'
  · change e'.symm (b (e (R g x)))=R' g y
    rw [hEq]
    exact e'.left_inv hy'

/-- On the very same overlap, equality of one original marked
moment component with unchanged signed quadratic scale implies
equality of the ACTUAL complex radii, including at zero. -/
theorem actualNativeMarkedTransition_radius
    (e:PartialDiffeomorph I₀ Iₘ X M ∞) (b:PartialDiffeomorph Iₘ Iₘ' M M' ∞)
    (e':PartialDiffeomorph I₁ Iₘ' X' M' ∞)
    (z:X→Complex) (z':X'→Complex) (m:M→ℝ) (m':M'→ℝ) (c k:ℝ) (hk:k≠0)
    (hE:∀x∈e.source,m (e x)=c-k*‖z x‖^2)
    (hE':∀y∈e'.source,m' (e' y)=c-k*‖z' y‖^2)
    (hB:∀q∈b.source,m' (b q)=m q) (x:X) (hx:x∈(actualNativeMarkedTransition e b e').source) :
    ‖z' ((actualNativeMarkedTransition e b e') x)‖=‖z x‖ := by
  obtain ⟨hx₀,hx₁,hx₂⟩ := (actualNativeMarkedTransition_source e b e' x).mp hx
  let y := e'.symm (b (e x))
  have hy : y∈e'.source := e'.map_target hx₂
  have hv : e' y=b (e x) := e'.right_inv hx₂
  have hEq : c-k*‖z' y‖^2=c-k*‖z x‖^2 :=
    (hE' y hy).symm.trans ((congrArg m' hv).trans ((hB (e x) hx₁).trans (hE x hx₀)))
  have hMul : k*‖z' y‖^2=k*‖z x‖^2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (mul_left_cancel₀ hk hMul)

#print axioms actualNativeMarkedTransition_intertwines
#print axioms actualNativeMarkedTransition_radius
end CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
