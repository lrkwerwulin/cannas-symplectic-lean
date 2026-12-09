import CannasHarness.CodexAIGCUnnumbered17L2CompactHodgeAdjoint
import CannasHarness.CodexAIGCUnnumbered17HodgePairingPositive
import CannasHarness.CodexAIGCUnnumbered17ManifoldHodgeLaplacian

/-! Integrated energy and self-adjointness of the actual compact Hodge
Laplacian. Explicit endpoint conventions omit the nonexistent terms. -/
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory Module
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch17LaplacianEnergy

open Ch17CompactTopIntegral Ch17TopFormLinearity Ch17HodgeOverlap Ch17IntegratedAdjoint
  Ch17VariableHodgeStar Ch17ManifoldHodgeLaplacian Ch17EuclideanStokes
  Ch17HodgePositivity

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (L2Coordinates n) M] [IsManifold 𝓘(ℝ, L2Coordinates n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "E" => L2Coordinates n
local notation "b" => l2Frame n
local notation "D" => Form.exteriorDerivative


/-- The integrated Hodge pairing with the canonical complementary degree. -/
def pairing (g : RiemannianMetric E M) {q : ℕ} (hq : q ≤ n+1) (A B : Form E M q) : ℝ :=
  compactHodgePairing volume b (Nat.add_sub_of_le hq) g A B

theorem pairing_symm (g : RiemannianMetric E M) (ho : PositiveAtlas b M) {q : ℕ} (hq : q≤n+1)
    (A B : Form E M q) : pairing g hq A B = pairing g hq B A :=
  compactHodgePairing_symm volume b ho (Nat.add_sub_of_le hq) g A B

omit [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M] in
private theorem regrade_add {u v : ℕ} (h : u=v) (A B : Form E M u) :
    regradeForm h (A+B) = regradeForm h A + regradeForm h B := by
  subst v
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M] in
private theorem wedgeTo_left_add {q l : ℕ} (h : q+l=n+1)
    (A B : Form E M q) (C : Form E M l) :
    formWedgeTo b h (A+B) C = formWedgeTo b h A C + formWedgeTo b h B C := by
  have e : formWedge b (A+B) C = formWedge b A C + formWedge b B C := by
    funext p
    change wedgeCAM b (A p+B p) (C p) = wedgeCAM b (A p) (C p) + wedgeCAM b (B p) (C p)
    exact DFunLike.congr_fun ((wedgeCAMCLM b).map_add (A p) (B p)) (C p)
  unfold formWedgeTo
  rw [e, regrade_add]

theorem pairing_add_left (g : RiemannianMetric E M) (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q≤n+1) (A B C : Form E M q)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hC : C.IsSmooth) :
    pairing g hq (A+B) C = pairing g hq A C + pairing g hq B C := by
  let h : q+(n+1-q)=n+1 := Nat.add_sub_of_le hq
  let Z := manifoldHodgeStar b h g C
  have hZ := manifoldHodgeStar_isSmooth b ho h g hg C hC
  have hW₁ := formWedgeTo_isSmooth b h A Z hA hZ
  have hW₂ := formWedgeTo_isSmooth b h B Z hB hZ
  have hW₃ := formWedgeTo_isSmooth b h (A+B) Z ((smoothFormSubmodule q).add_mem hA hB) hZ
  change compactTopIntegral volume b (formWedgeTo b h (A+B) Z) =
    compactTopIntegral volume b (formWedgeTo b h A Z) +
      compactTopIntegral volume b (formWedgeTo b h B Z)
  rw [← compactTopIntegralExtension_apply_of_smooth volume b _ hW₃,
    ← compactTopIntegralExtension_apply_of_smooth volume b _ hW₁,
    ← compactTopIntegralExtension_apply_of_smooth volume b _ hW₂,
    wedgeTo_left_add h, map_add]

private theorem compactHodgePairing_eq_of_complement (g : RiemannianMetric E M)
    {q l l' : ℕ} (h : q+l=n+1) (h' : q+l'=n+1) (A B : Form E M q) :
    compactHodgePairing volume b h g A B = compactHodgePairing volume b h' g A B := by
  have he : l=l' := by omega
  subst l'
  rfl

theorem pairing_d_adjoint (g : RiemannianMetric E M) (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q+1≤n+1) (A : Form E M q) (B : Form E M (q+1))
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    pairing g hq (D A) B =
      pairing g (show q≤n+1 by omega) A (manifoldMetricCodifferential b hq g B) := by
  let h : q+((n-q)+1)=n+1 := by omega
  let h' : (q+1)+(n-q)=n+1 := by omega
  have hv := Ch17L2CompactHodgeAdjoint.compactTopIntegral_hodgeAdjoint ho h g hg A B hA hB
  unfold pairing
  rw [compactHodgePairing_eq_of_complement g (Nat.add_sub_of_le hq) h',
    compactHodgePairing_eq_of_complement g (Nat.add_sub_of_le (show q≤n+1 by omega)) h]
  exact hv

/-- Mixed energy from the exterior derivative, with zero at top degree. -/
def upEnergy (g : RiemannianMetric E M) {q : ℕ} (A B : Form E M q) : ℝ :=
  if hd : q+1 ≤ n+1 then pairing g hd (D A) (D B) else 0

/-- Mixed energy from the metric codifferential, with zero at degree zero. -/
def downEnergy (g : RiemannianMetric E M) : (q : ℕ) → q ≤ n+1 → Form E M q → Form E M q → ℝ
  | 0, _, _, _ => 0
  | q+1, hq, A, B => pairing g (show q≤n+1 by omega)
      (manifoldMetricCodifferential b hq g A) (manifoldMetricCodifferential b hq g B)

theorem upEnergy_symm (g : RiemannianMetric E M) (ho : PositiveAtlas b M) {q : ℕ} (A B : Form E M q) :
    upEnergy g A B = upEnergy g B A := by
  unfold upEnergy
  split <;> rename_i h
  · exact pairing_symm g ho h _ _
  · rfl

theorem downEnergy_symm (g : RiemannianMetric E M) (ho : PositiveAtlas b M) {q : ℕ} (hq : q ≤ n+1) (A B : Form E M q) :
    downEnergy g q hq A B = downEnergy g q hq B A := by
  cases q with
  | zero => rfl
  | succ q =>
    exact pairing_symm g ho (show q≤n+1 by omega) _ _

theorem laplacian_mixedEnergy (g : RiemannianMetric E M) (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q ≤ n+1) (A B : Form E M q) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    pairing g hq (manifoldHodgeLaplacian b g q hq A) B =
      downEnergy g q hq A B + upEnergy g A B := by
  have hup {j : ℕ} (hj : j + 1 ≤ n+1) (U V : Form E M j)
      (hU : U.IsSmooth) (hV : V.IsSmooth) :
      pairing g (show j≤n+1 by omega) (manifoldMetricCodifferential b hj g (D U)) V =
        pairing g hj (D U) (D V) := by
    rw [pairing_symm g ho _ _ V, ← pairing_d_adjoint g ho hg hj V (D U) hV
      (realExteriorDerivative_isSmooth _ hU), pairing_symm g ho hj]
  cases q with
  | zero =>
    rw [manifoldLaplacian_zero_eq b g (show 1≤n+1 by omega)]
    simp only [downEnergy, zero_add, upEnergy, dif_pos (show 0+1≤n+1 by omega)]
    exact hup _ _ _ hA hB
  | succ q =>
    have hδA := manifoldMetricCodifferential_isSmooth b ho hq g hg A hA
    by_cases hdn : q+2≤n+1
    · rw [manifoldLaplacian_positive_eq b g hdn]
      rw [pairing_add_left g ho hg hq _ _ B (realExteriorDerivative_isSmooth _ hδA)
        (manifoldMetricCodifferential_isSmooth b ho hdn g hg _ (realExteriorDerivative_isSmooth _ hA)) hB]
      simp only [downEnergy, upEnergy, dif_pos hdn]
      rw [pairing_d_adjoint g ho hg hq _ B hδA hB, hup hdn A B hA hB]
    · simp only [manifoldHodgeLaplacian, hdn, dite_false, add_zero, downEnergy, upEnergy]
      exact pairing_d_adjoint g ho hg hq _ B hδA hB

/-- The equal-form case is the exact Dirichlet energy identity. -/
theorem laplacian_energy (g : RiemannianMetric E M) (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q ≤ n+1) (A : Form E M q) (hA : A.IsSmooth) :
    pairing g hq (manifoldHodgeLaplacian b g q hq A) A =
      downEnergy g q hq A A + upEnergy g A A :=
  laplacian_mixedEnergy g ho hg hq A A hA hA

theorem laplacian_selfAdjoint (g : RiemannianMetric E M) (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q ≤ n+1) (A B : Form E M q) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    pairing g hq (manifoldHodgeLaplacian b g q hq A) B =
      pairing g hq A (manifoldHodgeLaplacian b g q hq B) := by
  rw [laplacian_mixedEnergy g ho hg hq A B hA hB, pairing_symm g ho hq A,
    laplacian_mixedEnergy g ho hg hq B A hB hA, upEnergy_symm g ho B A,
    downEnergy_symm g ho hq B A]

#print axioms pairing_add_left
#print axioms pairing_d_adjoint
#print axioms laplacian_mixedEnergy
#print axioms laplacian_energy
#print axioms laplacian_selfAdjoint

end CannasHarness.Smooth.Ch17LaplacianEnergy
