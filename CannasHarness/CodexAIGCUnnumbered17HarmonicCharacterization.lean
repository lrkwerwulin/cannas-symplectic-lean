import CannasHarness.CodexAIGCUnnumbered17LaplacianEnergy
import CannasHarness.CodexAIGCUnnumbered17CanonicalHodgePairing

/-! Closed and coclosed characterization and the uniqueness part of the
harmonic representative theorem, not existence of a smooth solution. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Module
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch17HarmonicCharacterization

open Ch17EuclideanStokes Ch17HodgeOverlap Ch17IntegratedAdjoint Ch17VariableHodgeStar
  Ch17TopFormLinearity Ch17CanonicalHodgePairing Ch17ManifoldHodgeLaplacian
  Ch17LaplacianEnergy

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (L2Coordinates n) M] [IsManifold 𝓘(ℝ, L2Coordinates n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "Model" => L2Coordinates n
local notation "b" => l2Frame n
local notation "D" => Form.exteriorDerivative

theorem pairing_zero_left (g : RiemannianMetric Model M) (ho : PositiveAtlas b M)
    (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q≤n+1) (A : Form Model M q) (hA : A.IsSmooth) :
    pairing g hq 0 A = 0 := by
  let Q := canonicalHodgePairing (Nat.add_sub_of_le hq) g ho hg
  change Q 0 ⟨A,hA⟩ = 0
  simp

theorem pairing_zero_right (g : RiemannianMetric Model M) (ho : PositiveAtlas b M)
    (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q≤n+1) (A : Form Model M q) (hA : A.IsSmooth) :
    pairing g hq A 0 = 0 :=
  (pairing_symm g ho hq A 0).trans (pairing_zero_left g ho hg hq A hA)

theorem pairing_self_eq_zero_iff (g : RiemannianMetric Model M) (ho : PositiveAtlas b M)
    (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q≤n+1) (A : Form Model M q) (hA : A.IsSmooth) :
    pairing g hq A A = 0 ↔ A = 0 := by
  let U : SmoothForms (E := L2Coordinates n) (M := M) q := ⟨A,hA⟩
  change canonicalHodgePairing (Nat.add_sub_of_le hq) g ho hg U U = 0 ↔ A = 0
  rw [canonicalHodgePairing_self_eq_zero_iff]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext (by exact h)⟩

theorem pairing_self_nonneg (g : RiemannianMetric Model M) (ho : PositiveAtlas b M)
    (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q≤n+1) (A : Form Model M q) (hA : A.IsSmooth) :
    0 ≤ pairing g hq A A :=
  canonicalHodgePairing_nonneg (Nat.add_sub_of_le hq) g ho hg ⟨A,hA⟩

def ClosedAndCoclosed (g : RiemannianMetric Model M) :
    (q : ℕ) → q ≤ n+1 → Form Model M q → Prop
  | 0, _, A => D A = 0
  | q+1, hq, A => manifoldMetricCodifferential b hq g A = 0 ∧
      ∀ _ : q+2≤n+1, D A = 0

private theorem upEnergy_nonneg (g : RiemannianMetric Model M) (ho : PositiveAtlas b M)
    (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (A : Form Model M q) (hA : A.IsSmooth) : 0 ≤ upEnergy g A A := by
  unfold upEnergy
  split
  · exact pairing_self_nonneg g ho hg ‹q+1≤n+1› _ (realExteriorDerivative_isSmooth _ hA)
  · exact le_rfl

private theorem downEnergy_nonneg (g : RiemannianMetric Model M) (ho : PositiveAtlas b M)
    (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q≤n+1) (A : Form Model M q) (hA : A.IsSmooth) :
    0 ≤ downEnergy g q hq A A := by
  cases q with
  | zero => exact le_rfl
  | succ q =>
    exact pairing_self_nonneg g ho hg (show q≤n+1 by omega) _
      (manifoldMetricCodifferential_isSmooth b ho hq g hg _ hA)

theorem laplacian_nonneg (g : RiemannianMetric Model M) (ho : PositiveAtlas b M)
    (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q≤n+1) (A : Form Model M q) (hA : A.IsSmooth) :
    0 ≤ pairing g hq (manifoldHodgeLaplacian b g q hq A) A := by
  rw [laplacian_energy g ho hg hq A hA]
  exact add_nonneg (downEnergy_nonneg g ho hg hq A hA) (upEnergy_nonneg g ho hg A hA)

/-- The operator vanishes exactly when both adjacent operators vanish,
with the conventional omission of the nonexistent endpoint operators. -/
theorem laplacian_eq_zero_iff (g : RiemannianMetric Model M) (ho : PositiveAtlas b M)
    (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q≤n+1) (A : Form Model M q) (hA : A.IsSmooth) :
    manifoldHodgeLaplacian b g q hq A = 0 ↔ ClosedAndCoclosed g q hq A := by
  constructor
  · intro hΔ
    have h := laplacian_energy g ho hg hq A hA
    rw [hΔ, pairing_zero_left g ho hg hq A hA] at h
    have hu : upEnergy g A A = 0 := by
      have h₁ := downEnergy_nonneg g ho hg hq A hA
      have h₂ := upEnergy_nonneg g ho hg A hA
      linarith
    have hd : downEnergy g q hq A A = 0 := by rw [hu, add_zero] at h; exact h.symm
    have hc (hq' : q+1≤n+1) : D A = 0 := by
      rw [upEnergy, dif_pos hq'] at hu
      exact (pairing_self_eq_zero_iff g ho hg hq' _ (realExteriorDerivative_isSmooth _ hA)).1 hu
    cases q with
    | zero => exact hc (by omega)
    | succ q =>
      exact ⟨(pairing_self_eq_zero_iff g ho hg (show q≤n+1 by omega) _
        (manifoldMetricCodifferential_isSmooth b ho hq g hg _ hA)).1 hd, hc⟩
  · intro h
    let V := manifoldHodgeLaplacian b g q hq A
    have hV : V.IsSmooth := manifoldHodgeLaplacian_isSmooth b g ho hg hq A hA
    have hv := laplacian_mixedEnergy g ho hg hq A V hA hV
    change pairing g hq V V = downEnergy g q hq A V + upEnergy g A V at hv
    apply (pairing_self_eq_zero_iff g ho hg hq V hV).mp
    have hnear (hs : q+1≤n+1) : D A = 0 := by
      cases q with
      | zero => exact h
      | succ j => exact h.2 hs
    have hup : upEnergy g A V = 0 := by
      unfold upEnergy
      split
      · rename_i hs
        rw [hnear hs, pairing_zero_left g ho hg hs _ (realExteriorDerivative_isSmooth _ hV)]
      · rfl
    have hdown : downEnergy g q hq A V = 0 := by
      cases q with
      | zero => rfl
      | succ q =>
        change pairing g (show q≤n+1 by omega)
          (manifoldMetricCodifferential b hq g A) (manifoldMetricCodifferential b hq g V) = 0
        have hz : manifoldMetricCodifferential b hq g A = 0 := h.1
        rw [hz, pairing_zero_left g ho hg _ _
          (manifoldMetricCodifferential_isSmooth b ho hq g hg _ hV)]
    rw [hv, hup, hdown, add_zero]

omit [IsManifold 𝓘(ℝ,Model) ∞ M] [T2Space M] [CompactSpace M] in
theorem overDegreeForm_eq_zero {q : ℕ} (hq : n+1<q) (A : Form Model M q) : A = 0 := by
  funext x
  ext v
  have hv : ¬ LinearIndependent ℝ v := by
    intro h
    have hm : LinearIndependent ℝ (show Fin q → Model from v) := h
    have hc := hm.fintype_card_le_finrank
    change Fintype.card (Fin q) ≤ Module.finrank ℝ (L2Coordinates n) at hc
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hc
    omega
  exact (A x).toAlternatingMap.map_linearDependent v hv

/-- At the top endpoint, even the literal exterior derivative into
overdegree tensors is zero, not just the model's omitted energy term. -/
theorem laplacian_eq_zero_iff_closed_coclosed
    (g : RiemannianMetric Model M) (ho : PositiveAtlas b M)
    (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q≤n+1) (A : Form Model M q) (hA : A.IsSmooth) :
    manifoldHodgeLaplacian b g q hq A = 0 ↔
      D A = 0 ∧ (match q, hq, A with
        | 0, _, _ => True
        | _j+1, hj, U => manifoldMetricCodifferential b hj g U = 0) := by
  rw [laplacian_eq_zero_iff g ho hg hq A hA]
  cases q with
  | zero => change (D A = 0) ↔ (D A=0 ∧ True); simp
  | succ q =>
    change (manifoldMetricCodifferential b hq g A=0 ∧ (∀ _ : q+2≤n+1, D A=0)) ↔
      (D A=0 ∧ manifoldMetricCodifferential b hq g A=0)
    exact ⟨fun ⟨hδ, hD⟩ => ⟨if h : q+2≤n+1 then hD h else overDegreeForm_eq_zero (by omega) _,hδ⟩,
      fun ⟨hD,hδ⟩ => ⟨hδ,fun _ => hD⟩⟩

/-- Two harmonic forms differing by an exact smooth form must coincide.
This does not assert that any class admits a harmonic representative. -/
theorem harmonic_unique_of_exact_difference (g : RiemannianMetric Model M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)
    {q : ℕ} (hq : q+1≤n+1) (A B : Form Model M (q+1)) (C : Form Model M q)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hC : C.IsSmooth)
    (hAh : manifoldHodgeLaplacian b g (q+1) hq A = 0)
    (hBh : manifoldHodgeLaplacian b g (q+1) hq B = 0)
    (hdiff : A = D C + B) : A = B := by
  have hcA := ((laplacian_eq_zero_iff g ho hg hq A hA).1 hAh).1
  have hcB := ((laplacian_eq_zero_iff g ho hg hq B hB).1 hBh).1
  have hCA : pairing g hq (D C) A = 0 := by
    rw [pairing_d_adjoint g ho hg hq C A hC hA, hcA, pairing_zero_right g ho hg _ C hC]
  have hCB : pairing g hq (D C) B = 0 := by
    rw [pairing_d_adjoint g ho hg hq C B hC hB, hcB, pairing_zero_right g ho hg _ C hC]
  have hDC := realExteriorDerivative_isSmooth _ hC
  have hin := pairing_add_left g ho hg hq (D C) B (D C) hDC hB hDC
  rw [← hdiff, pairing_symm g ho hq A, hCA, pairing_symm g ho hq B, hCB, add_zero] at hin
  have hz := (pairing_self_eq_zero_iff g ho hg hq _ hDC).1 hin.symm
  rw [hdiff, hz, zero_add]

#print axioms pairing_self_eq_zero_iff
#print axioms laplacian_nonneg
#print axioms laplacian_eq_zero_iff
#print axioms overDegreeForm_eq_zero
#print axioms laplacian_eq_zero_iff_closed_coclosed
#print axioms harmonic_unique_of_exact_difference

end CannasHarness.Smooth.Ch17HarmonicCharacterization
