import CannasHarness.Chapter11ActualBishopNearRoundRadialGauge
import CannasHarness.Chapter11ActualBishopDiskCorotatingJet
import CannasHarness.Chapter11ActualBishopCollapsingUniformBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional reduction on a single given complex-valued physical
disk readout. The boundary, reference snapshot, old barrier, and
late trace all come from the same G, on the original open domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section
open Set Function
open scoped NNReal ComplexConjugate
open CannasHarness.Ch11ActualNearRoundBishop
  CannasHarness.Ch11ActualBishopDiskCorotation
  CannasHarness.Ch11ActualCollapsingBishop
namespace CannasHarness.Ch11ActualBishopPhysicalJoin

def actualPhysicalDiskBoundary (G : ActualDiskTimeSpace → ℂ) (r : ℝ)
    (u : ActualBoundaryUnit) : ℂ := G (r,(u:ℂ))

/-- The same actual small physical slices all have the quarter conditions.
The real first time jet and the original open spatial slice remain visible. -/
theorem actual_single_physical_family_uniform_boundary_control
    {G : ActualDiskTimeSpace → ℂ} {U : Set ActualDiskTimeSpace} {V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hDisk : Metric.closedBall (0:ℂ) 1 ⊆ V)
    (hSmooth : ContDiffOn ℝ 2 G U)
    (hInitialIn : ∀ z ∈ V, ((0:ℝ),z) ∈ U)
    (hCollapse : ∀ z ∈ V, G (0,z) = 0)
    (hInitial : ∀ z ∈ V, HasDerivAt (fun t : ℝ => G (t,z)) z 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      (∀ t ∈ Set.Icc (0:ℝ) r, ∀ z ∈ Metric.closedBall (0:ℂ) 1, (t,z) ∈ U) ∧
      (∀ u : ActualBoundaryUnit,
        ‖actualBishopCorotating r (actualPhysicalDiskBoundary G r) u - 1‖ ≤ (1:ℝ)/4) ∧
      LipschitzWith (1/4:ℝ≥0) (actualBishopCorotating r (actualPhysicalDiskBoundary G r)) := by
  obtain ⟨δ,hδ,hSmall⟩ := actual_collapsing_disk_uniform_relative_C1_budget
    hU hV (isCompact_closedBall (0:ℂ) 1) hDisk hSmooth hInitialIn hCollapse hInitial
    (by norm_num : 0 < (1:ℝ)/4)
  refine ⟨δ,hδ,fun r hr hrd => ?_⟩
  let g : ℂ → ℂ := fun z => G (r,z)
  have hDiff (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) 1) : DifferentiableAt ℝ g z :=
    (hSmall r hr hrd z hz).2.1
  have hBudget (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) 1) :
      ‖g z - r • z‖ + ‖fderiv ℝ g z - r • ContinuousLinearMap.id ℝ ℂ‖ ≤ r/4 := by
    have hEq : (1:ℝ)/4 * r = r/4 := by ring
    exact hEq ▸ (hSmall r hr hrd z hz).2.2
  obtain ⟨h0,hBoundary,hD⟩ := actual_bishop_physical_disk_C1_supplies_corotating_extension
    hr g hDiff hBudget
  let C : ℂ → ℂ := actualBishopDiskCorotatingExtension r g
  have hExact (u : ActualBoundaryUnit) :
      C (u:ℂ) = actualBishopCorotating r (actualPhysicalDiskBoundary G r) u :=
    hBoundary u.val (actual_boundary_unit_norm u)
  refine ⟨fun t ht z hz => (hSmall r hr hrd z hz).1 t ht,?_⟩
  exact actual_bishop_quarter_control_from_real_extension (actualPhysicalDiskBoundary G r)
    C h0 hExact (fun z hz => (hD z hz).1) (fun z hz => (hD z hz).2)

/-- Actual connected late boundary of the same physical family G.
Disjointness from the earlier half-scale boundary and one actual
reference point in the later trace are retained. No exterior sign is
assumed. This proves coordinate separation, not ambient regularity. -/
theorem actual_single_physical_family_connected_late_boundary_separation
    {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    {G : ActualDiskTimeSpace → ℂ} {U : Set ActualDiskTimeSpace} {V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hDisk : Metric.closedBall (0:ℂ) 1 ⊆ V)
    (hSmooth : ContDiffOn ℝ 2 G U)
    (hInitialIn : ∀ z ∈ V, ((0:ℝ),z) ∈ U)
    (hCollapse : ∀ z ∈ V, G (0,z) = 0)
    (hInitial : ∀ z ∈ V, HasDerivAt (fun t : ℝ => G (t,z)) z 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ sigma : ℝ, 0 < sigma → sigma < δ →
      ∀ (τ : I → ℝ) (p : I → ActualBoundaryUnit),
        Continuous τ → Continuous p →
        (∀ i, (τ i,(p i:ℂ)) ∈ U) →
        (∃ i0, τ i0 = sigma) →
        (∀ i, G (τ i,(p i:ℂ)) ∉ Set.range (actualPhysicalDiskBoundary G (sigma/2))) →
        ∀ i, (3:ℝ)*sigma/8 < ‖G (τ i,(p i:ℂ))‖ := by
  obtain ⟨δ,hδ,hFor⟩ := actual_single_physical_family_uniform_boundary_control
    hU hV hDisk hSmooth hInitialIn hCollapse hInitial
  refine ⟨δ,hδ,fun sigma hs hsd τ p hτ hp hUlate hRef hDisj => ?_⟩
  have hEarlyPos : 0 < sigma/2 := by linarith
  have hEarlyScale : sigma/2 < δ := by linarith
  obtain ⟨_,heClose,heLip⟩ := hFor (sigma/2) hEarlyPos hEarlyScale
  obtain ⟨_,hsClose,_⟩ := hFor sigma hs hsd
  let late : I → ℂ := fun i => G (τ i,(p i:ℂ))
  have hCtrl : Continuous (fun i : I => (τ i,(p i:ℂ))) :=
    hτ.prodMk (continuous_subtype_val.comp hp)
  have hLate : Continuous late :=
    continuousOn_univ.1 (hSmooth.continuousOn.comp hCtrl.continuousOn (fun i _ => hUlate i))
  have hSame : ∃ i u, late i = actualPhysicalDiskBoundary G sigma u := by
    obtain ⟨i0,hi0⟩ := hRef
    refine ⟨i0,p i0,?_⟩
    change G (τ i0,(p i0:ℂ)) = G (sigma,(p i0:ℂ))
    rw [hi0]
  have hScale : 5*(sigma/2) < 3*sigma := by linarith
  have hSep := actual_bishop_two_scales_separate_connected_same_trace hEarlyPos hs hScale
    (actualPhysicalDiskBoundary G (sigma/2)) (actualPhysicalDiskBoundary G sigma)
    heClose hsClose heLip late hLate hDisj hSame
  have hEq : (3:ℝ)*(sigma/2)/4 = (3:ℝ)*sigma/8 := by ring
  intro i
  exact hEq ▸ hSep i

#print axioms actual_single_physical_family_uniform_boundary_control
#print axioms actual_single_physical_family_connected_late_boundary_separation
end CannasHarness.Ch11ActualBishopPhysicalJoin
