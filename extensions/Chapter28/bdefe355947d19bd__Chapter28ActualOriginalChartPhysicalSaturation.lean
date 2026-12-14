import CannasHarness.Chapter28OriginalOrbitCenteredConeChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28ActualOriginalChartPhysicalSaturation
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart

variable {G M V : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (μ : M → V) (hInv : ∀ (g : G) (p : M), μ (g • p) = μ p)

local notation "Q" => MulAction.orbitRel.Quotient G M
local notation "π" => (Quotient.mk'' : M → Q)
local notation "f" => originalOrbitMomentReadout μ hInv

/-- Actual ambient pullback of the specific centered orbit chart. -/
def actualOriginalChartAmbientWindow (p : M)
    (w : OriginalOrbitCenteredConeChart f (π p)) : Set M :=
  π ⁻¹' w.source

theorem actualOriginalChartAmbientWindow_image (p : M)
    (w : OriginalOrbitCenteredConeChart f (π p)) :
    μ '' (actualOriginalChartAmbientWindow μ hInv p w) = f '' w.source := by
  ext y
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨π x,hx,he⟩
  · rintro ⟨a,ha,he⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    exact ⟨x,ha,he⟩

/-- For this one true original centered chart, the actual complement
image is compact and misses a whole physical ball. Inside that same
ball every original representative lies in the chosen ambient
window, and the whole original range is this exact translated cone.
The only fibre premise is the singleton at the given value. -/
theorem actualOriginalMomentChart_oneSheet_physicalGerm [CompactSpace M]
    (hμ : Continuous μ) (p : M) (w : OriginalOrbitCenteredConeChart f (π p))
    (hSingle : μ ⁻¹' {μ p} = {p}) :
    let U := actualOriginalChartAmbientWindow μ hInv p w
    ∃ r : ℝ, 0 < r ∧ r ≤ w.radius ∧
      IsCompact (μ '' Uᶜ) ∧ Metric.ball (μ p) r ⊆ (μ '' Uᶜ)ᶜ ∧
      μ ⁻¹' Metric.ball (μ p) r ⊆ U ∧
      range μ ∩ Metric.ball (μ p) r =
        {y : V | y-μ p ∈ w.cone} ∩ Metric.ball (μ p) r := by
  let U := actualOriginalChartAmbientWindow μ hInv p w
  have hU : IsOpen U := w.source_open.preimage continuous_quotient_mk'
  have hp : p ∈ U := w.center_mem
  have hK : IsCompact (μ '' Uᶜ) := hU.isClosed_compl.isCompact.image hμ
  have hpOut : μ p ∈ (μ '' Uᶜ)ᶜ := by
    rintro ⟨q,hq,hEq⟩
    have hqF : q ∈ μ ⁻¹' {μ p} := hEq
    rw [hSingle] at hqF
    exact hq ((mem_singleton_iff.mp hqF).symm ▸ hp)
  obtain ⟨ε,hε,hExclude⟩ :=
    Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hpOut)
  let r := min ε w.radius
  have hr : 0 < r := lt_min hε w.radius_pos
  have hrW : r ≤ w.radius := min_le_right _ _
  have hBall : Metric.ball (μ p) r ⊆ (μ '' Uᶜ)ᶜ :=
    (Metric.ball_subset_ball (min_le_left ε w.radius)).trans hExclude
  have hPre : μ ⁻¹' Metric.ball (μ p) r ⊆ U := by
    intro x hx
    by_contra hout
    exact (hBall hx) ⟨x,hout,rfl⟩
  have hR : range μ ∩ Metric.ball (μ p) r = (μ '' U) ∩ Metric.ball (μ p) r := by
    ext y
    constructor
    · rintro ⟨⟨x,rfl⟩,hx⟩
      exact ⟨⟨x,hPre hx,rfl⟩,hx⟩
    · rintro ⟨⟨x,_,rfl⟩,hx⟩
      exact ⟨mem_range_self x,hx⟩
  refine ⟨r,hr,hrW,hK,hBall,hPre,?_⟩
  have hImg : μ '' U = f '' w.source := actualOriginalChartAmbientWindow_image μ hInv p w
  rw [hR,hImg]
  ext y
  change (y ∈ f '' w.source ∧ y ∈ Metric.ball (μ p) r) ↔
    (y-μ p ∈ w.cone ∧ y ∈ Metric.ball (μ p) r)
  by_cases hy : y ∈ Metric.ball (μ p) r
  · have hRad := Metric.ball_subset_ball hrW hy
    have hDiff : y-μ p ∈ Metric.ball 0 w.radius := by
      simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hRad
    have hEq : f (π p)+(y-μ p) = y := by
      change μ p+(y-μ p) = y
      rw [← add_sub_assoc,add_sub_cancel_left]
    have hLocal := w.mem_image_iff_cone_of_mem_ball (y-μ p) hDiff
    rw [hEq] at hLocal
    exact and_congr hLocal Iff.rfl
  · simp only [hy,and_false]

#print axioms actualOriginalChartAmbientWindow_image
#print axioms actualOriginalMomentChart_oneSheet_physicalGerm
end CannasHarness.Chapter28ActualOriginalChartPhysicalSaturation
