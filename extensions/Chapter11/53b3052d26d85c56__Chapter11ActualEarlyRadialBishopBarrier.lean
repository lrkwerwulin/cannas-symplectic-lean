import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! An actual positive radial graph separates the center from a
connected late trace. The uniform radius is constructed, not assumed.
A single exterior anchor and disjointness from the actual graph are
both used: winding alone is not substituted for these inputs. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Function
open scoped Topology
namespace CannasHarness.Ch11ActualRadialBishopBarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev ActualBishopRadialUnit (E : Type*) [NormedAddCommGroup E] :=
  ↥(Metric.sphere (0:E) 1)

abbrev ActualBishopPuncturedFilling (E : Type*) [NormedAddCommGroup E] :=
  {x : E // x ≠ 0}

def actualBishopRadialDirection (x : ActualBishopPuncturedFilling E) :
    ActualBishopRadialUnit E := by
  have hn : 0 < ‖(x:E)‖ := norm_pos_iff.mpr x.property
  refine ⟨(‖(x:E)‖⁻¹ : ℝ) • (x:E),?_⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ (ne_of_gt hn)]

theorem actual_bishop_radial_direction_scaled_returns_point (x : ActualBishopPuncturedFilling E) :
    ‖(x:E)‖ • ((actualBishopRadialDirection x : ActualBishopRadialUnit E) : E) = (x:E) := by
  change ‖(x:E)‖ • ((‖(x:E)‖⁻¹ : ℝ) • (x:E)) = (x:E)
  rw [smul_smul,mul_inv_cancel₀ (ne_of_gt (norm_pos_iff.mpr x.property)),one_smul]

theorem actual_bishop_radial_direction_continuous :
    Continuous (actualBishopRadialDirection : ActualBishopPuncturedFilling E → ActualBishopRadialUnit E) := by
  have hN : Continuous (fun x : ActualBishopPuncturedFilling E => ‖(x:E)‖) :=
    continuous_subtype_val.norm
  have hI : Continuous (fun x : ActualBishopPuncturedFilling E => (‖(x:E)‖⁻¹ : ℝ)) :=
    hN.inv₀ (fun x => ne_of_gt (norm_pos_iff.mpr x.property))
  exact (hI.smul continuous_subtype_val).subtype_mk _

def actualBishopEarlyRadialGraph (r : ActualBishopRadialUnit E → ℝ) : Set E :=
  Set.range (fun u => r u • (u:E))

def actualBishopEarlyRadialGap (r : ActualBishopRadialUnit E → ℝ)
    (x : ActualBishopPuncturedFilling E) : ℝ :=
  ‖(x:E)‖ - r (actualBishopRadialDirection x)

theorem actual_bishop_early_radial_gap_continuous
    (r : ActualBishopRadialUnit E → ℝ) (hr : Continuous r) :
    Continuous (actualBishopEarlyRadialGap r) :=
  continuous_subtype_val.norm.sub (hr.comp actual_bishop_radial_direction_continuous)

theorem actual_bishop_zero_gap_lands_on_earlier_radial_boundary
    (r : ActualBishopRadialUnit E → ℝ) (x : ActualBishopPuncturedFilling E)
    (h : actualBishopEarlyRadialGap r x = 0) :
    (x:E) ∈ actualBishopEarlyRadialGraph r := by
  have he : ‖(x:E)‖ = r (actualBishopRadialDirection x) := sub_eq_zero.mp h
  refine ⟨actualBishopRadialDirection x,?_⟩
  change r (actualBishopRadialDirection x) • ((actualBishopRadialDirection x : ActualBishopRadialUnit E) : E) = (x:E)
  rw [← he]
  exact actual_bishop_radial_direction_scaled_returns_point x

variable {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]

theorem actual_bishop_disjoint_connected_late_trace_stays_exterior
    (r : ActualBishopRadialUnit E → ℝ) (hr : Continuous r)
    (g : I → ActualBishopPuncturedFilling E) (hg : Continuous g)
    (havoid : ∀ i, (g i : E) ∉ actualBishopEarlyRadialGraph r)
    (hanchor : ∃ i, 0 < actualBishopEarlyRadialGap r (g i)) :
    ∀ i, 0 < actualBishopEarlyRadialGap r (g i) := by
  let d : I → ℝ := actualBishopEarlyRadialGap r ∘ g
  have hd : Continuous d := (actual_bishop_early_radial_gap_continuous r hr).comp hg
  obtain ⟨j,hj⟩ := hanchor
  intro i
  change 0 < d i
  by_contra! hi
  have h0 : (0:ℝ) ∈ Icc (d i) (d j) := ⟨hi,hj.le⟩
  obtain ⟨k,_,hk⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ i) (Set.mem_univ j)
    hd.continuousOn h0
  exact havoid k (actual_bishop_zero_gap_lands_on_earlier_radial_boundary r (g k) hk)

omit [NormedSpace ℝ E] in
theorem actual_bishop_early_positive_radius_has_true_uniform_floor [ProperSpace E]
    (r : ActualBishopRadialUnit E → ℝ) (hr : Continuous r)
    (hpos : ∀ u, 0 < r u) : ∃ m : ℝ, 0 < m ∧ ∀ u, m ≤ r u := by
  letI : CompactSpace (ActualBishopRadialUnit E) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hk : IsCompact (univ : Set (ActualBishopRadialUnit E)) := isCompact_univ
  obtain ⟨m,hm,hl⟩ := hk.exists_forall_le' (a := (0:ℝ)) hr.continuousOn (fun u _ => hpos u)
  exact ⟨m,hm,fun u => hl u (Set.mem_univ u)⟩

/-- The strict coordinate gap is derived from an actual earlier boundary,
and implies a uniform positive distance in the original filling chart. -/
theorem actual_bishop_earlier_radial_boundary_gives_uniform_exterior [ProperSpace E]
    (r : ActualBishopRadialUnit E → ℝ) (hr : Continuous r) (hpos : ∀ u, 0 < r u)
    (g : I → ActualBishopPuncturedFilling E) (hg : Continuous g)
    (havoid : ∀ i, (g i : E) ∉ actualBishopEarlyRadialGraph r)
    (hanchor : ∃ i, 0 < actualBishopEarlyRadialGap r (g i)) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, m < ‖(g i:E)‖ := by
  obtain ⟨m,hm,hfloor⟩ := actual_bishop_early_positive_radius_has_true_uniform_floor r hr hpos
  refine ⟨m,hm,fun i => (hfloor (actualBishopRadialDirection (g i))).trans_lt ?_⟩
  exact sub_pos.mp (actual_bishop_disjoint_connected_late_trace_stays_exterior r hr g hg havoid hanchor i)

#print axioms actual_bishop_radial_direction_scaled_returns_point
#print axioms actual_bishop_radial_direction_continuous
#print axioms actual_bishop_zero_gap_lands_on_earlier_radial_boundary
#print axioms actual_bishop_disjoint_connected_late_trace_stays_exterior
#print axioms actual_bishop_early_positive_radius_has_true_uniform_floor
#print axioms actual_bishop_earlier_radial_boundary_gives_uniform_exterior
end CannasHarness.Ch11ActualRadialBishopBarrier
