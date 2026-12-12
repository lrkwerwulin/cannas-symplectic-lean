import CannasHarness.Chapter05NativePlaneReflection
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Calculus.Deriv.Mul
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch05NativeConvexFlight
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- ACTUAL directed Euclidean unit chord, not an abstract velocity. -/
def unitDirection (a b:V):V := ‖b-a‖⁻¹ • (b-a)

/-- The actual free flight with physical time and unit Euclidean speed. -/
def unitFlight (a b:V) (τ:ℝ):V := a+τ • unitDirection a b

theorem direction_norm_one (a b:V) (hab:a≠b) : ‖unitDirection a b‖=1 := by
  rw [unitDirection,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))]

/-- Strict convexity of the ACTUAL closed region rules out straight
passage through a boundary vertex. No inward normal is assumed. -/
theorem strict_convex_no_straight (K:Set V) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (a b c:V) (ha:a∈frontier K) (hb:b∈frontier K) (hc:c∈frontier K)
    (hab:a≠b) (hbc:b≠c) : unitDirection a b≠unitDirection b c := by
  intro h
  have hr:SameRay ℝ (b-a) (c-b) :=
    (sameRay_iff_inv_norm_smul_eq_of_ne (sub_ne_zero.mpr hab.symm)
      (sub_ne_zero.mpr hbc.symm)).2 h
  have hseg:b∈segment ℝ a c := mem_segment_iff_wbtw.mpr (wbtw_iff_sameRay_vsub.mpr hr)
  rw [hK.frontier_eq] at ha hb hc
  by_cases hac:a=c
  · subst c
    have hba:b=a := by simpa only [segment_same,mem_singleton_iff] using hseg
    exact hab hba.symm
  · exact hb.2 (hs.openSegment_subset ha.1 hc.1 hac
      (mem_openSegment_of_ne_left_right hab hbc.symm hseg))

/-- Real native derivative at every physical flight time. -/
theorem flight_hasDerivAt (a b:V) (τ:ℝ) : HasDerivAt (unitFlight a b) (unitDirection a b) τ := by
  have h : HasDerivAt (fun s:ℝ => s • unitDirection a b) (unitDirection a b) τ := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id τ).smul_const (unitDirection a b)
  exact h.const_add a

theorem flight_start (a b:V) : unitFlight a b 0=a := by simp [unitFlight]

theorem flight_finish (a b:V) (hab:a≠b) : unitFlight a b ‖b-a‖=b := by
  rw [unitFlight,unitDirection,smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)),one_smul]
  abel

/-- Every genuine interior flight time stays in the interior of the
ACTUAL region, so there is no intervening boundary collision. -/
theorem flight_interior (K:Set V) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (a b:V) (ha:a∈frontier K) (hb:b∈frontier K) (hab:a≠b)
    (τ:ℝ) (hτ:τ∈Ioo 0 ‖b-a‖) : unitFlight a b τ∈interior K := by
  have hpos:0<‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hline:unitFlight a b τ=AffineMap.lineMap a b (τ/‖b-a‖) := by
    simp only [unitFlight,unitDirection,AffineMap.lineMap_apply_module',smul_smul,div_eq_mul_inv]
    exact add_comm _ _
  rw [hK.frontier_eq] at ha hb
  rw [hline]
  exact hs.openSegment_subset ha.1 hb.1 hab
    (lineMap_mem_openSegment ℝ a b ⟨div_pos hτ.1 hpos,(div_lt_one hpos).2 hτ.2⟩)

/-- The actual next positive boundary collision is the displayed chord
endpoint, at its real physical travel time; no next-collision witness
is supplied. -/
theorem flight_boundary_iff_endpoints (K:Set V) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (a b:V) (ha:a∈frontier K) (hb:b∈frontier K) (hab:a≠b)
    (τ:ℝ) (hτ:τ∈Icc 0 ‖b-a‖) :
    unitFlight a b τ∈frontier K ↔ τ=0 ∨ τ=‖b-a‖ := by
  constructor
  · intro hf
    by_cases h0:τ=0
    · exact Or.inl h0
    by_cases h1:τ=‖b-a‖
    · exact Or.inr h1
    have hi:unitFlight a b τ∈interior K :=
      flight_interior K hK hs a b ha hb hab τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h0),lt_of_le_of_ne hτ.2 h1⟩
    exact (hf.2 hi).elim
  · rintro (h0|h1)
    · rw [h0,flight_start]
      exact ha
    · rw [h1,flight_finish a b hab]
      exact hb

#print axioms direction_norm_one
#print axioms strict_convex_no_straight
#print axioms flight_hasDerivAt
#print axioms flight_start
#print axioms flight_finish
#print axioms flight_interior
#print axioms flight_boundary_iff_endpoints
end CannasHarness.Smooth.Ch05NativeConvexFlight
