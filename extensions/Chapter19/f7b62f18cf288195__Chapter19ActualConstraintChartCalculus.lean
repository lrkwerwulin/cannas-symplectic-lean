import CannasHarness.Chapter19ActualParticleStationarity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The original configuration constraint is an actual subset of the
finite particle space, with the inherited topology and a smooth submanifold
atlas. Chart image and intrinsic tangent inclusion are not stand-ins. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Ch19ActualConstraint
open Ch19ActualFamily

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {S : Set (Config n)} [ChartedSpace H S] [IsManifold 𝓘(ℝ, H) ∞ S]
local notation "IChart" => 𝓘(ℝ, H)
local notation "T" => 𝓘(ℝ, ℝ)
local notation "C" => 𝓘(ℝ, Config n)

def chartInclusion (p : S) (z : H) : Config n := ((chartAt H p).symm z).val

def tangentInclusion (x : S) : H →L[ℝ] Config n :=
  mfderiv IChart C (Subtype.val : S → Config n) x

omit [IsManifold 𝓘(ℝ, H) ∞ S] in
theorem constraint_curve_ambient_smooth {q : ℝ → S} {K : Set ℝ}
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n)) (hq : ContMDiffOn T IChart ∞ q K) :
    ContDiffOn ℝ ∞ (fun t => (q t).val) K :=
  (hS.comp_contMDiffOn hq).contDiffOn

theorem constraint_chart_inclusion_smooth (p : S)
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n)) :
    ContDiffOn ℝ ∞ (chartInclusion p) (chartAt H p).target :=
  (hS.comp_contMDiffOn (contMDiffOn_chart_symm (I := IChart) (x := p))).contDiffOn

theorem constraint_coordinate_path_smooth (p : S) {q : ℝ → S} {K : Set ℝ}
    (hq : ContMDiffOn T IChart ∞ q K) (hU : MapsTo q K (chartAt H p).source) :
    ContDiffOn ℝ ∞ (fun t => chartAt H p (q t)) K :=
  ((contMDiffOn_chart (I := IChart) (x := p)).comp hq hU).contDiffOn

theorem chart_inclusion_actual_tangent_range (p x : S)
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n))
    (hx : x ∈ (chartAt H p).source) :
    Set.range (fderiv ℝ (chartInclusion p) (chartAt H p x)) =
      Set.range (tangentInclusion x : H → Config n) := by
  let e := chartAt H p
  have he := mdifferentiable_chart (I := IChart) p
  have hx' : e x ∈ e.target := e.map_source hx
  have hsymm := he.mdifferentiableAt_symm hx'
  have hval : MDifferentiableAt IChart C (Subtype.val : S → Config n) x :=
    (hS.mdifferentiable (by simp)).mdifferentiableAt
  let D : H →L[ℝ] H := mfderiv IChart IChart e.symm (e x)
  have hpoint (u : H) :
      fderiv ℝ (chartInclusion p) (e x) u = tangentInclusion x (D u) := by
    have hp := mfderiv_comp_apply_of_eq (e x) hval hsymm (e.left_inv hx) u
    rw [mfderiv_eq_fderiv] at hp
    exact hp
  have hsurj : Function.Surjective D := he.symm.mfderiv_surjective hx'
  change Set.range (fderiv ℝ (chartInclusion p) (e x)) = _
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨D u, (hpoint u).symm⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨w, hw⟩ := hsurj u
    exact ⟨w, (hpoint w).trans (congrArg (tangentInclusion x) hw)⟩

omit [NormedSpace ℝ H] [IsManifold 𝓘(ℝ, H) ∞ S] in
theorem exists_constraint_chart_time_window (p : S) {q : ℝ → S} {K : Set ℝ} {t₀ : ℝ}
    (hq : ContinuousWithinAt q K t₀) (hp : q t₀ ∈ (chartAt H p).source) :
    ∃ d : ℝ, 0 < d ∧ MapsTo q (K ∩ Metric.closedBall t₀ d) (chartAt H p).source := by
  have hs : q ⁻¹' (chartAt H p).source ∈ 𝓝[K] t₀ :=
    hq ((chartAt H p).open_source.mem_nhds hp)
  obtain ⟨d₀, hd₀, hd⟩ := Metric.mem_nhdsWithin_iff.mp hs
  refine ⟨d₀/2, by positivity, ?_⟩
  intro t ht
  apply hd
  exact ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp ht.2).trans_lt (by linarith)), ht.1⟩

#print axioms constraint_curve_ambient_smooth
#print axioms constraint_chart_inclusion_smooth
#print axioms constraint_coordinate_path_smooth
#print axioms chart_inclusion_actual_tangent_range
#print axioms exists_constraint_chart_time_window

end CannasHarness.Ch19ActualConstraint
