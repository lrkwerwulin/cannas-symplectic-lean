import CannasHarness.Chapter17ActualHopfClockGridCentralBlock
import Mathlib.Algebra.Order.Archimedean.Basic

/-! The elementary finite-grid Stokes obstruction on the actual Hopf
box uses weak nonnegativity on the boundary and a strictly positive
compact central block; there is no singular-cohomology comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section
open Set Filter
open scoped ContDiff Manifold BigOperators Topology

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold

theorem hopfClockGrid_exists_small_quarter_mesh {δ : ℝ} (hδ : 0<δ) :
    ∃ m : ℕ, 0<m ∧ 2*(((4*m:ℕ):ℝ))⁻¹ < δ := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
  let m := k+1
  have hm : 0<m := Nat.succ_pos k
  refine ⟨m,hm,?_⟩
  have hM : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have hN : (0:ℝ)<((4*m:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) hm)
  have hle : 2*(((4*m:ℕ):ℝ))⁻¹ ≤ (1:ℝ)/(m:ℝ) := by
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ hN hM).2
    push_cast
    linarith only [hM]
  exact hle.trans_lt (by simpa [m] using hk)

def hopfClockGridPhysicalRiemannSum (B : HopfClockPlane → HopfClockAltThree)
    (n : ℕ) : ℝ :=
  8 * ((∑ x : Fin 4 → Fin n, hopfCubeClockTopDensity B (hopfClockGridBase x))/(n:ℝ)^4)

theorem hopfClockGridPhysicalRiemannSum_tendsto_zero
    (B : HopfClockPlane → HopfClockAltThree) (hB : ContDiff ℝ 1 B)
    (hFace : HopfClockGridActualFaceConditions B) :
    Tendsto (hopfClockGridPhysicalRiemannSum B) atTop (𝓝 0) := by
  let F : ℕ → ℝ := fun n =>
    (∑ x : Fin 4 → Fin n, hopfCubeClockTopDensity B (hopfClockGridBase x))/(n:ℝ)^4
  have hF : Tendsto F atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hu⟩ := hopfClockGrid_true_abs_density_sum_small B hB hFace (ε/8)
      (div_pos hε (by norm_num))
    obtain ⟨m,hm,hs⟩ := hopfClockGrid_exists_small_quarter_mesh hδ
    have hN : 0<4*m := Nat.mul_pos (by decide) hm
    filter_upwards [eventually_ge_atTop (4*m)] with n hn
    have hn0 : 0<n := hN.trans_le hn
    have hNr : (0:ℝ) < (↑(4*m:ℕ):ℝ) := Nat.cast_pos.mpr hN
    have hnr : (0:ℝ)<n := Nat.cast_pos.mpr hn0
    have hNrn : (↑(4*m:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hmesh : 2*(n:ℝ)⁻¹ < δ := (mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ hnr hNr).2 hNrn) (by norm_num)).trans_lt hs
    have h4 := pow_pos hnr 4
    have h := (hu n hn0 hmesh).trans_lt (mul_lt_mul_of_pos_right
      (show 4*(ε/8)<ε by linarith only [hε]) h4)
    rw [Real.dist_eq,sub_zero]
    unfold F
    rwa [abs_div,abs_of_pos h4,div_lt_iff₀ h4]
  change Tendsto (fun n : ℕ => (8:ℝ) * F n) atTop (𝓝 (0:ℝ))
  have h8 : Tendsto (fun _ : ℕ => (8:ℝ)) atTop (𝓝 (8:ℝ)) := tendsto_const_nhds
  simpa only [mul_zero] using h8.mul hF

theorem hopfClockGrid_no_exterior_nonnegative_positive_center
    (B : HopfClockPlane → HopfClockAltThree) (hB : ContDiff ℝ 1 B)
    (hFace : HopfClockGridActualFaceConditions B)
    (hWeak : ∀ z ∈ HopfClockGridBox, 0 ≤ hopfCubeClockTopDensity B z)
    (hStrict : ∀ z ∈ HopfClockGridCentralBox, 0 < hopfCubeClockTopDensity B z) : False := by
  obtain ⟨z,hz,hmin⟩ := hopfClockGridCentralBox_compact.exists_isMinOn
    hopfClockGridCentralBox_nonempty (hopfClockGridTopDensity_continuous B hB).continuousOn
  let a := hopfCubeClockTopDensity B z
  have ha : 0<a := hStrict z hz
  have haMin : ∀ w ∈ HopfClockGridCentralBox, a ≤ hopfCubeClockTopDensity B w := fun _ hw => hmin hw
  let ε := a/2048
  have hε : 0<ε := div_pos ha (by norm_num)
  obtain ⟨δ,hδ,hu⟩ := hopfClockGrid_true_abs_density_sum_small B hB hFace ε hε
  obtain ⟨m,hm,hδm⟩ := hopfClockGrid_exists_small_quarter_mesh hδ
  have hN : 0<4*m := Nat.mul_pos (by decide) hm
  have hl := hopfClockGrid_true_density_sum_lower B hWeak a haMin m hm
  have hh := (le_abs_self _).trans (hu (4*m) hN hδm)
  have hEq : (4*ε)*((↑(4*m:ℕ):ℝ)^4) = (a/2)*(m:ℝ)^4 := by
    dsimp [ε]
    push_cast
    ring
  rw [hEq] at hh
  have ht : (a/2)*(m:ℝ)^4 < a*(m:ℝ)^4 :=
    mul_lt_mul_of_pos_right (by linarith only [ha]) (pow_pos (Nat.cast_pos.mpr hm) _)
  exact (not_lt_of_ge (hl.trans hh)) ht

theorem hopfActualRealProduct_no_native_closed_nondegenerate_twoTensor
    (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hSkew : HopfNativeFiberSkew Ω)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ¬ HopfNativeFiberNondegenerate Ω := by
  intro hn
  obtain ⟨A,ε,_,_,hB,_,hpos,hnn,hsp,hph⟩ :=
    hopfActualCube_has_oriented_native_beta Ω hN hS hSkew hn hcN hcS
  let B := hopfActualCubeOrientedBeta ε A Ω
  exact hopfClockGrid_no_exterior_nonnegative_positive_center B (contDiff_infty.1 hB 1)
    ⟨hsp,hph⟩
    (fun z hz => hnn z ((hopfClockGridBox_is_literal_closed_box z).1 hz).2)
    (fun z hz => hpos z (hopfClockGridCentralBox_spatial_interior z hz))

#print axioms hopfClockGrid_exists_small_quarter_mesh
#print axioms hopfClockGridPhysicalRiemannSum_tendsto_zero
#print axioms hopfClockGrid_no_exterior_nonnegative_positive_center
#print axioms hopfActualRealProduct_no_native_closed_nondegenerate_twoTensor

end CannasHarness.Ch17ActualHopf
