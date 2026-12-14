import CannasHarness.Chapter30ActualSmoothSymplecticVolumeForm

/-! The signed scalar of a literal top form with respect to the actual
nonvanishing symplectic volume tensor. No coordinate-identification
or reference-orientation axiom is required. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeVolume
open Ch30ActualTopWedge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "volF" => actualOriginalSmoothSymplecticVolume
variable [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]

def actualOrientedTopRatio (w : SymplecticForm ES M) (A : Form ES M (2*n)) (x : M) : ℝ :=
  A x (actualLiouvilleOrderedBasis n) / volF w x (actualLiouvilleOrderedBasis n)

theorem actual_oriented_top_denominator_ne_zero (w : SymplecticForm ES M) (x : M) :
    volF w x (actualLiouvilleOrderedBasis n) ≠ 0 := by
  have h := actual_original_symplectic_volume_ne_zero w x
  exact ((volF w x).toAlternatingMap.map_basis_ne_zero_iff (actualLiouvilleOrderedBasis n)).mpr
    (fun he => h (ContinuousAlternatingMap.toAlternatingMap_injective he))

theorem actual_oriented_top_ratio_times_reference
    (w : SymplecticForm ES M) (A : Form ES M (2*n)) (x : M) :
    A x = actualOrientedTopRatio w A x • volF w x := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change (A x).toAlternatingMap = actualOrientedTopRatio w A x • (volF w x).toAlternatingMap
  rw [(A x).toAlternatingMap.eq_smul_basis_det (actualLiouvilleOrderedBasis n), (volF w x).toAlternatingMap.eq_smul_basis_det (actualLiouvilleOrderedBasis n),
    smul_smul]
  change A x (actualLiouvilleOrderedBasis n) • (actualLiouvilleOrderedBasis n).det = (A x (actualLiouvilleOrderedBasis n) / volF w x (actualLiouvilleOrderedBasis n) * volF w x (actualLiouvilleOrderedBasis n)) • (actualLiouvilleOrderedBasis n).det
  rw [div_mul_cancel₀ _ (actual_oriented_top_denominator_ne_zero w x)]

theorem actual_oriented_top_ratio_chart_mul
    (w : SymplecticForm ES M) (A : Form ES M (2*n)) (p : M) (y : ES)
    (hy : y ∈ (chartAt ES p).target) :
    Form.inChart A p y (actualLiouvilleOrderedBasis n) =
      actualOrientedTopRatio w A ((chartAt ES p).symm y) * actualSignedLiouvilleInChart w p y := by
  let x := (chartAt ES p).symm y
  let D := mfderiv IE IE (chartAt ES p).symm y
  have hV : Form.inChart (volF w) p y (actualLiouvilleOrderedBasis n) = actualSignedLiouvilleInChart w p y := by
    rw [actual_original_symplectic_volume_chart_exact w p y hy]
    change actualSignedLiouvilleInChart w p y * ((actualLiouvilleOrderedBasis n).det (actualLiouvilleOrderedBasis n)) = _
    rw [Basis.det_self, mul_one]
  change A x (D ∘ (actualLiouvilleOrderedBasis n)) = actualOrientedTopRatio w A x * _
  rw [actual_oriented_top_ratio_times_reference w A x]
  change actualOrientedTopRatio w A x * Form.inChart (volF w) p y (actualLiouvilleOrderedBasis n) = _
  rw [hV]

theorem actual_oriented_top_ratio_continuous
    (w : SymplecticForm ES M) (A : Form ES M (2*n)) (hA : A.IsSmooth) :
    Continuous (actualOrientedTopRatio w A) := by
  rw [continuous_iff_continuousAt]
  intro x
  let c := chartAt ES x
  let g := fun y => Form.inChart A x y (actualLiouvilleOrderedBasis n) / actualSignedLiouvilleInChart w x y
  have hx : x ∈ c.source := mem_chart_source _ _
  have hcx : c x ∈ c.target := c.map_source hx
  have hA' : ContinuousOn (fun y => Form.inChart A x y (actualLiouvilleOrderedBasis n)) c.target :=
    (continuous_eval_const ((actualLiouvilleOrderedBasis n) : Fin (2*n) → ES)).comp_continuousOn (hA x).continuousOn
  have hg : ContinuousOn g c.target := hA'.div
    (actual_signed_liouville_chart_continuousOn w x)
    (fun y hy => actual_signed_liouville_chart_ne_zero w x y hy)
  have hg' : ContinuousAt (g ∘ c) x :=
    (hg.continuousAt (c.open_target.mem_nhds hcx)).comp
      (c.continuousOn.continuousAt (c.open_source.mem_nhds hx))
  apply hg'.congr
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  have hky := actual_oriented_top_ratio_chart_mul w A x (c y) (c.map_source hy)
  change Form.inChart A x (c y) (actualLiouvilleOrderedBasis n) = actualOrientedTopRatio w A (c.symm (c y)) *
    actualSignedLiouvilleInChart w x (c y) at hky
  rw [c.left_inv hy] at hky
  change g (c y) = _
  change Form.inChart A x (c y) (actualLiouvilleOrderedBasis n) / actualSignedLiouvilleInChart w x (c y) = _
  rw [hky, mul_div_cancel_right₀ _ (actual_signed_liouville_chart_ne_zero w x _ (c.map_source hy))]

@[simp] theorem actual_oriented_top_ratio_reference
    (w : SymplecticForm ES M) (x : M) :
    actualOrientedTopRatio w (volF w) x = 1 :=
  div_self (actual_oriented_top_denominator_ne_zero w x)

theorem actual_oriented_top_ratio_finsetSum {ι : Type*}
    (w : SymplecticForm ES M) (T : Finset ι)
    (A : ι → Form ES M (2*n)) (x : M) :
    actualOrientedTopRatio w (∑ i ∈ T, A i) x = ∑ i ∈ T, actualOrientedTopRatio w (A i) x := by
  simp only [actualOrientedTopRatio, Finset.sum_apply, ContinuousAlternatingMap.sum_apply, Finset.sum_div]

#print axioms actual_oriented_top_ratio_times_reference
#print axioms actual_oriented_top_ratio_chart_mul
#print axioms actual_oriented_top_ratio_continuous
#print axioms actual_oriented_top_ratio_reference
#print axioms actual_oriented_top_ratio_finsetSum
end CannasHarness.Smooth.Ch30NativeVolume
