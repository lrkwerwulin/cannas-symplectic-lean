import CannasHarness.Chapter30ActualSmoothSymplecticVolumeForm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
noncomputable section
open Function Set Filter Module Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch30ActualTopWedge
namespace RawCh30ActualSymplecticOrientation

/-- Actual transposition of the two Euclidean basis vectors; this
uses the signed factor (−1), not the previous absolute Jacobian. -/
theorem raw_actual_order_reversing_linear_pullback_negative
    (a : (RealCoordinates (2*1)) [⋀^Fin 2]→ₗ[ℝ]ℝ) :
    let b := actualLiouvilleOrderedBasis 1
    let σ := Equiv.swap (0:Fin (2*1)) (1:Fin (2*1))
    let L := (b.equiv b σ).toLinearMap
    LinearMap.det L=(-1:ℝ) ∧
      actualNormalizedTopExterior (actualPairedChartOrder 1) (a.compLinearMap L) b =
        -actualNormalizedTopExterior (actualPairedChartOrder 1) a b := by
  let b := actualLiouvilleOrderedBasis 1
  let σ := Equiv.swap (0:Fin (2*1)) (1:Fin (2*1))
  let L := (b.equiv b σ).toLinearMap
  change LinearMap.det L=(-1:ℝ) ∧
      actualNormalizedTopExterior (actualPairedChartOrder 1) (a.compLinearMap L) b =
        -actualNormalizedTopExterior (actualPairedChartOrder 1) a b
  have hB : L ∘ (b : Fin (2*1)→RealCoordinates (2*1))=b∘σ := by
    funext i
    change (b.equiv b σ) (b i)=b (σ i)
    simp
  have h : LinearMap.det L=(-1:ℝ) := by
    calc
      LinearMap.det L = b.det (L ∘ b) :=
        ((b.det_comp L b).trans ((congrArg (fun z : ℝ => LinearMap.det L * z) b.det_self).trans
          (mul_one (LinearMap.det L)))).symm
      _ = (-1:ℝ) := by
        rw [hB,b.det.map_swap b (by decide : (0:Fin (2*1))≠1),b.det_self]
  refine ⟨h,(actual_normalized_top_exterior_signed_linear_determinant
    (V:=RealCoordinates (2*1)) (actualPairedChartOrder 1) a L b).trans ?_⟩
  rw [h,neg_one_mul]

section Native
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "Iota" => (Fin (2*n))

theorem raw_actual_original_symplectic_volume_is_smooth_nonzero_signed_chart
    (w : SymplecticForm ES M) :
    ∃ Ω : Form ES M (2*n), Ω.IsSmooth ∧ (∀ x : M, Ω x≠0) ∧
      (∀ p : M, ∀ y∈(chartAt ES p).target,
        Ω.inChart p y (actualLiouvilleOrderedBasis n)=actualSignedLiouvilleInChart w p y) := by
  refine ⟨actualOriginalSmoothSymplecticVolume w,actual_original_symplectic_volume_smooth w,
    actual_original_symplectic_volume_ne_zero w,?_⟩
  intro p y hy
  rw [actual_original_symplectic_volume_chart_exact w p y hy]
  have hD : actualLiouvilleDetCAM n (actualLiouvilleOrderedBasis n)=1 :=
    (actualLiouvilleOrderedBasis n).det_self
  change actualSignedLiouvilleInChart w p y *
    actualLiouvilleDetCAM n (actualLiouvilleOrderedBasis n)=actualSignedLiouvilleInChart w p y
  rw [hD,mul_one]

theorem raw_actual_tangent_orientation_coherent_under_actual_differential
    (w : SymplecticForm ES M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p∈U ∧ ∃ hU : U⊆(chartAt ES p).source,
      ∃ o : Orientation ℝ ES Iota, ∀ x (hx : x∈U),
        (∀ v : TangentSpace IE x,
          actualLiouvilleChartTangentEquiv p x (hU hx) v=mfderiv IE IE (chartAt ES p) x v) ∧
        Orientation.map Iota (actualLiouvilleChartTangentEquiv p x (hU hx))
          (actualIntrinsicSymplecticOrientation w x)=o := by
  obtain ⟨U,hO,hp,hU,o,ho⟩ := actual_intrinsic_symplectic_orientation_chart_locally_constant w p
  exact ⟨U,hO,hp,hU,o,fun x hx =>
    ⟨actual_liouville_chart_tangent_equiv_forward p x (hU hx),ho x hx⟩⟩

/-- Both positivity hypotheses use genuine orientation rays and
the fixed Euclidean basis (no supplied signed determinant law). -/
theorem raw_actual_positive_ray_overlap_det
    (w : SymplecticForm ES M) (p q x : M)
    (hp : x∈(chartAt ES p).source) (hq : x∈(chartAt ES q).source)
    (hP : Orientation.map Iota (actualLiouvilleChartTangentEquiv p x hp)
      (actualIntrinsicSymplecticOrientation w x)=(actualLiouvilleOrderedBasis n).orientation)
    (hQ : Orientation.map Iota (actualLiouvilleChartTangentEquiv q x hq)
      (actualIntrinsicSymplecticOrientation w x)=(actualLiouvilleOrderedBasis n).orientation) :
    0<LinearMap.det (fderiv ℝ ((chartAt ES q) ∘ (chartAt ES p).symm) ((chartAt ES p) x)).toLinearMap :=
  actual_intrinsic_orientation_aligned_overlap_positive_jacobian w p q x hp hq hP hQ
end Native

#print axioms raw_actual_order_reversing_linear_pullback_negative
#print axioms raw_actual_original_symplectic_volume_is_smooth_nonzero_signed_chart
#print axioms raw_actual_tangent_orientation_coherent_under_actual_differential
#print axioms raw_actual_positive_ray_overlap_det
end RawCh30ActualSymplecticOrientation
