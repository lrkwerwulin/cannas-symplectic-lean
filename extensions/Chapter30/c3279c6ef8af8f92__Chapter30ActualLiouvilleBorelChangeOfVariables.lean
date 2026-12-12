import CannasHarness.Chapter30ActualSymplectomorphismTopVolume
import Mathlib.MeasureTheory.Function.Jacobian

/-! Exact change of variables for Borel chart pieces. This is a
supporting step toward whole-measure preservation, using the signed
intrinsic form (and then taking its required magnitude). Historical
chart overlap alone is not the final conclusion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Filter Module Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualTopWedge

variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M]
  [TopologicalSpace N] [ChartedSpace (RealCoordinates (2*n)) N]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ N] [MeasurableSpace N]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)

theorem actual_liouville_image_change_variables_via_signed_form
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (p : M) (e : ES→M) (U : Set ES) (hU : MeasurableSet U)
    (he : ∀ y∈U, ContMDiffAt IE IE ∞ e y) (hI : InjOn e U)
    (hSub : U⊆e ⁻¹' (chartAt ES p).source) :
    η.measure (e '' U)=∫⁻ y in U, ENNReal.ofReal |actualSignedLiouvilleInCoordinates w e y| ∂volume := by
  let c := chartAt ES p
  let t : ES→ES := c ∘ e
  have hc : ContMDiffOn IE IE ∞ c c.source := contMDiffOn_chart
  have hT (y : ES) (hy : y∈U) : HasFDerivWithinAt t (fderiv ℝ t y) U y := by
    have h := (hc.contMDiffAt (c.open_source.mem_nhds (hSub hy))).comp y (he y hy)
    exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hTI : InjOn t U := fun _ hx _ hy h => hI hx hy (c.injOn (hSub hx) (hSub hy) h)
  have hTT : t '' U ⊆ c.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact c.map_source (hSub hy)
  have hEq : c.symm '' (t '' U)=e '' U := by
    ext q
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,(c.left_inv (hSub hy)).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨t y,⟨y,hy,rfl⟩,c.left_inv (hSub hy)⟩
  have hm : MeasurableSet (t '' U) := measurable_image_of_fderivWithin hU hT hTI
  rw [←hEq,η.local_density p (t '' U) hm hTT,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hT hTI]
  apply setLIntegral_congr_fun hU
  intro y hy
  change ENNReal.ofReal |LinearMap.det (fderiv ℝ t y).toLinearMap| *
      ENNReal.ofReal (liouvilleDensity w p (t y)) =
    ENNReal.ofReal |actualSignedLiouvilleInCoordinates w e y|
  have h : |actualSignedLiouvilleInCoordinates w e y| =
      |LinearMap.det (fderiv ℝ t y).toLinearMap| * liouvilleDensity w p (t y) := by
    rw [actual_signed_liouville_coordinate_jacobian w p e y (he y hy) (hSub hy),abs_mul]
    exact congrArg (fun z : ℝ => |LinearMap.det (fderiv ℝ t y).toLinearMap| * z)
      (actual_signed_liouville_chart_abs w p (t y) (c.map_source (hSub hy)))
  rw [h,ENNReal.ofReal_mul (abs_nonneg _)]

/-- Actual Liouville masses of corresponding native Borel chart
pieces, using a genuine original symplectomorphism. -/
theorem actual_symplectomorphism_liouville_image_of_chart_piece
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v)
    (φ : M ≃ₘ⟮IE,IE⟯ N) (hφ : IsSymplectomorphism w v φ)
    (p : M) (q : N) (U : Set ES) (hU : MeasurableSet U)
    (hUT : U⊆(chartAt ES p).target)
    (hIm : U⊆(φ ∘ (chartAt ES p).symm) ⁻¹' (chartAt ES q).source) :
    ν.measure ((φ ∘ (chartAt ES p).symm) '' U) = η.measure ((chartAt ES p).symm '' U) := by
  let c := chartAt ES p
  let e : ES→N := φ ∘ c.symm
  have hs (y : ES) (hy : y∈U) : ContMDiffAt IE IE ∞ c.symm y :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (hUT hy))
  have he (y : ES) (hy : y∈U) : ContMDiffAt IE IE ∞ e y :=
    φ.contMDiffAt.comp y (hs y hy)
  have hI : InjOn e U := fun _ hx _ hy h => c.symm.injOn (hUT hx) (hUT hy) (φ.injective h)
  rw [actual_liouville_image_change_variables_via_signed_form v ν q e U hU he hI hIm,
    η.local_density p U hU hUT]
  apply setLIntegral_congr_fun hU
  intro y hy
  change ENNReal.ofReal |actualSignedLiouvilleInCoordinates v (φ ∘ c.symm) y| =
    ENNReal.ofReal (liouvilleDensity w p y)
  rw [actual_symplectomorphism_preserves_signed_parametrized_volume w v φ hφ c.symm y (hs y hy)]
  exact congrArg ENNReal.ofReal (actual_signed_liouville_chart_abs w p y (hUT hy))

#print axioms actual_liouville_image_change_variables_via_signed_form
#print axioms actual_symplectomorphism_liouville_image_of_chart_piece
end CannasHarness.Smooth.Ch30ActualTopWedge
