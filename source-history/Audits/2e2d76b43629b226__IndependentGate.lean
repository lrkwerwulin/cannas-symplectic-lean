import CannasHarness.Chapter30ActualSymplectomorphismLiouvilleMeasure

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Set Function Module Topology Manifold MeasureTheory
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch30ActualTopWedge
namespace RawCh30SymplectomorphismLiouville

section Native
variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  [TopologicalSpace N] [ChartedSpace (RealCoordinates (2*n)) N]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ N]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)

theorem raw_original_two_form_preservation_implies_actual_smooth_top_and_orientation
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (φ : M ≃ₘ⟮IE,IE⟯ N)
    (h : Form.pullback φ v.form=w.form) :
    Form.pullback φ (actualOriginalSmoothSymplecticVolume v)=actualOriginalSmoothSymplecticVolume w ∧
    ∀ x : M, Orientation.map (Fin (2*n))
      (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
          (actualIntrinsicSymplecticOrientation w x)=actualIntrinsicSymplecticOrientation v (φ x) :=
  ⟨actual_original_symplectomorphism_preserves_normalized_top_volume w v φ h,
    fun x => actual_original_symplectomorphism_preserves_intrinsic_tangent_orientation w v φ h x⟩

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]

theorem raw_exact_original_liouville_all_Borel_preimage_masses
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v)
    (φ : M ≃ₘ⟮IE,IE⟯ N) (h : Form.pullback φ v.form=w.form)
    (A : Set N) (hA : MeasurableSet A) :
    η.measure ((φ : M→N) ⁻¹' A)=ν.measure A := by
  rw [←Measure.map_apply φ.continuous.measurable hA]
  exact congrArg (fun μ : Measure N => μ A) (actual_original_symplectomorphism_liouville_map_eq w v η ν φ h)

theorem raw_original_liouville_forward_and_inverse_preserve_measure_no_source_countability
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v)
    (φ : M ≃ₘ⟮IE,IE⟯ N) (h : Form.pullback φ v.form=w.form) :
    MeasurePreserving (φ : M→N) η.measure ν.measure ∧
      MeasurePreserving (φ.symm : N→M) ν.measure η.measure :=
  actual_original_symplectomorphism_liouville_measurePreserving_pair w v η ν φ h
end Native

section Identity
variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)

/-- Identity calibration with two independently given actual
Liouville witnesses: equality is a derived result. -/
theorem raw_actual_identity_equalizes_original_liouville_witnesses
    (w : SymplecticForm ES M) (η ν : LiouvilleMeasure w) : η.measure=ν.measure := by
  let r : M ≃ₘ⟮IE,IE⟯ M := Diffeomorph.refl IE M ∞
  have hr : IsSymplectomorphism w w r := by
    change Form.pullback (id : M→M) w.form=w.form
    funext x
    ext z
    change w.form x ((mfderiv IE IE (id : M→M) x) ∘ z)=w.form x z
    rw [mfderiv_id]
    rfl
  have h := actual_original_symplectomorphism_liouville_map_eq w w η ν r hr
  change Measure.map (id : M→M) η.measure=ν.measure at h
  rwa [Measure.map_id] at h
end Identity

#print axioms raw_original_two_form_preservation_implies_actual_smooth_top_and_orientation
#print axioms raw_exact_original_liouville_all_Borel_preimage_masses
#print axioms raw_original_liouville_forward_and_inverse_preserve_measure_no_source_countability
#print axioms raw_actual_identity_equalizes_original_liouville_witnesses
end RawCh30SymplectomorphismLiouville
