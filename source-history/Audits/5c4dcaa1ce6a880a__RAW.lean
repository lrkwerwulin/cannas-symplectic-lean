import CannasHarness.Chapter19ActualConstrainedStationarityConverse

/-! The physical ambient family is independently typed: only genuine
subset membership, fixed endpoints and ambient smoothness, with the
original Euclidean inclusions, masses, velocity and potential. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Manifold Interval InnerProductSpace

namespace CannasHarness.Ch19ActualConstraint.RawConverse
open Ch19ActualFamily

abbrev XYZ := EuclideanSpace ℝ (Fin 3)
abbrev Physical (n : ℕ) := Fin n → XYZ

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (S : Set (Physical n)) [ChartedSpace H S] [IsManifold 𝓘(ℝ,H) ∞ S]

theorem raw01_actual_family_parameter_velocity_is_tangent
    (q : ℝ → S) (G : ℝ × ℝ → Physical n) (r a b t : ℝ) (hr : 0 < r) (ht : t ∈ Icc a b)
    (hS : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ, Physical n) ∞ (Subtype.val : S → Physical n))
    (hImm : Function.Injective (show H →L[ℝ] Physical n from
      mfderiv 𝓘(ℝ,H) 𝓘(ℝ, Physical n) (Subtype.val : S → Physical n) (q t)))
    (hG : ContDiffOn ℝ ∞ G (Icc (-r) r ×ˢ Icc a b))
    (hmaps : MapsTo G (Icc (-r) r ×ˢ Icc a b) S)
    (hbase : G (0,t) = (q t).val) :
    fderivWithin ℝ G (Icc (-r) r ×ˢ Icc a b) (0,t) (1,0) ∈
      Set.range (show H →L[ℝ] Physical n from
        mfderiv 𝓘(ℝ,H) 𝓘(ℝ, Physical n) (Subtype.val : S → Physical n) (q t)) :=
  actual_constraint_parameter_field_mem_native_tangent (H := H) q hr ht hS hImm hG hmaps hbase

theorem raw02_actual_tangent_balance_makes_all_constrained_families_stationary
    (q : ℝ → S) (m : Fin n → ℝ) (V : Physical n → ℝ) (a b : ℝ) (hab : a < b)
    (hV : ContDiff ℝ ∞ V)
    (hS : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ, Physical n) ∞ (Subtype.val : S → Physical n))
    (hq : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,H) ∞ q (Icc a b))
    (hImm : ∀ t ∈ Icc a b,
      Function.Injective (mfderiv 𝓘(ℝ,H) 𝓘(ℝ, Physical n) (Subtype.val : S → Physical n) (q t)))
    (hR : ∀ t ∈ Icc a b, ∀ u : H,
      let W := mfderiv 𝓘(ℝ,H) 𝓘(ℝ, Physical n) (Subtype.val : S → Physical n) (q t) u
      (∑ i, m i * ⟪derivWithin (derivWithin (fun s => (q s).val i) (Icc a b)) (Icc a b) t,
        W i⟫_ℝ) + fderiv ℝ V (q t).val W = 0) :
    ∀ (r : ℝ) (G : ℝ × ℝ → Physical n), 0 < r →
      ContDiffOn ℝ ∞ G (Icc (-r) r ×ˢ Icc a b) →
      MapsTo G (Icc (-r) r ×ˢ Icc a b) S →
      (∀ t ∈ Icc a b, G (0,t) = (q t).val) →
      (∀ e ∈ Icc (-r) r, G (e,a) = G (0,a) ∧ G (e,b) = G (0,b)) →
      HasDerivAt (fun e => ∫ t in a..b, (∑ i, m i/2 *
        ‖derivWithin (fun s => G (e,s)) (Icc a b) t i‖^2) - V (G (e,t))) 0 0 := by
  change ActualConstrainedStationary S m V (fun t => (q t).val) a b
  apply actual_tangent_balance_implies_constrained_stationarity q m V a b hab hV hS hImm
  intro t ht
  ext u
  let W : Physical n := mfderiv 𝓘(ℝ,H) 𝓘(ℝ, Physical n) (Subtype.val : S → Physical n) (q t) u
  change massMomentum m
      (derivWithin (derivWithin (fun s => (q s).val) (Icc a b)) (Icc a b) t) W +
    fderiv ℝ V (q t).val W = 0
  rw [massMomentum_apply]
  have hq' := constraint_curve_ambient_smooth hS hq
  simpa only [particle_component_second_deriv hab hq' _ ht] using hR t ht u

#print axioms raw01_actual_family_parameter_velocity_is_tangent
#print axioms raw02_actual_tangent_balance_makes_all_constrained_families_stationary

end CannasHarness.Ch19ActualConstraint.RawConverse
