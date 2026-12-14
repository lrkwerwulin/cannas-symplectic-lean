import CannasHarness.Chapter19ActualConstraintOrthogonalProjection

/-! Independent literal subset, finite particles, fixed endpoints and
printed kinetic-minus-potential action for the rigid-constraint example. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Manifold Interval InnerProductSpace

namespace CannasHarness.Ch19ActualConstraint.Raw
open Ch19ActualFamily

abbrev XYZ := EuclideanSpace ℝ (Fin 3)
abbrev Physical (n : ℕ) := Fin n → XYZ

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (S : Set (Physical n)) [ChartedSpace H S] [IsManifold 𝓘(ℝ,H) ∞ S]

theorem raw01_actual_constrained_stationarity_implies_tangent_balance
    (q : ℝ → S) (m : Fin n → ℝ) (V : Physical n → ℝ) (a b : ℝ) (hab : a < b)
    (hV : ContDiff ℝ ∞ V)
    (hS : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ, Physical n) ∞ (Subtype.val : S → Physical n))
    (hq : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,H) ∞ q (Icc a b))
    (hs : ∀ (r : ℝ) (G : ℝ × ℝ → Physical n), 0 < r →
      ContDiffOn ℝ ∞ G (Icc (-r) r ×ˢ Icc a b) →
      MapsTo G (Icc (-r) r ×ˢ Icc a b) S →
      (∀ t ∈ Icc a b, G (0,t) = (q t).val) →
      (∀ e ∈ Icc (-r) r, G (e,a) = G (0,a) ∧ G (e,b) = G (0,b)) →
      HasDerivAt (fun e => ∫ t in a..b, (∑ i, m i/2 *
        ‖derivWithin (fun s => G (e,s)) (Icc a b) t i‖^2) - V (G (e,t))) 0 0) :
    ∀ t ∈ Icc a b, ∀ u : H,
      let W := mfderiv 𝓘(ℝ,H) 𝓘(ℝ, Physical n) (Subtype.val : S → Physical n) (q t) u
      (∑ i, m i * ⟪derivWithin (derivWithin (fun s => (q s).val i) (Icc a b)) (Icc a b) t,
        W i⟫_ℝ) + fderiv ℝ V (q t).val W = 0 := by
  intro t ht u W
  have hz := actual_constrained_stationary_tangent_residual_zero q m V a b hab hV hS hq hs t ht
  have he := congrArg (fun L : H →L[ℝ] ℝ => L u) hz
  change massMomentum m
      (derivWithin (derivWithin (fun s => (q s).val) (Icc a b)) (Icc a b) t) W +
    fderiv ℝ V (q t).val W = 0 at he
  rw [massMomentum_apply] at he
  have hq' := constraint_curve_ambient_smooth hS hq
  simpa only [particle_component_second_deriv hab hq' _ ht] using he

theorem raw02_actual_constrained_minimum_gives_euclidean_projection_zero
    (q : ℝ → S) (m : Fin n → ℝ) (V : Physical n → ℝ) (a b : ℝ) (hab : a < b)
    (hV : ContDiff ℝ ∞ V)
    (hS : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ, Physical n) ∞ (Subtype.val : S → Physical n))
    (hq : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,H) ∞ q (Icc a b))
    (hmin : ∀ η : ℝ → Physical n, ContDiffOn ℝ ∞ η (Icc a b) →
      MapsTo η (Icc a b) S →
      η a = (q a).val → η b = (q b).val →
      (∫ t in a..b, (∑ i, m i/2 *
        ‖derivWithin (fun s => (q s).val) (Icc a b) t i‖^2) - V (q t).val) ≤
      (∫ t in a..b, (∑ i, m i/2 * ‖derivWithin η (Icc a b) t i‖^2) - V (η t))) :
    ∀ t ∈ Icc a b,
      (((flattenParticles n).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ,H) 𝓘(ℝ, Physical n) (Subtype.val : S → Physical n) (q t))).range).starProjection
        (residualRepresentative (particleNewtonResidual m V (fun s => (q s).val) a b t)) = 0 :=
  actual_constrained_minimizer_orthogonal_projection_zero q m V a b hab hV hS hq hmin

#print axioms raw01_actual_constrained_stationarity_implies_tangent_balance
#print axioms raw02_actual_constrained_minimum_gives_euclidean_projection_zero

end CannasHarness.Ch19ActualConstraint.Raw
