import CannasHarness.Chapter19ActualImmersionAmbientVelocity
import CannasHarness.Chapter19ActualConstrainedResidual

/-! Converse under the genuine smooth embedding condition on the visited
points of the original constraint subset. No tangent condition or
intrinsic differentiability is imposed on the allowed variations. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology Interval

namespace CannasHarness.Ch19ActualConstraint
open Ch19ActualFamily

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {S : Set (Config n)} [ChartedSpace H S] [IsManifold 𝓘(ℝ,H) ∞ S]
local notation "IChart" => 𝓘(ℝ,H)
local notation "C" => 𝓘(ℝ, Config n)
local notation "T" => 𝓘(ℝ, ℝ)

/-- Any genuine ambient fixed-time column of the original family which
remains in the original embedded configuration near zero has its true
variation velocity in the true embedded tangent image. This includes the
closed physical time endpoints, because the parameter varies around zero. -/
theorem actual_constraint_parameter_field_mem_native_tangent (q : ℝ → S)
    {G : ℝ × ℝ → Config n} {r a b t : ℝ}
    (hr : 0 < r) (ht : t ∈ window a b)
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n))
    (hImm : Function.Injective (tangentInclusion (H := H) (q t)))
    (hG : ContDiffOn ℝ ∞ G (rectangle r a b))
    (hmaps : MapsTo G (rectangle r a b) S)
    (hbase : G (0,t) = (q t).val) :
    parameterField G r a b (0,t) ∈ Set.range (tangentInclusion (H := H) (q t) : H → Config n) := by
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hs : Icc (-r) r ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hr
  have hline : HasDerivAt (fun e : ℝ => (e,t)) eParam 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (x := (0:ℝ)) t)
  have hnear : ∀ᶠ e : ℝ in 𝓝 0, (e,t) ∈ rectangle r a b := by
    filter_upwards [hs] with e he
    exact ⟨he, ht⟩
  have hd : HasDerivAt (fun e => G (e,t)) (parameterField G r a b (0,t)) 0 :=
    ((hG.differentiableOn (by simp) (0,t) ⟨h0,ht⟩).hasFDerivWithinAt)
      |>.comp_hasDerivAt 0 hline hnear
  exact actual_ambient_velocity_mem_native_tangent (q t) hS hImm hbase
    (hnear.mono (fun _ he => hmaps he)) hd

/-- The converse for the genuine embedded configuration. The Newton
residual need only vanish against the true native tangent image, not
against every ambient direction. All admissible families remain the
ambient jointly smooth paths with fixed endpoints and actual subset
containment; no new test class is introduced. -/
theorem actual_tangent_balance_implies_constrained_stationarity (q : ℝ → S)
    (m : Fin n → ℝ) (V : Config n → ℝ) (a b : ℝ) (hab : a < b)
    (hV : ContDiff ℝ ∞ V)
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n))
    (hImm : ∀ t ∈ window a b, Function.Injective (tangentInclusion (H := H) (q t)))
    (hR : ∀ t ∈ window a b,
      (particleNewtonResidual m V (fun s => (q s).val) a b t).comp
        (tangentInclusion (H := H) (q t)) = 0) :
    ActualConstrainedStationary S m V (fun t => (q t).val) a b := by
  intro r G hr hG hmaps hbase hfix
  let q₀ := fun t => (q t).val
  let γ := fun t => G (0,t)
  have hDer : EqOn (derivWithin γ (window a b)) (derivWithin q₀ (window a b)) (window a b) :=
    fun _ ht => derivWithin_congr hbase (hbase ht)
  have hev (t : ℝ) (ht : t ∈ window a b) :
      particleNewtonResidual m V γ a b t = particleNewtonResidual m V q₀ a b t := by
    have hpos : γ t = q₀ t := hbase ht
    simp only [particleNewtonResidual, hpos, derivWithin_congr hDer (hDer ht)]
  have hF (t : ℝ) (ht : t ∈ window a b) :
      particleNewtonResidual m V γ a b t (parameterField G r a b (0,t)) = 0 := by
    obtain ⟨w, hw⟩ := actual_constraint_parameter_field_mem_native_tangent q
      hr ht hS (hImm t ht) hG hmaps (hbase ht)
    rw [hev t ht, ← hw]
    exact congrArg (fun L : H →L[ℝ] ℝ => L w) (hR t ht)
  have hz : (∫ t in a..b, particleNewtonResidual m V γ a b t (parameterField G r a b (0,t))) = 0 := by
    calc
      _ = ∫ t in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab.le]
        exact hF
      _ = 0 := intervalIntegral.integral_zero
  have hD := actual_particle_nonaffine_variational_identity m V G r a b hr hab hV hG hfix
  have hZ : -(∫ t in a..b, particleNewtonResidual m V γ a b t (parameterField G r a b (0,t))) = 0 := by
    rw [hz, neg_zero]
  exact hD.congr_deriv hZ

/-- The exact equivalence for an embedded constraint. The prior forward
theorem itself needs only the smooth inclusion, not the immersion
hypothesis used here for the converse. -/
theorem actual_embedded_constrained_stationary_iff_tangent_balance (q : ℝ → S)
    (m : Fin n → ℝ) (V : Config n → ℝ) (a b : ℝ) (hab : a < b)
    (hV : ContDiff ℝ ∞ V)
    (hS : ContMDiff IChart C ∞ (Subtype.val : S → Config n))
    (hq : ContMDiffOn T IChart ∞ q (window a b))
    (hImm : ∀ t ∈ window a b, Function.Injective (tangentInclusion (H := H) (q t))) :
    ActualConstrainedStationary S m V (fun t => (q t).val) a b ↔
      ∀ t ∈ window a b, (particleNewtonResidual m V (fun s => (q s).val) a b t).comp
        (tangentInclusion (H := H) (q t)) = 0 :=
  ⟨fun hs t ht => actual_constrained_stationary_tangent_residual_zero
      q m V a b hab hV hS hq hs t ht,
    actual_tangent_balance_implies_constrained_stationarity q m V a b hab hV hS hImm⟩

#print axioms actual_constraint_parameter_field_mem_native_tangent
#print axioms actual_tangent_balance_implies_constrained_stationarity
#print axioms actual_embedded_constrained_stationary_iff_tangent_balance

end CannasHarness.Ch19ActualConstraint
