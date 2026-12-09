import CannasHarness.CodexAIGCVariation

/-! Cannas da Silva §19.4, PDF p.125 b003–b005: actual coordinate
Legendre normal form and local initial values, as propositions. -/

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace CannasHarness.Variation

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The velocity differential of the existing chart Lagrangian. -/
def legendreVelocityCovector (F : A × A → ℝ) (x v : A) : A →L[ℝ] ℝ :=
  fderiv ℝ (fun w : A ↦ F (x, w)) v

/-- The velocity Hessian as a map from velocities to covectors. -/
def legendreVelocityHessian (F : A × A → ℝ) (x v : A) : A →L[ℝ] (A →L[ℝ] ℝ) :=
  fderiv ℝ (legendreVelocityCovector F x) v

/-- The mixed term is the position derivative of the velocity covector. -/
def legendreMixedHessian (F : A × A → ℝ) (x v : A) : A →L[ℝ] (A →L[ℝ] ℝ) :=
  fderiv ℝ (fun y ↦ legendreVelocityCovector F y v) x

/-- For finite-dimensional coordinate spaces this is exactly invertibility of
the velocity Hessian matrix, not its positive-definiteness. -/
def LegendreVelocityNonsingular (U : Set A) (F : A × A → ℝ) : Prop :=
  ∀ x ∈ U, ∀ v : A, Function.Bijective (legendreVelocityHessian F x v)

/-- Position gradient minus the mixed Hessian applied to velocity, then
apply the literal inverse velocity Hessian. -/
def legendreAcceleration (F : A × A → ℝ) (x v : A)
    (h : Function.Bijective (legendreVelocityHessian F x v)) : A :=
  (LinearEquiv.ofBijective (legendreVelocityHessian F x v).toLinearMap h).symm
    (fderiv ℝ (fun y ↦ F (y, v)) x - legendreMixedHessian F x v v)

/-- The displayed second-order equation on the interior of the path interval. -/
def IsLegendreNormalFormOn (U : Set A) (F : A × A → ℝ)
    (γ : ℝ → A) (a b : ℝ) (h : LegendreVelocityNonsingular U F)
    (hγ : MapsTo γ (Icc a b) U) : Prop :=
  let v := fun t ↦ derivWithin γ (Icc a b) t
  ∀ t, ∀ ht : t ∈ Ioo a b,
    derivWithin v (Icc a b) t =
      legendreAcceleration F (γ t) (v t) (h _ (hγ (Ioo_subset_Icc_self ht)) _)

/-- PDF p.125 b004, for the existing EulerLagrangeOn of the chart action. -/
def eulerLagrangeLegendreNormalFormStatement (U : Set A) (F : A × A → ℝ)
    (γ : ℝ → A) (a b : ℝ) : Prop :=
  a < b → IsOpen U → ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)) →
  ContDiffOn ℝ ∞ γ (Icc a b) →
  ∀ (hγ : MapsTo γ (Icc a b) U) (h : LegendreVelocityNonsingular U F),
    EulerLagrangeOn F γ a b ↔ IsLegendreNormalFormOn U F γ a b h hγ

/-- A solution in a neighborhood of the initial time. The radius witnesses
are not part of the uniqueness claim. -/
def IsLegendreIVPSolution (U : Set A) (F : A × A → ℝ) (h : LegendreVelocityNonsingular U F)
    (t₀ : ℝ) (x₀ v₀ : A) (γ : ℝ → A) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    let a := t₀ - r
    let b := t₀ + r
    ∃ hγ : MapsTo γ (Icc a b) U,
      ContDiffOn ℝ ∞ γ (Icc a b) ∧
      γ t₀ = x₀ ∧ derivWithin γ (Icc a b) t₀ = v₀ ∧
      IsLegendreNormalFormOn U F γ a b h hγ

/-- PDF p.125 b005, local existence and uniqueness as a germ; no completeness
or equality of global extensions is asserted. -/
def legendreLocalIVPStatement [FiniteDimensional ℝ A] (U : Set A) (F : A × A → ℝ) : Prop :=
  IsOpen U → ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)) →
  ∀ (h : LegendreVelocityNonsingular U F) (t₀ : ℝ) (x₀ : A), x₀ ∈ U →
  ∀ v₀ : A, ∃ γ : ℝ → A,
    IsLegendreIVPSolution U F h t₀ x₀ v₀ γ ∧
    ∀ η : ℝ → A, IsLegendreIVPSolution U F h t₀ x₀ v₀ η → η =ᶠ[𝓝 t₀] γ

#print axioms LegendreVelocityNonsingular
#print axioms legendreAcceleration
#print axioms eulerLagrangeLegendreNormalFormStatement
#print axioms legendreLocalIVPStatement

end CannasHarness.Variation
