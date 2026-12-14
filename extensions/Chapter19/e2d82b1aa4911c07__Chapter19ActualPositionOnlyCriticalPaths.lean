import CannasHarness.Chapter19ActualLegendreVelocityBlocks
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Cannas §19.4 Case 1. The Lagrangian is genuinely independent of the
velocity, so the full displayed Euler–Lagrange equation becomes the
zero position differential. This is not Newtonian mechanics with a
nonzero kinetic energy. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function
open scoped ContDiff
namespace CannasHarness.Smooth.Ch19PositionOnly

open Ch19ActualLegendre (Covector momentum position)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def positionLagrangian (F : E → ℝ) (z : E × E) : ℝ := F z.1

def criticalSet (U : Set E) (F : E → ℝ) : Set E :=
  {x ∈ U | fderiv ℝ F x = 0}

@[simp] theorem positionLagrangian_momentum (F : E → ℝ) (x v : E) :
    momentum (positionLagrangian F) (x,v) = 0 := by
  change fderiv ℝ (fun _ : E => F x) v = 0
  exact (hasFDerivAt_const (F x) v).fderiv

@[simp] theorem positionLagrangian_position (F : E → ℝ) (x v : E) :
    position (positionLagrangian F) (x,v) = fderiv ℝ F x := rfl

def ActualEulerLagrangeOn (F : E → ℝ) (γ : ℝ → E) (a b : ℝ) : Prop :=
  let v := fun t => derivWithin γ (Icc a b) t
  ∀ t ∈ Ioo a b, HasDerivWithinAt (fun s => momentum (positionLagrangian F) (γ s, v s))
    (position (positionLagrangian F) (γ t, v t)) (Icc a b) t

theorem actual_eulerLagrange_iff_interior_critical (F : E → ℝ)
    (γ : ℝ → E) {a b : ℝ} (hab : a < b) :
    ActualEulerLagrangeOn F γ a b ↔ ∀ t ∈ Ioo a b, fderiv ℝ F (γ t) = 0 := by
  constructor
  · intro h t ht
    have ht' := Ioo_subset_Icc_self ht
    have he := h t ht
    simp only [positionLagrangian_momentum, positionLagrangian_position] at he
    have hz := hasDerivWithinAt_const t (Icc a b) (0 : Covector E)
    have hu := uniqueDiffOn_Icc hab t ht'
    exact (he.derivWithin hu).symm.trans (hz.derivWithin hu)
  · intro h t ht
    simp only [positionLagrangian_momentum, positionLagrangian_position, h t ht]
    exact hasDerivWithinAt_const t (Icc a b) (0 : Covector E)

/-- Smoothness of the input potential and continuity of the actual path
also give the critical set condition at the physical endpoints. -/
theorem actual_eulerLagrange_iff_critical_set {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContDiffOn ℝ 1 F U) {γ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn γ (Icc a b)) (hmap : MapsTo γ (Icc a b) U) :
    ActualEulerLagrangeOn F γ a b ↔ MapsTo γ (Icc a b) (criticalSet U F) := by
  rw [actual_eulerLagrange_iff_interior_critical _ _ hab]
  constructor
  · intro he
    have hh : EqOn (fun t => fderiv ℝ F (γ t)) (fun _ => (0 : Covector E)) (Ioo a b) := he
    have hcomp : ContinuousOn (fun t => fderiv ℝ F (γ t)) (Icc a b) :=
      (hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp hc hmap
    have hf := hh.of_subset_closure hcomp continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
    exact fun t ht => ⟨hmap ht,hf ht⟩
  · exact fun h t ht => (h (Ioo_subset_Icc_self ht)).2

/-- Every such trajectory is constant when the actual critical set is
discrete; the value is its actual initial point. -/
theorem actual_critical_trajectory_eq_constant {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContDiffOn ℝ 1 F U) (hD : IsDiscrete (criticalSet U F))
    {γ : ℝ → E} {a b : ℝ} (hab : a < b) (hc : ContinuousOn γ (Icc a b))
    (hmap : MapsTo γ (Icc a b) U) (he : ActualEulerLagrangeOn F γ a b) :
    EqOn γ (fun _ => γ a) (Icc a b) := by
  have hcrit := (actual_eulerLagrange_iff_critical_set hU hF hab hc hmap).mp he
  intro t ht
  exact isPreconnected_Icc.constant_of_mapsTo hD hc hcrit ht (left_mem_Icc.mpr hab.le)

/-- Exact explicit solutions with given endpoints in the discrete case. -/
theorem actual_positionOnly_endpoints_iff {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContDiffOn ℝ 1 F U) (hD : IsDiscrete (criticalSet U F))
    {a b : ℝ} (hab : a < b) (p q : E) :
    (∃ γ : ℝ → E, γ a = p ∧ γ b = q ∧ ContDiffOn ℝ ∞ γ (Icc a b) ∧
      MapsTo γ (Icc a b) U ∧ ActualEulerLagrangeOn F γ a b) ↔
      p = q ∧ p ∈ criticalSet U F := by
  constructor
  · rintro ⟨γ,h₀,h₁,hs,hm,he⟩
    have hcrit := (actual_eulerLagrange_iff_critical_set hU hF hab hs.continuousOn hm).mp he
    have H := actual_critical_trajectory_eq_constant hU hF hD hab hs.continuousOn hm he
    exact ⟨h₀.symm.trans ((H (right_mem_Icc.mpr hab.le)).symm.trans h₁),
      h₀ ▸ hcrit (left_mem_Icc.mpr hab.le)⟩
  · rintro ⟨rfl,hp⟩
    exact ⟨fun _ => p,rfl,rfl,contDiffOn_const,fun _ _ => hp.1,
      (actual_eulerLagrange_iff_interior_critical F _ hab).mpr (fun _ _ => hp.2)⟩

#print axioms actual_eulerLagrange_iff_interior_critical
#print axioms actual_eulerLagrange_iff_critical_set
#print axioms actual_critical_trajectory_eq_constant
#print axioms actual_positionOnly_endpoints_iff

end CannasHarness.Smooth.Ch19PositionOnly
