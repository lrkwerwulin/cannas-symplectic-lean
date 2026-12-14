import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The genuine coordinate Gram operator and indexed second-kind
Christoffel coefficient. The construction uses the actual Fréchet
derivative and the inverse of the metric itself. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000
noncomputable section

open Set Function ContinuousLinearMap Module
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch19MixedChristoffel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Covector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] ℝ

abbrev Gram (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] Covector E

/-- Strictly positive, symmetric smooth metric on the actual coordinate open. -/
structure ChartMetric (U : Set E) (g : E → Gram E) : Prop where
  open_domain : IsOpen U
  smooth : ContDiffOn ℝ 1 g U
  symmetric : ∀ x ∈ U, ∀ u v, g x u v = g x v u
  positive : ∀ x ∈ U, ∀ v ≠ 0, 0 < g x v v

def koszulCovector (g : E → Gram E) (x u v : E) : Covector E :=
  let d := fderiv ℝ g x
  (1/2 : ℝ) • (d u v + d v u - (d.flip u).flip v)

theorem koszulCovector_apply (g : E → Gram E) (x u v w : E) :
    koszulCovector g x u v w =
      (1/2 : ℝ) * (fderiv ℝ g x u v w + fderiv ℝ g x v u w - fderiv ℝ g x w u v) := by
  simp [koszulCovector]

def christoffel (g : E → Gram E) (x u v : E) : E :=
  (g x).inverse (koszulCovector g x u v)

theorem gram_injective {g : Gram E} (hp : ∀ v ≠ 0, 0 < g v v) :
    Injective g := by
  intro u v huv
  by_contra huv'
  have hh := hp (u-v) (sub_ne_zero.mpr huv')
  have h0 : g (u-v) = 0 := by rw [map_sub, huv, sub_self]
  rw [h0, zero_apply] at hh
  exact (lt_irrefl _) hh

theorem gram_isInvertible [FiniteDimensional ℝ E] {g : Gram E}
    (hp : ∀ v ≠ 0, 0 < g v v) : g.IsInvertible := by
  let S : Module.Dual ℝ E ≃ₗ[ℝ] Covector E := LinearMap.toContinuousLinearMap
  have hd : finrank ℝ E = finrank ℝ (Covector E) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans S.finrank_eq
  have hin : Function.Injective g.toLinearMap := gram_injective hp
  have hsu : Function.Surjective g.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hin
  refine ⟨(LinearEquiv.ofBijective g.toLinearMap ⟨hin,hsu⟩).toContinuousLinearEquiv, ?_⟩
  ext u v
  rfl

theorem christoffel_metric_pair [FiniteDimensional ℝ E] {U : Set E} {g : E → Gram E}
    (hg : ChartMetric U g) {x : E} (hx : x ∈ U) (u v w : E) :
    g x (christoffel g x u v) w =
      (1/2 : ℝ) * (fderiv ℝ g x u v w + fderiv ℝ g x v u w - fderiv ℝ g x w u v) := by
  have h := (gram_isInvertible (hg.positive x hx)).inverse_apply_eq.mp
    (rfl : (g x).inverse (koszulCovector g x u v) = christoffel g x u v)
  change koszulCovector g x u v = g x (christoffel g x u v) at h
  rw [← h, koszulCovector_apply]

#print axioms gram_isInvertible
#print axioms christoffel_metric_pair

end CannasHarness.Smooth.Ch19MixedChristoffel
