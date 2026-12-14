import CannasHarness.Chapter30ActualFlatTorusAllLevelReduction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30BookCircle CannasHarness.Smooth.Ch30NativeChern
attribute [local instance] actualFlatNativeCirclePairChartedSpace actual_flat_circle_pair_isManifold
attribute [local instance] actualFlatPrincipalThreeChartedSpace actual_flat_principal_three_isManifold
attribute [local instance] actualFlatFreeProductChartedSpace actual_flat_free_product_isManifold
namespace IndependentGate

local notation "EC" => StockCircleModel
local notation "E₂" => (EC×EC)
local notation "T₂" => (Circle×Circle)
local notation "P" => ActualFlatPrincipalThreeTorus
local notation "EP" => ActualFlatPrincipalThreeModel
local notation "M" => ActualFlatFreeProduct
local notation "EM" => ActualFlatFreeProductModel

theorem literal_flat_actual_ambient_is_proper_free_hamiltonian :
    Module.finrank ℝ EM=4 ∧ IsProperMap actualFlatTorusPositiveClock ∧
      Surjective actualFlatTorusPositiveClock ∧
      actualFlatTorusProductPhases.IsFree ∧
      actualFlatTorusProductPhases.IsHamiltonianWithGenerator
        actualFlatTorusProductSymplectic actualBookCircleGenerator :=
  ⟨actual_flat_torus_original_and_reduced_dimensions.1,actual_flat_torus_positive_clock_proper,
    actual_flat_torus_positive_clock_surj,actual_flat_torus_product_isFree,
    actual_flat_torus_original_period_one_hamiltonian⟩

theorem literal_flat_actual_principal_quotient_is_unvarying_at_each_original_level (t : ℝ) :
    range (actualFlatTorusLiteralLevelInclude t)={p : M|actualFlatTorusPositiveClock p=t} ∧
      IsOpenQuotientMap actualFlatTorusPrincipalProjection ∧
      (∀ p q : P,actualFlatTorusPrincipalProjection p=actualFlatTorusPrincipalProjection q ↔
        ∃ g : Circle,actualFlatTorusPrincipalPhases.action g p=q) ∧
      Form.exteriorDerivative actualFlatTorusPrincipalConnection=
        Form.pullback actualFlatTorusPrincipalProjection (0:Form E₂ T₂ 2) ∧
      Form.pullback (E:=EP) (actualFlatTorusLiteralLevelInclude t) actualFlatTorusProductSymplectic.form=
        Form.pullback actualFlatTorusPrincipalProjection actualFlatCirclePairSymplectic.form :=
  ⟨actual_flat_torus_literal_level_include_image t,actual_flat_torus_principal_projection_isOpenQuotientMap,
    actual_flat_torus_principal_fiber_iff,actual_flat_torus_connection_zero_curvature,
    actual_flat_torus_literal_all_levels_same_reduced_form t⟩

theorem literal_flat_actual_reduced_volume_one_exact_degree_is_impossible
    (volume : SymplecticForm E₂ T₂→ℝ) (p : Polynomial ℝ) (hp : p.natDegree=1)
    (W : ℝ→SymplecticForm E₂ T₂)
    (hw : ∀ t : ℝ,Form.pullback actualFlatTorusPrincipalProjection (W t).form=
      Form.pullback (E:=EP) (actualFlatTorusLiteralLevelInclude t) actualFlatTorusProductSymplectic.form)
    (hv : ∀ t : ℝ,|t|<1 → p.eval t=volume (W t)) : False :=
  actual_flat_torus_original_no_exact_degree_one volume (by norm_num : (0:ℝ)<1) W hw ⟨p,hp,hv⟩

#print axioms literal_flat_actual_ambient_is_proper_free_hamiltonian
#print axioms literal_flat_actual_principal_quotient_is_unvarying_at_each_original_level
#print axioms literal_flat_actual_reduced_volume_one_exact_degree_is_impossible
end IndependentGate
