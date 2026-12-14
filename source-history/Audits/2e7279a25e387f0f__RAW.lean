import CannasHarness.Chapter04ActualNativeTwistedLagrangianImage

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace CannasAudit.Ch04ActualTwistedGraphRecipe
open CannasHarness.Smooth.Ch04ActualCotangentProduct
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E F D X Y N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  [TopologicalSpace N] [ChartedSpace D N]

local notation "TX" => NativeCot (E := E) (M := X)
local notation "TY" => NativeCot (E := F) (M := Y)
local notation "IX" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,CDual E)
local notation "IY" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,CDual F)
local notation "I" => ModelWithCorners.prod IX IY
local notation "ID" => 𝓘(ℝ,D)

omit [TopologicalSpace N] in
theorem raw_literal_twisted_image
    (f : N → TX × TY) :
    let S : (TX × TY) ≃ₘ⟮I,I⟯ (TX × TY) := nativeCotangentProductTwist (E := E) (F := F) (X := X) (Y := Y)
    Set.range (nativeTwistedEmbedding f) = S '' Set.range f :=
  nativeTwistedEmbedding_range f

theorem raw_true_twisted_native_derivative (f : N → TX × TY)
    (_hs : ContMDiff ID I ∞ f) (x : N) (u : TangentSpace ID x) :
    let S : (TX × TY) ≃ₘ⟮I,I⟯ (TX × TY) := nativeCotangentProductTwist (E := E) (F := F) (X := X) (Y := Y)
    mfderiv ID I (fun y : N => S (f y)) x u =
      mfderiv I I S (f x) (mfderiv ID I f x u) :=
  nativeTwistedEmbedding_jet (E := E) (F := F) (D := D) (X := X) (Y := Y) (i := f) _hs x u

theorem raw_twisted_native_maximal_lagrangian (f : N → TX × TY)
    (_hs : ContMDiff ID I ∞ f)
    (_hY : nativeMarkedLagrangian (D := D) cotOriginalProductSum f) :
    nativeMarkedLagrangian (D := D) cotOriginalProductDifference
      (fun y : N => (nativeCotangentProductTwist (E := E) (F := F) (X := X) (Y := Y)) (f y)) :=
  nativeTwistedEmbedding_lagrangian (E := E) (F := F) (D := D) (X := X) (Y := Y) (i := f) _hs _hY

#print axioms raw_literal_twisted_image
#print axioms raw_true_twisted_native_derivative
#print axioms raw_twisted_native_maximal_lagrangian
end CannasAudit.Ch04ActualTwistedGraphRecipe
