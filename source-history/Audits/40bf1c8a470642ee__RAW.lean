import CannasHarness.Chapter04ActualNativeCotangentProductAlpha
import CannasHarness.Chapter04ActualNativeCotangentProductFactorCanonical

/-! Independent exact signatures for the original native identification
and the author's ordinary sum on the actual factor tangents. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold Topology

namespace Audit.Ch04ActualCotangentProductForms
open CannasHarness.Smooth.Ch04ActualCotangentProduct
open scoped CannasHarness.Smooth.Ch04ActualCotangentProduct
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]

local notation "TX" => NativeCot (E := E) (M := X)
local notation "TY" => NativeCot (E := F) (M := Y)
local notation "TS" => NativeCot (E := E×F) (M := X×Y)
local notation "IX" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,CDual E)
local notation "IY" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,CDual F)
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,E×F) 𝓘(ℝ,CDual (E×F))
local notation "IQ" => ModelWithCorners.prod IX IY
local notation "PX" => 𝓘(ℝ,CPhase E)
local notation "PY" => 𝓘(ℝ,CPhase F)
local notation "PS" => 𝓘(ℝ,CPhase (E×F))

theorem raw_native_alpha_sum (z : TS) (u : TangentSpace IS z) :
    let G : TS ≃ₘ⟮IS,IQ⟯ (TX × TY) := nativeCotangentProductDiffeomorph
    nativeCotangentClockTautological z u =
      nativeCotangentClockTautological (G z).1
        (mfderiv IS IX (fun v : TS => (G v).1) z u) +
      nativeCotangentClockTautological (G z).2
        (mfderiv IS IY (fun v : TS => (G v).2) z u) :=
  nativeCotangentProduct_tautological_split z u

theorem raw_actual_factor_canonical_sum (a : X) (b : Y) (z : TS)
    (hx : z.proj.1 ∈ (chartAt E a).source) (hy : z.proj.2 ∈ (chartAt F b).source)
    (u v : TangentSpace IS z) :
    let G : TS ≃ₘ⟮IS,IQ⟯ (TX × TY) := nativeCotangentProductDiffeomorph
    let dz := G z
    let du := mfderiv IS IQ G z u
    let dv := mfderiv IS IQ G z v
    let K := cotExtChart (E := E×F) (a,b)
    let KX := cotExtChart (E := E) a
    let KY := cotExtChart (E := F) b
    bookCanonical (mfderiv IS PS K z u) (mfderiv IS PS K z v) =
      bookCanonical (mfderiv IX PX KX dz.1 du.1) (mfderiv IX PX KX dz.1 dv.1) +
      bookCanonical (mfderiv IY PY KY dz.2 du.2) (mfderiv IY PY KY dz.2 dv.2) :=
  nativeCotangentProduct_canonical_sum_of_actual_factor_pulls a b z ⟨hx,hy⟩ u v

omit [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] in
theorem raw_printed_negative_exterior_sign (z u v : CPhase (E×F)) :
    bookCanonical u v =
      fderiv ℝ (bookTautological (E := E×F)) z v u -
        fderiv ℝ (bookTautological (E := E×F)) z u v :=
  nativeProductCanonical_model_eq_negative_exterior z u v

#print axioms raw_native_alpha_sum
#print axioms raw_actual_factor_canonical_sum
#print axioms raw_printed_negative_exterior_sign
end Audit.Ch04ActualCotangentProductForms
