import CannasHarness.Chapter17ActualHopfClockGridStokesObstruction

/-! Re-type the native exterior, physical Riemann sum, and full original
smooth/closed/skew/nondegenerate assumptions independently. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

noncomputable section
open Set Filter
open scoped ContDiff Manifold BigOperators Topology
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local notation "Iₚ" => hopfRealProductModel

namespace Audit.HopfGridStokes

theorem raw_hopf_actual_alternatized_slot_derivative
    (B : HopfClockPlane → HopfClockAltThree) (hB : ContDiff ℝ 1 B) (z : HopfClockPlane) :
    ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ B z) hopfCubeClockBasis =
      ∑ q : Fin 4, (-1:ℝ)^q.val *
        fderiv ℝ (fun w : HopfClockPlane => B w (Fin.removeNth q hopfCubeClockBasis))
          z (hopfCubeClockBasis q) :=
  hopfClockGridTopDensity_actual_partials B hB z

theorem raw_hopf_actual_physical_Riemann_sum_vanishes
    (B : HopfClockPlane → HopfClockAltThree) (hB : ContDiff ℝ 1 B)
    (hSp : ∀ (t a b c : ℝ) (x u v w : X3) (i : Fin 3), (x i)^2=1 → u i=0 → v i=0 → w i=0 →
      B (t,x) ![(a,u),(b,v),(c,w)] = 0)
    (hPh : ∀ x : X3, B (1,x) = B (0,x)) :
    Tendsto (fun n : ℕ => 8 * ((∑ x : Fin 4 → Fin n,
      let q : Fin 4 → ℝ := fun j => (↑((x j).val):ℝ)/(n:ℝ)
      let z : HopfClockPlane := (q 0,fun i : Fin 3 => 2*q i.succ-1)
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ B z) hopfCubeClockBasis)/(n:ℝ)^4))
      atTop (𝓝 0) :=
  hopfClockGridPhysicalRiemannSum_tendsto_zero B hB ⟨hSp,hPh⟩

theorem raw_original_hopf_native_smooth_closed_nondegenerate_impossible
    (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hSkew : ∀ (p : HopfRealProduct) (u v : TangentSpace Iₚ p), Ω p u v = -Ω p v u)
    (hNondeg : ∀ (p : HopfRealProduct) (u : TangentSpace Iₚ p),
      (∀ v : TangentSpace Iₚ p, Ω p u v = 0) → u = 0)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    False :=
  hopfActualRealProduct_no_native_closed_nondegenerate_twoTensor Ω hN hS hSkew hcN hcS hNondeg

#print axioms raw_hopf_actual_alternatized_slot_derivative
#print axioms raw_hopf_actual_physical_Riemann_sum_vanishes
#print axioms raw_original_hopf_native_smooth_closed_nondegenerate_impossible

end Audit.HopfGridStokes
