import CannasHarness.Chapter17ActualHopfCubeOrientedBeta

/-! Independent declaration audit of actual pullback nondegeneracy and
the genuine sign-normalized alternating exterior on the entire box. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

namespace Audit.HopfCubePfaffian

theorem raw_hopf_frame_pfaffian_is_nonzero (C : HopfClockBilinear)
    (hSkew : ∀ u v, C u v = - C v u)
    (hNondeg : ∀ u, (∀ v, C u v = 0) → u=0) :
    let e := hopfCubeClockBasis
    C (e 0) (e 1) * C (e 2) (e 3) - C (e 0) (e 2) * C (e 1) (e 3) +
      C (e 0) (e 3) * C (e 1) (e 2) ≠ 0 :=
  hopfClockSkew_nondegenerate_ordered_pfaffian_ne_zero C hSkew hNondeg

theorem raw_hopf_cube_true_derivative_slots_left_kernel_zero
    (Ω : HopfProductNativeBilinearField)
    (hNondeg : ∀ (p : HopfRealProduct) (u : TangentSpace Iₚ p),
      (∀ v : TangentSpace Iₚ p, Ω p u v = 0) → u=0)
    (z u : HopfClockPlane) (hz : ∀ i, -1 < z.2 i ∧ z.2 i < 1)
    (hker : ∀ v : HopfClockPlane,
      Ω (hopfCompactifiedCubeMap z) (mfderiv I₀ Iₚ hopfCompactifiedCubeMap z u)
        (mfderiv I₀ Iₚ hopfCompactifiedCubeMap z v) = 0) :
    u=0 :=
  hopfActualCubePulledTwo_nondegenerate_inside Ω hNondeg z hz u hker

theorem raw_hopf_stokes_inputs_exact_exterior_sign
    (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hk : ∀ (p : HopfRealProduct) (u v : TangentSpace Iₚ p), Ω p u v = -Ω p v u)
    (hn : ∀ (p : HopfRealProduct) (u : TangentSpace Iₚ p),
      (∀ v : TangentSpace Iₚ p, Ω p u v=0) → u=0)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ (A : HopfNativeCotangentField) (ε : ℝ),
      (ε=1 ∨ ε = -1) ∧
      let B : HopfClockPlane → HopfClockAltThree := fun z => ε • hopfActualCubeBeta A Ω z
      let d : HopfClockPlane → ℝ := fun z =>
        ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ B z) hopfCubeClockBasis
      ContDiff ℝ ∞ B ∧
      (∀ z, (∀ i, -1 < z.2 i ∧ z.2 i < 1) → 0 < d z) ∧
      (∀ z, (∀ i, -1 ≤ z.2 i ∧ z.2 i ≤ 1) → 0 ≤ d z) ∧
      (∀ (t a b c : ℝ) (x u v w : X3) (i : Fin 3), (x i)^2=1 → u i=0 → v i=0 → w i=0 →
        B (t,x) ![(a,u),(b,v),(c,w)] = 0) ∧
      ∀ x : X3, B (1,x) = B (0,x) := by
  obtain ⟨A,ε,hε,_,hB,_,hpos,hnn,hsp,hph⟩ :=
    hopfActualCube_has_oriented_native_beta Ω hN hS hk hn hcN hcS
  exact ⟨A,ε,hε,hB,hpos,hnn,hsp,hph⟩

#print axioms raw_hopf_frame_pfaffian_is_nonzero
#print axioms raw_hopf_cube_true_derivative_slots_left_kernel_zero
#print axioms raw_hopf_stokes_inputs_exact_exterior_sign

end Audit.HopfCubePfaffian
