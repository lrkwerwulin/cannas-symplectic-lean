import CannasHarness.Chapter05OriginalLiftAllLoopWindingZero
import CannasHarness.Chapter05OriginalPerturbedPlaneDynamics

/-! Every loop of the actual continuous fixed-set-preserving perturbation
has the same displacement winding as the original lift. This is a global
transfer, including loops of arbitrary shape or spanning multiple
fundamental cells; it does not assume an excision theorem. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05PerturbationGlobalWindingTransfer
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OriginalLiftAllLoopWindingZero Ch05LiteralStripPlaneExtension
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics Ch05ActualPeriodicFreeDiskChain
  Ch05OriginalPerturbedPlaneDynamics

theorem planeLoopVariation_equal_of_avoiding_family
    (f₀ f₁ : Plane → Plane) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (G : I × Plane → Plane) (hG : Continuous G)
    (h₀ : ∀ x, G (0,x) = f₀ x) (h₁ : ∀ x, G (1,x) = f₁ x)
    (L : C(I,Plane)) (hL : L 0 = L 1)
    (hN : ∀ t s : I, G (t,L s) ≠ L s)
    (hfN₀ : ∀ s, f₀ (L s) ≠ L s) (hfN₁ : ∀ s, f₁ (L s) ≠ L s) :
    angularVariation (planeLoopAngle f₀ hf₀ L hfN₀) =
    angularVariation (planeLoopAngle f₁ hf₁ L hfN₁) := by
  let C : C(I × I, TurnCircle) := planeAngle.comp
    ⟨fun v => ⟨G (v.1,L v.2) - L v.2, sub_ne_zero.mpr (hN v.1 v.2)⟩,
      (((hG.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)))).sub
        (L.continuous.comp continuous_snd)).subtype_mk _⟩
  have hC (t : I) : C (t,0) = C (t,1) := by
    apply congrArg planeAngle; apply Subtype.ext
    change G (t,L 0) - L 0 = G (t,L 1) - L 1
    rw [hL]
  have hE₀ : angularSlice C 0 = planeLoopAngle f₀ hf₀ L hfN₀ := by
    ext s
    apply congrArg planeAngle; apply Subtype.ext
    change G (0,L s) - L s = f₀ (L s) - L s
    rw [h₀]
  have hE₁ : angularSlice C 1 = planeLoopAngle f₁ hf₁ L hfN₁ := by
    ext s
    apply congrArg planeAngle; apply Subtype.ext
    change G (1,L s) - L s = f₁ (L s) - L s
    rw [h₁]
  have hh := angularVariation_family_constant_difference C
    (fun t => by rw [hC t, hC 0, sub_self, sub_self]) 0 1
  rwa [hE₀, hE₁] at hh

theorem perturbed_plane_of_lift_all_loop_winding_zero
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hzi : z ∈ annulusInterior) (hu : ∀ t, e t = t → t = z)
    (G : ℝ → Plane ≃ₜ Plane)
    (hG : Continuous (fun v : ℝ × Plane => G v.1 v.2))
    (h₀ : ∀ y, G 0 y = planeExtend F.toFun y)
    (hfix : ∀ t y, G t y = y ↔ planeExtend F.toFun y = y)
    (L : C(I,Plane)) (hL : L 0 = L 1)
    (hn : ∀ s, G 1 (L s) ≠ L s) :
    let W := planeLoopAngle (G 1) (G 1).continuous L hn
    ∃ h : W 0 = W 1, nativeWinding W h = 0 := by
  let W := planeLoopAngle (G 1) (G 1).continuous L hn
  change ∃ h : W 0 = W 1, nativeWinding W h = 0
  have hn₀ (s : I) : planeExtend F.toFun (L s) ≠ L s :=
    fun h => hn s ((hfix 1 _).mpr h)
  let D : I × Plane → Plane := fun v => G v.1 v.2
  have hD : Continuous D := hG.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hN (t s : I) : D (t,L s) ≠ L s := fun h => hn₀ s ((hfix t _).mp h)
  have hv := planeLoopVariation_equal_of_avoiding_family (planeExtend F.toFun) (G 1)
    (continuous_planeExtend F.continuous_toFun) (G 1).continuous D hD h₀ (fun _ => rfl) L hL hN hn₀ hn
  obtain ⟨hc, hz⟩ := original_lift_with_at_most_one_interior_fixed_has_all_loop_winding_zero F he hzi hu L hL hn₀
  have hvar₀ := nativeWinding_cast _ hc
  rw [hz, Int.cast_zero, hv] at hvar₀
  have hw : W 0 = W 1 := by
    apply congrArg planeAngle; apply Subtype.ext
    change G 1 (L 0) - L 0 = G 1 (L 1) - L 1
    rw [hL]
  refine ⟨hw, ?_⟩
  have hvar₁ : (nativeWinding W hw : ℝ) = 0 := (nativeWinding_cast W hw).trans hvar₀.symm
  exact_mod_cast hvar₁

/-- From the already verified real free-disk perturbation, obtain both
its actual period and zero winding for every loop avoiding that same
perturbation's fixed set under the original uniqueness hypothesis. -/
theorem original_disk_chain_periodic_perturbation_with_all_windings_zero
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hzi : z ∈ annulusInterior) (hu : ∀ p, e p = p → p = z)
    (B : PeriodicNativeFreeDiskChain F) :
    ∃ (g : Plane ≃ₜ Plane) (x : Plane) (n : ℕ),
      1 < n ∧ (g : Plane → Plane)^[n] x = x ∧ g x ≠ x ∧
      ∀ (L : C(I,Plane)), L 0 = L 1 → ∀ (hn : ∀ s, g (L s) ≠ L s),
        let W := planeLoopAngle g g.continuous L hn
        ∃ h : W 0 = W 1, nativeWinding W h = 0 := by
  obtain ⟨K,G,x,n,hK,hKi,hG,hGi,h₀,hOff,hfix,hn,hper,hx⟩ :=
    actual_chain_realizes_plane_perturbed_periodic_orbit e F he B
  exact ⟨G 1,x,n,hn,hper,hx,fun L hL hnL =>
    perturbed_plane_of_lift_all_loop_winding_zero F he hzi hu G hG h₀ hfix L hL hnL⟩

#print axioms planeLoopVariation_equal_of_avoiding_family
#print axioms perturbed_plane_of_lift_all_loop_winding_zero
#print axioms original_disk_chain_periodic_perturbation_with_all_windings_zero
end CannasHarness.Ch05PerturbationGlobalWindingTransfer
