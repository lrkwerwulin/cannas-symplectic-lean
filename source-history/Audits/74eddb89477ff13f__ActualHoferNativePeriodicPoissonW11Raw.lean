import CannasHarness.Chapter11HoferNativePeriodicPoissonDerivatives

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Topology
open Set MeasureTheory
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
namespace ActualHoferNativePeriodicPoissonW11Raw

theorem literal_periodic_cartesian_green_poisson_W11
    (f : ℝ×ℝ→ℝ) (hC : ContDiffOn ℝ ∞ f (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)))
    (hP : ∀ x>0,∀ t : ℝ,f (x,t+1)=f (x,t)) (s : ℝ) (hs : 1<s) :
    let S := Icc s (s+1)×ˢ Icc (0:ℝ) 1
    let T := Icc (s-1) (s+2)×ˢ Icc (0:ℝ) 1
    let d₁ := fun z : ℝ×ℝ=>fderiv ℝ f z (1,0)
    let d₂ := fun z : ℝ×ℝ=>fderiv ℝ f z (0,1)
    (∫ z in S,|d₁ z| ∂(volume.prod volume)) +
      (∫ z in S,|d₂ z| ∂(volume.prod volume)) ≤
      4*(∫ z in T,|f z| ∂(volume.prod volume))+
      2*(∫ z in T,|fderiv ℝ d₁ z (1,0)+fderiv ℝ d₂ z (0,1)| ∂(volume.prod volume)) :=
  native_periodic_poisson_slab_W11_no_extra_seam f hC hP s hs

#print axioms literal_periodic_cartesian_green_poisson_W11
end ActualHoferNativePeriodicPoissonW11Raw
