import CannasHarness.Chapter11HoferNativePoissonSlabW11
import CannasHarness.Chapter11HoferNativePeriodicEnvelope

/-! Actual period-one value gluing forces every native derivative
periodicity. Subtracting a true action line preserves the Poisson
source and gives exactly the intended two first partials. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel

theorem native_halfPlane_partial_periodic_of_periodic (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hP : ∀ s>0,Function.Periodic (fun t : ℝ=>f (s,t)) 1)
    (v : P) (s : ℝ) (hs : 0<s) :
    Function.Periodic (fun t : ℝ=>nativeCylinderPartial f v (s,t)) 1 := by
  intro t
  let p : P := (s,t)
  let δ : P := (0,1)
  have hp : p∈hoferOpenHalfPlane := ⟨hs,mem_univ t⟩
  have hq : p+δ∈hoferOpenHalfPlane := ⟨by change 0<s+0; simpa only [add_zero] using hs,mem_univ _⟩
  have hF := ((hf (p+δ) hq).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hq)).differentiableAt (by simp)
  have hδ : HasFDerivAt (fun z : P=>z+δ) (ContinuousLinearMap.id ℝ P) p :=
    (hasFDerivAt_id p).add_const δ
  have hC := hF.hasFDerivAt.comp p hδ
  rw [ContinuousLinearMap.comp_id] at hC
  have hEq : f=ᶠ[𝓝 p](fun z : P=>f (z+δ)) := by
    refine mem_of_superset (hoferOpenHalfPlane_isOpen.mem_nhds hp) ?_
    intro z hz
    change f (z.1,z.2)=f (z.1+0,z.2+1)
    rw [add_zero]
    exact (hP z.1 hz.1 z.2).symm
  have hD := (hC.congr_of_eventuallyEq hEq).fderiv
  have hV := congrArg (fun u : P→L[ℝ]ℝ=>u v) hD
  change (fderiv ℝ f (s,t)) v=(fderiv ℝ f (s+0,t+1)) v at hV
  rw [add_zero] at hV
  exact hV.symm

theorem native_halfPlane_laplacian_periodic_of_periodic (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hP : ∀ s>0,Function.Periodic (fun t : ℝ=>f (s,t)) 1)
    (s : ℝ) (hs : 0<s) :
    Function.Periodic (fun t : ℝ=>nativeCylinderLaplacian f (s,t)) 1 := by
  have hA (v : P) := native_halfPlane_partial_periodic_of_periodic
    (nativeCylinderPartial f v) (nativeCylinderPartial_smoothOn_halfPlane f hf v)
    (fun r hr=>native_halfPlane_partial_periodic_of_periodic f hf hP v r hr) v s hs
  exact (hA domainS).add (hA domainT)

theorem native_halfPlane_affine_sub_partials
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (L K s t : ℝ) (hs : 0<s) :
    let g := fun z : P=>f z-(L*z.1+K)
    nativeCylinderPartial g domainS (s,t)=nativeCylinderPartial f domainS (s,t)-L ∧
    nativeCylinderPartial g domainT (s,t)=nativeCylinderPartial f domainT (s,t) ∧
    nativeCylinderLaplacian g (s,t)=nativeCylinderLaplacian f (s,t) := by
  let g := fun z : P=>f z-(L*z.1+K)
  have hg : ContDiffOn ℝ ∞ g hoferOpenHalfPlane := by dsimp [g]; fun_prop
  have hL : HasDerivAt (fun x : ℝ=>L*x+K) L s := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id s).const_mul L).add_const K
  have hA : HasDerivAt (fun r : ℝ=>g (r,t)) (nativeCylinderPartial f domainS (s,t)-L) s :=
    (native_halfPlane_sLine_hasDerivAt f hf s t hs).sub hL
  have hB : HasDerivAt (fun y : ℝ=>g (s,y)) (nativeCylinderPartial f domainT (s,t)) t :=
    (native_halfPlane_tLine_hasDerivAt f hf s t hs).sub_const (L*s+K)
  refine ⟨(native_halfPlane_sLine_hasDerivAt g hg s t hs).unique hA,
    (native_halfPlane_tLine_hasDerivAt g hg s t hs).unique hB,?_⟩
  have hh := native_halfPlane_affine_sub_plus_quadratic_laplacian f hf L K 0 0 0 s t hs
  simpa only [zero_mul,mul_zero,add_zero] using hh

theorem native_periodic_poisson_slab_W11_no_extra_seam
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hP : ∀ x>0,Function.Periodic (fun t : ℝ=>f (x,t)) 1) (s : ℝ) (hs : 1<s) :
    nativeCoordinateSlabIntegral (fun z=>|nativeCylinderPartial f domainS z|) s (s+1)+
    nativeCoordinateSlabIntegral (fun z=>|nativeCylinderPartial f domainT z|) s (s+1)≤
      4*nativeCoordinateSlabIntegral (fun z=>|f z|) (s-1) (s+2)+
      2*nativeCoordinateSlabIntegral (fun z=>|nativeCylinderLaplacian f z|) (s-1) (s+2) :=
  native_periodic_poisson_slab_W11 f hf hP (native_halfPlane_laplacian_periodic_of_periodic f hf hP) s hs

#print axioms native_halfPlane_laplacian_periodic_of_periodic
#print axioms native_halfPlane_affine_sub_partials
#print axioms native_periodic_poisson_slab_W11_no_extra_seam
end CannasHarness.Smooth.Ch11HoferEnergy
