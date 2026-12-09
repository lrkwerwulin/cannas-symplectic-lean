import CannasHarness.CodexAIGCChapter30NativeSphereOrdinaryChartIntegral

/-! The actual stereographic charts each have a fixed orientation sign;
the outward scalar of a smooth sphere top form is continuous. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Metric Module MeasureTheory
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeHigherWeight

variable {m : ℕ}

theorem nativeSphereChart_target (p : Sphere m) :
    (chartAt (SphereModel m) p).target = univ :=
  stereographic'_target (-p)

def outwardChartCoeff (p : Sphere m) : SphereModel m → ℝ :=
  topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p

theorem outwardChartCoeff_ne_zero (p : Sphere m) (y : SphereModel m) :
    outwardChartCoeff p y ≠ 0 := by
  let E := SphereModel m
  let e := chartAt E p
  let x := e.symm y
  have hy : y ∈ e.target := nativeSphereChart_target p ▸ mem_univ y
  have hx : x ∈ e.source := e.map_target hy
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  let R : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x
  have h := chart_inv_comp_deriv p hx
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e x)).comp R = ContinuousLinearMap.id ℝ E at h
  have hyx : e x = y := e.right_inv hy
  rw [hyx] at h
  change L.comp R = ContinuousLinearMap.id ℝ E at h
  have hs : Function.Surjective L := fun v => ⟨R v, DFunLike.congr_fun h v⟩
  have hb : Function.Bijective L.toLinearMap :=
    ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  let b := (sphereChartBasis m).map (LinearEquiv.ofBijective L.toLinearMap hb)
  change (show NativeAlt E (m*2+1) from sphereOutwardVolume m x)
    (fun i => L (sphereChartBasis m i)) ≠ 0
  exact sphereOutwardVolume_basis_ne_zero x b

theorem outwardChartCoeff_continuous (p : Sphere m) : Continuous (outwardChartCoeff p) := by
  let f := sphereChartParam p
  let B := sphereChartBasis m
  let C : SphereModel m → ℝ := fun y =>
    sphereAmbientVolume m (Fin.cons (f y) (fun i => fderiv ℝ f y (B i)))
  have hf : ContDiff ℝ ∞ f := by
    have h := sphereChartParam_smooth p
    rw [nativeSphereChart_target p,contDiffOn_univ] at h
    exact h
  have hC : Continuous C := by
    apply (sphereAmbientVolume m).cont.comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hf.continuous
    · exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have he : C = outwardChartCoeff p := by
    funext y
    have hy : y ∈ (chartAt (SphereModel m) p).target := by rw [nativeSphereChart_target]; trivial
    have h := sphereConeSignedJacobian_eq p 1 hy
    rw [one_pow,one_mul] at h
    change C y = topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y
    rw [← h]
    unfold C sphereConeSignedJacobian
    rw [(sphereConeChart_hasFDerivAt p hy 1).fderiv]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [f,B]
  rw [← he]
  exact hC

def sphereChartSign (p : Sphere m) : ℝ :=
  if 0 ≤ outwardChartCoeff p 0 then 1 else -1

theorem outwardChartCoeff_nonneg_iff (p : Sphere m) (y : SphereModel m) :
    0 ≤ outwardChartCoeff p y ↔ 0 ≤ outwardChartCoeff p 0 := by
  let C := outwardChartCoeff p
  have hc : IsPreconnected (C '' univ) :=
    isPreconnected_univ.image C (outwardChartCoeff_continuous p).continuousOn
  have hy : C y ∈ C '' univ := ⟨y,mem_univ _,rfl⟩
  have hz : C 0 ∈ C '' univ := ⟨0,mem_univ _,rfl⟩
  have hn : (0 : ℝ) ∉ C '' univ := by
    rintro ⟨z,_,e⟩
    exact outwardChartCoeff_ne_zero p z e
  change 0 ≤ C y ↔ 0 ≤ C 0
  constructor
  · intro h
    by_contra! h'
    exact hn (hc.ordConnected.out hz hy ⟨h'.le,h⟩)
  · intro h
    by_contra! h'
    exact hn (hc.ordConnected.out hy hz ⟨h'.le,h⟩)

theorem sphereSignedChartCoeff_fixedSign (A : Form (SphereModel m) (Sphere m) (m*2+1))
    (p : Sphere m) (y : SphereModel m) :
    sphereSignedChartCoeff A p y =
      sphereChartSign p * topFormCoefficient (sphereChartBasis m) A p y := by
  unfold sphereSignedChartCoeff sphereChartSign
  change (if 0 ≤ outwardChartCoeff p y then _ else _) = _
  by_cases h : 0 ≤ outwardChartCoeff p 0
  · rw [if_pos ((outwardChartCoeff_nonneg_iff p y).mpr h),if_pos h,one_mul]
  · rw [if_neg (mt (outwardChartCoeff_nonneg_iff p y).mp h),if_neg h,neg_one_mul]

theorem sphereOrientedDensity_continuous (A : Form (SphereModel m) (Sphere m) (m*2+1))
    (hA : A.IsSmooth) : Continuous (sphereOrientedDensity A) := by
  rw [continuous_iff_continuousAt]
  intro p
  let E := SphereModel m
  let e := chartAt E p
  let N := topFormCoefficient (sphereChartBasis m) A p
  let C := outwardChartCoeff p
  have hc : Continuous N := by
    have h := (topFormCoefficient_isSmooth (sphereChartBasis m) A hA p).continuousOn
    rw [nativeSphereChart_target p,continuousOn_univ] at h
    exact h
  have hcp : ContinuousAt (fun x : Sphere m => N (e x) / C (e x)) p :=
    ((hc.div (outwardChartCoeff_continuous p) (outwardChartCoeff_ne_zero p)).continuousAt).comp
      (e.continuousAt (mem_chart_source E p))
  apply hcp.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds (mem_chart_source E p)] with x hx
  have h := sphereTopCoeff_density A p (e x)
  change N (e x) = sphereOrientedDensity A (e.symm (e x)) * C (e x) at h
  rw [e.left_inv hx] at h
  rw [h,mul_div_cancel_right₀ _ (outwardChartCoeff_ne_zero p (e x))]

end CannasHarness.Smooth.NativeHigherWeight
