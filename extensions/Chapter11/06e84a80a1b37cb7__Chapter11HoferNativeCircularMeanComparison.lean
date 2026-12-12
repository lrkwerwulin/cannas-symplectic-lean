import CannasHarness.Chapter11HoferNativeParametricCompactIntegral

/-! A native smooth superharmonic function at the center dominates
its mean on every true concentric circle of radius at most one.
Derived from the exact polar angular derivative cancellation;
no disk mean, maximum, or elliptic package is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
noncomputable section
open scoped ContDiff Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "π" => Real.pi

def nativePolarCircleIntegral (f : P→ℝ) (s t r : ℝ) : ℝ :=
  ∫ θ in (-π)..π,f (nativePolarPoint s t r θ)

theorem native_polar_continuousOn_apply (f : P→ℝ)
    (hf : ContinuousOn f hoferOpenHalfPlane) (s t : ℝ) :
    ContinuousOn (fun z : P=>f (nativePolarPoint s t z.1 z.2)) (Ioo (-s) s ×ˢ (univ : Set ℝ)) := by
  have hp : Continuous (fun z : P=>nativePolarPoint s t z.1 z.2) := by
    unfold nativePolarPoint
    fun_prop
  exact hf.comp hp.continuousOn (fun z hz=>nativePolarPoint_snd_mem s t z.1 z.2
    (abs_lt.mpr hz.1))

theorem native_polar_continuousOn_radialJet (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t : ℝ) :
    ContinuousOn (fun z : P=>nativePolarRadialJet f s t z.1 z.2)
      (Ioo (-s) s ×ˢ (univ : Set ℝ)) := by
  let area := Ioo (-s) s ×ˢ (univ : Set ℝ)
  have hA (e : P) := native_polar_continuousOn_apply (nativeCylinderPartial f e)
    (nativeCylinderPartial_smoothOn_halfPlane f hf e).continuousOn s t
  have hCos : Continuous (fun z : P=>Real.cos z.2) := Real.continuous_cos.comp continuous_snd
  have hSin : Continuous (fun z : P=>Real.sin z.2) := Real.continuous_sin.comp continuous_snd
  exact (hCos.continuousOn.mul (hA domainS)).add (hSin.continuousOn.mul (hA domainT))

theorem native_polar_continuousOn_second_and_angularDerivative (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t : ℝ) :
    ContinuousOn (fun z : P=>nativePolarSecondRadialJet f s t z.1 z.2)
      (Ioo (-s) s ×ˢ (univ : Set ℝ)) ∧
    ContinuousOn (fun z : P=>nativePolarAngularJetDerivative f s t z.1 z.2)
      (Ioo (-s) s ×ˢ (univ : Set ℝ)) := by
  let area := Ioo (-s) s ×ˢ (univ : Set ℝ)
  have hA (e v : P) : ContinuousOn
      (fun z : P=>nativeCylinderPartial (nativeCylinderPartial f e) v (nativePolarPoint s t z.1 z.2)) area :=
    native_polar_continuousOn_apply _
      (nativeCylinderPartial_smoothOn_halfPlane _ (nativeCylinderPartial_smoothOn_halfPlane f hf e) v).continuousOn
      s t
  have hCos : ContinuousOn (fun z : P=>Real.cos z.2) area :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have hSin : ContinuousOn (fun z : P=>Real.sin z.2) area :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have hRad := native_polar_continuousOn_radialJet f hf s t
  constructor
  · exact (hCos.mul ((hCos.mul (hA domainS domainS)).add (hSin.mul (hA domainS domainT)))).add
      (hSin.mul ((hCos.mul (hA domainT domainS)).add (hSin.mul (hA domainT domainT))))
  · exact (continuous_fst.continuousOn.mul
      ((hSin.neg.mul ((hSin.neg.mul (hA domainS domainS)).add (hCos.mul (hA domainS domainT)))).add
        (hCos.mul ((hSin.neg.mul (hA domainT domainS)).add (hCos.mul (hA domainT domainT)))))).sub hRad

private theorem native_polar_slice_continuous
    (g : P→ℝ) (s r : ℝ) (h : ContinuousOn g (Ioo (-s) s ×ˢ (univ : Set ℝ))) (hr : |r|<s) :
    Continuous (fun θ : ℝ=>g (r,θ)) :=
  h.comp_continuous (continuous_const.prodMk continuous_id)
    (fun θ=>⟨abs_lt.mp hr,mem_univ θ⟩)

/-- Actual circular super-mean inequality in centered Cartesian
coordinates. The proof works for a given smooth scalar field and
makes no assertion about nonlinear geometric jet bounds. -/
theorem native_superharmonic_circle_integral_le_center
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hLap : ∀ z∈hoferOpenHalfPlane,nativeCylinderLaplacian f z≤0)
    (s t : ℝ) (hs : 1<s) :
    ∀ r∈Icc (0:ℝ) 1,nativePolarCircleIntegral f s t r≤(2*π)*f (s,t) := by
  let U := Ioo (-s) s
  let I := Icc (0:ℝ) 1
  let A := nativePolarCircleIntegral f s t
  let G := fun r : ℝ=>∫ θ in (-π)..π,nativePolarRadialJet f s t r θ
  let E := fun r : ℝ=>∫ θ in (-π)..π,nativePolarSecondRadialJet f s t r θ
  have hπ : -π≤π := by linarith [Real.pi_pos]
  have hIU (r : ℝ) (hr : r∈I) : |r|<s := by
    rw [abs_of_nonneg hr.1]
    exact hr.2.trans_lt hs
  have hFC := native_polar_continuousOn_apply f hf.continuousOn s t
  have hGC := native_polar_continuousOn_radialJet f hf s t
  obtain ⟨hEC,hTC⟩ := native_polar_continuousOn_second_and_angularDerivative f hf s t
  have hAD (r : ℝ) (hr : |r|<s) : HasDerivAt A (G r) r :=
    native_open_compact_interval_integral_hasDerivAt U isOpen_Ioo _ _ hFC hGC
      (fun q hq θ=>native_polar_radial_hasDerivAt f hf s t q θ (abs_lt.mpr hq)) _ _ _ hπ (abs_lt.mp hr)
  have hGD (r : ℝ) (hr : |r|<s) : HasDerivAt G (E r) r :=
    native_open_compact_interval_integral_hasDerivAt U isOpen_Ioo _ _ hGC hEC
      (fun q hq θ=>native_polar_radialJet_hasDerivAt f hf s t q θ (abs_lt.mpr hq)) _ _ _ hπ (abs_lt.mp hr)
  have hEq (r : ℝ) (hr : |r|<s) :
      r*E r+G r = ∫ θ in (-π)..π,r*nativeCylinderLaplacian f (nativePolarPoint s t r θ) := by
    have hG := (native_polar_slice_continuous _ s r hGC hr).intervalIntegrable (μ:=volume) (-π) π
    have hE := (native_polar_slice_continuous _ s r hEC hr).intervalIntegrable (μ:=volume) (-π) π
    have hT := (native_polar_slice_continuous _ s r hTC hr).intervalIntegrable (μ:=volume) (-π) π
    have hZero : (∫ θ in (-π)..π,nativePolarAngularJetDerivative f s t r θ)=0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun θ _=>native_polar_scaledAngularJet_hasDerivAt f hf s t r θ hr) hT]
      exact sub_eq_zero.mpr (native_polar_scaledAngularJet_closed f s t r)
    have he := intervalIntegral.integral_congr (a:=-π) (b:=π) (μ:=volume)
      (fun θ _=>native_polar_exact_weighted_laplacian f s t r θ)
    rwa [intervalIntegral.integral_add ((hE.const_mul r).add hG) hT,
      intervalIntegral.integral_add (hE.const_mul r) hG,intervalIntegral.integral_const_mul,hZero,add_zero] at he
  let RG := fun r : ℝ=>r*G r
  have hRG (r : ℝ) (hr : r∈I) : HasDerivAt RG (r*E r+G r) r := by
    have h : HasDerivAt RG (1*G r+r*E r) r := (hasDerivAt_id r).mul (hGD r (hIU r hr))
    rwa [one_mul,add_comm] at h
  have hRGAnti : AntitoneOn RG I := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun r hr=>(hRG r hr).continuousAt.continuousWithinAt)
      (fun r hr=>(hRG r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    intro r hi
    have hR := interior_subset hi
    rw [(hRG r hR).deriv,hEq r (hIU r hR)]
    rw [intervalIntegral.integral_of_le hπ]
    apply MeasureTheory.integral_nonpos
    intro θ
    exact mul_nonpos_of_nonneg_of_nonpos hR.1 (hLap _ (nativePolarPoint_snd_mem _ _ _ _ (hIU r hR)))
  have hGAntiAt (r : ℝ) (hr : r∈interior I) : G r≤0 := by
    have hri : r∈I := interior_subset hr
    have hRp : 0<r := by
      have h := hr
      dsimp [I] at h
      rw [interior_Icc] at h
      exact h.1
    have h0 : (0:ℝ)∈I := ⟨le_rfl,zero_le_one⟩
    have h := hRGAnti h0 hri hri.1
    have hrG : r*G r≤0 := by simpa [RG] using h
    exact nonpos_of_mul_nonpos_right hrG hRp
  have hAAnti : AntitoneOn A I := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun r hr=>(hAD r (hIU r hr)).continuousAt.continuousWithinAt)
      (fun r hr=>(hAD r (hIU r (interior_subset hr))).differentiableAt.differentiableWithinAt)
    intro r hr
    rw [(hAD r (hIU r (interior_subset hr))).deriv]
    exact hGAntiAt r hr
  intro r hr
  have h := hAAnti (show (0:ℝ)∈I from ⟨le_rfl,zero_le_one⟩) hr hr.1
  have hA0 : A 0=(2*π)*f (s,t) := by
    simp only [A,nativePolarCircleIntegral,nativePolarPoint,zero_mul,add_zero,intervalIntegral.integral_const,smul_eq_mul]
    ring
  exact h.trans_eq hA0

#print axioms native_superharmonic_circle_integral_le_center
end CannasHarness.Smooth.Ch11HoferEnergy
