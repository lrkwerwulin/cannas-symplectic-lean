import CannasHarness.Chapter11HoferNativeCRRealLineEnergyModulus

/-! Actual rectangular line energy and the two coordinate moduli for
smooth fields. The only second derivative used is the mixed one. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20800000
set_option synthInstance.maxHeartbeats 1120000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRJetEnergy (p : P) (γ : ℝ) (q : P→W) : ℝ :=
  ∫ z in ball p γ,‖q z‖^2 ∂ν

def nativeHoferCRJetEnergyBudget (γ E M : ℝ) : ℝ :=
  (2/(2*γ))*E+2*(2*γ)*M

structure NativeHoferCRJetCoordinateModulus (p : P) (γ : ℝ) (q : P→W) (Ks Kt : ℝ) : Prop where
  normal : ∀ s s' t : ℝ,s∈Icc (p.1-γ) (p.1+γ)→s'∈Icc (p.1-γ) (p.1+γ)→
    t∈Icc (p.2-γ) (p.2+γ)→‖q (s,t)-q (s',t)‖^2≤ |s-s'| *Ks
  tangent : ∀ s t t' : ℝ,s∈Icc (p.1-γ) (p.1+γ)→t∈Icc (p.2-γ) (p.2+γ)→
    t'∈Icc (p.2-γ) (p.2+γ)→‖q (s,t)-q (s,t')‖^2≤ |t-t'| *Kt

theorem native_hofer_CR_closed_centered_rectangle_eq (p : P) (γ : ℝ) :
    Icc (p.1-γ) (p.1+γ)×ˢIcc (p.2-γ) (p.2+γ)=closedBall p γ := by
  rcases p with ⟨s,t⟩
  rw [←Real.closedBall_eq_Icc,←Real.closedBall_eq_Icc,closedBall_prod_same]

theorem native_hofer_CR_centered_rect_restrict_eq (p : P) (γ : ℝ) :
    nativeHoferCRRectMeasure (p.1-γ) (p.1+γ) (p.2-γ) (p.2+γ)=(ν).restrict (ball p γ) := by
  rcases p with ⟨s,t⟩
  unfold nativeHoferCRRectMeasure nativeHoferCRTestRectangle
  rw [←Measure.prod_restrict,←restrict_Ioo_eq_restrict_Ioc,←restrict_Ioo_eq_restrict_Ioc,
    Measure.prod_restrict,←Real.ball_eq_Ioo,←Real.ball_eq_Ioo,ball_prod_same]

private theorem native_hofer_CR_rectangle_energy_swap (g : P→W) (hg : Continuous g) (a b c d : ℝ) :
    nativeHoferCRRectIntegral c d a b (fun z=>‖g (z.2,z.1)‖^2)=
      nativeHoferCRRectIntegral a b c d (fun z=>‖g z‖^2) := by
  let k : P→ℝ := fun z=>‖g z‖^2
  have hk : Continuous k := hg.norm.pow 2
  have hI := native_hofer_CR_rectangle_integrable a b c d k hk.continuousOn
  change (∫ z in Ioc c d×ˢIoc a b,k (z.2,z.1) ∂ν)=∫ z in Ioc a b×ˢIoc c d,k z ∂ν
  have hIs := native_hofer_CR_rectangle_integrable c d a b (fun z : P=>k (z.2,z.1))
    (hk.comp (continuous_snd.prodMk continuous_fst)).continuousOn
  have hIs' : Integrable k (((volume : Measure ℝ).restrict (Ioc a b)).prod
      ((volume : Measure ℝ).restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact hI
  rw [setIntegral_prod _ hIs,setIntegral_prod _ hI]
  exact (integral_integral_swap hIs').symm

theorem native_hofer_CR_true_rectangle_horizontal_energy
    (u g k : P→W) (hg : Continuous g) (hk : Continuous k)
    (hD : ∀ s t : ℝ,HasDerivAt (fun x=>u (x,t)) (g (s,t)) s)
    (hM : ∀ s t : ℝ,HasDerivAt (fun x=>g (s,x)) (k (s,t)) t)
    (a b c d s s' t : ℝ) (hcd : c<d) (hs : s∈Icc a b) (hs' : s'∈Icc a b) (ht : t∈Icc c d) :
    ‖u (s,t)-u (s',t)‖^2≤ |s-s'| *
      ((2/(d-c))*nativeHoferCRRectIntegral a b c d (fun z=>‖g z‖^2)+
        2*(d-c)*nativeHoferCRRectIntegral a b c d (fun z=>‖k z‖^2)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let τ := (volume : Measure ℝ).restrict (Ioc c d)
  let G : P→ℝ := fun z=>‖g z‖^2
  let J : P→ℝ := fun z=>‖k z‖^2
  have hG : Integrable G (μ.prod τ) := by
    rw [show μ.prod τ=(ν).restrict (Ioc a b×ˢIoc c d) from Measure.prod_restrict _ _]
    exact native_hofer_CR_rectangle_integrable a b c d G (hg.norm.pow 2).continuousOn
  have hJ : Integrable J (μ.prod τ) := by
    rw [show μ.prod τ=(ν).restrict (Ioc a b×ˢIoc c d) from Measure.prod_restrict _ _]
    exact native_hofer_CR_rectangle_integrable a b c d J (hk.norm.pow 2).continuousOn
  have hGt : Integrable (fun x=>G (x,t)) μ :=
    (((hg.comp (continuous_id.prodMk continuous_const)).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hFTC := native_hofer_CR_real_line_difference_energy
    (fun x=>u (x,t)) (fun x=>g (x,t)) (hg.comp (continuous_id.prodMk continuous_const))
    (fun s=>hD s t) a b s s' hs hs'
  refine hFTC.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  change (∫ x,G (x,t) ∂μ)≤(2/(d-c))*nativeHoferCRRectIntegral a b c d G+
      2*(d-c)*nativeHoferCRRectIntegral a b c d J
  have hI₁ := hG.integral_prod_left.const_mul (2/(d-c))
  have hI₂ := hJ.integral_prod_left.const_mul (2*(d-c))
  have h :
      (∫ x,G (x,t) ∂μ)≤∫ x,(2/(d-c))*(∫ y,G (x,y) ∂τ)+
        2*(d-c)*(∫ y,J (x,y) ∂τ) ∂μ := by
    apply integral_mono hGt (hI₁.add hI₂)
    intro x
    exact native_hofer_CR_real_line_point_energy (fun y=>g (x,y)) (fun y=>k (x,y))
      (hg.comp (continuous_const.prodMk continuous_id)) (hk.comp (continuous_const.prodMk continuous_id))
      (hM x) c d t hcd ht
  have hE (h : P→ℝ) (hh : Integrable h (μ.prod τ)) :
      nativeHoferCRRectIntegral a b c d h=∫ x,(∫ y,h (x,y) ∂τ) ∂μ := by
    change (∫ z,h z ∂((ν).restrict (Ioc a b×ˢIoc c d)))=_
    rw [←Measure.prod_restrict]
    exact integral_prod h hh
  rw [hE G hG,hE J hJ]
  simpa only [integral_add hI₁ hI₂,integral_const_mul] using h

theorem native_hofer_CR_smooth_square_two_coordinate_moduli
    (u : P→W) (hu : ContDiff ℝ ∞ u) (p : P) (γ : ℝ) (hγ : 0<γ) :
    let g := nativeHoferCRWeakFirst u 0
    let k := nativeHoferCRWeakFirst u 1
    let m := nativeHoferCRClassicalSecond u 0 1
    NativeHoferCRJetCoordinateModulus p γ u
      (nativeHoferCRJetEnergyBudget γ (nativeHoferCRJetEnergy p γ g) (nativeHoferCRJetEnergy p γ m))
      (nativeHoferCRJetEnergyBudget γ (nativeHoferCRJetEnergy p γ k) (nativeHoferCRJetEnergy p γ m)) := by
  dsimp only
  let g := nativeHoferCRWeakFirst u 0
  let k := nativeHoferCRWeakFirst u 1
  let m := nativeHoferCRClassicalSecond u 0 1
  let a := p.1-γ
  let b := p.1+γ
  let c := p.2-γ
  let d := p.2+γ
  have hab : a<b := by dsimp [a,b]; linarith
  have hcd : c<d := by dsimp [c,d]; linarith
  have hWidth₁ : b-a=2*γ := by dsimp [a,b]; ring
  have hWidth₂ : d-c=2*γ := by dsimp [c,d]; ring
  have hR := native_hofer_CR_centered_rect_restrict_eq p γ
  have hE (q : P→W) : nativeHoferCRRectIntegral a b c d (fun z=>‖q z‖^2)=nativeHoferCRJetEnergy p γ q := by
    unfold nativeHoferCRRectIntegral nativeHoferCRJetEnergy
    exact congrArg (fun ν' : Measure P=>∫ z,‖q z‖^2 ∂ν') hR
  have hgS := native_hofer_CR_smooth_actual_partial u hu 0
  have hkS := native_hofer_CR_smooth_actual_partial u hu 1
  have hmS := native_hofer_CR_smooth_actual_partial g hgS 1
  have hu₂ : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  have hg (s t : ℝ) : HasDerivAt (fun x=>u (x,t)) (g (s,t)) s := by
    have ht := (hu.differentiable (by simp) (s,t)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    change HasDerivAt (fun x=>u (x,t)) (fderiv ℝ u (s,t) (1,0)) s
    simpa only [Function.comp_def,id_eq] using ht
  have hg' (s t : ℝ) : HasDerivAt (fun x=>g (s,x)) (m (s,t)) t := by
    have ht := (hgS.differentiable (by simp) (s,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    change HasDerivAt (fun x=>g (s,x)) (fderiv ℝ g (s,t) (0,1)) t
    simpa only [Function.comp_def,id_eq] using ht
  have hk (s t : ℝ) : HasDerivAt (fun x=>u (s,x)) (k (s,t)) t := by
    have ht := (hu.differentiable (by simp) (s,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    change HasDerivAt (fun x=>u (s,x)) (fderiv ℝ u (s,t) (0,1)) t
    simpa only [Function.comp_def,id_eq] using ht
  have hk' (s t : ℝ) : HasDerivAt (fun x=>k (x,t)) (m (s,t)) s := by
    have ht := (hkS.differentiable (by simp) (s,t)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    have he : fderiv ℝ k (s,t) domainS=m (s,t) :=
      native_hofer_CR_C2_vector_mixed_pointwise u hu₂ domainS domainT (s,t)
    rw [←he]
    simpa only [domainS,Function.comp_def,id_eq] using ht
  constructor
  · intro s s' t hs hs' ht
    have h := native_hofer_CR_true_rectangle_horizontal_energy u g m
      hgS.continuous hmS.continuous hg hg' a b c d s s' t hcd hs hs' ht
    rw [hWidth₂,hE g,hE m] at h
    exact h
  · intro s t t' hs ht ht'
    let sw : P→P := fun z=>(z.2,z.1)
    have hSw : Continuous sw := continuous_snd.prodMk continuous_fst
    have h := native_hofer_CR_true_rectangle_horizontal_energy (u∘sw) (k∘sw) (m∘sw)
      (hkS.continuous.comp hSw) (hmS.continuous.comp hSw) (fun x y=>hk y x) (fun x y=>hk' y x)
      c d a b t t' s hab ht ht' hs
    change ‖u (s,t)-u (s,t')‖^2≤ |t-t'| *
      ((2/(b-a))*nativeHoferCRRectIntegral c d a b (fun z=>‖k (z.2,z.1)‖^2)+
        2*(b-a)*nativeHoferCRRectIntegral c d a b (fun z=>‖m (z.2,z.1)‖^2)) at h
    rw [hWidth₁,native_hofer_CR_rectangle_energy_swap k hkS.continuous,
      native_hofer_CR_rectangle_energy_swap m hmS.continuous,hE k,hE m] at h
    exact h

#print axioms native_hofer_CR_closed_centered_rectangle_eq
#print axioms native_hofer_CR_centered_rect_restrict_eq
#print axioms native_hofer_CR_true_rectangle_horizontal_energy
#print axioms native_hofer_CR_smooth_square_two_coordinate_moduli
end CannasHarness.Smooth.Ch11HoferNativeBoundary
