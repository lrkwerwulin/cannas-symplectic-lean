import CannasHarness.Chapter11HoferNativeCRStrongL2VectorTestContinuity

/-! Keep the genuine C¹ test fixed, mollify only the given q, and
pass the two actual mixed pairings using its same smooth derivatives.
No assumption is made about weak derivatives of the zero extension. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20500000
set_option synthInstance.maxHeartbeats 1080000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_C2_vector_mixed_pointwise
    (u : P→W) (hu : ContDiff ℝ 2 u) (e d z : P) :
    fderiv ℝ (fun x=>fderiv ℝ u x d) z e=
      fderiv ℝ (fun x=>fderiv ℝ u x e) z d := by
  have hD := (hu.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero z
  have hDer (w : P) : fderiv ℝ (fun x=>fderiv ℝ u x w) z=
      (fderiv ℝ (fderiv ℝ u) z).flip w := by
    have hh := hD.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using hh.fderiv
  rw [hDer d,hDer e]
  exact (hu.contDiffAt (x:=z)).isSymmSndFDerivAt (by norm_num) e d

theorem native_hofer_CR_smooth_ball_first_weak_test
    (p : P) (γ : ℝ) (hγ : 0<γ) (u : P→W) (hu : ContDiff ℝ 1 u)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆ball p γ)
    (e : P) (he : e=domainS∨e=domainT) :
    NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p γ)) u
      (fun z=>fderiv ℝ u z e) φ e := by
  let a := p.1-γ
  let b := p.1+γ
  let c := p.2-γ
  let d := p.2+γ
  have hab : a≤b := by dsimp [a,b]; linarith
  have hcd : c≤d := by dsimp [c,d]; linarith
  have hRect : Ioo a b×ˢIoo c d=ball p γ := by
    change Ioo (p.1-γ) (p.1+γ)×ˢIoo (p.2-γ) (p.2+γ)=ball p γ
    rw [←Real.ball_eq_Ioo,←Real.ball_eq_Ioo,ball_prod_same]
  have hφR : tsupport φ⊆Ioo a b×ˢIoo c d := hRect.symm ▸ hS
  have hSR : ball p γ⊆nativeHoferCRTestRectangle a b c d := by
    rw [←hRect]
    exact prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
  have hR : NativeHoferCRWeakVectorTestIdentity (nativeHoferCRRectMeasure a b c d) u
      (fun z=>fderiv ℝ u z e) φ e :=
    native_hofer_CR_vector_first_weak_test_rectangle u isOpen_univ hu.contDiffOn a b c d hab hcd
      (subset_univ _) φ hφ hφR e he
  exact native_hofer_CR_weak_test_nested_restriction ν hSR u (fun z=>fderiv ℝ u z e) φ e hS hR

theorem native_hofer_CR_true_weak_s_t_test_exchange_C1
    (p : P) (ε γ : ℝ) (hγ : 0<γ) (hγε : γ<ε) (q : P→W) (H : Fin 2→P→W)
    (hq : MemLp q 2 (Measure.restrict ν (ball p ε)))
    (hH : ∀ k,MemLp (H k) 2 (Measure.restrict ν (ball p ε)))
    (hW : ∀ (k : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) q (H k) φ (nativeHoferCRWeakAxis k))
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hφS : tsupport φ⊆ball p γ) :
    (∫ z in ball p γ,fderiv ℝ φ z domainT • H 0 z ∂ν)=
      ∫ z in ball p γ,fderiv ℝ φ z domainS • H 1 z ∂ν := by
  obtain ⟨η⟩ := native_hofer_CR_exists_actual_concentrating_unit_kernels
  let μ := Measure.restrict ν (ball p γ)
  let g := fun n=>nativeHoferCRLocalSmoothKernel p ε q (η.kernel n)
  let J := fun (n : ℕ) (k : Fin 2)=>nativeHoferCRWeakFirst (g n) k
  let ds := fun z=>fderiv ℝ φ z domainS
  let dt := fun z=>fderiv ℝ φ z domainT
  let hApp := native_hofer_CR_weak_pair_actual_mollified_jets η p ε γ hγε q H hq hH hW
  have hJ (n : ℕ) (k : Fin 2) : ContDiff ℝ 1 (J n k) :=
    (native_hofer_CR_smooth_actual_partial (g n) (hApp.smooth n) k).of_le (by simp)
  have hEq (n : ℕ) : (∫ z,dt z • J n 0 z ∂μ)=∫ z,ds z • J n 1 z ∂μ := by
    have hC2 : ContDiff ℝ 2 (g n) := (hApp.smooth n).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
    have hs := native_hofer_CR_smooth_ball_first_weak_test p γ hγ (J n 0) (hJ n 0) φ hφ hφS domainT (Or.inr rfl)
    have ht := native_hofer_CR_smooth_ball_first_weak_test p γ hγ (J n 1) (hJ n 1) φ hφ hφS domainS (Or.inl rfl)
    apply neg_injective
    refine hs.2.2.symm.trans ((integral_congr_ae (ae_of_all _ (fun z=>?_))).trans ht.2.2)
    exact congrArg (fun x : W=>φ z • x) (native_hofer_CR_C2_vector_mixed_pointwise (g n) hC2 domainT domainS z)
  have hs := native_hofer_CR_strong_L2_vector_test_integral_tendsto p γ ds
    (native_hofer_CR_C1_partial_continuous φ hφ domainS) ((tsupport_fderiv_apply_subset ℝ domainS).trans hφS)
    (fun n=>J n 1) (H 1)
    ((hH 1).mono_measure (Measure.restrict_mono_set ν (ball_subset_ball hγε.le))) (hApp.derivatives 1)
  have ht := native_hofer_CR_strong_L2_vector_test_integral_tendsto p γ dt
    (native_hofer_CR_C1_partial_continuous φ hφ domainT) ((tsupport_fderiv_apply_subset ℝ domainT).trans hφS)
    (fun n=>J n 0) (H 0)
    ((hH 0).mono_measure (Measure.restrict_mono_set ν (ball_subset_ball hγε.le))) (hApp.derivatives 0)
  exact tendsto_nhds_unique ht (hs.congr (fun n=>(hEq n).symm))

theorem native_hofer_CR_actual_mixed_normal_weak_test_C1
    (p : P) (ε γ : ℝ) (hγ : 0<γ) (hγε : γ<ε) (q : P→W) (H : Fin 2→P→W)
    (hq : MemLp q 2 (Measure.restrict ν (ball p ε)))
    (hH : ∀ k,MemLp (H k) 2 (Measure.restrict ν (ball p ε)))
    (hW : ∀ (k : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) q (H k) φ (nativeHoferCRWeakAxis k))
    (Gs : P→W)
    (hG : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p γ)) (H 0) Gs φ domainT)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hφS : tsupport φ⊆ball p γ) :
    NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p γ)) (H 1) Gs φ domainS := by
  have hG' := hG φ hφ hφS
  have hi := native_hofer_CR_ball_directional_test_field_integrable p γ φ hφ hφS (H 1)
    ((hH 1).mono_measure (Measure.restrict_mono_set ν (ball_subset_ball hγε.le))) domainS
  have he := native_hofer_CR_true_weak_s_t_test_exchange_C1 p ε γ hγ hγε q H hq hH hW φ hφ hφS
  exact ⟨hG'.1,hi,hG'.2.2.trans (congrArg Neg.neg he)⟩

#print axioms native_hofer_CR_C2_vector_mixed_pointwise
#print axioms native_hofer_CR_smooth_ball_first_weak_test
#print axioms native_hofer_CR_true_weak_s_t_test_exchange_C1
#print axioms native_hofer_CR_actual_mixed_normal_weak_test_C1
end CannasHarness.Smooth.Ch11HoferNativeBoundary
