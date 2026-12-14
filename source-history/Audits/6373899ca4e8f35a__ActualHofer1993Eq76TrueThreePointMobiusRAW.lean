import CannasHarness.Chapter11HoferNative76ActualHolomorphicMobiusMaps

/-! Independent original Cartesian membership and oriented-area formula,
true inverse maps on all three source sets, and literal mark values. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open Set Function Topology Complex
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferNativeBubble
private abbrev RawP := ℝ×ℝ
private abbrev rawClosed : Set RawP := fun w=>w.1^2+w.2^2≤(1:ℝ)^2
private abbrev rawOpen : Set RawP := fun w=>w.1^2+w.2^2<(1:ℝ)^2
private abbrev rawCircle : Set RawP := fun w=>w.1^2+w.2^2=(1:ℝ)^2
private abbrev rawCCW (x y z : RawP) : Prop :=
  0<(y.1-x.1)*(z.2-x.2)-(y.2-x.2)*(z.1-x.1)
private abbrev rawComplexFractionWithNonzeroDerivative (f : ℂ→ℂ) : Prop :=
  ∃ a b c e : ℂ,a*e-b*c≠0 ∧ (∀ w : ℂ,f w=(a*w+b)/(c*w+e)) ∧
    ∀ w : ℂ,w.re*w.re+w.im*w.im≤1→
      c*w+e≠0 ∧ HasDerivAt f ((a*e-b*c)/(c*w+e)^2) w ∧ (a*e-b*c)/(c*w+e)^2≠0

theorem rawHoferEq76ActualThreeCCWMarksNormalizeBothWaysByTrueDiskAutomorphisms
    (x y z : RawP) (hx : x∈rawCircle) (hy : y∈rawCircle) (hz : z∈rawCircle) (hccw : rawCCW x y z) :
    ∃ F G : RawP→RawP,
      F x=(1,0) ∧ F y=(0,1) ∧ F z=(-1,0) ∧ G (1,0)=x ∧ G (0,1)=y ∧ G (-1,0)=z ∧
      (∃ e : rawClosed≃ₜ rawClosed,(∀ v : rawClosed,(e v).val=F v.val) ∧
        ∀ v : rawClosed,(e.symm v).val=G v.val) ∧
      (∃ e : rawOpen≃ₜ rawOpen,(∀ v : rawOpen,(e v).val=F v.val) ∧
        ∀ v : rawOpen,(e.symm v).val=G v.val) ∧
      (∃ e : rawCircle≃ₜ rawCircle,(∀ v : rawCircle,(e v).val=F v.val) ∧
        ∀ v : rawCircle,(e.symm v).val=G v.val) ∧
      (∀ v∈rawCircle,∀ w∈rawCircle,∀ q∈rawCircle,v≠w→w≠q→v≠q→
        (rawCCW (F v) (F w) (F q)↔rawCCW v w q)) ∧
      rawComplexFractionWithNonzeroDerivative (fun w=>
        Complex.equivRealProdCLM.symm (F (Complex.equivRealProdCLM w))) ∧
      rawComplexFractionWithNonzeroDerivative (fun w=>
        Complex.equivRealProdCLM.symm (G (Complex.equivRealProdCLM w))) := by
  obtain ⟨d,β,hd,h₁,h₂,h₃,h₁',h₂',h₃',hK,hO,hC,hF,_⟩ :=
    actual_native_hofer_76_three_ccw_true_boundary_marks_have_real_disk_automorphism x y z hx hy hz hccw
  let p := Complex.equivRealProdCLM.symm x
  have hp : Complex.normSq p=1 := by
    change (x.1^2+x.2^2=(1:ℝ)^2) at hx
    change Complex.normSq (Complex.equivRealProdCLM.symm x)=1
    rw [←native_hofer_76_original_radiusSq_eq_complex x]
    change x.1^2+x.2^2=1
    simpa only [one_pow] using hx
  refine ⟨nativeHofer76RealNormalize p d β,nativeHofer76RealDenormalize p d β,
    h₁,h₂,h₃,h₁',h₂',h₃',hK,hO,hC,hF,?_,?_⟩
  · have hM := native_hofer_76_actual_complex_normalize_is_nonsingular_holomorphic_mobius hp hd β
    unfold NativeHofer76ActualMobiusOnClosedDisk at hM
    unfold rawComplexFractionWithNonzeroDerivative
    simp only [nativeHofer76RealNormalize,ContinuousLinearEquiv.symm_apply_apply]
    simpa only [Complex.normSq_apply] using hM
  · have hM := native_hofer_76_actual_complex_denormalize_is_nonsingular_holomorphic_mobius hp hd β
    unfold NativeHofer76ActualMobiusOnClosedDisk at hM
    unfold rawComplexFractionWithNonzeroDerivative
    simp only [nativeHofer76RealDenormalize,ContinuousLinearEquiv.symm_apply_apply]
    simpa only [Complex.normSq_apply] using hM

theorem rawHoferEq76OriginalCompositionHitsTheGivenLeaves
    {M : Type*} (u : RawP→M) (L₁ L₂ L₃ : Set M) (x y z : RawP)
    (hx : x∈rawCircle) (hy : y∈rawCircle) (hz : z∈rawCircle) (hccw : rawCCW x y z)
    (h₁ : u x∈L₁) (h₂ : u y∈L₂) (h₃ : u z∈L₃) :
    ∃ φ : RawP→RawP,
      (∃ e : rawClosed≃ₜ rawClosed,∀ v : rawClosed,(e v).val=φ v.val) ∧
      (∃ e : rawCircle≃ₜ rawCircle,∀ v : rawCircle,(e v).val=φ v.val) ∧
      rawComplexFractionWithNonzeroDerivative (fun w=>
        Complex.equivRealProdCLM.symm (φ (Complex.equivRealProdCLM w))) ∧
      (u∘φ) (1,0)∈L₁ ∧ (u∘φ) (0,1)∈L₂ ∧ (u∘φ) (-1,0)∈L₃ := by
  obtain ⟨_,G,_,_,_,hX,hY,hZ,⟨eK,_,hK⟩,_,⟨eC,_,hC⟩,_,_,hG⟩ :=
    rawHoferEq76ActualThreeCCWMarksNormalizeBothWaysByTrueDiskAutomorphisms x y z hx hy hz hccw
  refine ⟨G,⟨eK.symm,hK⟩,⟨eC.symm,hC⟩,hG,?_,?_,?_⟩
  · rw [Function.comp_apply,hX]
    exact h₁
  · rw [Function.comp_apply,hY]
    exact h₂
  · rw [Function.comp_apply,hZ]
    exact h₃

#print axioms rawHoferEq76ActualThreeCCWMarksNormalizeBothWaysByTrueDiskAutomorphisms
#print axioms rawHoferEq76OriginalCompositionHitsTheGivenLeaves
