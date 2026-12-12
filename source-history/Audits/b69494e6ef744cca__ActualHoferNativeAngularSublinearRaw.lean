import CannasHarness.Chapter11HoferNativeAngularSublinearAsymptotics

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
namespace ActualHoferNativeAngularSublinearRaw

private theorem fourth_root_cube_eq_three_quarters {x : ℝ} (hx : 0≤x) :
    (nativeFourthRoot x)^3=x^(3/4:ℝ) := by
  calc
    _=((x^(1/2:ℝ))^(1/2:ℝ))^3 := by simp only [nativeFourthRoot,Real.sqrt_eq_rpow]
    _=((x^(1/2:ℝ))^(1/2:ℝ))^(3:ℝ) := (Real.rpow_natCast _ 3).symm
    _=_ := by
      rw [←Real.rpow_mul hx (1/2) (1/2),←Real.rpow_mul hx]
      norm_num

theorem literal_finite_hofer_positive_end_has_true_sublinear_angular_variation
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t)) :
    let H := fun z : ℝ×ℝ=>
      let v := reebProjection α R (F.u z) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u z (1,0))
      Form.eval₂ (Form.exteriorDerivative α) (F.u z) v (J (F.u z) v)
    ∃ (L : ℝ) (s : ℕ→ℝ),0<L ∧ (∀ n,0<s n) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun r : ℝ=>∫ t in (0:ℝ)..1,
        Form.eval₁ α (F.u (r,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (r,t) (0,1))) atTop (𝓝 L) ∧
      Tendsto (fun r : ℝ=>(∫ t in (0:ℝ)..1,F.a (r,t))/r) atTop (𝓝 L) ∧
      Tendsto (fun n=>∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (H (s n,t))) atTop (𝓝 0) ∧
      TendstoUniformlyOn
        (fun n t=>(F.a (s n,t)-(∫ u in (0:ℝ)..1,F.a (s n,u)))/(s n)^(3/4:ℝ))
        (fun _ : ℝ=>0) atTop (Icc (0:ℝ) 1) := by
  obtain ⟨L,s,hL,hs0,hs,hA,hm,hH,_,hU⟩ :=
    actual_finite_hofer_positive_end_angular_variation_littleO_three_quarters_on_late_slices
      α hα R hR J F hJ hSeam hE hEscape
  refine ⟨L,s,hL,hs0,hs,hA,hm,hH,hU.congr ?_⟩
  apply Eventually.of_forall
  intro n t _
  show (F.a (s n,t)-nativeHalfLongitudinalMean F.a (s n))/(nativeFourthRoot (s n))^3 =
    (F.a (s n,t)-nativeHalfLongitudinalMean F.a (s n))/(s n)^(3/4:ℝ)
  rw [fourth_root_cube_eq_three_quarters (hs0 n).le]

#print axioms literal_finite_hofer_positive_end_has_true_sublinear_angular_variation
end ActualHoferNativeAngularSublinearRaw
