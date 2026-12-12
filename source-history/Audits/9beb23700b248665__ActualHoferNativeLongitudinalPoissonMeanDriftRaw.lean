import CannasHarness.Chapter11HoferNativeLongitudinalMeanDrift

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
namespace ActualHoferNativeLongitudinalPoissonMeanDriftRaw

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem literal_hofer_cylinder_scalar_Poisson_equation
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (z : ℝ×ℝ) (hz : 0<z.1) :
    fderiv ℝ (fun x : ℝ×ℝ=>fderiv ℝ F.a x (1,0)) z (1,0) +
      fderiv ℝ (fun x : ℝ×ℝ=>fderiv ℝ F.a x (0,1)) z (0,1) =
      let v := reebProjection α R (F.u z) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u z (1,0))
      Form.eval₂ (Form.exteriorDerivative α) (F.u z) v (J (F.u z) v) :=
  actual_hofer_longitudinal_poisson_eq_horizontal_density α hα R hR J F z ⟨hz,mem_univ z.2⟩

theorem literal_hofer_periodic_mean_has_actual_horizontal_second_derivative
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0)) (s : ℝ) (hs : 0<s) :
    deriv (deriv (fun q : ℝ=>∫ t in (0:ℝ)..1,F.a (q,t))) s=
      ∫ t in (0:ℝ)..1,
        let v := reebProjection α R (F.u (s,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s,t) (1,0))
        Form.eval₂ (Form.exteriorDerivative α) (F.u (s,t)) v (J (F.u (s,t)) v) :=
  actual_hofer_mean_second_derivative_eq_horizontal_slice α hα R hR J F hSeam s hs

theorem literal_hofer_finite_energy_mean_drift_is_exact_tail_loss
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞)) :
    let m := fun s : ℝ=>∫ t in (0:ℝ)..1,F.a (s,t)
    let A := fun s : ℝ=>∫ t in (0:ℝ)..1,
      Form.eval₁ α (F.u (s,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (s,t) (0,1))
    let H := fun z : ℝ×ℝ=>
      let v := reebProjection α R (F.u z) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u z (1,0))
      Form.eval₂ (Form.exteriorDerivative α) (F.u z) v (J (F.u z) v)
    let tail := fun r : ℝ=>(∫⁻ z in (Ioi r ×ˢ Ioc (0:ℝ) 1), ENNReal.ofReal (H z)
      ∂(volume.prod volume)).toReal
    ∃ L : ℝ, Tendsto A atTop (𝓝 L) ∧
      Tendsto (fun s : ℝ=>m s/s) atTop (𝓝 L) ∧
      AntitoneOn (fun s : ℝ=>m s-L*s) (Ioi (0:ℝ)) ∧
      ∀ r>0,∀ s≥r,
        let loss := (m r-L*r)-(m s-L*s)
        loss=(∫ q in r..s,tail q) ∧ 0≤loss ∧ loss≤(s-r)*tail r :=
  actual_finite_hofer_mean_drift_and_tail_loss α hα R hR J F hJ hSeam hE

#print axioms literal_hofer_cylinder_scalar_Poisson_equation
#print axioms literal_hofer_periodic_mean_has_actual_horizontal_second_derivative
#print axioms literal_hofer_finite_energy_mean_drift_is_exact_tail_loss
end ActualHoferNativeLongitudinalPoissonMeanDriftRaw
