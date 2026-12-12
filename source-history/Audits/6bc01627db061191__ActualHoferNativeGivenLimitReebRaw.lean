import CannasHarness.Chapter11HoferNativeGivenAsymptoticReebOrbit

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter Function Manifold MeasureTheory CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy CannasHarness.Smooth.Ch11HoferSliceLimit

/-- Genuine native tangent-bundle convergence and positive actual
longitudinal speed are explicit inputs. The output is a true
normalized periodic trajectory at the actual integrated speed. -/
theorem actual_hofer_given_finite_energy_native_limit_reeb_raw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (u : ℝ×ℝ→M) (a : ℝ×ℝ→ℝ)
    (hu : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) ∞ u (Ioi (0:ℝ) ×ˢ (univ:Set ℝ)))
    (ha : ContDiffOn ℝ ∞ a (Ioi (0:ℝ) ×ˢ (univ:Set ℝ)))
    (hCR : ∀ z∈(Ioi (0:ℝ) ×ˢ (univ:Set ℝ)), CylindricalCRAt α R (J (u z)) u a z)
    (hJ2 : ∀ p w, Form.eval₁ α p w=0 → J p (J p w)= -w)
    (hPos : ∀ p w, Form.eval₁ α p w=0 → w≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hQ : Continuous (nativeVerticalHorizontalQuadratic α R J))
    (hSeam : ∀ s>0, u (s,1)=u (s,0))
    (hE : actualOpenDomainHoferEnergy α u a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞))
    (γ : ℝ→M) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ)
    (hLim : ∀ t∈Icc (0:ℝ) 1,
      Tendsto (fun s : ℝ=>(⟨u (s,t),mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) u (s,t) (0,1)⟩ :
        TangentBundle 𝓘(ℝ,E) M)) atTop
        (𝓝 (⟨γ t,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1:ℝ)⟩ : TangentBundle 𝓘(ℝ,E) M)))
    (hSpeedC : ContinuousOn
      (fun t=>Form.eval₁ α (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1:ℝ))) (Icc (0:ℝ) 1))
    (hSpeed : ∀ t∈Icc (0:ℝ) 1, 0<Form.eval₁ α (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1:ℝ))) :
    ∃ η : ℝ→M, (0 < ∫ t in (0:ℝ)..1, Form.eval₁ α (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1:ℝ))) ∧
      IsMIntegralCurve (I:=𝓘(ℝ,E)) η R.atPoint ∧ Function.Periodic η
        (∫ t in (0:ℝ)..1, Form.eval₁ α (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1:ℝ))) ∧
      η 0=γ 0 ∧ (∃ t, η t≠η 0) ∧
      ∀ t∈Icc (0:ℝ) 1, γ t=η
        (∫ x in (0:ℝ)..t, Form.eval₁ α (γ x) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ x (1:ℝ))) := by
  exact actual_finite_energy_with_given_C1_end_yields_periodic_reeb α hα R hR J
    ⟨u,a,hu,ha,hCR⟩ hJ2 hPos hQ hSeam hE γ hγ hLim hSpeedC hSpeed

#print axioms actual_hofer_given_finite_energy_native_limit_reeb_raw
