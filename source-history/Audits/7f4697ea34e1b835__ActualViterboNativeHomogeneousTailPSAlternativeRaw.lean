import CannasHarness.Chapter11ViterboActualHomogeneousTailAlternative

open Set Function Filter Topology
open scoped ContDiff Manifold NNReal
open CannasHarness.Smooth
open Ch11ActualStandardS3Radial Ch10GrayNativeContactCoordinates Ch27NativePullback
open Ch11ViterboActualFlatGaugeHamiltonian Ch11ViterboActualR4ComplexStructure
open Ch11ViterboActualNativeDualAction Ch11ViterboActualPeriodicLpRepresentative
open Ch11ViterboActualSmoothPeriodicInverse Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualHomogeneousTailAlternative

theorem auditActualNonlinearTailCompactnessOrOriginalOrbit
    (f : NativeWeinsteinS3→ℝ) (hf : ContMDiff (𝓘(ℝ,E₃)) (𝓘(ℝ,ℝ)) ∞ f)
    (hfpos : ∀q,0<f q) (R : SmoothVectorField E₃ NativeWeinsteinS3)
    (hR : IsReebVectorField (fun q=>f q•actualWeinsteinStandardAlphaS3 q) R)
    (a : ℝ) (ha : 0<a) (T : ℝ) (hT : 0<T) :
    ∃ (r : NativeWeinsteinS3→ℝ) (k : ℝ≥0),
      let X := ActualViterboLpForcing E₄ T
      let H := actualViterboFlatGaugeHamiltonian r a
      let Ψ := actualViterboNativeDualAction actualViterboStandardJ (k:ℝ) T hT.le
        (actualViterboFenchelDual k H)
      let M := actualViterboPeriodicInverse actualViterboStandardJ (k:ℝ) T
      let ReebOrbit : Prop := ∃ (P : ℝ) (γ : ℝ→NativeWeinsteinS3),
        0<P ∧ ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,E₃)) ∞ γ ∧ Periodic γ P ∧
          ∀t,mfderiv (𝓘(ℝ,ℝ)) (𝓘(ℝ,E₃)) γ t (1:ℝ)=R.atPoint (γ t)
      (∀q,r q^2=f q) ∧
      (ReebOrbit ∨
        ((∀ u : ℕ→X,Tendsto (fun n=>fderiv ℝ Ψ (u n)) atTop (𝓝 0) →
          ∃ x : X,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 x) ∧ fderiv ℝ Ψ x=0) ∧
        (∀ u : X,fderiv ℝ Ψ u=0→ (∃t∈Icc (0:ℝ) T,M u t≠M u 0)→ReebOrbit))) :=
  actual_viterbo_positive_S3_flat_gauge_compactness_alternative f hf hfpos R hR a ha T hT

#print axioms auditActualNonlinearTailCompactnessOrOriginalOrbit
