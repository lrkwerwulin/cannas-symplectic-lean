import CannasHarness.Chapter11ViterboActualFlatProfileReeb

open Set Function
open scoped ContDiff Manifold
open CannasHarness.Smooth
open Ch11ActualStandardS3Radial Ch10GrayNativeContactCoordinates Ch27NativePullback
open Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualR4ComplexStructure
open Ch11ViterboActualFlatGaugeHamiltonian Ch11ViterboActualFlatProfileReeb

theorem auditActualNonconstantProfileImpliesOriginalReeb
    (f : NativeWeinsteinS3→ℝ) (hf : ContMDiff (𝓘(ℝ,E₃)) (𝓘(ℝ,ℝ)) ∞ f)
    (hfpos : ∀q,0<f q) :
    ∃ r : NativeWeinsteinS3→ℝ,(∀q,r q^2=f q) ∧
      ∀ (R : SmoothVectorField E₃ NativeWeinsteinS3),
        IsReebVectorField (fun q=>f q•actualWeinsteinStandardAlphaS3 q) R →
        ∀ (a T : ℝ),0<a→0<T→∀ x : ℝ→E₄,
          ActualViterboHamiltonianCurve
            (fun v=>actualViterboStandardJ (actualViterboFlatGaugeGradient r a v)) T x →
          (∃ t∈Icc (0:ℝ) T,x t≠x 0) →
          ∃ (P : ℝ) (γ : ℝ→NativeWeinsteinS3),0<P ∧
            ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,E₃)) ∞ γ ∧ Periodic γ P ∧
            ∀t,mfderiv (𝓘(ℝ,ℝ)) (𝓘(ℝ,E₃)) γ t (1:ℝ)=R.atPoint (γ t) :=
  actual_viterbo_positive_S3_nonconstant_profile_to_reeb f hf hfpos

#print axioms auditActualNonconstantProfileImpliesOriginalReeb
