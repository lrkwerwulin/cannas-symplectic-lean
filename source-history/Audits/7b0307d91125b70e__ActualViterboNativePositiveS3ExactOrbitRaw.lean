import CannasHarness.Chapter11ViterboActualPositiveS3AnalyticBridge

open Set Function Filter Topology
open scoped ContDiff Manifold NNReal RealInnerProductSpace
open CannasHarness.Smooth
open Ch11ActualStandardS3Radial Ch11ActualPositiveSphereRadialGraph
open Ch10GrayNativeContactCoordinates Ch27NativePullback
open Ch11ViterboActualR4ComplexStructure Ch11ViterboActualPositiveS3AnalyticBridge
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate

theorem auditActualS3DualCompactnessAndExactEnergyOrbit
    (f : NativeWeinsteinS3→ℝ) (hf : ContMDiff (𝓘(ℝ,E₃)) (𝓘(ℝ,ℝ)) ∞ f)
    (hfpos : ∀q,0<f q) (R : SmoothVectorField E₃ NativeWeinsteinS3)
    (hR : IsReebVectorField (fun q=>f q•actualWeinsteinStandardAlphaS3 q) R)
    (T : ℝ) (hT : 0<T) :
    ∃ (r : NativeWeinsteinS3→ℝ) (H : E₄→ℝ) (k : ℝ≥0),
      let X := ActualViterboLpForcing E₄ T
      let Ψ := actualViterboNativeDualAction actualViterboStandardJ (k:ℝ) T hT.le
        (actualViterboFenchelDual k H)
      let M := actualViterboPeriodicInverse actualViterboStandardJ (k:ℝ) T
      {x : E₄ | H x=1}=range (actualWeinsteinSphereRadialGraph r) ∧
      (∀ u : ℕ→X,Tendsto (fun n=>fderiv ℝ Ψ (u n)) atTop (𝓝 0) →
        ∃ z : X,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 z) ∧ fderiv ℝ Ψ z=0) ∧
      ∀ u : X,fderiv ℝ Ψ u=0→H (M u 0)=1→
        ∃ γ : ℝ→NativeWeinsteinS3,ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,E₃)) ∞ γ ∧
          Periodic γ T ∧ EqOn (actualWeinsteinSphereRadialGraph r∘γ) (M u) (Icc 0 T) ∧
          ∀ t,mfderiv (𝓘(ℝ,ℝ)) (𝓘(ℝ,E₃)) γ t (1:ℝ)=R.atPoint (γ t) :=
  actual_viterbo_positive_S3_native_dual_problem f hf hfpos R hR T hT

#print axioms auditActualS3DualCompactnessAndExactEnergyOrbit
