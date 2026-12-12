import CannasHarness.Chapter11ViterboActualExactEnergyReeb
import CannasHarness.Chapter11ViterboActualNativePalaisSmale

/-! Assemble the verified analytic route on the actual positive
conformal S³. This constructs the dual-action problem, proves its
native Palais–Smale compactness, and translates a true unit-energy
critical point to a same-period Reeb orbit of the exact input form.
It does not supply a unit-energy critical point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold NNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualPositiveS3AnalyticBridge
open Ch11ActualStandardS3Radial Ch11ActualPositiveSphereRadialGraph Ch11ActualRadialLiouville
  Ch11ViterboActualExactEnergyReeb Ch11ViterboActualR4ComplexStructure
  Ch11ViterboActualContactLevelHamiltonian Ch11ViterboActualNativePalaisSmale
  Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualNativeDualAction
  Ch11ViterboActualSmoothPeriodicInverse
  Ch11ViterboActualFenchelConjugate Ch11ViterboActualFenchelHamiltonianCorrespondence
  Ch10GrayNativeContactCoordinates Ch27NativePullback
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "J" => actualViterboStandardJ

theorem actual_viterbo_positive_S3_native_dual_problem
    (f : NativeWeinsteinS3→ℝ) (hf : ContMDiff IS IR ∞ f) (hfpos : ∀q,0<f q)
    (R : SmoothVectorField E₃ NativeWeinsteinS3)
    (hR : IsReebVectorField (fun q=>f q•actualWeinsteinStandardAlphaS3 q) R)
    (T : ℝ) (hT : 0<T) :
    ∃ (r : NativeWeinsteinS3→ℝ) (H : E₄→ℝ) (k : ℝ≥0),
      let X := ActualViterboLpForcing E₄ T
      let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)
      {x : E₄ | H x=1}=range (actualWeinsteinSphereRadialGraph r) ∧
      (∀ u : ℕ→X,Tendsto (fun n=>fderiv ℝ Ψ (u n)) atTop (𝓝 0) →
        ∃ z : X,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 z) ∧ fderiv ℝ Ψ z=0) ∧
      (∀ u : X,fderiv ℝ Ψ u=0→H (actualViterboPeriodicInverse J (k:ℝ) T u 0)=1→
        ∃ γ : ℝ→NativeWeinsteinS3,ContMDiff IR IS ∞ γ ∧ Periodic γ T ∧
          EqOn (actualWeinsteinSphereRadialGraph r∘γ)
            (actualViterboPeriodicInverse J (k:ℝ) T u) (Icc 0 T) ∧
          ∀t,mfderiv IR IS γ t (1:ℝ)=R.atPoint (γ t)) := by
  obtain ⟨r,hr,hrpos,_,_,_,_,hAlpha,_⟩ := actual_weinstein_S3_conformal_contact_type f hf hfpos
  obtain ⟨_,H,p,ell,L,k,B,_,_,_,hLev,hH,_,_,hp,hNorm,hL,hBk,hA,hB,hn,hnEll⟩ :=
    actual_viterbo_exact_contact_level_hamiltonian r hrpos hr T hT
  have hR' : IsReebVectorField
    (Form.pullback (E:=E₃) (actualWeinsteinSphereRadialGraph r)
      (actualWeinsteinLiouville actualWeinsteinOmegaR4)) R := by rwa [hAlpha]
  refine ⟨r,H,k,hLev,?_,?_⟩
  · intro u hu
    obtain ⟨z,σ,hσ,hz,hc,_,_⟩ := actual_viterbo_fenchel_native_palais_smale J
      actual_viterbo_standard_J_square actual_viterbo_standard_J_norm hBk T hT.le hn
      H p hp hL ell B hA hnEll hB u hu
    exact ⟨z,σ,hσ,hz,hc⟩
  · intro u hu h₀
    have hx := actual_viterbo_constructed_fenchel_critical_to_hamiltonian J
      actual_viterbo_standard_J_square actual_viterbo_standard_J_norm hBk T hT.le hn
      H p hp hL u hu
    exact actual_viterbo_R4_exact_energy_periodic_reeb r hr hrpos R hR' H p hH hp hLev hNorm
      T hT _ hx h₀

#print axioms actual_viterbo_positive_S3_native_dual_problem
end CannasHarness.Smooth.Ch11ViterboActualPositiveS3AnalyticBridge
