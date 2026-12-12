import CannasHarness.Chapter11ViterboActualFlatGaugeOrbitNormalization

/-! Every genuinely nonconstant periodic solution of the actual
flat-profile Hamiltonian produces a Reeb orbit of the original
positive conformal standard sphere form, with no supplied energy. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Manifold RealInnerProductSpace NNReal

namespace CannasHarness.Smooth.Ch11ViterboActualFlatProfileReeb
open Ch11ActualStandardS3Radial Ch11ActualPositiveSphereRadialGraph
  Ch11ActualRadialLiouville Ch11ViterboActualR4ComplexStructure
  Ch11ViterboActualExactEnergyReeb Ch11ViterboActualFlatGaugeOrbitNormalization
  Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualSphereGauge
  Ch11ViterboActualHomogeneousGaugeGradient Ch11ViterboActualFlatGaugeHamiltonian
  Ch11ViterboActualContactLevelHamiltonian Ch10GrayNativeContactCoordinates Ch27NativePullback
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "J" => actualViterboStandardJ

theorem actual_viterbo_nonconstant_flat_gauge_periodic_to_reeb
    (r : NativeWeinsteinS3→ℝ) (hr : ContMDiff IS IR ∞ r) (hrpos : ∀q,0<r q)
    (R : SmoothVectorField E₃ NativeWeinsteinS3)
    (hR : IsReebVectorField
      (Form.pullback (E:=E₃) (actualWeinsteinSphereRadialGraph r)
        (actualWeinsteinLiouville actualWeinsteinOmegaR4)) R)
    (a : ℝ) (ha : 0<a) (T : ℝ) (hT : 0<T) (x : ℝ→E₄)
    (hx : ActualViterboHamiltonianCurve (fun v=>J (actualViterboFlatGaugeGradient r a v)) T x)
    (hNon : ∃t∈Icc (0:ℝ) T,x t≠x 0) :
    ∃ (T' : ℝ) (γ : ℝ→NativeWeinsteinS3),0<T' ∧ ContMDiff IR IS ∞ γ ∧ Periodic γ T' ∧
      ∀t,mfderiv IR IS γ t (1:ℝ)=R.atPoint (γ t) := by
  obtain ⟨τ,y,hτ,hP,hY,hG,hYD⟩ := actual_viterbo_flat_gauge_periodic_orbit_normalize
    r hr hrpos a ha T hT x hx hNon
  obtain ⟨U,H,p,_,_,_,_,hU,hGU,hEq,hLev,hH,_,_,hD,hRNorm,_,_,_,_,_,_⟩ :=
    actual_viterbo_exact_contact_level_hamiltonian r hrpos hr τ hτ
  let q := actualViterboGaugeGradient r
  let ρ := actualViterboSphereGauge r
  have hyGrp (t : ℝ) : y t∈range (actualWeinsteinSphereRadialGraph r) := by
    rw [←actual_viterbo_gauge_one_level_eq_graph r hrpos]
    exact hG t
  have hY0 : H (y 0)=1 := by
    have hh := hyGrp 0
    rw [←hLev] at hh
    exact hh
  have hGrad (t : ℝ) : p (y t)=q (y t) := by
    have hy := hGU (hyGrp t)
    have hNear : H=ᶠ[𝓝 (y t)]ρ := Filter.mem_of_superset (hU.mem_nhds hy) fun _ hz=>hEq hz
    have hDq := actual_viterbo_gauge_hasFDerivAt_gradient r hrpos hr (y t)
    apply (InnerProductSpace.toDual ℝ E₄).injective
    change innerSL ℝ (p (y t))=innerSL ℝ (q (y t))
    rw [←(hD (y t)).fderiv,←hDq.fderiv,hNear.fderiv_eq]
  have hyD : ActualViterboHamiltonianCurve (fun v=>J (p v)) τ y := by
    refine ⟨hY.continuous.continuousOn,?_,?_⟩
    · simpa only [zero_add] using hP 0
    · intro t _
      change HasDerivAt y (J (p (y t))) t
      rw [hGrad]
      exact hYD t
  obtain ⟨γ,hγ,hγP,_,hγD⟩ :=
    actual_viterbo_R4_exact_energy_periodic_reeb r hr hrpos R hR H p hH hD hLev hRNorm
      τ hτ y hyD hY0
  exact ⟨τ,γ,hτ,hγ,hγP,hγD⟩

theorem actual_viterbo_positive_S3_nonconstant_profile_to_reeb
    (f : NativeWeinsteinS3→ℝ) (hf : ContMDiff IS IR ∞ f) (hfpos : ∀q,0<f q) :
    ∃ r : NativeWeinsteinS3→ℝ,(∀q,r q^2=f q) ∧
      ∀ (R : SmoothVectorField E₃ NativeWeinsteinS3),
        IsReebVectorField (fun q=>f q•actualWeinsteinStandardAlphaS3 q) R →
        ∀ (a T : ℝ),0<a→0<T→∀ x : ℝ→E₄,
          ActualViterboHamiltonianCurve (fun v=>J (actualViterboFlatGaugeGradient r a v)) T x →
          (∃ t∈Icc (0:ℝ) T,x t≠x 0) →
          ∃ (T' : ℝ) (γ : ℝ→NativeWeinsteinS3),0<T' ∧ ContMDiff IR IS ∞ γ ∧ Periodic γ T' ∧
            ∀t,mfderiv IR IS γ t (1:ℝ)=R.atPoint (γ t) := by
  obtain ⟨r,hr,hrpos,hSq,_,_,_,hAlpha,_⟩ := actual_weinstein_S3_conformal_contact_type f hf hfpos
  refine ⟨r,hSq,?_⟩
  intro R hR a T ha hT x hx hNon
  exact actual_viterbo_nonconstant_flat_gauge_periodic_to_reeb r hr hrpos R
    (by rwa [hAlpha]) a ha T hT x hx hNon

#print axioms actual_viterbo_nonconstant_flat_gauge_periodic_to_reeb
#print axioms actual_viterbo_positive_S3_nonconstant_profile_to_reeb
end CannasHarness.Smooth.Ch11ViterboActualFlatProfileReeb
