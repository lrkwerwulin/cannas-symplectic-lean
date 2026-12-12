import CannasHarness.Chapter11ActualStandardS3Radial

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth
open Ch11ActualStandardS3Radial Ch11ActualPositiveSphereRadialGraph Ch11ActualRadialLiouville
theorem ActualS3StandardConformalRadialContactTypeRaw
    (f : NativeWeinsteinS3→ℝ) (hf : ContMDiff 𝓘(ℝ,E₃) 𝓘(ℝ,ℝ) ∞ f) (hp : ∀p,0<f p) :
    ∃ r : NativeWeinsteinS3→ℝ,ContMDiff 𝓘(ℝ,E₃) 𝓘(ℝ,ℝ) ∞ r ∧
      (∀p,0<r p) ∧ (∀p,r p^2=f p) ∧
      IsCompact (range (fun p=>r p • (p.val : E₄))) ∧
      IsClosedEmbedding (fun p=>r p • (p.val : E₄)) ∧
      (∀ p,(1/2:ℝ) • (r p • p.val)∉LinearMap.range
        (mfderiv 𝓘(ℝ,E₃) 𝓘(ℝ,E₄) (fun p : NativeWeinsteinS3=>r p • p.val) p).toLinearMap) ∧
      Form.pullback (E:=E₃) (fun p : NativeWeinsteinS3=>r p • (p.val : E₄))
        (actualWeinsteinLiouville actualWeinsteinOmegaR4)=
        (fun p=>f p • actualWeinsteinStandardAlphaS3 p) ∧
      Form.IsContactForm (fun p=>f p • actualWeinsteinStandardAlphaS3 p) :=
  actual_weinstein_S3_conformal_contact_type f hf hp
theorem ActualR4StandardRadialPrimitiveRaw (p u v : E₄) :
    Form.eval₁ (actualWeinsteinLiouville actualWeinsteinOmegaR4) p v=
      (1/2:ℝ)*(p 0*v 1-p 1*v 0+p 2*v 3-p 3*v 2) ∧
    Form.eval₂ (Form.exteriorDerivative (actualWeinsteinLiouville actualWeinsteinOmegaR4)) p u v=
      u 0*v 1-v 0*u 1+u 2*v 3-v 2*u 3 := by
  refine ⟨actual_weinstein_standard_R4_potential_literal p v,?_⟩
  change Form.exteriorDerivative (actualWeinsteinLiouville actualWeinsteinOmegaR4) p ![u,v]=_
  rw [actual_weinstein_liouville_exterior]
  exact actual_weinstein_omega_R4_eval u v
#print axioms ActualS3StandardConformalRadialContactTypeRaw
#print axioms ActualR4StandardRadialPrimitiveRaw
end CannasHarness.Smooth

