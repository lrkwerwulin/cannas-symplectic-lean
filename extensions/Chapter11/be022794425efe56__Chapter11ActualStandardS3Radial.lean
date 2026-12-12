import CannasHarness.Chapter11ActualRadialContactType

/-! Literal standard symplectic tensor of the actual R^4 ambient
coordinate space, and actual contact-type realization of every smooth
positive standard-sphere conformal factor. This is the geometric
part of the S³ branch, not a closed-orbit existence theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Metric Topology Function Manifold ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ActualStandardS3Radial
open Ch11ActualPositiveSphereRadialGraph Ch11ActualRadialLiouville Ch11ActualRadialContactType
open Ch10GrayNativeContactCoordinates Ch16LocalExteriorCalculus Ch27NativePullback
abbrev E₄ := EuclideanSpace ℝ (Fin 4)
abbrev E₃ := EuclideanSpace ℝ (Fin 3)
abbrev NativeWeinsteinS3 := Metric.sphere (0:E₄) 1
instance weinstein_standard_sphere_dim : Fact (Module.finrank ℝ E₄=3+1) :=
  ⟨by simp [E₄]⟩

def actualCoordinateSlot (i : Fin 4) : E₄→L[ℝ]ℝ :=
  PiLp.proj (𝕜:=ℝ) (p:=2) (fun _ : Fin 4=>ℝ) i

def actualStandardR4Pair : E₄→L[ℝ] (E₄→L[ℝ]ℝ) :=
  (actualCoordinateSlot 0).smulRight (actualCoordinateSlot 1) +
    (actualCoordinateSlot 2).smulRight (actualCoordinateSlot 3)

def actualWeinsteinOmegaR4 : E₄ [⋀^Fin 2]→L[ℝ]ℝ :=
  alternatizeUncurryFin ((unbundleOne (E:=E₄)).symm.toContinuousLinearMap.comp actualStandardR4Pair)

theorem actual_weinstein_omega_R4_eval (u v : E₄) :
    actualWeinsteinOmegaR4 ![u,v]=u 0*v 1-v 0*u 1+u 2*v 3-v 2*u 3 := by
  rw [actualWeinsteinOmegaR4,alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth (![u,v] : Fin 2→E₄)=![v] := by
    funext i
    fin_cases i
    rfl
  have h₁ : (1 : Fin 2).removeNth (![u,v] : Fin 2→E₄)=![u] := by
    funext i
    fin_cases i
    rfl
  rw [h₀,h₁]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_zsmul,neg_zsmul,
    ContinuousLinearMap.comp_apply]
  change (unbundleOne.symm (actualStandardR4Pair u)) ![v]+
    (-(unbundleOne.symm (actualStandardR4Pair v)) ![u])=_
  rw [←unbundleOne_apply,←unbundleOne_apply,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  change (u 0*v 1+u 2*v 3)-(v 0*u 1+v 2*u 3)=_
  ring

theorem actual_weinstein_omega_R4_nondegenerate (u : E₄)
    (h : ∀v : E₄,actualWeinsteinOmegaR4 ![u,v]=0) : u=0 := by
  have e₀ := h (EuclideanSpace.single (1:Fin 4) (1:ℝ))
  have e₁ := h (EuclideanSpace.single (0:Fin 4) (1:ℝ))
  have e₂ := h (EuclideanSpace.single (3:Fin 4) (1:ℝ))
  have e₃ := h (EuclideanSpace.single (2:Fin 4) (1:ℝ))
  rw [actual_weinstein_omega_R4_eval] at e₀ e₁ e₂ e₃
  have h0 : u 0=0 := by simpa [PiLp.single_apply] using e₀
  have h1 : u 1=0 := by simpa [PiLp.single_apply] using e₁
  have h2 : u 2=0 := by simpa [PiLp.single_apply] using e₂
  have h3 : u 3=0 := by simpa [PiLp.single_apply] using e₃
  ext i
  fin_cases i <;> simpa only [PiLp.zero_apply] using ‹u _=0›

def actualWeinsteinSymplecticR4 : Form E₄ E₄ 2 := fun _=>actualWeinsteinOmegaR4

theorem actual_weinstein_R4_is_symplectic : Form.IsSymplectic actualWeinsteinSymplecticR4 := by
  have hS : Form.IsSmooth actualWeinsteinSymplecticR4 := by
    intro p
    rw [inChart_model]
    exact contDiffOn_const
  refine ⟨hS,native_closed_of_exterior_zero _ hS (fun p=>?_),
    fun _ u hu=>actual_weinstein_omega_R4_nondegenerate u hu⟩
  rw [exteriorDerivative_model]
  change alternatizeUncurryFin (fderiv ℝ (Function.const E₄ actualWeinsteinOmegaR4) p)=0
  rw [fderiv_const]
  exact (alternatizeUncurryFinCLM ℝ E₄ ℝ).map_zero

def actualWeinsteinStandardAlphaS3 : Form E₃ NativeWeinsteinS3 1 :=
  actualWeinsteinSphereContactPotential (n:=3) actualWeinsteinOmegaR4

theorem actual_weinstein_standard_R4_potential_literal (p v : E₄) :
    Form.eval₁ (actualWeinsteinLiouville actualWeinsteinOmegaR4) p v=
      (1/2:ℝ)*(p 0*v 1-p 1*v 0+p 2*v 3-p 3*v 2) := by
  rw [actual_weinstein_liouville_eval,actual_weinstein_omega_R4_eval]
  ring

/-- Every structural hypothesis in the contact-type radial realization
is supplied on the literal native sphere and symplectic R⁴. The
arbitrary factor is not assumed strictly convex, regular, or constant. -/
theorem actual_weinstein_S3_conformal_contact_type
    (f : NativeWeinsteinS3→ℝ)
    (hf : ContMDiff 𝓘(ℝ,E₃) 𝓘(ℝ,ℝ) ∞ f) (hp : ∀p,0<f p) :
    ∃ r : NativeWeinsteinS3→ℝ,ContMDiff 𝓘(ℝ,E₃) 𝓘(ℝ,ℝ) ∞ r ∧
      (∀p,0<r p) ∧ (∀p,r p^2=f p) ∧
      IsCompact (range (actualWeinsteinSphereRadialGraph r)) ∧
      IsClosedEmbedding (actualWeinsteinSphereRadialGraph r) ∧
      (∀ p,(1/2:ℝ) • actualWeinsteinSphereRadialGraph r p∉
        LinearMap.range (actualWeinsteinRadialPush (n:=3) r p).toLinearMap) ∧
      Form.pullback (E:=E₃) (actualWeinsteinSphereRadialGraph r) (actualWeinsteinLiouville actualWeinsteinOmegaR4)=
        (fun p=>f p • actualWeinsteinStandardAlphaS3 p) ∧
      Form.IsContactForm (fun p=>f p • actualWeinsteinStandardAlphaS3 p) := by
  obtain ⟨r,hr,hp',hSq,hComp,hEmb,hTrans,hEq⟩ :=
    exists_actual_positive_conformal_sphere_liouville_graph actualWeinsteinOmegaR4 f hf hp
  refine ⟨r,hr,hp',hSq,hComp,hEmb,hTrans,hEq,?_⟩
  exact hEq ▸ actual_weinstein_radial_contact_type actualWeinsteinOmegaR4
    actual_weinstein_omega_R4_nondegenerate r hr hp'

#print axioms actual_weinstein_omega_R4_eval
#print axioms actual_weinstein_omega_R4_nondegenerate
#print axioms actual_weinstein_R4_is_symplectic
#print axioms actual_weinstein_S3_conformal_contact_type
end CannasHarness.Smooth.Ch11ActualStandardS3Radial

