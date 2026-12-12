import CannasHarness.Chapter11ViterboActualPositiveStandardS3ClosedOrbit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Function
open scoped Manifold ContDiff
open CannasHarness.Smooth
open Ch11ActualStandardS3Radial Ch11ActualPositiveSphereRadialGraph
open Ch11ViterboActualPositiveStandardS3ClosedOrbit
open Ch11ViterboActualLinkedPositiveCritical Ch11ViterboActualCylindricalMinimax

local notation "IS" => 𝓘(ℝ,E₃)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem auditActualPositiveConformalS3NonconstantClosedReebOrbit
    (f : NativeWeinsteinS3→ℝ) (hf : ContMDiff IS IR ∞ f) (hfpos : ∀q,0<f q)
    (R : SmoothVectorField E₃ NativeWeinsteinS3)
    (hR : IsReebVectorField (fun q=>f q•actualWeinsteinStandardAlphaS3 q) R) :
    ∃ (P : ℝ) (γ : ℝ→NativeWeinsteinS3),
      0<P ∧ ContMDiff IR IS ∞ γ ∧ Periodic γ P ∧
      (∀t,mfderiv IR IS γ t (1:ℝ)=R.atPoint (γ t)) ∧ ∃t,γ t≠γ 0 := by
  obtain ⟨P,γ,hP,hγ,hPer,hDer⟩ :=
    actual_viterbo_positive_conformal_standard_S3_closed_reeb_orbit f hf hfpos R hR
  refine ⟨P,γ,hP,hγ,hPer,hDer,?_⟩
  by_contra! h
  have he : γ=(fun _ : ℝ=>γ 0) := funext h
  have hd : (mfderiv IR IS γ (0:ℝ) : ℝ→L[ℝ]E₃)=0 := by
    rw [he,mfderiv_const]
  have hz : mfderiv IR IS γ 0 (1:ℝ)=0 :=
    congrArg (fun D : ℝ→L[ℝ]E₃=>D 1) hd
  have hR0 : R.atPoint (γ 0)=0 := (hDer 0).symm.trans hz
  let α : Form E₃ NativeWeinsteinS3 1 := fun q=>f q•actualWeinsteinStandardAlphaS3 q
  have hA : Form.eval₁ α (γ 0) (R.atPoint (γ 0))=1 := (hR (γ 0)).1
  rw [hR0] at hA
  let v : Fin 1→TangentSpace IS (γ 0) := ![0]
  have hZ : α (γ 0) v=0 := (α (γ 0)).map_coord_zero 0 (by rfl)
  change α (γ 0) v=1 at hA
  rw [hZ] at hA
  exact (zero_ne_one : (0:ℝ)≠1) hA

#print axioms auditActualPositiveConformalS3NonconstantClosedReebOrbit
#print axioms actual_viterbo_locally_flat_native_dual_positive_critical
#print axioms actual_viterbo_negative_boundary_positive_sphere_critical

