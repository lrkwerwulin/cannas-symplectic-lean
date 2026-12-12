import CannasHarness.Chapter11HoferNativeCutoffEnergy

/-! Local zero-energy rigidity, not the existence of a holomorphic
plane or a positive-period Reeb orbit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

private theorem domainBasis_linear_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : P→L[ℝ]V)
    (hs : L domainS=0) (ht : L domainT=0) : L=0 := by
  apply ContinuousLinearMap.ext
  intro v
  change L v=0
  have hv : v.1 • domainS + v.2 • domainT = v := by
    apply Prod.ext
    · change v.1 * 1 + v.2 * 0 = v.1
      simp
    · change v.1 * 0 + v.2 * 1 = v.2
      simp
  rw [← hv, map_add, map_smul, map_smul, hs, ht, smul_zero, smul_zero, add_zero]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- A strictly increasing positive cutoff and strict contact-plane
tameness make zero true energy density force both actual derivatives
of the cylindrical holomorphic map to vanish at that point. -/
theorem actual_hofer_density_zero_derivatives
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : E→E) (u : P→M)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U)
    (a : P→ℝ) (φ : ℝ→ℝ) (z : P) (hz : z∈U)
    (ha : DifferentiableAt ℝ a z) (hφ : DifferentiableAt ℝ φ (a z))
    (hCR : CylindricalCRAt α R J u a z)
    (hφ0 : 0<φ (a z)) (hφd : 0<deriv φ (a z)) (hJ0 : J 0=0)
    (hJ : ∀ v : E, Form.eval₁ α (u z) v=0 → v≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) (u z) v (J v))
    (hZero : actualHoferDensity α u a φ z = 0) :
    fderiv ℝ a z = 0 ∧ mfderiv IP IE u z = 0 := by
  let D : P→L[ℝ]E := mfderiv IP IE u z
  let X := fderiv ℝ a z domainS
  let Y := fderiv ℝ a z domainT
  let π := reebProjection α R (u z)
  let v := π (D domainS)
  let Q : ℝ := Form.eval₂ (Form.exteriorDerivative α) (u z) v (J v)
  have hvα : Form.eval₁ α (u z) v = 0 :=
    reebProjection_in_contact_plane α R hR _ _
  have hQ : 0≤Q := by
    by_cases hv : v=0
    · have hQV : Q=0 := by
        change Form.eval₂ (Form.exteriorDerivative α) (u z) v (J v) = 0
        rw [hv]
        let B : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α (u z)
        change B ![0,J 0]=0
        exact B.map_coord_zero 0 (show (![0,J 0] : Fin 2→E) 0=0 from rfl)
      exact hQV.ge
    · exact (hJ v hvα hv).le
  have h := actual_hofer_density_identity α hα R hR J u hU hu a φ z hz ha hφ hCR
  rw [hZero] at h
  change 0=deriv φ (a z)*(X^2+Y^2)+φ (a z)*Q at h
  have hA : 0≤deriv φ (a z)*(X^2+Y^2) := mul_nonneg hφd.le
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hB : 0≤φ (a z)*Q := mul_nonneg hφ0.le hQ
  have hA0 : deriv φ (a z)*(X^2+Y^2)=0 := by linarith
  have hB0 : φ (a z)*Q=0 := by linarith
  have hsum : X^2+Y^2=0 := (mul_eq_zero.mp hA0).resolve_left hφd.ne'
  have hx : X=0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg Y]) (sq_nonneg X))
  have hy : Y=0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg X]) (sq_nonneg Y))
  have hQ0 : Q=0 := (mul_eq_zero.mp hB0).resolve_left hφ0.ne'
  have hv : v=0 := by
    by_contra hn
    exact (hJ v hvα hn).ne' hQ0
  have hαT : Form.eval₁ α (u z) (D domainT)=0 := hCR.real_s.symm.trans hx
  have hY : Y = -Form.eval₁ α (u z) (D domainS) := hCR.real_t
  have hαS : Form.eval₁ α (u z) (D domainS)=0 :=
    neg_eq_zero.mp (hY.symm.trans hy)
  have hDS : D domainS=0 := by
    have hP : π (D domainS)=D domainS := by
      unfold π
      rw [reebProjection_apply, hαS, zero_smul, sub_zero]
    exact hP.symm.trans hv
  have hPT : π (D domainT)=0 := by
    have he : π (D domainT) = J v := hCR.horizontal_t
    rw [he,hv,hJ0]
  have hDT : D domainT=0 := by
    have hP : π (D domainT)=D domainT := by
      unfold π
      rw [reebProjection_apply, hαT, zero_smul, sub_zero]
    exact hP.symm.trans hPT
  exact ⟨domainBasis_linear_zero _ hx hy, domainBasis_linear_zero D hDS hDT⟩

#print axioms actual_hofer_density_zero_derivatives
end CannasHarness.Smooth.Ch11HoferEnergy
