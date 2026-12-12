import CannasHarness.Chapter11ActualStandardS3Radial
import CannasHarness.Chapter11ActualClosedCharacteristicReeb
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! An actual ambient characteristic on the constructed standard R⁴
radial graph lifts to the original native S³, then becomes the actual
positive-period Reeb orbit. No inverse map, tangent comparison, or
chosen reparametrization is supplied. This is not Viterbo existence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology Metric Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ActualAmbientCharacteristicLift
open Ch11ActualStandardS3Radial Ch11ActualPositiveSphereRadialGraph
open Ch11ActualRadialLiouville Ch11ActualRadialContactType Ch11ActualReebCurveNormalization
open Ch11ActualClosedCharacteristicReeb Ch16LocalExteriorCalculus
local notation "IA" => 𝓘(ℝ,E₄)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IR" => 𝓘(ℝ,ℝ)

def actualWeinsteinUnitDirection (x : E₄) : E₄ := ‖x‖⁻¹ • x

theorem actual_weinstein_unit_direction_sphere (x : E₄) (hx : x≠0) :
    actualWeinsteinUnitDirection x∈Metric.sphere (0:E₄) 1 := by
  rw [mem_sphere_zero_iff_norm,actualWeinsteinUnitDirection,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem actual_weinstein_unit_direction_on_radial_graph (r : NativeWeinsteinS3→ℝ)
    (hp : ∀p,0<r p) (p : NativeWeinsteinS3) :
    actualWeinsteinUnitDirection (actualWeinsteinSphereRadialGraph r p)=p.val := by
  rw [actualWeinsteinUnitDirection,actual_weinstein_radial_graph_norm r hp,
    actualWeinsteinSphereRadialGraph,smul_smul,inv_mul_cancel₀ (hp p).ne',one_smul]

theorem actual_contDiff_curve_unit_direction (Γ : ℝ→E₄)
    (hΓ : ContDiff ℝ ∞ Γ) (hne : ∀t,Γ t≠0) :
    ContDiff ℝ ∞ (actualWeinsteinUnitDirection∘Γ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hS : ContDiffAt ℝ ∞ (norm : E₄→ℝ) (Γ t) := contDiffAt_norm ℝ (hne t)
  have hH := hΓ.contDiffAt (x:=t)
  have hN : ContDiffAt ℝ ∞ (fun s=>‖Γ s‖) t := hS.comp t hH
  exact (hN.inv (norm_ne_zero_iff.mpr (hne t))).smul hH

/-- A literal smooth regular closed ambient characteristic of the
true radial graph yields a literal smooth positive-period Reeb
curve on the original sphere with the same ambient image. -/
theorem actual_ambient_radial_closed_characteristic_to_S3_reeb
    (r : NativeWeinsteinS3→ℝ) (hr : ContMDiff IS IR ∞ r) (hp : ∀p,0<r p)
    (R : SmoothVectorField E₃ NativeWeinsteinS3)
    (hR : IsReebVectorField
      (Form.pullback (E:=E₃) (actualWeinsteinSphereRadialGraph r)
        (actualWeinsteinLiouville actualWeinsteinOmegaR4)) R)
    (Γ : ℝ→E₄) (hΓ : ContDiff ℝ ∞ Γ)
    {T : ℝ} (hT : 0<T) (hP : Periodic Γ T)
    (hImage : ∀t,Γ t∈range (actualWeinsteinSphereRadialGraph r))
    (hReg : ∀t,deriv Γ t≠0)
    (hCharacteristic : ∀ (t : ℝ) (p : NativeWeinsteinS3),
      actualWeinsteinSphereRadialGraph r p=Γ t →
      ∀u : E₃,actualWeinsteinOmegaR4 ![deriv Γ t,actualWeinsteinRadialPush (n:=3) r p u]=0) :
    ∃ (T' : ℝ) (η : ℝ→NativeWeinsteinS3),0<T' ∧ ContMDiff IR IS ∞ η ∧
      range (actualWeinsteinSphereRadialGraph r∘η)=range Γ ∧
      actualWeinsteinSphereRadialGraph r (η 0)=Γ 0 ∧ Periodic η T' ∧
      ∀t,mfderiv IR IS η t (1:ℝ)=R.atPoint (η t) := by
  let g := actualWeinsteinSphereRadialGraph r
  let α : Form E₃ NativeWeinsteinS3 1 := Form.pullback g (actualWeinsteinLiouville actualWeinsteinOmegaR4)
  have hne (t : ℝ) : Γ t≠0 := by
    obtain ⟨p,hpΓ⟩ := hImage t
    intro h0
    have h := actual_weinstein_radial_graph_norm r hp p
    rw [hpΓ,h0,norm_zero] at h
    exact (hp p).ne' h.symm
  let γ : ℝ→NativeWeinsteinS3 := fun t=>⟨actualWeinsteinUnitDirection (Γ t),
    actual_weinstein_unit_direction_sphere _ (hne t)⟩
  have hγ : ContMDiff IR IS ∞ γ := by
    have h := (actual_contDiff_curve_unit_direction Γ hΓ hne).contMDiff
    exact h.codRestrict_sphere (fun t=>actual_weinstein_unit_direction_sphere _ (hne t))
  have hG (t : ℝ) : g (γ t)=Γ t := by
    obtain ⟨p,h⟩ := hImage t
    have e : γ t=p := by
      apply Subtype.ext
      change actualWeinsteinUnitDirection (Γ t)=p.val
      rw [←h]
      exact actual_weinstein_unit_direction_on_radial_graph r hp p
    exact (congrArg g e).trans h
  have hGfun : g∘γ=Γ := funext hG
  have hγP : Periodic γ T := fun t=>Subtype.ext (congrArg actualWeinsteinUnitDirection (hP t))
  have hgS := actual_weinstein_radial_graph_smooth r hr
  have hα : Form.IsContactForm α := actual_weinstein_radial_contact_type actualWeinsteinOmegaR4
    actual_weinstein_omega_R4_nondegenerate r hr hp
  have hΓD (t : ℝ) : actualWeinsteinRadialPush (n:=3) r (γ t)
      (actualReebCharacteristicVelocity (E:=E₃) γ t)=deriv Γ t := by
    let D := actualWeinsteinRadialPush (n:=3) r (γ t)
    let V : ℝ→L[ℝ]E₃ := mfderiv IR IS γ t
    let C : ℝ→L[ℝ]E₄ := mfderiv IR IA Γ t
    have he : (show ℝ→L[ℝ]E₄ from mfderiv IR IA (g∘γ) t)=D.comp V :=
      mfderiv_comp t (hgS.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
    have hEq : C=D.comp V := by
      change mfderiv IR IA Γ t=D.comp V
      rw [←hGfun]
      exact he
    have hW : C 1=deriv Γ t := by
      have hF := (hΓ.differentiable (by simp) t).hasDerivAt.hasFDerivAt
      change mfderiv IR IA Γ t (1:ℝ)=_
      rw [mfderiv_eq_fderiv,hF.fderiv]
      change (1:ℝ) • deriv Γ t=deriv Γ t
      exact one_smul ℝ _
    exact (congrArg (fun L : ℝ→L[ℝ]E₄=>L 1) hEq).symm.trans hW
  have hγReg (t : ℝ) : actualReebCharacteristicVelocity (E:=E₃) γ t≠0 := by
    intro h0
    have he := hΓD t
    rw [h0,map_zero] at he
    exact hReg t he.symm
  have hγChar (t : ℝ) (v : E₃) :
      Form.eval₂ (Form.exteriorDerivative α) (γ t) (actualReebCharacteristicVelocity (E:=E₃) γ t) v=0 := by
    let D := actualWeinsteinRadialPush (n:=3) r (γ t)
    have hE := exteriorDerivative_pullback_onOpen g isOpen_univ hgS.contMDiffOn
      (actualWeinsteinLiouville actualWeinsteinOmegaR4)
      (actual_weinstein_liouville_smooth actualWeinsteinOmegaR4) (γ t) (mem_univ _)
    rw [actual_weinstein_liouville_exterior] at hE
    have hd : Form.exteriorDerivative α (γ t)=actualWeinsteinOmegaR4.compContinuousLinearMap D := hE
    let u := actualReebCharacteristicVelocity (E:=E₃) γ t
    change Form.exteriorDerivative α (γ t) ![u,v]=0
    rw [hd]
    change actualWeinsteinOmegaR4 (fun i=>D (![u,v] i))=0
    have hh : (fun i : Fin 2=>D (![u,v] i))=![D u,D v] := by funext i;fin_cases i <;> rfl
    rw [hh,show D u=deriv Γ t from hΓD t]
    exact hCharacteristic t (γ t) (hG t) v
  obtain ⟨T',η,hηT,hη,hηImage,hη₀,hηP,hηD⟩ :=
    actual_regular_closed_characteristic_is_reeb α hα R hR γ hγ hT hγP hγReg hγChar
  refine ⟨T',η,hηT,hη,?_,?_,hηP,hηD⟩
  · rw [range_comp,hηImage,←range_comp,hGfun]
  · exact (congrArg g hη₀).trans (hG 0)

#print axioms actual_weinstein_unit_direction_on_radial_graph
#print axioms actual_ambient_radial_closed_characteristic_to_S3_reeb
end CannasHarness.Smooth.Ch11ActualAmbientCharacteristicLift

