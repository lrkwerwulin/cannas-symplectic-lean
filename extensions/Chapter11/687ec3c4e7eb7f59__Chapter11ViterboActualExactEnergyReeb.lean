import CannasHarness.Chapter11ViterboActualR4ComplexStructure
import CannasHarness.Chapter11ViterboActualSmoothPeriodicLift
import CannasHarness.Chapter11ActualAmbientCharacteristicLift
import CannasHarness.Chapter11ViterboActualContactLevelHamiltonian

/-! Exact energy conservation and same-period Reeb transport for a
genuine dual-action trajectory *at the calibrated energy*. No
critical point on that energy is assumed to exist automatically. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Manifold NNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualExactEnergyReeb
open Ch11ActualStandardS3Radial Ch11ActualPositiveSphereRadialGraph
  Ch11ActualRadialLiouville Ch11ActualRadialContactType Ch11ActualAmbientCharacteristicLift
  Ch11ActualReebCurveNormalization Ch11ViterboActualR4ComplexStructure
  Ch11ViterboActualSmoothPeriodicLift Ch11ViterboActualContinuousHamiltonianCurve
  Ch10GrayNativeContactCoordinates Ch16LocalExteriorCalculus Ch27NativePullback
local notation "IA" => 𝓘(ℝ,E₄)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "J" => actualViterboStandardJ

theorem actual_viterbo_R4_gradient_smooth (H : E₄→ℝ) (p : E₄→E₄)
    (hH : ContDiff ℝ ∞ H) (hp : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) :
    ContDiff ℝ ∞ p := by
  let A := InnerProductSpace.toDual ℝ E₄
  have hEq : p=A.symm∘(fderiv ℝ H) := by
    funext x
    change p x=A.symm (fderiv ℝ H x)
    rw [(hp x).fderiv]
    change p x=A.symm (A (p x))
    exact (A.symm_apply_apply _).symm
  rw [hEq]
  exact A.symm.toContinuousLinearEquiv.contDiff.comp (hH.fderiv_right (by rfl))

theorem actual_viterbo_R4_global_energy_conservation (H : E₄→ℝ) (p : E₄→E₄)
    (hp : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (Γ : ℝ→E₄) (hD : ∀t,HasDerivAt Γ (J (p (Γ t))) t) :
    ∀t,H (Γ t)=H (Γ 0) := by
  have hz (t : ℝ) : inner ℝ (p (Γ t)) (J (p (Γ t)))=0 := by
    rw [real_inner_comm (J (p (Γ t))) (p (Γ t)),actual_viterbo_standard_J_symplectic_pairing,
      actual_weinstein_omega_R4_eval]
    ring
  have hd (t : ℝ) : HasDerivAt (H∘Γ) 0 t := by
    have hh : HasDerivAt (H∘Γ) (inner ℝ (p (Γ t)) (J (p (Γ t)))) t :=
      HasFDerivAt.comp_hasDerivAt_of_eq t (hp (Γ t)) (hD t) rfl
    rwa [hz] at hh
  intro t
  exact is_const_of_deriv_eq_zero (fun s=>(hd s).differentiableAt) (fun s=>(hd s).deriv) t 0

theorem actual_viterbo_R4_graph_tangent_in_kernel
    (r : NativeWeinsteinS3→ℝ) (hr : ContMDiff IS IR ∞ r) (H : E₄→ℝ) (p : E₄→E₄)
    (hp : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hLev : {x : E₄ | H x=1}=range (actualWeinsteinSphereRadialGraph r))
    (y : NativeWeinsteinS3) (v : E₃) :
    actualWeinsteinOmegaR4 ![J (p (actualWeinsteinSphereRadialGraph r y)),
      actualWeinsteinRadialPush (n:=3) r y v]=0 := by
  let g := actualWeinsteinSphereRadialGraph r
  let d := actualWeinsteinRadialPush (n:=3) r y
  have hConst : H∘g=(fun _ : NativeWeinsteinS3=>1) := by
    funext z
    have hx : g z∈{x : E₄ | H x=1} := by rw [hLev]; exact mem_range_self _
    exact hx
  have hD : mfderiv IS IR (H∘g) y=(innerSL ℝ (p (g y))).comp d := by
    have hChain := mfderiv_comp y (hp (g y)).differentiableAt.mdifferentiableAt
      ((actual_weinstein_radial_graph_smooth r hr).mdifferentiableAt (by simp))
    change mfderiv IS IR (H∘g) y=(mfderiv IA IR H (g y)).comp d at hChain
    rw [mfderiv_eq_fderiv,(hp (g y)).fderiv] at hChain
    exact hChain
  rw [hConst,mfderiv_const] at hD
  have he : inner ℝ (p (g y)) (d v)=0 := by
    have e := congrArg (fun F : E₃→L[ℝ]ℝ=>F v) hD.symm
    exact e
  change actualWeinsteinOmegaR4 ![J (p (g y)),d v]=0
  rw [←actual_viterbo_standard_J_symplectic_pairing,actual_viterbo_standard_J_square,
    inner_neg_left,he,neg_zero]

theorem actual_viterbo_R4_exact_energy_periodic_reeb
    (r : NativeWeinsteinS3→ℝ) (hr : ContMDiff IS IR ∞ r) (hrpos : ∀q,0<r q)
    (R : SmoothVectorField E₃ NativeWeinsteinS3)
    (hR : IsReebVectorField
      (Form.pullback (E:=E₃) (actualWeinsteinSphereRadialGraph r)
        (actualWeinsteinLiouville actualWeinsteinOmegaR4)) R)
    (H : E₄→ℝ) (p : E₄→E₄) (hH : ContDiff ℝ ∞ H)
    (hp : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hLev : {x : E₄ | H x=1}=range (actualWeinsteinSphereRadialGraph r))
    (hNorm : ∀x,H x=1→inner ℝ (p x) x=2)
    (T : ℝ) (hT : 0<T) (x : ℝ→E₄)
    (hx : ActualViterboHamiltonianCurve (fun z=>J (p z)) T x) (hEnergy : H (x 0)=1) :
    ∃ γ : ℝ→NativeWeinsteinS3,ContMDiff IR IS ∞ γ ∧ Periodic γ T ∧
      EqOn (actualWeinsteinSphereRadialGraph r∘γ) x (Icc 0 T) ∧
      ∀t,mfderiv IR IS γ t (1:ℝ)=R.atPoint (γ t) := by
  let g := actualWeinsteinSphereRadialGraph r
  let Ω := actualWeinsteinOmegaR4
  let lam := actualWeinsteinLiouville Ω
  let α : Form E₃ NativeWeinsteinS3 1 := Form.pullback g lam
  have hZ : ContDiff ℝ ∞ (fun z=>J (p z)) :=
    actualViterboStandardJ.contDiff.comp (actual_viterbo_R4_gradient_smooth H p hH hp)
  obtain ⟨Γ,hΓx,hΓP,hΓ,hΓD⟩ := actual_viterbo_smooth_real_periodic_extension _ hZ T hT x hx
  have hE (t : ℝ) : H (Γ t)=1 := by
    rw [actual_viterbo_R4_global_energy_conservation H p hp Γ hΓD,
      hΓx (left_mem_Icc.mpr hT.le)]
    exact hEnergy
  have hgMem (t : ℝ) : Γ t∈range g := by
    rw [←hLev]
    exact hE t
  have hne (t : ℝ) : Γ t≠0 := by
    obtain ⟨q,hq⟩ := hgMem t
    intro h0
    have he := actual_weinstein_radial_graph_norm r hrpos q
    change ‖g q‖=r q at he
    rw [hq,h0,norm_zero] at he
    exact (hrpos q).ne' he.symm
  let γ : ℝ→NativeWeinsteinS3 := fun t=>⟨actualWeinsteinUnitDirection (Γ t),
    actual_weinstein_unit_direction_sphere _ (hne t)⟩
  have hγ : ContMDiff IR IS ∞ γ := by
    exact ((actual_contDiff_curve_unit_direction Γ hΓ hne).contMDiff).codRestrict_sphere
      (fun t=>actual_weinstein_unit_direction_sphere _ (hne t))
  have hG (t : ℝ) : g (γ t)=Γ t := by
    obtain ⟨q,hq⟩ := hgMem t
    have e : γ t=q := by
      apply Subtype.ext
      change actualWeinsteinUnitDirection (Γ t)=q.val
      rw [←hq]
      exact actual_weinstein_unit_direction_on_radial_graph r hrpos q
    exact (congrArg g e).trans hq
  have hGfun : g∘γ=Γ := funext hG
  have hα : Form.IsContactForm α := actual_weinstein_radial_contact_type Ω
    actual_weinstein_omega_R4_nondegenerate r hr hrpos
  have hγP : Periodic γ T := fun t=>Subtype.ext (congrArg actualWeinsteinUnitDirection (hΓP t))
  refine ⟨γ,hγ,hγP,?_,?_⟩
  · rw [show actualWeinsteinSphereRadialGraph r∘γ=Γ from hGfun]
    exact hΓx
  intro t
  let v : E₃ := mfderiv IR IS γ t (1:ℝ)
  let q := γ t
  let D := actualWeinsteinRadialPush (n:=3) r q
  have hPush : D v=J (p (Γ t)) := by
    have he : mfderiv IR IA (g∘γ) t=D.comp (mfderiv IR IS γ t) :=
      mfderiv_comp t ((actual_weinstein_radial_graph_smooth r hr).mdifferentiableAt (by simp))
        (hγ.mdifferentiableAt (by simp))
    rw [hGfun,mfderiv_eq_fderiv,(hΓD t).hasFDerivAt.fderiv] at he
    have hh := congrArg (fun F : ℝ→L[ℝ]E₄=>F (1:ℝ)) he
    change (1:ℝ)•J (p (Γ t))=D v at hh
    simpa only [one_smul] using hh.symm
  have hChar (w : E₃) : Form.eval₂ (Form.exteriorDerivative α) q v w=0 := by
    have hP : Form.exteriorDerivative α q=Ω.compContinuousLinearMap D := by
      change Form.exteriorDerivative (Form.pullback g lam) q=_
      rw [actual_weinstein_radial_liouville_pullback Ω r hr]
      exact actual_weinstein_radial_liouville_twoform Ω r hr q
    rw [Form.eval₂,hP]
    change Ω (fun i : Fin 2=>D (![v,w] i))=0
    have hh : (fun i : Fin 2=>D (![v,w] i))=![D v,D w] := by funext i;fin_cases i <;> rfl
    rw [hh,hPush,←hG t]
    exact actual_viterbo_R4_graph_tangent_in_kernel r hr H p hp hLev q w
  have hUnit : Form.eval₁ α q v=1 := by
    have hEval : Form.eval₁ α q v=Form.eval₁ lam (g q) (D v) := by
      change lam (g q) (fun i : Fin 1=>D (![v] i))=lam (g q) ![D v]
      congr 1
      funext i
      fin_cases i
      rfl
    rw [hEval,hG t,hPush,actual_weinstein_liouville_eval]
    change (1/2:ℝ)*actualWeinsteinOmegaR4 ![Γ t,J (p (Γ t))]=1
    rw [←actual_viterbo_standard_J_symplectic_pairing]
    let A : E₄→ₗᵢ[ℝ]E₄ := ⟨actualViterboStandardJ.toLinearMap,actual_viterbo_standard_J_norm⟩
    have hi : inner ℝ (J (Γ t)) (J (p (Γ t)))=inner ℝ (Γ t) (p (Γ t)) :=
      A.inner_map_map _ _
    rw [hi,real_inner_comm (p (Γ t)) (Γ t),hNorm _ (hE t)]
    norm_num
  have hf := actual_characteristic_velocity_is_reeb_multiple α hα R hR q v hChar
  change v=R.atPoint q
  rw [hUnit,one_smul] at hf
  exact hf

#print axioms actual_viterbo_R4_global_energy_conservation
#print axioms actual_viterbo_R4_exact_energy_periodic_reeb
end CannasHarness.Smooth.Ch11ViterboActualExactEnergyReeb
