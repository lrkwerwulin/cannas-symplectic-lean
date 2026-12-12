import CannasHarness.Chapter11ViterboActualNonstationaryHamiltonian
import CannasHarness.Chapter11ActualClosedCharacteristicReeb

/-! A genuine regular periodic Hamiltonian orbit on an actual
contact leaf of a Euclidean collar is transferred to the fixed
original contact manifold. It is characteristic by the true tangent
derivative of the constant height and the leaf pullback, not by an
assumed characteristic identity. The sign of the leaf scale need
not agree with the Hamiltonian orientation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualCollarLeafReebTransfer
open Ch11ViterboActualQuadraticTailGradient Ch11ViterboActualNonstationaryHamiltonian
open Ch11ActualClosedCharacteristicReeb Ch11ActualReebCurveNormalization Ch10GrayNativeContactCoordinates
variable {E F M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ,F) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold IF ∞ M] in
theorem actual_viterbo_native_hamiltonian_orbit_gives_regular_characteristic
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (g : E→ℝ) (hg : ContDiff ℝ ∞ g)
    (α : Form F M 1)
    (j : M→E) (hj : ContMDiff IF IE ∞ j) (c : ℝ)
    (hLev : ∀p,g (j p)=c) (a : M→ℝ) (hA : ∀p,a p≠0)
    (hPull : ∀ (p : M) (u v : F),
      inner ℝ (J (mfderiv IF IE j p u)) (mfderiv IF IE j p v)=
        a p*Form.eval₂ (Form.exteriorDerivative α) p u v)
    (q : E→M) {U : Set E} (hq : ContMDiffOn IE IF ∞ q U)
    (Γ : ℝ→E) (hΓ : ContDiff ℝ ∞ Γ) {P : ℝ} (hPer : Periodic Γ P)
    (hU : ∀t,Γ t∈U) (hLeft : ∀t,j (q (Γ t))=Γ t)
    (hΓD : ∀t,HasDerivAt Γ (J (actualViterboCompactGradient g (Γ t))) t)
    (hNon : ∃t,Γ t≠Γ 0) :
    ∃ γ : ℝ→M,ContMDiff IR IF ∞ γ ∧ Periodic γ P ∧ range (j∘γ)=range Γ ∧
      (∀t,actualReebCharacteristicVelocity (E:=F) γ t≠0) ∧
      ∀ (t : ℝ) (v : F),Form.eval₂ (Form.exteriorDerivative α) (γ t)
        (actualReebCharacteristicVelocity (E:=F) γ t) v=0 := by
  let γ := q∘Γ
  have hγ : ContMDiff IR IF ∞ γ := hq.comp_contMDiff hΓ.contMDiff hU
  have hγP : Periodic γ P := fun t=>congrArg q (hPer t)
  have hLift : j∘γ=Γ := funext hLeft
  have hD (t : ℝ) : mfderiv IF IE j (γ t) (actualReebCharacteristicVelocity (E:=F) γ t)=
      J (actualViterboCompactGradient g (Γ t)) := by
    have h := mfderiv_comp_apply (I:=IR) (I':=IF) (I'':=IE) (x:=t) (hj.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)) (1:ℝ)
    change mfderiv IR IE (j∘γ) t (1:ℝ)=
      mfderiv IF IE j (γ t) (actualReebCharacteristicVelocity (E:=F) γ t) at h
    rw [hLift,mfderiv_eq_fderiv,(hΓD t).hasFDerivAt.fderiv] at h
    exact h.symm.trans (one_smul ℝ _)
  have hReg := (actual_viterbo_gradient_trajectory_energy_and_regularity J hJ hJi g hg Γ hΓD hNon).2
  have hγReg (t : ℝ) : actualReebCharacteristicVelocity (E:=F) γ t≠0 := by
    intro h
    have h0 := hD t
    rw [h,map_zero,←(hΓD t).deriv] at h0
    exact hReg t h0.symm
  have hTang (p : M) (v : F) :
      inner ℝ (actualViterboCompactGradient g (j p)) (mfderiv IF IE j p v)=0 := by
    have hF := actual_viterbo_compact_gradient_hasFDerivAt g hg (j p)
    have h := mfderiv_comp_apply (I:=IF) (I':=IE) (I'':=IR) (x:=p) hF.hasMFDerivAt.mdifferentiableAt
      (hj.mdifferentiableAt (by simp)) v
    change mfderiv IF IR (g∘j) p v=mfderiv IE IR g (j p) (mfderiv IF IE j p v) at h
    rw [show g∘j=(fun _ : M=>c) from funext hLev,mfderiv_const,zero_apply,
      mfderiv_eq_fderiv,hF.fderiv] at h
    exact h.symm
  have hChar (t : ℝ) (v : F) :
      Form.eval₂ (Form.exteriorDerivative α) (γ t) (actualReebCharacteristicVelocity (E:=F) γ t) v=0 := by
    have h := hPull (γ t) (actualReebCharacteristicVelocity (E:=F) γ t) v
    rw [hD,hJ,inner_neg_left,←hLeft t] at h
    have ht := hTang (γ t) v
    change inner ℝ (actualViterboCompactGradient g (j (γ t))) (mfderiv IF IE j (γ t) v)=0 at ht
    change -inner ℝ (actualViterboCompactGradient g (j (γ t))) (mfderiv IF IE j (γ t) v)=_ at h
    rw [ht,neg_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hA _)
  exact ⟨γ,hγ,hγP,congrArg range hLift,hγReg,hChar⟩

theorem actual_viterbo_native_hamiltonian_orbit_transfers_from_contact_leaf
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (g : E→ℝ) (hg : ContDiff ℝ ∞ g)
    (α : Form F M 1) (hα : α.IsContactForm) (R : SmoothVectorField F M)
    (hR : IsReebVectorField α R)
    (j : M→E) (hj : ContMDiff IF IE ∞ j) (c : ℝ)
    (hLev : ∀p,g (j p)=c) (a : M→ℝ) (hA : ∀p,a p≠0)
    (hPull : ∀ (p : M) (u v : F),
      inner ℝ (J (mfderiv IF IE j p u)) (mfderiv IF IE j p v)=
        a p*Form.eval₂ (Form.exteriorDerivative α) p u v)
    (q : E→M) {U : Set E} (hq : ContMDiffOn IE IF ∞ q U)
    (Γ : ℝ→E) (hΓ : ContDiff ℝ ∞ Γ) {P : ℝ} (hP : 0<P) (hPer : Periodic Γ P)
    (hU : ∀t,Γ t∈U) (hLeft : ∀t,j (q (Γ t))=Γ t)
    (hΓD : ∀t,HasDerivAt Γ (J (actualViterboCompactGradient g (Γ t))) t)
    (hNon : ∃t,Γ t≠Γ 0) :
    ∃ (T : ℝ) (η : ℝ→M),0<T ∧ ContMDiff IR IF ∞ η ∧ Periodic η T ∧
      range (j∘η)=range Γ ∧ (∀t,mfderiv IR IF η t (1:ℝ)=R.atPoint (η t)) := by
  obtain ⟨γ,hγ,hγP,hγImg,hγReg,hChar⟩ :=
    actual_viterbo_native_hamiltonian_orbit_gives_regular_characteristic
      J hJ hJi g hg α j hj c hLev a hA hPull q hq Γ hΓ hPer hU hLeft hΓD hNon
  obtain ⟨T,η,hT,hη,hImg,_,hEP,hEq⟩ :=
    actual_regular_closed_characteristic_is_reeb α hα R hR γ hγ hP hγP hγReg hChar
  refine ⟨T,η,hT,hη,hEP,?_,hEq⟩
  have he : range (j∘η)=range (j∘γ) := by rw [range_comp,range_comp,hImg]
  exact he.trans hγImg

#print axioms actual_viterbo_native_hamiltonian_orbit_gives_regular_characteristic
#print axioms actual_viterbo_native_hamiltonian_orbit_transfers_from_contact_leaf
end CannasHarness.Smooth.Ch11ViterboActualCollarLeafReebTransfer
