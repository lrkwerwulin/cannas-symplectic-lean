import CannasHarness.Chapter11ActualReebCurveNormalization

/-! A true regular closed characteristic has a genuinely normalized
Reeb parametrization as a curve, with no independently chosen
global Reeb vector field. One signed smooth coordinate absorbs
both possible orientations; its absolute clock has strictly
positive derivative and exact original period increment. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ViterboActualIntrinsicSignedReeb
open Ch10GrayNativeContactCoordinates Ch11ActualReebCurveNormalization Ch11ActualPositivePeriodicClock
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem actual_viterbo_intrinsic_closed_reeb_from_regular_characteristic
    (α : Form F M 1) (hα : α.IsContactForm)
    (γ : ℝ→M) (hγ : ContMDiff IR IF ∞ γ) {T : ℝ} (hT : 0<T) (hP : Periodic γ T)
    (hReg : ∀t,actualReebCharacteristicVelocity (E:=F) γ t≠0)
    (hChar : ∀ (t : ℝ) (v : F),Form.eval₂ (Form.exteriorDerivative α) (γ t)
      (actualReebCharacteristicVelocity (E:=F) γ t) v=0) :
    ∃ (P : ℝ) (η : ℝ→M),0<P ∧ ContMDiff IR IF ∞ η ∧ Periodic η P ∧ range η=range γ ∧
      ∀t,Form.eval₁ α (η t) (actualReebCharacteristicVelocity (E:=F) η t)=1 ∧
        ∀v : F,Form.eval₂ (Form.exteriorDerivative α) (η t)
          (actualReebCharacteristicVelocity (E:=F) η t) v=0 := by
  let a := actualReebCharacteristicSpeed α γ
  have ha := actual_characteristic_speed_smooth α hα.1 γ hγ
  have hPer := actual_characteristic_speed_periodic α γ hγ hP
  have hne (t : ℝ) : a t≠0 := by
    intro ht
    apply hReg t
    exact (hα.2 (γ t)).2 _ ht (fun v _=>hChar t v)
  have hSign : ∃ e : ℝ,(e=1 ∨ e=-1) ∧ ∀t,0<e*a t := by
    rcases lt_or_gt_of_ne (hne 0) with hn|hp
    · refine ⟨-1,Or.inr rfl,fun t=>?_⟩
      have hh : a t<0 := by
        by_contra! h
        obtain ⟨s,_,hs⟩ := isPreconnected_univ.intermediate_value (mem_univ (0:ℝ)) (mem_univ t)
          ha.continuous.continuousOn (show (0:ℝ)∈Icc (a 0) (a t) from ⟨hn.le,h⟩)
        exact hne s hs
      rw [neg_one_mul]
      exact neg_pos.mpr hh
    · refine ⟨1,Or.inl rfl,fun t=>?_⟩
      have hh : 0<a t := by
        by_contra! h
        obtain ⟨s,_,hs⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ (0:ℝ))
          ha.continuous.continuousOn (show (0:ℝ)∈Icc (a t) (a 0) from ⟨h,hp.le⟩)
        exact hne s hs
      rwa [one_mul]
  obtain ⟨e,he,hePos⟩ := hSign
  let b : ℝ→ℝ := fun t=>e*a t
  have hb : ContDiff ℝ ∞ b := contDiff_const.mul ha
  have hbP : Periodic b T := fun t=>congrArg (e*·) (hPer t)
  obtain ⟨W,hW,_,hInv,hPos,hShift,hD⟩ := exists_actual_periodic_characteristic_clock hb hePos hT hbP
  let P := actualCharacteristicClock b T
  let f : ℝ→ℝ := fun t=>e*t
  let z := γ∘W.symm
  let η := z∘f
  have hz : Periodic z P := by
    intro t
    change γ (W.symm (t+P))=γ (W.symm t)
    rw [hShift,hP]
  have hη : ContMDiff IR IF ∞ η := hγ.comp (hInv.contMDiff.comp ((contDiff_const.mul contDiff_id).contMDiff))
  have hηP : Periodic η P := by
    intro t
    change z (e*(t+P))=z (e*t)
    rcases he with he₁|he₂
    · simpa only [he₁,one_mul] using hz t
    · have h := hz (-(t+P))
      rw [show -(t+P)+P= -t by ring] at h
      simpa only [he₂,neg_one_mul] using h.symm
  have heNe : e≠0 := by rcases he with rfl|rfl <;> norm_num
  have hfS : Surjective f := by
    intro s
    refine ⟨s/e,?_⟩
    change e*(s/e)=s
    field_simp [heNe]
  have hRange : range η=range γ := by
    rw [show η=(γ∘W.symm)∘f from rfl,range_comp,hfS.range_eq,image_univ,range_comp,
      W.symm.surjective.range_eq,image_univ]
  refine ⟨P,η,hPos,hη,hηP,hRange,?_⟩
  intro t
  let s := W.symm (e*t)
  let v := actualReebCharacteristicVelocity (E:=F) γ s
  let c := (b s)⁻¹*e
  have hfD : HasDerivAt f e t := by simpa only [f,id_eq,mul_one] using (hasDerivAt_id t).const_mul e
  have hψ : HasDerivAt (W.symm∘f) c t := (hD (e*t)).comp t hfD
  have hC := ((hγ.mdifferentiableAt (x:=s) (by simp)).hasMFDerivAt.comp t
    hψ.hasFDerivAt.hasMFDerivAt).mfderiv
  have hvel : actualReebCharacteristicVelocity (E:=F) η t=c•v := by
    have h := congrArg (fun Q : ℝ→L[ℝ]F=>Q (1:ℝ)) hC
    change actualReebCharacteristicVelocity (E:=F) η t=
      mfderiv IR IF γ s ((1:ℝ)•c) at h
    rw [show (1:ℝ)•c=c•(1:ℝ) by simp [smul_eq_mul],map_smul] at h
    exact h
  constructor
  · change Form.eval₁ α (γ s) (actualReebCharacteristicVelocity (E:=F) η t)=1
    rw [hvel]
    let A : Alt1 F := α (γ s)
    change A ![c•v]=1
    rw [←unbundleOne_apply (E:=F),map_smul,smul_eq_mul,unbundleOne_apply (E:=F)]
    change ((b s)⁻¹*e)*a s=1
    rw [mul_assoc,show e*a s=b s from rfl,inv_mul_cancel₀ (hePos s).ne']
  · intro u
    change Form.eval₂ (Form.exteriorDerivative α) (γ s)
      (actualReebCharacteristicVelocity (E:=F) η t) u=0
    rw [hvel]
    let A : F→L[ℝ]Alt1 F := (show F [⋀^Fin 2]→L[ℝ]ℝ from
      (Form.exteriorDerivative α) (γ s)).curryLeft
    change A (c•v) ![u]=0
    rw [map_smul]
    change c*A v ![u]=0
    rw [show A v ![u]=0 from hChar s u,mul_zero]

#print axioms actual_viterbo_intrinsic_closed_reeb_from_regular_characteristic
end CannasHarness.Smooth.Ch11ViterboActualIntrinsicSignedReeb
