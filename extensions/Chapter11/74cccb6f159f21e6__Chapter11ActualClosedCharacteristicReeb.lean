import CannasHarness.Chapter11ActualReebCurveNormalization

/-! A regular closed characteristic needs no supplied positive
orientation. Its actual signed speed cannot change sign on the
line; reverse the true original curve when necessary. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ActualClosedCharacteristicReeb
open Ch11ActualPositivePeriodicClock Ch11ActualReebCurveNormalization Ch10GrayNativeContactCoordinates
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

private theorem actual_periodic_curve_reverse_velocity (γ : ℝ→M)
    (hγ : ContMDiff IR IE ∞ γ) (t : ℝ) :
    actualReebCharacteristicVelocity (E:=E) (fun s=>γ (-s)) t=
      -actualReebCharacteristicVelocity (E:=E) γ (-t) := by
  let h : ℝ→ℝ := fun s=>-s
  have h1 : HasFDerivAt h (-(ContinuousLinearMap.id ℝ ℝ)) t := (hasFDerivAt_id t).neg
  have hD := ((hγ.mdifferentiableAt (x:=-t) (by simp)).hasMFDerivAt.comp t h1.hasMFDerivAt).mfderiv
  have he := congrArg (fun L : ℝ→L[ℝ]E=>L 1) hD
  change (show E from mfderiv IR IE (fun s=>γ (-s)) t (1:ℝ)) =
    (show ℝ→L[ℝ]E from mfderiv IR IE γ (-t)) (-(1:ℝ)) at he
  rwa [map_neg] at he

private theorem actual_reversed_characteristic_speed (α : Form E M 1) (γ : ℝ→M)
    (hγ : ContMDiff IR IE ∞ γ) (t : ℝ) :
    actualReebCharacteristicSpeed α (fun s=>γ (-s)) t =
      -actualReebCharacteristicSpeed α γ (-t) := by
  let B : Alt1 E := α (γ (-t))
  let v := actualReebCharacteristicVelocity (E:=E) γ (-t)
  change B ![actualReebCharacteristicVelocity (E:=E) (fun s=>γ (-s)) t]=-B ![v]
  rw [actual_periodic_curve_reverse_velocity γ hγ]
  have h (u : E) : B ![u]=unbundleOne B u := (unbundleOne_apply B u).symm
  rw [h,h,map_neg]

private theorem actual_continuous_ne_zero_sign {f : ℝ→ℝ} (hf : Continuous f)
    (hne : ∀ t,f t≠0) : (∀t,0<f t) ∨ (∀t,f t<0) := by
  rcases lt_or_gt_of_ne (hne 0) with hneg|hpos
  · right
    intro t
    by_contra! ht
    have h : (0:ℝ)∈Icc (f 0) (f t) := ⟨hneg.le,ht⟩
    obtain ⟨x,_,hx⟩ := isPreconnected_univ.intermediate_value (mem_univ (0:ℝ)) (mem_univ t)
      hf.continuousOn h
    exact hne x hx
  · left
    intro t
    by_contra! ht
    have h : (0:ℝ)∈Icc (f t) (f 0) := ⟨ht,hpos.le⟩
    obtain ⟨x,_,hx⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ (0:ℝ))
      hf.continuousOn h
    exact hne x hx

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Every existing smooth regular closed characteristic for the
actual contact exterior derivative can be parametrized by its
actual Reeb vector field, with a positive period and the same
original geometric image and base point. -/
theorem actual_regular_closed_characteristic_is_reeb
    (α : Form E M 1) (hα : α.IsContactForm) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (γ : ℝ→M) (hγ : ContMDiff IR IE ∞ γ)
    {T : ℝ} (hT : 0<T) (hPer : Periodic γ T)
    (hReg : ∀ t,actualReebCharacteristicVelocity (E:=E) γ t≠0)
    (hChar : ∀ (t : ℝ) (v : E),Form.eval₂
      (Form.exteriorDerivative α) (γ t) (actualReebCharacteristicVelocity (E:=E) γ t) v=0) :
    ∃ (T' : ℝ) (η : ℝ→M),0<T' ∧ ContMDiff IR IE ∞ η ∧
      range η=range γ ∧ η 0=γ 0 ∧ Periodic η T' ∧
      ∀ t,mfderiv IR IE η t (1:ℝ)=R.atPoint (η t) := by
  let a := actualReebCharacteristicSpeed α γ
  have ha : Continuous a := (actual_characteristic_speed_smooth α hα.1 γ hγ).continuous
  have hne (t : ℝ) : a t≠0 := by
    intro h
    have he := actual_characteristic_velocity_is_reeb_multiple α hα R hR
      (γ t) (actualReebCharacteristicVelocity (E:=E) γ t) (hChar t)
    change actualReebCharacteristicVelocity (E:=E) γ t=a t • (show E from R.atPoint (γ t)) at he
    rw [h,zero_smul] at he
    exact hReg t he
  rcases actual_continuous_ne_zero_sign ha hne with hp|hn
  · obtain ⟨η,hη,hr,h0,hp,hper,hEq⟩ :=
      actual_positive_characteristic_is_periodic_reeb α hα R hR γ hγ hT hPer hp hChar
    exact ⟨_,η,hp,hη,hr,h0,hper,hEq⟩
  · let g : ℝ→M := fun t=>γ (-t)
    have hg : ContMDiff IR IE ∞ g := hγ.comp (contDiff_id.neg.contMDiff)
    have hgP : Periodic g T := by
      intro t
      change γ (-(t+T))=γ (-t)
      have h := hPer (-t-T)
      rw [sub_add_cancel] at h
      exact (show -(t+T)=-t-T by ring) ▸ h.symm
    have hgp (t : ℝ) : 0<actualReebCharacteristicSpeed α g t := by
      rw [show actualReebCharacteristicSpeed α g t=-a (-t) from actual_reversed_characteristic_speed α γ hγ t]
      exact neg_pos.mpr (hn (-t))
    have hgC (t : ℝ) (v : E) :
        Form.eval₂ (Form.exteriorDerivative α) (g t) (actualReebCharacteristicVelocity (E:=E) g t) v=0 := by
      let D : E→L[ℝ]Alt1 E :=
        (show E [⋀^Fin 2]→L[ℝ]ℝ from (Form.exteriorDerivative α) (g t)).curryLeft
      change D (actualReebCharacteristicVelocity (E:=E) g t) ![v]=0
      have he : (actualReebCharacteristicVelocity (E:=E) g t)=
          -actualReebCharacteristicVelocity (E:=E) γ (-t) :=
        actual_periodic_curve_reverse_velocity γ hγ t
      have h := hChar (-t) v
      change D (actualReebCharacteristicVelocity (E:=E) γ (-t)) ![v]=0 at h
      rw [he,map_neg]
      change -(D (actualReebCharacteristicVelocity (E:=E) γ (-t)) ![v])=0
      rw [h,neg_zero]
    obtain ⟨η,hη,hr,h0,hp,hper,hEq⟩ :=
      actual_positive_characteristic_is_periodic_reeb α hα R hR g hg hT hgP hgp hgC
    have hImage : range g=range γ := by
      change range (γ∘(fun t : ℝ=>-t))=range γ
      have hs : Surjective (fun t : ℝ=>-t) := fun t=>⟨-t,neg_neg t⟩
      rw [range_comp,hs.range_eq,image_univ]
    exact ⟨_,η,hp,hη,hr.trans hImage,h0.trans (by simp [g]),hper,hEq⟩

#print axioms actual_regular_closed_characteristic_is_reeb
end CannasHarness.Smooth.Ch11ActualClosedCharacteristicReeb

