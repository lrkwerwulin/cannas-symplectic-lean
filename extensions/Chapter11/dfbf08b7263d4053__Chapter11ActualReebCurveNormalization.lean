import CannasHarness.Chapter11ActualPositivePeriodicClock
import CannasHarness.Chapter10GrayNativeContactCoordinates
import CannasHarness.Chapter27NativeSmoothClosedPullback
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! A true positive regular periodic characteristic of a genuine
contact form gives a smooth periodic integral curve of its actual
Reeb field. Its speed is computed from the form and its original
native tangent derivative, not independently supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 44000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ActualReebCurveNormalization
open Ch11ActualPositivePeriodicClock Ch10GrayNativeContactCoordinates Ch27NativePullback
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def actualReebCharacteristicVelocity (γ : ℝ→M) (t : ℝ) : E :=
  mfderiv IR IE γ t (1:ℝ)

def actualReebCharacteristicSpeed (α : Form E M 1) (γ : ℝ→M) (t : ℝ) : ℝ :=
  Form.eval₁ α (γ t) (actualReebCharacteristicVelocity (E:=E) γ t)

private theorem actual_curve_pullback_real_smooth
    (α : Form E M 1) (hα : α.IsSmooth) (γ : ℝ→M) (hγ : ContMDiff IR IE ∞ γ) :
    ContDiff ℝ ∞ (fun t : ℝ=> (show Alt1 ℝ from Form.pullback (E:=ℝ) γ α t)) := by
  let B : Form ℝ ℝ 1 := Form.pullback (E:=ℝ) γ α
  have h := native_pullback_smooth γ hγ α hα (0:ℝ)
  have hc : chartAt ℝ (0:ℝ)=OpenPartialHomeomorph.refl ℝ := chartAt_self_eq
  have ht : (chartAt ℝ (0:ℝ)).target=univ := by rw [hc]; rfl
  rw [ht] at h
  apply contDiffOn_univ.mp
  refine h.congr (fun t _=>?_ )
  change B t=Form.inChart B 0 t
  unfold Form.inChart
  rw [hc]
  change B t=(B t).compContinuousLinearMap (mfderiv IR IR (id : ℝ→ℝ) t)
  rw [mfderiv_id]
  rfl

theorem actual_characteristic_speed_smooth
    (α : Form E M 1) (hα : α.IsSmooth) (γ : ℝ→M) (hγ : ContMDiff IR IE ∞ γ) :
    ContDiff ℝ ∞ (actualReebCharacteristicSpeed α γ) := by
  let B : Form ℝ ℝ 1 := Form.pullback (E:=ℝ) γ α
  let L : Alt1 ℝ→L[ℝ]ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).comp (unbundleOne (E:=ℝ)).toContinuousLinearMap
  have h := L.contDiff.comp (actual_curve_pullback_real_smooth α hα γ hγ)
  have he : (fun t : ℝ=>L (B t))=actualReebCharacteristicSpeed α γ := by
    funext t
    change unbundleOne (E:=ℝ) (B t) (1:ℝ)=_
    rw [unbundleOne_apply]
    let G : ℝ→L[ℝ]E := mfderiv IR IE γ t
    change α (γ t) (fun i : Fin 1=>G (![ (1:ℝ)] i))=α (γ t) ![G 1]
    congr 1
    funext i
    fin_cases i
    rfl
  exact he ▸ h

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_characteristic_velocity_periodic (γ : ℝ→M) (hγ : ContMDiff IR IE ∞ γ)
    {T : ℝ} (hT : Periodic γ T) :
    Periodic (actualReebCharacteristicVelocity (E:=E) γ) T := by
  intro t
  let S : ℝ→ℝ := fun t=>t+T
  have hS : HasMFDerivAt IR IR S t (ContinuousLinearMap.id ℝ ℝ) := by
    have h : HasFDerivAt S (ContinuousLinearMap.id ℝ ℝ) t := (hasFDerivAt_id t).add_const T
    exact h.hasMFDerivAt
  have hG := (hγ.mdifferentiableAt (x:=t+T) (by simp)).hasMFDerivAt
  have h : mfderiv IR IE (γ∘S) t=(mfderiv IR IE γ (t+T)).comp (ContinuousLinearMap.id ℝ ℝ) :=
    (hG.comp t hS).mfderiv
  have hEq : γ∘S=γ := funext hT
  rw [hEq] at h
  exact (congrArg (fun L : ℝ→L[ℝ]E=>L 1) h).symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_characteristic_speed_periodic
    (α : Form E M 1) (γ : ℝ→M) (hγ : ContMDiff IR IE ∞ γ) {T : ℝ}
    (hT : Periodic γ T) : Periodic (actualReebCharacteristicSpeed α γ) T := by
  intro t
  have hV := actual_characteristic_velocity_periodic γ hγ hT t
  change α (γ (t+T)) ![actualReebCharacteristicVelocity (E:=E) γ (t+T)]=
    α (γ t) ![actualReebCharacteristicVelocity (E:=E) γ t]
  rw [hT t,hV]

/-- At an actual characteristic vector, the Reeb speed is exactly
the original contact covector, by nondegeneracy on its true kernel. -/
theorem actual_characteristic_velocity_is_reeb_multiple
    (α : Form E M 1) (hα : α.IsContactForm) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (p : M) (v : E)
    (hD : ∀ w : E,Form.eval₂ (Form.exteriorDerivative α) p v w=0) :
    v=Form.eval₁ α p v • (show E from R.atPoint p) := by
  let r : E := R.atPoint p
  let A : E→L[ℝ]ℝ := unbundleOne (α p)
  let D : E→L[ℝ]Alt1 E :=
    (show E [⋀^Fin 2]→L[ℝ]ℝ from (Form.exteriorDerivative α) p).curryLeft
  let a := Form.eval₁ α p v
  let u : E := (show E from v)-a•r
  have hAr : A r=1 := (unbundleOne_apply _ _).trans (hR p).1
  have hAv : A v=a := unbundleOne_apply _ _
  have hA : A u=0 := by rw [show u=v-a•r from rfl,map_sub,map_smul,hAv,hAr,smul_eq_mul,mul_one,sub_self]
  have hd (x : E) : D u ![x]=0 := by
    have hv : D v ![x]=0 := hD x
    have hr : D r ![x]=0 := (hR p).2 x
    rw [show u=v-a•r from rfl,map_sub,map_smul]
    change D v ![x]-a*D r ![x]=0
    rw [hv,hr,mul_zero,sub_zero]
  have hc : Form.eval₁ α p u=0 := (unbundleOne_apply (E:=E) (α p) u).symm.trans hA
  have h : (show E from u)=0 := (hα.2 p).2 u hc (fun x _=>by
    change D u ![(show E from x)]=0
    exact hd x)
  exact sub_eq_zero.mp h

/-- This theorem is a transport, not a closed-characteristic
existence assertion: its original regular characteristic must
actually be given. It retains exactly the original geometric orbit. -/
theorem actual_positive_characteristic_is_periodic_reeb
    (α : Form E M 1) (hα : α.IsContactForm) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (γ : ℝ→M) (hγ : ContMDiff IR IE ∞ γ)
    {T : ℝ} (hT : 0<T) (hPer : Periodic γ T)
    (hPos : ∀ t,0<actualReebCharacteristicSpeed α γ t)
    (hChar : ∀ (t : ℝ) (v : E), Form.eval₂
      (Form.exteriorDerivative α) (γ t) (actualReebCharacteristicVelocity (E:=E) γ t) v=0) :
    ∃ η : ℝ→M, ContMDiff IR IE ∞ η ∧ range η=range γ ∧ η 0=γ 0 ∧
      0<actualCharacteristicClock (actualReebCharacteristicSpeed α γ) T ∧
      Periodic η (actualCharacteristicClock (actualReebCharacteristicSpeed α γ) T) ∧
      ∀ t, mfderiv IR IE η t (1:ℝ)=R.atPoint (η t) := by
  let a := actualReebCharacteristicSpeed α γ
  have hA : ContDiff ℝ ∞ a := actual_characteristic_speed_smooth α hα.1 γ hγ
  have hP : Periodic a T := actual_characteristic_speed_periodic α γ hγ hPer
  obtain ⟨W,hW,_,hI,hT',hShift,hD⟩ := exists_actual_periodic_characteristic_clock hA hPos hT hP
  let η := γ ∘ W.symm
  have hη : ContMDiff IR IE ∞ η := hγ.comp hI.contMDiff
  have hRange : range η=range γ := by rw [show η=γ∘W.symm from rfl,range_comp,W.symm.surjective.range_eq,image_univ]
  have hZero : W.symm 0=0 := by
    have h : W 0=0 := (congrFun hW 0).trans (actual_characteristic_clock_zero a)
    exact (congrArg W.symm h).symm.trans (W.symm_apply_apply 0)
  have hz₀ : η 0=γ 0 := congrArg γ hZero
  refine ⟨η,hη,hRange,hz₀,hT',?_,?_⟩
  · intro t
    change γ (W.symm (t+actualCharacteristicClock a T))=γ (W.symm t)
    rw [hShift,hPer]
  · intro t
    let s := W.symm t
    let v : E := R.atPoint (γ s)
    let Q : ℝ→L[ℝ]E := mfderiv IR IE γ s
    let P : ℝ→L[ℝ]E := mfderiv IR IE η t
    have hVel : Q 1=a s•v :=
      actual_characteristic_velocity_is_reeb_multiple α hα R hR _ _ (hChar s)
    have hd := ((hγ.mdifferentiableAt (x:=s) (by simp)).hasMFDerivAt.comp t
      (hD t).hasFDerivAt.hasMFDerivAt).mfderiv
    have hEval := congrArg (fun L : ℝ→L[ℝ]E=>L 1) hd
    change P 1=v
    change P 1=Q ((1:ℝ) • (a s)⁻¹) at hEval
    have he : (1:ℝ) • (a s)⁻¹=(a s)⁻¹ • (1:ℝ) := by simp [smul_eq_mul]
    rw [he,map_smul,hVel,smul_smul,inv_mul_cancel₀ (hPos s).ne',one_smul] at hEval
    exact hEval

#print axioms actual_characteristic_speed_smooth
#print axioms actual_characteristic_speed_periodic
#print axioms actual_characteristic_velocity_is_reeb_multiple
#print axioms actual_positive_characteristic_is_periodic_reeb
end CannasHarness.Smooth.Ch11ActualReebCurveNormalization

