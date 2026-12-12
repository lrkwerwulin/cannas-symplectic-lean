import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff
namespace CannasHarness.Chapter28ActualAdjustedMomentDerivative

variable {K Y Y':Type} [Fintype K]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
local notation "W" => (K→ℂ)
local notation "V" => Y×W
local notation "V'" => Y'×W

/-- A literal diagonal, separately varying positive real scales
in each genuine complex coordinate. -/
def actualAxisMomentDiagonal (a:K→ℝ) (ha:∀i,a i≠0) : W≃L[ℝ]W where
  toFun z i := a i•z i
  invFun z i := (a i)⁻¹•z i
  left_inv z := by
    funext i
    change (a i)⁻¹•(a i•z i)=z i
    rw [smul_smul,inv_mul_cancel₀ (ha i),one_smul]
  right_inv z := by
    funext i
    change a i•((a i)⁻¹•z i)=z i
    rw [smul_smul,mul_inv_cancel₀ (ha i),one_smul]
  map_add' u v := by
    funext i
    exact smul_add (a i) (u i) (v i)
  map_smul' r u := by
    funext i
    exact smul_comm (a i) r (u i)
  continuous_toFun := continuous_pi (fun i↦continuous_const.smul (continuous_apply i))
  continuous_invFun := continuous_pi (fun i↦continuous_const.smul (continuous_apply i))

/-- The exact block triangular derivative; the free moment's transverse
cross-derivative is kept, and its real inverse is constructed. -/
def actualAxisFreeMomentJet (a:Y≃L[ℝ]Y') (b:W≃L[ℝ]W) (c:W→L[ℝ]Y') : V≃L[ℝ]V' where
  toFun x := (a x.1+c x.2,b x.2)
  invFun x := (a.symm (x.1-c (b.symm x.2)),b.symm x.2)
  left_inv x := by
    apply Prod.ext
    · change a.symm (a x.1+c x.2-c (b.symm (b x.2)))=x.1
      rw [ContinuousLinearEquiv.symm_apply_apply,add_sub_cancel_right,ContinuousLinearEquiv.symm_apply_apply]
    · exact b.symm_apply_apply x.2
  right_inv x := by
    apply Prod.ext
    · change a (a.symm (x.1-c (b.symm x.2)))+c (b.symm x.2)=x.1
      rw [ContinuousLinearEquiv.apply_symm_apply,sub_add_cancel]
    · exact b.apply_symm_apply x.2
  map_add' x y := by
    apply Prod.ext
    · change a (x.1+y.1)+c (x.2+y.2)=(a x.1+c x.2)+(a y.1+c y.2)
      rw [map_add,map_add]; abel
    · exact b.map_add _ _
  map_smul' r x := by
    apply Prod.ext
    · change a (r•x.1)+c (r•x.2)=r•(a x.1+c x.2)
      rw [map_smul,map_smul,smul_add]
    · exact b.map_smul _ _
  continuous_toFun := ((a.continuous.comp continuous_fst).add (c.continuous.comp continuous_snd)).prodMk
    (b.continuous.comp continuous_snd)
  continuous_invFun := (a.symm.continuous.comp (continuous_fst.sub (c.continuous.comp
    (b.symm.continuous.comp continuous_snd)))).prodMk (b.symm.continuous.comp continuous_snd)

/-- Use the original free moment and the true positive square roots of
individual angular Hamiltonian coefficients as actual coordinates. -/
def actualAdjustedMomentCoordinates (F:V→Y') (b:K→V→ℝ) (x:V) : V' :=
  (F x-F 0,fun i↦Real.sqrt (b i x)•x.2 i)

omit [Fintype K] [NormedSpace ℝ Y] [NormedSpace ℝ Y'] in
@[simp] theorem actualAdjustedMomentCoordinates_center (F:V→Y') (b:K→V→ℝ) :
    actualAdjustedMomentCoordinates F b 0=0 := by
  apply Prod.ext
  · exact sub_self _
  · funext i
    exact smul_zero _

theorem actualAdjustedMomentCoordinates_smoothOn
    (F:V→Y') (b:K→V→ℝ) (U:Set V) (hF:ContDiffOn ℝ ∞ F U)
    (hb:∀i,ContDiffOn ℝ ∞ (b i) U) (hpos:∀(i:K),∀x∈U,0<b i x) :
    ContDiffOn ℝ ∞ (actualAdjustedMomentCoordinates F b) U := by
  apply (hF.sub contDiffOn_const).prodMk
  apply contDiffOn_pi.mpr
  intro i
  have ht : ContDiffOn ℝ ∞ (fun x:V↦Real.sqrt (b i x)) U :=
    (hb i).sqrt (fun x hx↦(hpos i x hx).ne')
  exact ht.smul ((contDiff_apply ℝ ℂ i).comp contDiff_snd).contDiffOn

/-- Actual derivative at the total zero center. It is a real
continuous linear equivalence with no derivative equality input
except the genuinely free block. -/
theorem actualAdjustedMomentCoordinates_hasFDerivAt
    (F:V→Y') (b:K→V→ℝ) (hF:ContDiffAt ℝ ∞ F 0)
    (hb:∀i,ContDiffAt ℝ ∞ (b i) 0) (hpos:∀i,0<b i 0)
    (A:Y≃L[ℝ]Y') (hA:∀y:Y,fderiv ℝ F 0 (y,0)=A y) :
    let Q := actualAxisMomentDiagonal (fun i↦Real.sqrt (b i 0)) (fun i↦(Real.sqrt_pos.2 (hpos i)).ne')
    let C := (fderiv ℝ F 0).comp (ContinuousLinearMap.inr ℝ Y W)
    HasFDerivAt (actualAdjustedMomentCoordinates F b)
      (actualAxisFreeMomentJet A Q C).toContinuousLinearMap 0 := by
  let Q : W≃L[ℝ]W := actualAxisMomentDiagonal (fun i↦Real.sqrt (b i 0))
    (fun i↦(Real.sqrt_pos.2 (hpos i)).ne')
  let C := (fderiv ℝ F 0).comp (ContinuousLinearMap.inr ℝ Y W)
  let J : V→L[ℝ]W := Q.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ Y W)
  have hbD : HasFDerivAt (fun x:V↦fun i↦Real.sqrt (b i x)•x.2 i) J 0 := by
    apply hasFDerivAt_pi''
    intro i
    let p : V→L[ℝ]ℂ :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : K↦ℂ) i).comp (ContinuousLinearMap.snd ℝ Y W)
    have hp : HasFDerivAt (fun x:V↦x.2 i) p 0 := p.hasFDerivAt
    have ha : ContDiffAt ℝ ∞ (fun x:V↦Real.sqrt (b i x)) 0 :=
      (hb i).sqrt (hpos i).ne'
    have h := (ha.differentiableAt (by simp)).hasFDerivAt.smul hp
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro x
    change Real.sqrt (b i 0)•x.2 i+
      fderiv ℝ (fun x:V↦Real.sqrt (b i x)) 0 x•((0:V).2 i)=Real.sqrt (b i 0)•x.2 i
    simp
  have h0 := ((hF.differentiableAt (by simp)).hasFDerivAt.sub_const (F 0)).prodMk hbD
  apply h0.congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  apply Prod.ext
  · change fderiv ℝ F 0 p=A p.1+C p.2
    have ep : p=(p.1,0)+(0,p.2) := by simp
    calc
      fderiv ℝ F 0 p=fderiv ℝ F 0 ((p.1,0)+(0,p.2)) := congrArg (fderiv ℝ F 0) ep
      _=A p.1+C p.2 := by rw [map_add,hA]; rfl
  · rfl

#print axioms actualAdjustedMomentCoordinates_smoothOn
#print axioms actualAdjustedMomentCoordinates_hasFDerivAt
end CannasHarness.Chapter28ActualAdjustedMomentDerivative
