import CannasHarness.Chapter28ActualRelativeAffineSlope
import CannasHarness.Chapter28ActualPhysicalGaugeAnchorLift
import CannasHarness.Chapter28ActualPhysicalPeriodAngleDifference

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualPhysicalPeriodAngleDifference
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualPhysicalGaugeAnchorLift
open CannasHarness.Chapter28ActualRelativeAffineSlope

variable {N:Type} [Fintype N]
local notation "V" => (CircleProductModel N→L[ℝ]ℝ)
local notation "A" => (N→ℝ)
local notation "G" => (N→Circle)

def actualPhysicalPotentialPhase (Q:Set V) (f:V→ℝ) (C:G) : V→G :=
  fun v↦C*actualStockPeriodExp (actualPhysicalGaugeAngle Q f v)

omit [Fintype N] in
theorem actualStockPeriodExp_of_integer
    (κ:A) (h:∀i:N,κ i∈range (Int.cast:ℤ→ℝ)) :
    actualStockPeriodExp κ=(1:G) := by
  funext i
  obtain ⟨m,hm⟩ := h i
  change Circle.exp (2*Real.pi*κ i)=1
  rw [←hm]
  exact Circle.exp_eq_one.mpr ⟨m,by ring⟩

theorem actualPhysicalScalar_hasFDerivWithinAt_covector (Q:Set V) (f:V→ℝ) (v:V)
    (hf:DifferentiableWithinAt ℝ f Q v) :
    HasFDerivWithinAt f (actualOriginalPhysicalAngleCovector (actualPhysicalGaugeAngle Q f v)) Q v := by
  have he : actualOriginalPhysicalAngleCovector (actualPhysicalGaugeAngle Q f v)=fderivWithin ℝ f Q v := by
    ext w
    exact actualPhysicalGaugeAngle_covector Q f v w
  rw [he]
  exact hf.hasFDerivWithinAt

/-- Remove the true difference of lifts on all of the second
window, not merely as an equality at the anchor. -/
def actualSubtractPhysicalAffine (f:V→ℝ) (q:V) (κ:A) (c:ℝ) : V→ℝ :=
  fun v↦f v-(c+actualOriginalPhysicalAngleCovector κ (v-q))

set_option backward.isDefEq.respectTransparency true in
theorem actualSubtractPhysicalAffine_contDiffOn
    (Q:Set V) (f:V→ℝ) (q:V) (κ:A) (c:ℝ) (hf:ContDiffOn ℝ ∞ f Q) :
    ContDiffOn ℝ ∞ (actualSubtractPhysicalAffine f q κ c) Q := by
  let L := actualOriginalPhysicalAngleCovector κ
  have h : ContDiff ℝ ∞ (fun v:V↦c+L (v-q)) :=
    contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  exact hf.sub h.contDiffOn

theorem actualSubtractPhysicalAffine_phase
    (Q:Set V) (f:V→ℝ) (q:V) (κ:A) (c:ℝ) (hκ:actualStockPeriodExp κ=(1:G))
    (v:V) (hu:UniqueDiffWithinAt ℝ Q v) (hf:DifferentiableWithinAt ℝ f Q v) :
    actualPhysicalPotentialPhase Q (actualSubtractPhysicalAffine f q κ c) 1 v=
      actualPhysicalPotentialPhase Q f 1 v := by
  let L := actualOriginalPhysicalAngleCovector κ
  have hL := (actualCenteredAffine_hasFDerivAt L q v c).hasFDerivWithinAt (s:=Q)
  have hD := (actualPhysicalScalar_hasFDerivWithinAt_covector Q f v hf).sub hL
  have he : actualPhysicalGaugeAngle Q (actualSubtractPhysicalAffine f q κ c) v=
      actualPhysicalGaugeAngle Q f v-κ := by
    apply actualPhysicalGaugeAngle_of_hasFDerivWithinAt Q _ v _ hu
    rw [_root_.map_sub]
    exact hD
  change 1*actualStockPeriodExp (actualPhysicalGaugeAngle Q (actualSubtractPhysicalAffine f q κ c) v)=
    1*actualStockPeriodExp (actualPhysicalGaugeAngle Q f v)
  rw [he,one_mul,one_mul]
  calc
    _ = actualStockPeriodExp (actualPhysicalGaugeAngle Q f v-κ)*actualStockPeriodExp κ := by rw [hκ,mul_one]
    _ = _ := by rw [←actualStockPeriodExp_add,sub_add_cancel]

/-- Same physical coordinates, real affine adjustment and literal
within derivatives. No independence from the chosen representative
of the affine term is implicit. -/
structure ActualAlignedPhysicalPotentialPair (P U₀ U₁:Set V)
    (f₀ f₁:V→ℝ) (C₀ C₁:G) (q:V) where
  periodDifference : A
  scalarOffset : ℝ
  phase_period : actualStockPeriodExp periodDifference=1
  integer_period : ∀i:N,periodDifference i∈range (Int.cast:ℤ→ℝ)
  left : V→ℝ
  right : V→ℝ
  left_formula : left=actualPhysicalGaugeAbsorbedScalar f₀ q C₀
  right_formula : right=actualSubtractPhysicalAffine (actualPhysicalGaugeAbsorbedScalar f₁ q C₁)
    q periodDifference scalarOffset
  left_smooth : ContDiffOn ℝ ∞ left (P∩U₀)
  right_smooth : ContDiffOn ℝ ∞ right (P∩U₁)
  left_phase : EqOn (actualPhysicalPotentialPhase (P∩U₀) left 1)
    (actualPhysicalPotentialPhase (P∩U₀) f₀ C₀) (P∩U₀)
  right_phase : EqOn (actualPhysicalPotentialPhase (P∩U₁) right 1)
    (actualPhysicalPotentialPhase (P∩U₁) f₁ C₁) (P∩U₁)
  same_scalar : EqOn right left (P∩(U₀∩U₁))
  same_derivative : EqOn (fderivWithin ℝ right (P∩U₁))
    (fderivWithin ℝ left (P∩U₀)) (P∩(U₀∩U₁))

/-- Actual phase equality on a preconnected true overlap fixes
one integral slope and one scalar offset. Removing them preserves
the ENTIRE second old phase and matches both true scalar and
within derivative throughout the overlap. -/
theorem exists_actualAlignedPhysicalPotentialPair
    (P U₀ U₁:Set V) (hP:Convex ℝ P) (hi:(interior P).Nonempty)
    (ho₀:IsOpen U₀) (ho₁:IsOpen U₁) (hc:IsPreconnected (P∩(U₀∩U₁))) (q:V) (hq:q∈P∩(U₀∩U₁))
    (f₀ f₁:V→ℝ) (C₀ C₁:G) (hf₀:ContDiffOn ℝ ∞ f₀ (P∩U₀)) (hf₁:ContDiffOn ℝ ∞ f₁ (P∩U₁))
    (hEq:EqOn (actualPhysicalPotentialPhase (P∩U₀) f₀ C₀)
      (actualPhysicalPotentialPhase (P∩U₁) f₁ C₁) (P∩(U₀∩U₁))) :
    Nonempty (ActualAlignedPhysicalPotentialPair P U₀ U₁ f₀ f₁ C₀ C₁ q) := by
  let Q₀ := P∩U₀
  let Q₁ := P∩U₁
  let Q := P∩(U₀∩U₁)
  let fL := actualPhysicalGaugeAbsorbedScalar f₀ q C₀
  let F := actualPhysicalGaugeAbsorbedScalar f₁ q C₁
  let aL := actualPhysicalGaugeAngle Q₀ fL
  let aR := actualPhysicalGaugeAngle Q₁ F
  let κ := aR q-aL q
  let c := F q-fL q
  let fR := actualSubtractPhysicalAffine F q κ c
  have hu := uniqueDiffOn_convex hP hi
  have hu₀ : UniqueDiffOn ℝ Q₀ := hu.inter ho₀
  have hu₁ : UniqueDiffOn ℝ Q₁ := hu.inter ho₁
  have hs₀ : Q⊆Q₀ := fun _ hv↦⟨hv.1,hv.2.1⟩
  have hs₁ : Q⊆Q₁ := fun _ hv↦⟨hv.1,hv.2.2⟩
  have hL : ContDiffOn ℝ ∞ fL Q₀ := actualPhysicalGaugeAbsorbedScalar_contDiffOn Q₀ f₀ q C₀ hf₀
  have hF : ContDiffOn ℝ ∞ F Q₁ := actualPhysicalGaugeAbsorbedScalar_contDiffOn Q₁ f₁ q C₁ hf₁
  have hphase₀ : EqOn (actualPhysicalPotentialPhase Q₀ fL 1) (actualPhysicalPotentialPhase Q₀ f₀ C₀) Q₀ := by
    intro v hv
    simp only [actualPhysicalPotentialPhase,one_mul]
    exact actualPhysicalGaugeAbsorbedScalar_phase Q₀ f₀ q C₀ v (hu₀ v hv) (hf₀.differentiableOn (by simp) v hv)
  have hphase₁ : EqOn (actualPhysicalPotentialPhase Q₁ F 1) (actualPhysicalPotentialPhase Q₁ f₁ C₁) Q₁ := by
    intro v hv
    simp only [actualPhysicalPotentialPhase,one_mul]
    exact actualPhysicalGaugeAbsorbedScalar_phase Q₁ f₁ q C₁ v (hu₁ v hv) (hf₁.differentiableOn (by simp) v hv)
  have hPhase (v:V) (hv:v∈Q) : (1:G)*actualStockPeriodExp (aR v)=1*actualStockPeriodExp (aL v) :=
    (hphase₁ (hs₁ hv)).trans ((hEq hv).symm.trans (hphase₀ (hs₀ hv)).symm)
  obtain ⟨hκ',hAngle⟩ := actualOriginalPhysicalPeriodAngleDifference_constant Q hc q hq aR aL
    ((actualPhysicalGaugeAngle_contDiffOn Q₁ F hu₁ hF).continuousOn.mono hs₁)
    ((actualPhysicalGaugeAngle_contDiffOn Q₀ fL hu₀ hL).continuousOn.mono hs₀) 1 1 hPhase
  have hκ : actualStockPeriodExp κ=(1:G) := by simpa only [div_one] using hκ'
  have hInt : ∀i:N,κ i∈range (Int.cast:ℤ→ℝ) := by
    intro i
    simpa only [sub_zero] using actualOriginalStockPeriodExp_eq_integerDifference κ (0:A)
      (hκ.trans actualStockPeriodExp_zero.symm) i
  have hDR (v:V) (hv:v∈Q) :
      HasFDerivWithinAt F (actualOriginalPhysicalAngleCovector (aR v)) Q v :=
    (actualPhysicalScalar_hasFDerivWithinAt_covector Q₁ F v (hF.differentiableOn (by simp) v (hs₁ hv))).mono hs₁
  have hDL (v:V) (hv:v∈Q) :
      HasFDerivWithinAt fL (actualOriginalPhysicalAngleCovector (aL v)) Q v :=
    (actualPhysicalScalar_hasFDerivWithinAt_covector Q₀ fL v (hL.differentiableOn (by simp) v (hs₀ hv))).mono hs₀
  have hSlope (v:V) (hv:v∈Q) : HasFDerivWithinAt (fun u↦F u-fL u)
      (actualOriginalPhysicalAngleCovector κ) Q v := by
    have h := (hDR v hv).sub (hDL v hv)
    rw [←_root_.map_sub,show aR v-aL v=κ from hAngle hv] at h
    exact h
  have hAffine := actualRelativeConstantWithinSlope_affine P (U₀∩U₁) hP hi (ho₀.inter ho₁) hc q hq
    (fun u↦F u-fL u) (actualOriginalPhysicalAngleCovector κ) hSlope
  have hAgree : EqOn fR fL Q := by
    intro v hv
    have h : F v-fL v=c+actualOriginalPhysicalAngleCovector κ (v-q) := hAffine hv
    change F v-(c+actualOriginalPhysicalAngleCovector κ (v-q))=fL v
    rw [←h,sub_sub_cancel]
  have hR : ContDiffOn ℝ ∞ fR Q₁ := actualSubtractPhysicalAffine_contDiffOn Q₁ F q κ c hF
  refine ⟨⟨κ,c,hκ,hInt,fL,fR,rfl,rfl,hL,hR,hphase₀,?_,hAgree,?_⟩⟩
  · intro v hv
    exact (actualSubtractPhysicalAffine_phase Q₁ F q κ c hκ v (hu₁ v hv)
      (hF.differentiableOn (by simp) v hv)).trans (hphase₁ hv)
  · intro v hv
    have un := (hu.inter (ho₀.inter ho₁)) v hv
    have hOne := ((hR.differentiableOn (by simp) v (hs₁ hv)).hasFDerivWithinAt.mono hs₁).congr' hAgree.symm hv
    have hTwo := (hL.differentiableOn (by simp) v (hs₀ hv)).hasFDerivWithinAt.mono hs₀
    exact (hOne.fderivWithin un).symm.trans (hTwo.fderivWithin un)

#print axioms actualStockPeriodExp_of_integer
#print axioms actualSubtractPhysicalAffine_phase
#print axioms exists_actualAlignedPhysicalPotentialPair
end CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
