import CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal
import CannasHarness.Chapter25ActualHopfNativePrincipalTransitions

/-! Local potentials of the original real Hopf connection. These are the
native pullbacks of the same normalized radian covector, through the two
original sections on the literal open caps. Their gauge difference on the
actual overlap is the pullback of the real angular covector under the
actual principal phase, without any choice of a real angle. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeCapConnection
open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeFibreDivision
open CannasHarness.Chapter25ActualHopfNativePrincipalTransitions
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart (bookRoundSphereDenominator)

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  actualHopfRadianGroupChartedSpace hopfUnitPhaseChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IRT" => ModelWithCorners.prod IR IT

def actualHopfCapPotential (i : Fin 2) (b : hopfCapOpen i) :
    TangentSpace IB b →L[ℝ] ℝ :=
  (actualHopfConnection (actualCapSection i b)).comp
    (mfderiv IB IT (fun x : hopfCapOpen i => actualCapSection i x) b)

set_option backward.isDefEq.respectTransparency false in
theorem actualHopfCapPotential_eval_contMDiff (i : Fin 2) :
    ContMDiff (ModelWithCorners.tangent IB) IR ∞
      (fun p : TangentBundle IB (hopfCapOpen i) => actualHopfCapPotential i p.1 p.2) := by
  let f : hopfCapOpen i → HopfS3 := fun b => actualCapSection i b
  have hf : ContMDiff IB IT ∞ f := actualCapSection_contMDiff i
  have hD : ContMDiff (ModelWithCorners.tangent IB) (ModelWithCorners.tangent IT) ∞
      (tangentMap IB IT f) := hf.contMDiff_tangentMap (by simp)
  change ContMDiff (ModelWithCorners.tangent IB) IR ∞
    ((fun p : TangentBundle IT HopfS3 => actualHopfConnection p.1 p.2) ∘ tangentMap IB IT f)
  exact actualHopfConnectionEvaluation_contMDiff.comp hD

private theorem actualHopfPotential_in_cap (i : Fin 2) (b x : hopfCapOpen i) :
    actualHopfConnectionPotential (actualCapSection i b) (actualCapSection i x) =
      capRadius i b.val * capRadius i x.val *
      (actualCapStereo i b.val * conj (actualCapStereo i x.val)).im := by
  change (conj ((capVector i b.val) 0) * (capVector i x.val) 0 +
    conj ((capVector i b.val) 1) * (capVector i x.val) 1).im = _
  have h (r s : ℝ) (w y : ℂ) :
      (conj (r : ℂ) * (s : ℂ) +
        conj ((r : ℂ) * conj w) * ((s : ℂ) * conj y)).im =
          r*s*(w*conj y).im := by
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj]
    rw [show (↑r : ℂ) * ↑s + (↑r * w) * (↑s * conj y) =
      (↑(r*s) : ℂ) + (↑(r*s) : ℂ) * (w * conj y) by push_cast; ring]
    simp [Complex.mul_im]
  by_cases hi : i = 0
  · simpa only [capVector,if_pos hi,Matrix.cons_val_zero,Matrix.cons_val_one,actualCapOff_stereo i b,
      actualCapOff_stereo i x] using
      h (capRadius i b.val) (capRadius i x.val) (actualCapStereo i b.val) (actualCapStereo i x.val)
  · simpa only [capVector,if_neg hi,Matrix.cons_val_zero,Matrix.cons_val_one,actualCapOff_stereo i b,
      actualCapOff_stereo i x,add_comm] using
      h (capRadius i b.val) (capRadius i x.val) (actualCapStereo i b.val) (actualCapStereo i x.val)

private def stereoRead (i : Fin 2) (b : hopfCapOpen i) : ℂ := actualCapStereo i b.val
private def stereoImagLinear (w : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (w • (Complex.conjCLE : ℂ →L[ℝ] ℂ))

private theorem stereoImagLinear_self (w : ℂ) : stereoImagLinear w w = 0 := by
  change (w * conj w).im = 0
  rw [Complex.mul_conj,Complex.ofReal_im]

private def stereoPotential (w : ℂ) (y : ℂ) : ℝ :=
  actualCapStereoRadius w * actualCapStereoRadius y * stereoImagLinear w y

private theorem stereoPotential_hasFDerivAt (w : ℂ) :
    HasFDerivAt (stereoPotential w) ((actualCapStereoRadius w)^2 • stereoImagLinear w) w := by
  have hR : DifferentiableAt ℝ actualCapStereoRadius w :=
    actualCapStereoRadius_contDiff.differentiable (by simp) w
  have h := (hR.hasFDerivAt.const_mul (actualCapStereoRadius w)).mul
    ((stereoImagLinear w).hasFDerivAt (x := w))
  change HasFDerivAt
    ((fun y => actualCapStereoRadius w * actualCapStereoRadius y) * ⇑(stereoImagLinear w))
    ((actualCapStereoRadius w)^2 • stereoImagLinear w) w
  simpa only [Pi.mul_apply,stereoImagLinear_self,zero_smul,add_zero,pow_two] using h

/-- Signed coordinate expression of the actual pulled-back connection in
either original cap stereographic coordinate, including each cap centre. -/
theorem actualHopfCapPotential_stereo (i : Fin 2) (b : hopfCapOpen i) (v : TangentSpace IB b) :
    actualHopfCapPotential i b v =
      - (conj (stereoRead i b) * (show ℂ from mfderiv IB IB (stereoRead i) b v)).im /
        bookRoundSphereDenominator (stereoRead i b) := by
  let w := stereoRead i b
  let dw : ℂ := mfderiv IB IB (stereoRead i) b v
  have hS := (actualCapSection_contMDiff i).mdifferentiableAt (x := b) (by simp)
  have hA := (actualHopfConnectionPotential_contMDiff (actualCapSection i b)).mdifferentiableAt
    (x := actualCapSection i b) (by simp)
  have hread : MDifferentiableAt IB IB (stereoRead i) b :=
    (actualCapStereo_contMDiff i).mdifferentiableAt (by simp)
  have hP : MDifferentiableAt IB IR (stereoPotential w) w :=
    (stereoPotential_hasFDerivAt w).hasMFDerivAt.mdifferentiableAt
  have he : actualHopfConnectionPotential (actualCapSection i b) ∘
      (fun x : hopfCapOpen i => actualCapSection i x) = stereoPotential w ∘ stereoRead i := by
    funext x
    rw [Function.comp_apply,actualHopfPotential_in_cap,actualCapRadius_stereo i b,actualCapRadius_stereo i x]
    rfl
  have ha := mfderiv_comp_apply b hA hS v
  change _ = actualHopfCapPotential i b v at ha
  rw [he] at ha
  rw [← ha,mfderiv_comp_apply b hP hread v,mfderiv_eq_fderiv,(stereoPotential_hasFDerivAt w).fderiv]
  change actualCapStereoRadius w ^ 2 * (w * conj dw).im =
    -(conj w * dw).im / bookRoundSphereDenominator w
  have hsq : actualCapStereoRadius w ^ 2 = (bookRoundSphereDenominator w)⁻¹ := by
    change actualCapStereoRadius (actualCapStereo i b.val) ^ 2 =
      (bookRoundSphereDenominator (actualCapStereo i b.val))⁻¹
    rw [← actualCapRadius_stereo i b,capRadius,Real.sq_sqrt]
    · rw [actualCapStereo_denominator i b]
      have hp : 1 + capSign i * baseHeight b.val > 0 := b.property
      field_simp [hp.ne']
    · exact div_nonneg b.property.le (by norm_num)
  have him : (w * conj dw).im = -(conj w * dw).im := by
    rw [← Complex.conj_im, map_mul,Complex.conj_conj]
  rw [hsq,him,div_eq_mul_inv,mul_comm]

/-- The actual radian angular covector, expressed without an angle lift
using the derivative of the genuine original unit-phase map. -/
def actualHopfRadianAngular (g : RadianGroup) : TangentSpace IR g →L[ℝ] ℝ :=
  mfderiv IR IR
    (fun h : RadianGroup =>
      (conj (actualHopfRadianUnitPhase g).val * (actualHopfRadianUnitPhase h).val).im) g

private theorem actualHopfScalar_two_phases (g h : RadianGroup) (z : HopfS3) :
    actualHopfFibreScalar (rotate g z,rotate h z) =
      conj (actualHopfRadianUnitPhase g).val * (actualHopfRadianUnitPhase h).val := by
  let u := (actualHopfRadianUnitPhase g).val
  let w := (actualHopfRadianUnitPhase h).val
  have h0 : conj (z.val 0) * z.val 0 = (Complex.normSq (z.val 0) : ℂ) := by
    rw [mul_comm,Complex.mul_conj]
  have h1 : conj (z.val 1) * z.val 1 = (Complex.normSq (z.val 1) : ℂ) := by
    rw [mul_comm,Complex.mul_conj]
  change conj ((rotate g z).val 0) * (rotate h z).val 0 +
    conj ((rotate g z).val 1) * (rotate h z).val 1 = _
  simp only [rotate_coordinate]
  change conj (u*z.val 0)*(w*z.val 0) + conj (u*z.val 1)*(w*z.val 1) = conj u*w
  simp only [map_mul]
  calc
    _ = (conj u*w)*(conj (z.val 0)*z.val 0 + conj (z.val 1)*z.val 1) := by ring
    _ = _ := by rw [h0,h1,← Complex.ofReal_add,hopfSphere_unit,Complex.ofReal_one,mul_one]

theorem actualHopfConnection_along_phase (z : HopfS3) (g : RadianGroup) (v : TangentSpace IR g) :
    actualHopfConnection (rotate g z)
      (mfderiv IR IT (fun h : RadianGroup => rotate h z) g v) = actualHopfRadianAngular g v := by
  have hA := (actualHopfConnectionPotential_contMDiff (rotate g z)).mdifferentiableAt
    (x := rotate g z) (by simp)
  have hr : MDifferentiableAt IR IT (fun h : RadianGroup => rotate h z) g :=
    (actualHopfRotate_joint_contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have he : actualHopfConnectionPotential (rotate g z) ∘ (fun h : RadianGroup => rotate h z) =
      fun h => (conj (actualHopfRadianUnitPhase g).val * (actualHopfRadianUnitPhase h).val).im :=
    funext fun h => congrArg Complex.im (actualHopfScalar_two_phases g h z)
  exact (mfderiv_comp_apply g hA hr v).symm.trans
    (congrArg (fun f : RadianGroup → ℝ => mfderiv IR IR f g v) he)

/-- The fixed-action invariance and the phase-angular term on the genuine
native product, with both variations allowed at the same point. -/
theorem actualHopfConnection_joint_rotate (g : RadianGroup) (z : HopfS3)
    (u : TangentSpace IR g) (v : TangentSpace IT z) :
    actualHopfConnection (rotate g z)
      (mfderiv IRT IT (fun p : RadianGroup × HopfS3 => rotate p.1 p.2) (g,z) (u,v)) =
      actualHopfRadianAngular g u + actualHopfConnection z v := by
  have h : MDifferentiableAt IRT IT (fun p : RadianGroup × HopfS3 => rotate p.1 p.2) (g,z) :=
    actualHopfRotate_joint_contMDiff.mdifferentiableAt (by simp)
  rw [mfderiv_prod_eq_add_apply h,map_add]
  exact congrArg₂ (· + ·) (actualHopfConnection_along_phase z g u)
    (actualHopfConnection_fixed_phase_invariant g z v)

local notation "O" => actualHopfNativeCapOverlap

private theorem pullbacks_split {i j : Fin 2} (b : O i j) (v : TangentSpace IB b) :
    actualHopfCapPotential i (actualHopfOverlapLeft i j b)
      (mfderiv IB IB (actualHopfOverlapLeft i j) b v) =
        actualHopfRadianAngular (actualHopfOverlapRadianPhase i j b)
          (mfderiv IB IR (actualHopfOverlapRadianPhase i j) b v) +
        actualHopfCapPotential j (actualHopfOverlapRight i j b)
          (mfderiv IB IB (actualHopfOverlapRight i j) b v) := by
  let l := actualHopfOverlapLeft i j
  let r := actualHopfOverlapRight i j
  let s := fun x : O i j => actualCapSection j (r x)
  let t := fun x : O i j => actualCapSection i (l x)
  let g := actualHopfOverlapRadianPhase i j
  have hle : O i j ≤ hopfCapOpen i := fun _ h => h.1
  have hre : O i j ≤ hopfCapOpen j := fun _ h => h.2
  have hl : ContMDiff (M' := ↥(hopfCapOpen i)) IB IB ∞ l := contMDiff_inclusion hle
  have hr : ContMDiff (M' := ↥(hopfCapOpen j)) IB IB ∞ r := contMDiff_inclusion hre
  have hj := (actualCapSection_contMDiff j).mdifferentiableAt (x := r b) (by simp)
  have hi := (actualCapSection_contMDiff i).mdifferentiableAt (x := l b) (by simp)
  have hS : MDifferentiableAt IB IT s b :=
    ((actualCapSection_contMDiff j).comp hr).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt IB IR g b :=
    (actualHopfOverlapRadianPhase_contMDiff i j).mdifferentiableAt (by simp)
  have hR : MDifferentiableAt IRT IT
      (fun p : RadianGroup × HopfS3 => rotate p.1 p.2) (g b,s b) :=
    actualHopfRotate_joint_contMDiff.mdifferentiableAt (by simp)
  have he : (fun p : RadianGroup × HopfS3 => rotate p.1 p.2) ∘
      (fun x : O i j => (g x,s x)) = t := by
    funext x
    have hx := actualHopfNativeProductTransition_compat i j (x,1)
    change ((actualCapDiffeomorph j).symm
      (r x,actualHopfRadianPhaseDiffeomorph (actualHopfNativeProductTransition i j (x,1)).2)).val =
      ((actualCapDiffeomorph i).symm (l x,actualHopfRadianPhaseDiffeomorph 1)).val at hx
    rw [actualHopfNativeProductTransition_formula] at hx
    change unitPhaseScale (actualHopfRadianPhaseDiffeomorph (1 * g x)) (s x) =
      unitPhaseScale (actualHopfRadianPhaseDiffeomorph 1) (t x) at hx
    rw [one_mul] at hx
    change unitPhaseScale (actualHopfRadianUnitPhase (g x)) (s x) =
      unitPhaseScale (actualHopfRadianUnitPhase 1) (t x) at hx
    rw [← actualHopfRotate_eq_phaseScale,← actualHopfRotate_eq_phaseScale] at hx
    letI := CannasHarness.Chapter24WeightedActualProjectivization.circleLevelAction unitWeights unitLevel
    change g x • s x = (1 : RadianGroup) • t x at hx
    rw [one_smul] at hx
    exact hx
  have hD := mfderiv_comp_apply b hR (hG.prodMk hS) v
  rw [he,mfderiv_prodMk hG hS] at hD
  have hZ : rotate (g b) (s b) = t b := congrFun he b
  have ht := mfderiv_comp_apply b hi (hl.mdifferentiableAt (by simp)) v
  have hs := mfderiv_comp_apply b hj (hr.mdifferentiableAt (by simp)) v
  change mfderiv IB IT t b v = _ at ht
  change mfderiv IB IT s b v = _ at hs
  have h := actualHopfConnection_joint_rotate (g b) (s b)
      (mfderiv IB IR g b v) (mfderiv IB IT s b v)
  rw [hZ] at h
  change actualHopfCapPotential i (l b) (mfderiv IB IB l b v) =
    actualHopfRadianAngular (g b) (mfderiv IB IR g b v) +
      actualHopfCapPotential j (r b) (mfderiv IB IB r b v)
  change actualHopfConnection (t b) _ = _ + actualHopfConnection (s b) _
  have hD' : mfderiv IB IT t b v =
      mfderiv IRT IT (fun p : RadianGroup × HopfS3 => rotate p.1 p.2) (g b,s b)
        (mfderiv IB IR g b v,mfderiv IB IT s b v) := hD
  exact (congrArg (actualHopfConnection (t b)) ht.symm).trans
    ((congrArg (actualHopfConnection (t b)) hD').trans
      (h.trans (congrArg (fun u : X3 => actualHopfRadianAngular (g b) (mfderiv IB IR g b v) +
        actualHopfConnection (s b) u) hs)))

/-- On the actual overlap, s_i = τ_ij · s_j. The connection potentials
therefore differ by the native angular pullback with this sign. -/
theorem actualHopfCapPotential_overlap (i j : Fin 2) (b : O i j) (v : TangentSpace IB b) :
    actualHopfCapPotential i (actualHopfOverlapLeft i j b)
      (mfderiv IB IB (actualHopfOverlapLeft i j) b v) -
        actualHopfCapPotential j (actualHopfOverlapRight i j b)
          (mfderiv IB IB (actualHopfOverlapRight i j) b v) =
      actualHopfRadianAngular (actualHopfOverlapRadianPhase i j b)
        (mfderiv IB IR (actualHopfOverlapRadianPhase i j) b v) := by
  rw [pullbacks_split,add_sub_cancel_right]

#print axioms actualHopfCapPotential_eval_contMDiff
#print axioms actualHopfCapPotential_stereo
#print axioms actualHopfConnection_along_phase
#print axioms actualHopfConnection_joint_rotate
#print axioms actualHopfCapPotential_overlap
end CannasHarness.Chapter25ActualHopfNativeCapConnection
