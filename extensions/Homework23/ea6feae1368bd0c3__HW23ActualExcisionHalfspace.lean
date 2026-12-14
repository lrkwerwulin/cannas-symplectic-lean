import CannasHarness.HW23PositiveRadialHalfspace
import CannasHarness.HW23ActualFixedPointExcision
import CannasHarness.HW23ActualInnerBoundaryOrientation

/-! Genuine ambient smooth halfspace coordinates along the actual finite
fixed-point excision. The assertion is local and does not register a
global manifold-with-boundary structure or a Stokes theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
noncomputable section
open Set Function ChartedSpace IsManifold Metric
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualExcisionHalfspace
open CannasHarness.Smooth.HW23PositiveRadialHalfspace
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ,P)

private def ordinaryAmbientChart (p : M) : OpenPartialHomeomorph M E where
  toPartialEquiv := extChartAt IE p
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p
  continuousOn_toFun := continuousOn_extChartAt p
  continuousOn_invFun := continuousOn_extChartAt_symm p

private def rotatedOrdinaryFrame (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (a : ℂ) (ha : star a ≠ 0) :
    E ≃ₜ P :=
  (((Homeomorph.addRight (-(extChartAt IE p p))).trans e.toContinuousLinearEquiv.toHomeomorph).trans
    (Homeomorph.mulLeft₀ (star a) ha)).trans Complex.equivRealProdCLM.toHomeomorph

private theorem rotatedOrdinaryFrame_apply (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (a : ℂ)
    (ha : star a ≠ 0) (y : E) :
    rotatedOrdinaryFrame p e a ha y =
      Complex.equivRealProdCLM (star a * e (y-extChartAt IE p p)) := by
  rw [sub_eq_add_neg]
  rfl

private theorem rotatedOrdinaryFrame_symm_apply (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (a : ℂ)
    (ha : star a ≠ 0) (w : P) :
    (rotatedOrdinaryFrame p e a ha).symm w =
      e.symm ((star a)⁻¹ * Complex.equivRealProdCLM.symm w) + extChartAt IE p p := by
  change e.symm ((star a)⁻¹ * Complex.equivRealProdCLM.symm w) +
    -(-(extChartAt IE p p)) = _
  rw [neg_neg]

private theorem rotatedOrdinaryFrame_smooth (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (a : ℂ)
    (ha : star a ≠ 0) : ContDiff ℝ ∞ (rotatedOrdinaryFrame p e a ha : E → P) := by
  have h : ContDiff ℝ ∞ (fun y : E =>
      Complex.equivRealProdCLM (star a * e (y-extChartAt IE p p))) :=
    Complex.equivRealProdCLM.contDiff.comp (contDiff_const.mul
      (e.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)))
  rw [show (rotatedOrdinaryFrame p e a ha : E → P) = _ from
    funext (rotatedOrdinaryFrame_apply p e a ha)]
  exact h

private theorem rotatedOrdinaryFrame_symm_smooth (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (a : ℂ)
    (ha : star a ≠ 0) : ContDiff ℝ ∞ ((rotatedOrdinaryFrame p e a ha).symm : P → E) := by
  have h : ContDiff ℝ ∞ (fun w : P =>
      e.symm ((star a)⁻¹ * Complex.equivRealProdCLM.symm w) + extChartAt IE p p) :=
    (e.symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_const.mul Complex.equivRealProdCLM.symm.contDiff)).add contDiff_const
  rw [show ((rotatedOrdinaryFrame p e a ha).symm : P → E) = _ from
    funext (rotatedOrdinaryFrame_symm_apply p e a ha)]
  exact h

private theorem rotatedOrdinaryFrame_sq (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (a : ℂ)
    (ha : star a ≠ 0) (hN : ‖a‖ = 1) (y : E) :
    (rotatedOrdinaryFrame p e a ha y).1^2+(rotatedOrdinaryFrame p e a ha y).2^2 =
      dist y (extChartAt IE p p) ^ 2 := by
  rw [rotatedOrdinaryFrame_apply]
  let b := star a * e (y-extChartAt IE p p)
  have hb : ‖b‖ = dist y (extChartAt IE p p) := by
    rw [show b = star a * e (y-extChartAt IE p p) from rfl,norm_mul,norm_star,hN,one_mul,
      e.norm_map,dist_eq_norm]
  change b.re^2+b.im^2 = dist y (extChartAt IE p p)^2
  rw [← hb,Complex.sq_norm,Complex.normSq_apply]
  ring

private theorem rotatedOrdinaryFrame_radial (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (a : ℂ)
    (ha : star a ≠ 0) (hN : ‖a‖ = 1) (r : ℝ) :
    rotatedOrdinaryFrame p e a ha (extChartAt IE p p + r • e.symm a) = (r,0) := by
  have hU : star a * a = (1 : ℂ) := by
    have hM := Complex.mul_conj a
    change a * star a = (Complex.normSq a : ℂ) at hM
    rw [mul_comm,hM,Complex.normSq_eq_norm_sq,hN,one_pow,Complex.ofReal_one]
  rw [rotatedOrdinaryFrame_apply,add_sub_cancel_left,map_smul,e.apply_symm_apply,
    Complex.real_smul,← mul_left_comm,hU,mul_one]
  exact Prod.ext (Complex.ofReal_re r) (Complex.ofReal_im r)

private def rotatedOrdinaryLinear (e : E ≃ₗᵢ[ℝ] ℂ) (a : ℂ) : E →L[ℝ] P :=
  Complex.equivRealProdCLM.toContinuousLinearMap.comp
    (((ContinuousLinearMap.mul ℝ ℂ) (star a)).comp e.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem rotatedOrdinaryFrame_hasFDerivAt (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (a : ℂ)
    (ha : star a ≠ 0) (y : E) :
    HasFDerivAt (rotatedOrdinaryFrame p e a ha : E → P) (rotatedOrdinaryLinear e a) y := by
  have h := (rotatedOrdinaryLinear e a).hasFDerivAt.comp y
    ((hasFDerivAt_id y).sub_const (extChartAt IE p p))
  have he : (rotatedOrdinaryFrame p e a ha : E → P) =
      (fun z : E => rotatedOrdinaryLinear e a (z-extChartAt IE p p)) :=
    funext (rotatedOrdinaryFrame_apply p e a ha)
  rw [he]
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using h

private theorem rotatedOrdinaryLinear_radial_tangent (e : E ≃ₗᵢ[ℝ] ℂ) (a : ℂ)
    (hN : ‖a‖ = 1) :
    rotatedOrdinaryLinear e a (e.symm a) = (1,0) ∧
    rotatedOrdinaryLinear e a (e.symm (Complex.I*a)) = (0,1) := by
  have hU : star a * a = (1 : ℂ) := by
    have hM := Complex.mul_conj a
    change a * star a = (Complex.normSq a : ℂ) at hM
    rw [mul_comm,hM,Complex.normSq_eq_norm_sq,hN,one_pow,Complex.ofReal_one]
  constructor
  · change Complex.equivRealProdCLM (star a * e (e.symm a)) = _
    rw [e.apply_symm_apply,hU]
    exact Prod.ext Complex.one_re Complex.one_im
  · change Complex.equivRealProdCLM (star a * e (e.symm (Complex.I*a))) = _
    rw [e.apply_symm_apply,mul_left_comm (star a) Complex.I a,hU,mul_one]
    exact Prod.ext Complex.I_re Complex.I_im

variable [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem ambientRadialHalfspace_smooth
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (a : ℂ) (ha : star a ≠ 0) (r : ℝ) :
    let A := ordinaryAmbientChart (E := E) p
    let L := rotatedOrdinaryFrame p e a ha
    let B := (A.trans L.toOpenPartialHomeomorph).trans (radialPlaneFlatten r)
    ContMDiffOn IE IP ∞ B B.source ∧ ContMDiffOn IP IE ∞ B.symm B.target := by
  let A := ordinaryAmbientChart (E := E) p
  let L := rotatedOrdinaryFrame p e a ha
  let B₁ := A.trans L.toOpenPartialHomeomorph
  let B₂ := radialPlaneFlatten r
  let B := B₁.trans B₂
  have hA : ContMDiffOn IE IE ∞ A A.source := by
    change ContMDiffOn IE IE ∞ (extChartAt IE p) (extChartAt IE p).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hAi : ContMDiffOn IE IE ∞ A.symm A.target :=
    contMDiffOn_extChartAt_symm p
  have hL : ContMDiff IP IE ∞ (L.symm : P → E) :=
    (rotatedOrdinaryFrame_symm_smooth p e a ha).contMDiff
  have hB₁ : ContMDiffOn IE IP ∞ B₁ B₁.source := by
    have hF := (rotatedOrdinaryFrame_smooth p e a ha).contMDiff.comp_contMDiffOn hA
    apply hF.mono
    intro x hx
    rw [show B₁.source = A.source ∩ A ⁻¹' L.toOpenPartialHomeomorph.source from A.trans_source L.toOpenPartialHomeomorph]
      at hx
    exact hx.1
  have hB₁i : ContMDiffOn IP IE ∞ B₁.symm B₁.target := by
    apply hAi.comp hL.contMDiffOn
    intro w hw
    rw [show B₁.target = L.toOpenPartialHomeomorph.target ∩
      L.toOpenPartialHomeomorph.symm ⁻¹' A.target from A.trans_target L.toOpenPartialHomeomorph] at hw
    exact hw.2
  refine ⟨?_,?_⟩
  · have hF := (radialPlaneFlatten_smooth r).contMDiff.comp_contMDiffOn hB₁
    exact hF.mono (fun x hx => by
      rw [show B.source = B₁.source ∩ B₁ ⁻¹' B₂.source from B₁.trans_source B₂] at hx
      exact hx.1)
  · have hTarget : B.target ⊆ B₂.target := fun z hz => by
      rw [show B.target = B₂.target ∩ B₂.symm ⁻¹' B₁.target from B₁.trans_target B₂] at hz
      exact hz.1
    have hMaps : MapsTo B₂.symm B.target B₁.target := fun z hz => by
      rw [show B.target = B₂.target ∩ B₂.symm ⁻¹' B₁.target from B₁.trans_target B₂] at hz
      exact hz.2
    exact hB₁i.comp (((radialPlaneFlatten_inverse_smooth r).contMDiffOn).mono hTarget) hMaps

variable [ProperSpace E] [T2Space M] [AddAction RadianCircle M]
local notation "F" => actualSurfaceFixedSet M

/-- An ambient smooth chart at each actual excision circle point, whose
first coordinate reads the exact exterior side of the true excised
complement. One common R works at every marked fixed point and every
smaller positive r. -/
theorem actualExcision_localHalfspace (hF : (F).Finite) (e : E ≃ₗᵢ[ℝ] ℂ) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R →
    ∀ (p : M), p ∈ F → ∀ t : ℝ, ∃ H : OpenPartialHomeomorph M P,
      actualClockwiseNativeCircle p e r t ∈ H.source ∧
      H (actualClockwiseNativeCircle p e r t) = (0,0) ∧
      ContMDiffOn IE IP ∞ H H.source ∧ ContMDiffOn IP IE ∞ H.symm H.target ∧
      (let y := ordinaryFixedPointChartCircle p e r (-t)
       let a := ordinaryUnitClock (-t)
       let D : E →L[ℝ] P := mfderiv IE IP H (actualClockwiseNativeCircle p e r t)
       D (ordinaryChartInverseD p y (e.symm a)) = (2*r,0) ∧
       D (ordinaryChartInverseD p y (e.symm (Complex.I*a))) = (0,1)) ∧
      ∀ x ∈ H.source,
        (H x).1 = dist (extChartAt IE p x) (extChartAt IE p p)^2-r^2 ∧
        (H x).2 = (star (ordinaryUnitClock (-t)) *
          e (extChartAt IE p x-extChartAt IE p p)).im ∧
        (x ∈ (actualFiniteFixedExcision (E := E) r : Set M) ↔ 0 ≤ (H x).1) := by
  obtain ⟨R,hR,hU⟩ := actualFiniteFixedDisks_commonRadius (E := E) hF
  refine ⟨R,hR,?_⟩
  intro r hr hrr p hp t
  obtain ⟨hSep,hBig⟩ := hU R hR le_rfl
  obtain ⟨_,hSmall⟩ := hU r hr hrr.le
  let c := extChartAt IE p
  let a := ordinaryUnitClock (-t)
  have haN : ‖a‖ = 1 := ordinaryUnitClock_norm (-t)
  have ha : star a ≠ 0 := by
    intro h
    have hh := congrArg norm h
    rw [norm_star,haN,norm_zero] at hh
    exact one_ne_zero hh
  let A := ordinaryAmbientChart (E := E) p
  let L := rotatedOrdinaryFrame p e a ha
  let B₁ := A.trans L.toOpenPartialHomeomorph
  let B := B₁.trans (radialPlaneFlatten r)
  let U := actualFixedOpenDisk (E := E) p R
  have hOpen : IsOpen U :=
    actualFixedOpenDisk_isOpen p R (ball_subset_closedBall.trans (hBig p hp).1)
  let H := B.restrOpen U hOpen
  let y := ordinaryFixedPointChartCircle p e r (-t)
  let q := actualClockwiseNativeCircle p e r t
  have hyBall : y ∈ ball (c p) R := by
    change dist (c p+r • e.symm a) (c p) < R
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      e.symm.norm_map,haN,mul_one]
    exact hrr
  have hy : y ∈ c.target := (hBig p hp).1 (ball_subset_closedBall hyBall)
  have hq : A q = y := c.right_inv hy
  have hqA : q ∈ A.source := c.map_target hy
  have hqL : B₁ q = (r,0) := by
    change L (A q) = (r,0)
    rw [hq]
    exact rotatedOrdinaryFrame_radial p e a ha haN r
  have hB₁S : B₁.source = A.source := by
    rw [show B₁.source = A.source ∩ A ⁻¹' L.toOpenPartialHomeomorph.source from A.trans_source L.toOpenPartialHomeomorph]
    change A.source ∩ A ⁻¹' univ = A.source
    simp only [preimage_univ,inter_univ]
  have hBS : B.source = B₁.source ∩ B₁ ⁻¹' (radialPlaneFlatten r).source := B₁.trans_source (radialPlaneFlatten r)
  have hqB : q ∈ B.source := by
    rw [hBS,hB₁S]
    refine ⟨hqA,?_⟩
    change B₁ q ∈ (radialPlaneFlatten r).source
    rw [hqL]
    exact hr
  have hqU : q ∈ U := ⟨y,hyBall,rfl⟩
  have hqH : q ∈ H.source := ⟨hqB,hqU⟩
  have hq0 : H q = (0,0) := by
    change radialPlaneFlatten r (B₁ q) = (0,0)
    rw [hqL]
    change (r^2+(0:ℝ)^2-r^2,0) = (0,0)
    simp
  have hSm := ambientRadialHalfspace_smooth p e a ha r
  have hHT : H.target ⊆ B.target := by
    intro y hy
    have hx : H.symm y ∈ H.source := H.map_target hy
    have hB : B.symm y ∈ B.source := hx.1
    have hh : B (B.symm y) = y := H.right_inv hy
    rw [← hh]
    exact B.map_source hB
  refine ⟨H,hqH,hq0,hSm.1.mono (fun _ hx => hx.1),hSm.2.mono hHT,?_,?_⟩
  · let J := radialPlaneFlatten r
    let D := rotatedOrdinaryLinear e a
    have hCL : MDifferentiableAt IE IE c q := by
      apply mdifferentiableAt_extChartAt
      rw [← extChartAt_source (I := IE)]
      exact hqA
    have hqC : c q = y := hq
    have hyL : L y = (r,0) := by
      change L (c q) = (r,0) at hqL
      rwa [hqC] at hqL
    have hFlat : HasFDerivAt (J ∘ L) ((radialPlaneJacobian (r,0)).comp D) y := by
      have hh' : HasFDerivAt (radialPlaneFlatten r : P → P) (radialPlaneJacobian (r,0)) (L y) := by
        rw [hyL]
        exact radialPlaneFlatten_hasFDerivAt r (r,0)
      exact hh'.comp y (rotatedOrdinaryFrame_hasFDerivAt p e a ha y)
    have hFlatM : MDifferentiableAt IE IP (J ∘ L) (c q) := by
      rw [hqC]
      exact hFlat.differentiableAt.mdifferentiableAt
    have hx := mfderiv_comp q hFlatM hCL
    rw [mfderiv_eq_fderiv,hqC,hFlat.fderiv] at hx
    let DH : E →L[ℝ] P := mfderiv IE IP H q
    let Dc : E →L[ℝ] E := mfderiv IE IE c q
    change DH = ((radialPlaneJacobian (r,0)).comp D).comp Dc at hx
    have hInv : Dc.comp (ordinaryChartInverseD p y) = ContinuousLinearMap.id ℝ E := by
      have hh := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := IE) hy
      rw [modelWithCornersSelf_coe,range_id,mfderivWithin_univ] at hh
      exact hh
    have hAxis (v : E) : DH (ordinaryChartInverseD p y v) =
        radialPlaneJacobian (r,0) (D v) := by
      have hh := congrArg (fun K : E →L[ℝ] E => K v) hInv
      change Dc (ordinaryChartInverseD p y v) = v at hh
      rw [hx,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hh]
    obtain ⟨hRad,hTan⟩ := rotatedOrdinaryLinear_radial_tangent e a haN
    change DH (ordinaryChartInverseD p y (e.symm a)) = (2*r,0) ∧
      DH (ordinaryChartInverseD p y (e.symm (Complex.I*a))) = (0,1)
    rw [hAxis,hAxis,show D (e.symm a) = (1,0) from hRad,
      show D (e.symm (Complex.I*a)) = (0,1) from hTan]
    constructor
    · apply Prod.ext
      · change (2*r)*(1:ℝ)+(2*(0:ℝ))*0 = 2*r
        ring
      · rfl
    · apply Prod.ext
      · change (2*r)*(0:ℝ)+(2*(0:ℝ))*1 = 0
        ring
      · rfl
  intro x hx
  have hxU : x ∈ U := hx.2
  have hxA : x ∈ A.source := by
    have hh : x ∈ B.source := hx.1
    rw [hBS,hB₁S] at hh
    exact hh.1
  have hFirst : (H x).1 = dist (c x) (c p)^2-r^2 := by
    change (L (c x)).1^2+(L (c x)).2^2-r^2 = _
    rw [rotatedOrdinaryFrame_sq p e a ha haN]
  have hSecond : (H x).2 = (star (ordinaryUnitClock (-t)) * e (c x-c p)).im := by
    change (L (c x)).2 = (star a * e (c x-c p)).im
    rw [rotatedOrdinaryFrame_apply]
    rfl
  refine ⟨hFirst,hSecond,?_⟩
  rw [hFirst,sub_nonneg]
  have hBall : x ∈ actualFixedOpenDisk (E := E) p r ↔ dist (c x) (c p) < r := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      have hvt : v ∈ c.target := (hSmall p hp).1 (ball_subset_closedBall hv)
      rwa [c.right_inv hvt] 
    · intro hh
      exact ⟨c x,mem_ball.mpr hh,c.left_inv hxA⟩
  have hHere : x ∈ (actualFiniteFixedExcision (E := E) r : Set M) ↔
      x ∉ actualFixedOpenDisk (E := E) p r := by
    constructor
    · exact fun hn hx => hn (mem_iUnion₂.mpr ⟨p,hp,hx⟩)
    · intro hx hIn
      obtain ⟨s,hs,hxs⟩ := mem_iUnion₂.mp hIn
      by_cases he : s = p
      · subst s
        exact hx hxs
      · have hpC := actualFixedOpenDisk_subset_closedDisk (E := E) p R hxU
        have hsC : x ∈ actualFixedClosedDisk (E := E) s R :=
          Set.image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hrr.le)) hxs
        exact Set.disjoint_left.mp (hSep hp hs (Ne.symm he)) hpC hsC
  rw [hHere,hBall,not_lt]
  exact (sq_le_sq₀ hr.le dist_nonneg).symm

#print axioms actualExcision_localHalfspace
end CannasHarness.Smooth.HW23ActualExcisionHalfspace
