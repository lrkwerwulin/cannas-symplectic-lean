import CannasHarness.Chapter24ActualSO3NativeShiftSectionDescent

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The actual fixed-frame section gives the signed reduced radial coefficient.
Its first coordinate is r=‖q‖, not the squared radius. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 125000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftSectionCoefficient

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3SmoothKks
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame Chapter24ActualSO3NativeShiftGaugeCoordinates
  Chapter24ActualSO3NativeShiftGaugeSection Chapter24ActualSO3NativeShiftGaugeOrbitTopology
  Chapter24ActualSO3NativeShiftGaugeLocalSmooth Chapter24ActualSO3NativeShiftLevelAtlas
  Chapter24ActualSO3NativeShiftSmoothQuotient Chapter24ActualSO3NativeShiftGlobalInclusion
  Chapter24ActualSO3NativeShiftOrbitKernel Chapter24ActualSO3NativeShiftFormInvariance
  Chapter24ActualSO3NativeShiftSectionDescent

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IW" => (𝓘(ℝ,W))
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)
local notation "IQ" => (𝓘(ℝ,ℝ × ℝ))
local notation "IL" => (𝓘(ℝ,ActualShiftLevelModel))

/-- Every genuine extended chart of this quotient has the literal same
coordinate function, not a new real chart transported to the level. -/
theorem actualShiftQuotient_extChart_coordinates
    (hx : x ≠ 0) (q : ActualShiftGaugeOrbitQuotient x) :
    letI := actualShiftQuotientChartedSpace hx
    (extChartAt IQ q : ActualShiftGaugeOrbitQuotient x → ℝ × ℝ) =
      actualShiftQuotientCoordinates hx := by
  letI := actualShiftQuotientChartedSpace hx
  rw [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp]
  exact (actualShiftQuotient_chartAt hx q).2.2

theorem actualShiftQuotient_extChart_target
    (hx : x ≠ 0) (q : ActualShiftGaugeOrbitQuotient x) :
    letI := actualShiftQuotientChartedSpace hx
    (extChartAt IQ q).target = actualShiftGaugePositivePlane := by
  letI := actualShiftQuotientChartedSpace hx
  rw [extChartAt_target,ModelWithCorners.range_eq_univ,inter_univ]
  change (chartAt (ℝ × ℝ) q).target = actualShiftGaugePositivePlane
  exact (actualShiftQuotient_chartAt hx q).2.1

theorem actualShiftQuotientCoordinates_derivative
    (hx : x ≠ 0) (q : ActualShiftGaugeOrbitQuotient x) :
    letI := actualShiftQuotientChartedSpace hx
    mfderiv IQ IQ (actualShiftQuotientCoordinates hx) q =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  letI := actualShiftQuotientChartedSpace hx
  letI := actualShiftQuotient_isManifold hx
  rw [← actualShiftQuotient_extChart_coordinates hx q]
  exact mfderiv_extChartAt_self

private theorem actualNativeCotangentCoords_derivative (q : NativeCotangent) :
    mfderiv IC IW cotCoords q = ContinuousLinearMap.id ℝ W := by
  have h : ((extChartAt IC q) : NativeCotangent → W) = cotCoords :=
    funext (cotangent_extChart_coordinates q)
  rw [← h]
  exact mfderiv_extChartAt_self

private def actualSectionPositionCovectors (hx : x ≠ 0) (t : ℝ × ℝ) : W :=
  cotCoords (actualShiftGaugeSectionFormula hx t).1

private def actualSectionRadialCovectorEval (hx : x ≠ 0) : W →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (actualShiftGaugeFixedU hx)).comp
    (ContinuousLinearMap.snd ℝ Position Cov)

private theorem actualSectionRadialCovectorEval_eq (hx : x ≠ 0) (t : ℝ × ℝ)
    (ht : t ∈ actualShiftGaugePositivePlane) :
    actualSectionRadialCovectorEval hx (actualSectionPositionCovectors hx t) = t.2 := by
  let S := actualShiftGaugeSection hx ⟨t.1,ht⟩ t.2
  have h := actualShiftGaugeSection_radialCovector hx ⟨t.1,ht⟩ t.2
  change S.val.1.snd (actualShiftGaugeU S) = t.2 at h
  rw [show actualShiftGaugeU S = actualShiftGaugeFixedU hx from
    actualShiftGaugeSection_U hx ⟨t.1,ht⟩ t.2] at h
  exact h

/-- On the actual positive radial plane the native derivative of the
physical fixed section has no coadjoint component; its position component
is dr times the true fixed unit radial vector and its covector component
evaluated there is ds. The inverse-radius part need not be dropped. -/
theorem actualShiftGaugeSectionFormula_derivative_radial
    (A : NativeSO3CoadjointSpherePatch x hx) (t : ℝ × ℝ)
    (ht : t ∈ actualShiftGaugePositivePlane) (a : ℝ × ℝ) :
    letI := actualCoadjointRotatedChartedSpace A
    let d := mfderiv IQ IS (actualShiftGaugeSectionFormula hx) t
    (d a).1.1 = a.1 • actualShiftGaugeFixedU hx ∧
      (d a).1.2 (actualShiftGaugeFixedU hx) = a.2 ∧ (d a).2 = 0 := by
  letI := actualCoadjointRotatedChartedSpace A
  let B := actualShiftGaugeSectionFormula hx
  let U := actualShiftGaugeFixedU hx
  let d : (ℝ × ℝ) →L[ℝ] ActualShiftTangent x := mfderiv IQ IS B t
  let H := actualSectionPositionCovectors hx
  let F : ActualShiftSpace x → NativeCotangent := Prod.fst
  let M : ActualShiftSpace x → W := cotCoords ∘ F
  let P := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight U
  let V := actualSectionRadialCovectorEval hx
  let C := ContinuousLinearMap.fst ℝ W (OrthogonalPlane x)
  let N := ContinuousLinearMap.snd ℝ W (OrthogonalPlane x)
  have hB : MDifferentiableAt IQ IS B t :=
    ((actualShiftGaugeSectionFormula_smooth A).contMDiffAt
      (actualShiftGaugePositivePlane_open.mem_nhds ht)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt IS IC F (B t) := mdifferentiableAt_fst
  have hC : MDifferentiableAt IC IW cotCoords ((B t).1) :=
    (cotCoords_smooth ((B t).1)).mdifferentiableAt (by simp)
  have hM : MDifferentiableAt IS IW M (B t) := hC.comp _ hF
  have hh₁ := mfderiv_comp (I := IS) (I' := IC) (I'' := IW) (f := F) (g := cotCoords)
    (B t) hC hF
  have hM' : mfderiv IS IW M (B t) = C := by
    change mfderiv IS IW M (B t) =
      (ContinuousLinearMap.id ℝ W).comp (ContinuousLinearMap.fst ℝ W (OrthogonalPlane x))
    rw [hh₁,actualNativeCotangentCoords_derivative,mfderiv_fst]
    rfl
  have hh₂ := mfderiv_comp (I := IQ) (I' := IS) (I'' := IW) (f := B) (g := M) t hM hB
  have hHd : fderiv ℝ H t = C.comp d := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv IQ IW (M ∘ B) t = _
    rw [hh₂,hM']
  have hH : DifferentiableAt ℝ H t := (hM.comp t hB).differentiableAt
  have hPC : (P : (ℝ × ℝ) → Position) =
      (ContinuousLinearMap.fst ℝ Position Cov : W → Position) ∘ H := rfl
  have hPd : P = (ContinuousLinearMap.fst ℝ Position Cov).comp (C.comp d) := by
    have hh := ((ContinuousLinearMap.fst ℝ Position Cov).hasFDerivAt.comp t hH.hasFDerivAt).fderiv
    rw [← hPC,P.hasFDerivAt.fderiv,hHd] at hh
    exact hh
  have hVeq : (V : W → ℝ) ∘ H =ᶠ[𝓝 t] (Prod.snd : (ℝ × ℝ) → ℝ) := by
    filter_upwards [actualShiftGaugePositivePlane_open.mem_nhds ht] with s hs
    exact actualSectionRadialCovectorEval_eq hx s hs
  have hVd := (V.hasFDerivAt.comp t hH.hasFDerivAt).fderiv
  have hSnd : fderiv ℝ (Prod.snd : (ℝ × ℝ) → ℝ) t =
      ContinuousLinearMap.snd ℝ ℝ ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
  rw [hVeq.fderiv_eq,hSnd,hHd] at hVd
  let J : ActualShiftSpace x → ActualAxialOrbit x := Prod.snd
  have hJ : MDifferentiableAt IS IO J (B t) := mdifferentiableAt_snd
  have heQ : J ∘ B = fun _ : ℝ × ℝ => actualOrbitBase x := rfl
  have hJd := mfderiv_comp (I := IQ) (I' := IS) (I'' := IO) (f := B) (g := J) t hJ hB
  have hJ' : mfderiv IS IO J (B t) = N := mfderiv_snd
  rw [heQ,mfderiv_const,hJ'] at hJd
  change (d a).1.1 = a.1 • U ∧ (d a).1.2 U = a.2 ∧ (d a).2 = 0
  refine ⟨?_,?_,?_⟩
  · exact (congrArg (fun T : (ℝ × ℝ) →L[ℝ] Position => T a) hPd).symm
  · exact (congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T a) hVd).symm
  · exact (congrArg (fun T : (ℝ × ℝ) →L[ℝ] OrthogonalPlane x => T a) hJd).symm

/-- The true fixed-frame ambient section compares the actual sign to the
original canonical convention, not a separately stipulated reduced form. -/
theorem actualShiftGaugeSectionFormula_signedCoefficient
    (A : NativeSO3CoadjointSpherePatch x hx) (t a b : ℝ × ℝ)
    (ht : t ∈ actualShiftGaugePositivePlane) :
    letI := actualCoadjointRotatedChartedSpace A
    let B := actualShiftGaugeSectionFormula hx
    let d := mfderiv IQ IS B t
    actualNativeShiftForm A (B t) ![d a,d b] = a.1*b.2-a.2*b.1 := by
  letI := actualCoadjointRotatedChartedSpace A
  let B := actualShiftGaugeSectionFormula hx
  let d : (ℝ × ℝ) →L[ℝ] ActualShiftTangent x := mfderiv IQ IS B t
  obtain ⟨hA,hA',hA''⟩ := actualShiftGaugeSectionFormula_derivative_radial A t ht a
  obtain ⟨hB,hB',hB''⟩ := actualShiftGaugeSectionFormula_derivative_radial A t ht b
  change (d a).1.1 = a.1 • actualShiftGaugeFixedU hx at hA
  change (d a).1.2 (actualShiftGaugeFixedU hx) = a.2 at hA'
  change (d a).2 = 0 at hA''
  change (d b).1.1 = b.1 • actualShiftGaugeFixedU hx at hB
  change (d b).1.2 (actualShiftGaugeFixedU hx) = b.2 at hB'
  change (d b).2 = 0 at hB''
  change actualNativeShiftForm A (B t) ![d a,d b] = _
  rw [actualNativeShiftForm_eval,nativeCanonicalTwo_eval,hA'',hB'',
    (actualNativeOrbitKks A (B t).2).map_coord_zero (0 : Fin 2) rfl,sub_zero]
  rw [hA,hB,map_smul,map_smul,hA',hB']
  ring

/-- The actual descended tensor in the original (r,s) chart has the
positive coefficient dr∧ds. This is derived from the original section
with constant coadjoint component and the actual negative tautological exterior. -/
theorem actualShiftQuotientSectionTensor_radialCoefficient
    (A : NativeSO3CoadjointSpherePatch x hx) (q : ActualShiftGaugeOrbitQuotient x)
    (a b : ℝ × ℝ) :
    actualShiftQuotientSectionTensor A q ![a,b] = a.1*b.2-a.2*b.1 := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftQuotientChartedSpace hx
  let S := actualShiftQuotientFixedSection hx
  let c := actualShiftQuotientCoordinates hx
  let B := actualShiftGaugeSectionFormula hx
  let i : ActualShiftedZero x → ActualShiftSpace x := Subtype.val
  let D := actualShiftLevelSubtypeDerivative A (S q)
  let d := actualShiftQuotientFixedSectionDerivative A q
  let dB : (ℝ × ℝ) →L[ℝ] ActualShiftTangent x := mfderiv IQ IS B (c q)
  have hPos : c q ∈ actualShiftGaugePositivePlane :=
    (actualShiftQuotientOpenHomeomorph hx q).property
  have hEq : i ∘ S = B ∘ c := by
    funext y
    change (actualShiftQuotientSectionAtFrame hx (actualShiftGaugeFixedFrame hx) y).val = B (c y)
    rw [actualShiftQuotientSection_fixed]
    rfl
  have hi : MDifferentiableAt IL IS i (S q) :=
    (actualShiftLevelSubtype_smooth A).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt IQ IL S q :=
    (actualShiftQuotientFixedSection_smooth A).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt IQ IQ c q := by
    letI := actualShiftQuotient_isManifold hx
    change MDifferentiableAt IQ IQ (actualShiftQuotientCoordinates hx) q
    rw [← actualShiftQuotient_extChart_coordinates hx q]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ q)
  have hB : MDifferentiableAt IQ IS B (c q) :=
    ((actualShiftGaugeSectionFormula_smooth A).contMDiffAt
      (actualShiftGaugePositivePlane_open.mem_nhds hPos)).mdifferentiableAt (by simp)
  have hD₁ := mfderiv_comp (I := IQ) (I' := IL) (I'' := IS) (f := S) (g := i) q hi hs
  have hD₂ := mfderiv_comp (I := IQ) (I' := IQ) (I'' := IS) (f := c) (g := B) q hB hc
  have hDc : mfderiv IQ IQ c q = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    actualShiftQuotientCoordinates_derivative hx q
  rw [hEq,hD₂,hDc] at hD₁
  change dB.comp (ContinuousLinearMap.id ℝ (ℝ × ℝ)) = D.comp d at hD₁
  have hD : D.comp d = dB := hD₁.symm.trans (ContinuousLinearMap.comp_id dB)
  have hDa : D (d a) = dB a := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ActualShiftTangent x => T a) hD
  have hDb : D (d b) = dB b := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ActualShiftTangent x => T b) hD
  have hPt : (S q).val = B (c q) := congrFun hEq q
  rw [actualShiftQuotientSectionTensor,actualAlternatingTwo_pullback_eval,actualShiftLevelNativeForm_eval]
  change actualNativeShiftForm A (S q).val ![D (d a),D (d b)] = _
  rw [hDa,hDb,hPt]
  exact actualShiftGaugeSectionFormula_signedCoefficient A (c q) a b hPos

#print axioms actualShiftQuotient_extChart_coordinates
#print axioms actualShiftQuotient_extChart_target
#print axioms actualShiftQuotientCoordinates_derivative
#print axioms actualShiftGaugeSectionFormula_derivative_radial
#print axioms actualShiftGaugeSectionFormula_signedCoefficient
#print axioms actualShiftQuotientSectionTensor_radialCoefficient

end CannasHarness.Chapter24ActualSO3NativeShiftSectionCoefficient
