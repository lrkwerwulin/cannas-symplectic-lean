import CannasHarness.Chapter25ActualHopfNativeCapConnection

/-! Native product coordinates of the same round Hopf bundle. In the
original stereographic base and original radian windows, the actual
connection pulls back to the accepted cap covector plus dt. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4800000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter24WeightedSupportCircle (Radian RadianGroup circlePhase_cast)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
open CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal
open CannasHarness.Chapter25ActualHopfNativeCapConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  hopfUnitPhaseChartedSpace actualHopfRadianGroupChartedSpace actualHopfRadianGroup_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR
local notation "ITR" => ModelWithCorners.prod IT IR

theorem actualCapStereo_target (i : Fin 2) : (actualCapStereo i).target = univ := by
  by_cases h : i = 0
  · rw [actualCapStereo,if_pos h,bookNorthSphereChart_target]
  · rw [actualCapStereo,if_neg h,bookSouthSphereChart_target]

def actualCapStereoInverse (i : Fin 2) (w : ℂ) : hopfCapOpen i :=
  ⟨(actualCapStereo i).symm w,by
    change (actualCapStereo i).symm w ∈ cap i
    rw [← actualCapStereo_source]
    exact (actualCapStereo i).map_target (by rw [actualCapStereo_target]; trivial)⟩

theorem actualCapStereo_inverse_right (i : Fin 2) (w : ℂ) :
    actualCapStereo i (actualCapStereoInverse i w).val = w :=
  (actualCapStereo i).right_inv (by rw [actualCapStereo_target]; trivial)

theorem actualCapStereo_inverse_left (i : Fin 2) (b : hopfCapOpen i) :
    actualCapStereoInverse i (actualCapStereo i b.val) = b :=
  Subtype.ext ((actualCapStereo i).left_inv (by rw [actualCapStereo_source]; exact b.property))

theorem actualCapStereoInverse_contMDiff (i : Fin 2) :
    ContMDiff (M' := ↥(hopfCapOpen i)) IB IB ∞ (actualCapStereoInverse i) := by
  rw [← ContMDiff.subtypeVal_comp_iff (U := hopfCapOpen i)]
  intro w
  exact contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (actualCapStereo_atlas i))
    (by rw [actualCapStereo_target]; trivial)

def actualHopfCapParam (i : Fin 2) (p : ℂ × ℝ) : HopfS3 :=
  actualHopfRadianOrbit (actualCapSection i (actualCapStereoInverse i p.1)) p.2

set_option backward.isDefEq.respectTransparency false in
theorem actualHopfCapParam_contMDiff (i : Fin 2) :
    ContMDiff IBR IT ∞ (actualHopfCapParam i) := by
  let f : ℂ → HopfS3 := fun w => actualCapSection i (actualCapStereoInverse i w)
  have hf : ContMDiff IB IT ∞ f :=
    (actualCapSection_contMDiff i).comp (actualCapStereoInverse_contMDiff i)
  have hp : ContMDiff IBR ITR ∞ (fun p : ℂ × ℝ => (f p.1,p.2)) :=
    (hf.comp contMDiff_fst).prodMk contMDiff_snd
  change ContMDiff IBR IT ∞ (actualHopfJointRadianOrbit ∘ fun p : ℂ × ℝ => (f p.1,p.2))
  exact actualHopfJointRadianOrbit_contMDiff.comp hp

theorem actualHopfCapParam_projects (i : Fin 2) (p : ℂ × ℝ) :
    actualHopfRound (actualHopfCapParam i p) = (actualCapStereoInverse i p.1).val := by
  rw [actualHopfCapParam,actualHopfRadianOrbit_projects,actualCapSection_projection]

private theorem orbit_translate (z : HopfS3) (t : ℝ) :
    actualHopfRadianOrbit z ∘ (fun h : ℝ => t+h) =
      rotate (Multiplicative.ofAdd (t : Radian)) ∘ actualHopfRadianOrbit z := by
  funext h
  apply Subtype.ext
  funext k
  change (actualHopfRadianOrbit z (t+h)).val k =
    (rotate (Multiplicative.ofAdd (t : Radian)) (actualHopfRadianOrbit z h)).val k
  rw [actualHopfRadianOrbit_coordinate,rotate_coordinate]
  change Complex.exp (((t+h : ℝ) : ℂ) * Complex.I) * z.val k =
    CannasHarness.Chapter24WeightedSupportCircle.circlePhase (t : Radian) *
      (actualHopfRadianOrbit z h).val k
  rw [circlePhase_cast,actualHopfRadianOrbit_coordinate,Complex.ofReal_add,add_mul,
    Complex.exp_add,mul_assoc]

private theorem orbit_time_one (z : HopfS3) (t : ℝ) :
    actualHopfConnection (actualHopfRadianOrbit z t)
      (mfderiv IR IT (actualHopfRadianOrbit z) t (1 : ℝ)) = 1 := by
  let g : RadianGroup := Multiplicative.ofAdd (t : Radian)
  have hin :
      HasFDerivAt (fun h : ℝ => t+h) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).const_add t
  have ht : MDifferentiableAt IR IR (fun h : ℝ => t+h) 0 :=
    hin.hasMFDerivAt.mdifferentiableAt
  have hO := (actualHopfRadianOrbit_contMDiff z).mdifferentiableAt (x := t) (by simp)
  have hR := (actualHopfConnection_rotate_contMDiff g).mdifferentiableAt (x := z) (by simp)
  have hZ := (actualHopfRadianOrbit_contMDiff z).mdifferentiableAt (x := (0 : ℝ)) (by simp)
  have h₁ := mfderiv_comp_apply_of_eq (0 : ℝ) hO ht (add_zero t) (1 : ℝ)
  have h₂ := mfderiv_comp_apply_of_eq (0 : ℝ) hR hZ (actualHopfRadianOrbit_zero z) (1 : ℝ)
  rw [orbit_translate z t,mfderiv_eq_fderiv,hin.fderiv] at h₁
  have he : mfderiv IR IT (actualHopfRadianOrbit z) t (1 : ℝ) =
      mfderiv IT IT (rotate g) z (actualHopfVerticalGenerator z) := by
    change mfderiv IR IT (actualHopfRadianOrbit z) t ((ContinuousLinearMap.id ℝ ℝ) 1) = _
    exact h₁.symm.trans h₂
  rw [he]
  change actualHopfConnection (rotate g z) _ = 1
  rw [actualHopfConnection_fixed_phase_invariant,actualHopfConnection_generator_one]

theorem actualHopfConnection_on_real_orbit (z : HopfS3) (t a : ℝ) :
    actualHopfConnection (actualHopfRadianOrbit z t)
      (mfderiv IR IT (actualHopfRadianOrbit z) t a) = a := by
  let L : ℝ →L[ℝ] X3 := mfderiv IR IT (actualHopfRadianOrbit z) t
  let A : X3 →L[ℝ] ℝ := actualHopfConnection (actualHopfRadianOrbit z t)
  change A (L a) = a
  have hone : A (L 1) = 1 := orbit_time_one z t
  calc
    _ = A (L (a • (1 : ℝ))) := congrArg (fun x : ℝ => A (L x)) (mul_one a).symm
    _ = a := by rw [map_smul,map_smul,hone,smul_eq_mul,mul_one]

private def capBaseRead (i : Fin 2) (b : hopfCapOpen i) : ℂ := actualCapStereo i b.val

private theorem capStereoInverse_mfderiv_read (i : Fin 2) (w v : ℂ) :
    mfderiv IB IB (capBaseRead i) (actualCapStereoInverse i w)
      (mfderiv IB IB (actualCapStereoInverse i) w v) = v := by
  have hR : MDifferentiableAt IB IB (capBaseRead i) (actualCapStereoInverse i w) :=
    (actualCapStereo_contMDiff i).mdifferentiableAt (by simp)
  have hS := (actualCapStereoInverse_contMDiff i).mdifferentiableAt (x := w) (by simp)
  have h := mfderiv_comp_apply w hR hS v
  have he : capBaseRead i ∘ actualCapStereoInverse i = (id : ℂ → ℂ) :=
    funext (actualCapStereo_inverse_right i)
  rw [he,mfderiv_id] at h
  exact h.symm

private theorem stereoSectionDerivative (i : Fin 2) (w u : ℂ) :
    actualHopfConnection (actualCapSection i (actualCapStereoInverse i w))
      (mfderiv IB IT (fun y : ℂ => actualCapSection i (actualCapStereoInverse i y)) w u) =
    -(conj w*u).im / bookRoundSphereDenominator w := by
  have hC := (actualCapSection_contMDiff i).mdifferentiableAt
    (x := actualCapStereoInverse i w) (by simp)
  have hS := (actualCapStereoInverse_contMDiff i).mdifferentiableAt (x := w) (by simp)
  have h := mfderiv_comp_apply w hC hS u
  change mfderiv IB IT (fun y : ℂ => actualCapSection i (actualCapStereoInverse i y)) w u = _ at h
  rw [h]
  change actualHopfCapPotential i (actualCapStereoInverse i w)
      (mfderiv IB IB (actualCapStereoInverse i) w u) = _
  rw [actualHopfCapPotential_stereo]
  change -(conj (actualCapStereo i (actualCapStereoInverse i w).val) *
    (show ℂ from mfderiv IB IB (capBaseRead i) (actualCapStereoInverse i w)
      (mfderiv IB IB (actualCapStereoInverse i) w u))).im /
      bookRoundSphereDenominator (actualCapStereo i (actualCapStereoInverse i w).val) = _
  rw [actualCapStereo_inverse_right,capStereoInverse_mfderiv_read]

/-- In the actual round Hopf stereo and radian coordinates there is the
same normalized α, with an exact +dt term (not a period-one clock). -/
theorem actualHopfConnection_capParam (i : Fin 2) (w u : ℂ) (t a : ℝ) :
    actualHopfConnection (actualHopfCapParam i (w,t))
      (mfderiv IBR IT (actualHopfCapParam i) (w,t) (u,a)) =
    -(conj w*u).im / bookRoundSphereDenominator w + a := by
  have hP := (actualHopfCapParam_contMDiff i).mdifferentiableAt (x := (w,t)) (by simp)
  rw [mfderiv_prod_eq_add_apply hP,map_add]
  let s : ℂ → HopfS3 := fun y => actualCapSection i (actualCapStereoInverse i y)
  let g : RadianGroup := Multiplicative.ofAdd (t : Radian)
  change actualHopfConnection (rotate g (s w))
      (mfderiv IB IT (rotate g ∘ s) w u) +
    actualHopfConnection (actualHopfRadianOrbit (s w) t)
      (mfderiv IR IT (actualHopfRadianOrbit (s w)) t a) = _
  have hS : MDifferentiableAt IB IT s w :=
    ((actualCapSection_contMDiff i).comp (actualCapStereoInverse_contMDiff i)).mdifferentiableAt (by simp)
  have hR := (actualHopfConnection_rotate_contMDiff g).mdifferentiableAt (x := s w) (by simp)
  rw [mfderiv_comp_apply w hR hS u,actualHopfConnection_fixed_phase_invariant,
    actualHopfConnection_on_real_orbit]
  exact congrArg (fun r : ℝ => r + a) (stereoSectionDerivative i w u)

/-- Both original stereographic maps are genuine smooth bijections
from their actual open cap, with the old chart inverse, onto ℂ. -/
def actualCapStereoDiffeomorph (i : Fin 2) :
    Diffeomorph IB IB (↥(hopfCapOpen i)) ℂ ∞ where
  toEquiv := {
    toFun := capBaseRead i
    invFun := actualCapStereoInverse i
    left_inv := actualCapStereo_inverse_left i
    right_inv := actualCapStereo_inverse_right i }
  contMDiff_toFun := actualCapStereo_contMDiff i
  contMDiff_invFun := actualCapStereoInverse_contMDiff i

/-- The already accepted cap Diffeomorph, with its actual base stereo
and its actual RadianGroup fibre, not an alternate total carrier. -/
def actualHopfCapRadianDiffeomorph (i : Fin 2) :
    Diffeomorph IT IBR (↥(hopfCapTotalOpen i)) (ℂ × RadianGroup) ∞ :=
  (actualCapDiffeomorph i).trans
    ((actualCapStereoDiffeomorph i).prodCongr actualHopfRadianPhaseDiffeomorph.symm)

private def radianWindow (a : ℝ) : OpenPartialHomeomorph ℝ RadianGroup :=
  actualCircleWindow (2 * Real.pi) Real.two_pi_pos a

private theorem radianWindow_apply (a t : ℝ) :
    radianWindow a t = Multiplicative.ofAdd (t : Radian) := rfl

private theorem radianWindow_chart_mem (a : ℝ) :
    (radianWindow a).symm ∈ atlas ℝ RadianGroup :=
  actualAddCircleWindow_mem_atlas (2 * Real.pi) Real.two_pi_pos a

def actualHopfCapClockChart (i : Fin 2) (a : ℝ) :
    OpenPartialHomeomorph (↥(hopfCapTotalOpen i)) (ℂ × ℝ) :=
  ((actualHopfCapRadianDiffeomorph i).toHomeomorph.toOpenPartialHomeomorph).trans
    ((OpenPartialHomeomorph.refl ℂ).prod (radianWindow a).symm)

def actualHopfCapParamInTotal (i : Fin 2) (p : ℂ × ℝ) : hopfCapTotalOpen i :=
  ⟨actualHopfCapParam i p,by
    change actualHopfRound (actualHopfCapParam i p) ∈ cap i
    rw [actualHopfCapParam_projects]
    exact (actualCapStereoInverse i p.1).property⟩

theorem actualHopfCapClockChart_inverse (i : Fin 2) (a : ℝ) (p : ℂ × ℝ) :
    (actualHopfCapClockChart i a).symm p = actualHopfCapParamInTotal i p := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change ((actualCapDiffeomorph i).symm
    (actualCapStereoInverse i p.1,actualHopfRadianPhaseDiffeomorph (radianWindow a p.2))).val.val k =
      (actualHopfRadianOrbit (actualCapSection i (actualCapStereoInverse i p.1)) p.2).val k
  rw [radianWindow_apply,actualCapDiffeomorph_inverse_coordinate,actualHopfRadianOrbit_coordinate]
  change (actualHopfRadianUnitPhase (Multiplicative.ofAdd (p.2 : Radian))).val * _ = _
  rw [actualHopfRadianUnitPhase_on_real]

theorem actualHopfCapClockChart_inverse_contMDiff (i : Fin 2) (a : ℝ) :
    ContMDiff (M' := ↥(hopfCapTotalOpen i)) IBR IT ∞ (actualHopfCapClockChart i a).symm := by
  rw [← ContMDiff.subtypeVal_comp_iff (U := hopfCapTotalOpen i)]
  have h : (Subtype.val : hopfCapTotalOpen i → HopfS3) ∘ (actualHopfCapClockChart i a).symm =
      actualHopfCapParam i := by
    funext p
    rw [Function.comp_apply,actualHopfCapClockChart_inverse]
    rfl
  rw [h]
  exact actualHopfCapParam_contMDiff i

theorem actualHopfCapClockChart_contMDiffAt (i : Fin 2) (a : ℝ)
    (z : hopfCapTotalOpen i) (hz : z ∈ (actualHopfCapClockChart i a).source) :
    ContMDiffAt IT IBR ∞ (actualHopfCapClockChart i a) z := by
  let e := actualHopfCapRadianDiffeomorph i
  have hR : (e z).2 ∈ (radianWindow a).symm.source := hz.2.2
  have hS : ContMDiffAt IR IR ∞ (radianWindow a).symm (e z).2 :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (radianWindow_chart_mem a)) hR
  have hP : ContMDiffAt IBR IBR ∞ (fun p : ℂ × RadianGroup =>
      (p.1,(radianWindow a).symm p.2)) (e z) :=
    contMDiffAt_fst.prodMk (hS.comp (e z) contMDiffAt_snd)
  exact hP.comp z e.contMDiff.contMDiffAt

theorem actualHopfCapClockChart_cover (i : Fin 2) (z : hopfCapTotalOpen i) :
    ∃ a : ℝ, z ∈ (actualHopfCapClockChart i a).source := by
  let q := (actualHopfCapRadianDiffeomorph i z).2
  let a := Quotient.out (Multiplicative.toAdd q) - (2 * Real.pi) / 2
  have hq : q ∈ (radianWindow a).symm.source := mem_chart_source ℝ q
  exact ⟨a,Set.mem_univ _,Set.mem_univ _,hq⟩

#print axioms actualCapStereoInverse_contMDiff
#print axioms actualHopfCapParam_contMDiff
#print axioms actualHopfCapParam_projects
#print axioms actualHopfConnection_on_real_orbit
#print axioms actualHopfConnection_capParam
#print axioms actualHopfCapClockChart_inverse
#print axioms actualHopfCapClockChart_contMDiffAt
#print axioms actualHopfCapClockChart_inverse_contMDiff
#print axioms actualHopfCapClockChart_cover
end CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
