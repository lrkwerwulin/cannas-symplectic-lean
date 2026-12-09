import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneLiftCurvature
import CannasHarness.CodexAIGCChapter29NativeHirzebruchUniversalReducedPullback

/-! Install the homogeneous curvature equality on every one of the
actual four H₁ quotient pivots. The two homogeneous projections of
the exact incidence map are the classes of these very same lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Set Topology
open scoped Manifold ContDiff BigOperators InnerProductSpace
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology
local notation "V" => HirzPivotParams
local notation "Iₚ" => 𝓘(ℝ,V)
local notation "Iₛ" => 𝓡 3

def hirzOneUnitPivotU (j : Fin 2) (x : V) : HopfCoords 1 :=
  complexCoordinates 1 (hopfAffineSection 1 j x.2).val

def hirzOneUnitPivotV (i : Fin 2) (x : V) : HopfCoords 1 :=
  complexCoordinates 1 (hopfAffineSection 1 i x.1).val

def hirzOneUnitPivotX (i j : Fin 2) (x : V) : HopfCoords 2 :=
  hirzBlowupTriple (hirzOneUnitPivotV i x) (hirzOneUnitPivotU j x)

theorem hirzOneUnitPivotU_unit (j : Fin 2) (x : V) :
    Complex.normSq (hirzOneUnitPivotU j x 0) +
      Complex.normSq (hirzOneUnitPivotU j x 1) = 1 :=
  hopfUnitNormSq (hopfAffineSection 1 j x.2)

theorem hirzOneUnitPivotV_unit (i : Fin 2) (x : V) :
    Complex.normSq (hirzOneUnitPivotV i x 0) +
      Complex.normSq (hirzOneUnitPivotV i x 1) = 1 :=
  hopfUnitNormSq (hopfAffineSection 1 i x.1)

theorem hirzOneUnitPivotX_unit (i j : Fin 2) (x : V) :
    (∑ l : Fin 3, Complex.normSq (hirzOneUnitPivotX i j x l)) = 1 :=
  hirzOneTriple_unit (hopfAffineSection 1 j x.2,hopfAffineSection 1 i x.1)

theorem hirzOneUnitPivotU_contDiff (j : Fin 2) : ContDiff ℝ ∞ (hirzOneUnitPivotU j) :=
  (hirzSphereCoordinates_contMDiff (fun x : V ↦ hopfAffineSection 1 j x.2)
    ((hopfAffineSection_contMDiff 1 j).comp contDiff_snd.contMDiff)).contDiff

theorem hirzOneUnitPivotV_contDiff (i : Fin 2) : ContDiff ℝ ∞ (hirzOneUnitPivotV i) :=
  (hirzSphereCoordinates_contMDiff (fun x : V ↦ hopfAffineSection 1 i x.1)
    ((hopfAffineSection_contMDiff 1 i).comp contDiff_fst.contMDiff)).contDiff

theorem hirzOneUnitPivotX_contDiff (i j : Fin 2) : ContDiff ℝ ∞ (hirzOneUnitPivotX i j) :=
  hirzOneTripleFamily_contDiff _ _ (hirzOneUnitPivotU_contDiff j) (hirzOneUnitPivotV_contDiff i)

def hirzOnePivotRadius (j : Fin 2) (x : V) : ℝ :=
  hirzRadius 1 ⟨hirzOneUnitPivotU j x,hirzOneUnitPivotU_unit j x⟩

theorem hirzOnePivotRadius_contDiff (j : Fin 2) : ContDiff ℝ ∞ (hirzOnePivotRadius j) := by
  let g : V → ℝ := hirzAmbientWidth 1 ∘ fun x : V ↦ (hirzOneUnitPivotU j x,0)
  have hg : ContDiff ℝ ∞ g :=
    (hirzAmbientWidth_contDiff 1).comp ((hirzOneUnitPivotU_contDiff j).prodMk contDiff_const)
  apply contDiff_iff_contDiffAt.2
  intro x
  have hx : g x ≠ 0 :=
    (hirzWidth_pos 1 ⟨hirzOneUnitPivotU j x,hirzOneUnitPivotU_unit j x⟩).ne'
  exact (Real.contDiffAt_sqrt hx).comp x hg.contDiffAt

theorem hirzOnePivotRadius_squared (j : Fin 2) (x : V) :
    (hirzOnePivotRadius j x)^2 = 2-Complex.normSq (hirzOneUnitPivotU j x 0) := by
  rw [hirzOnePivotRadius,hirzRadius_sq]
  norm_num [hirzWidth]

theorem hirzOneUnitPivotX_ne_zero (i j : Fin 2) (x : V) : hirzOneUnitPivotX i j x ≠ 0 :=
  hirzOneTriple_ne_zero (hopfAffineSection 1 j x.2,hopfAffineSection 1 i x.1)

theorem hirzOneUnitPivotV_ne_zero (i : Fin 2) (x : V) : hirzOneUnitPivotV i x ≠ 0 := by
  obtain ⟨l,hl⟩ := exists_hopfPivot 1 (hopfAffineSection 1 i x.1)
  exact fun h ↦ hl (congrFun h l)

theorem hirzOneIncidence_pivot_lifts (i j : Fin 2) (x : V) :
    (hirzOneIncidenceHomeomorph (hirzPivotClass 1 i j x)).val =
      (Projectivization.mk ℂ (hirzOneUnitPivotX i j x) (hirzOneUnitPivotX_ne_zero i j x),
      Projectivization.mk ℂ (hirzOneUnitPivotV i x) (hirzOneUnitPivotV_ne_zero i x)) := by
  change (hirzOneIncidenceHomeomorph (Quotient.mk (hirzOrbitRel 1) (hirzPivotLevel 1 i j x))).val = _
  rw [hirzOneIncidenceHomeomorph_class]
  change (hirzOneSphereToIncidence ((hirzLevelSpheresHomeomorph 1)
    ((hirzLevelSpheresHomeomorph 1).symm (hopfAffineSection 1 j x.2,hopfAffineSection 1 i x.1)))).val = _
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- Actual reduced form tested in every native affine pivot. Its
pairing equals the sum of the two homogeneous curvature pullbacks
along the genuine normalized lifts of the incidence projections. -/
theorem hirzOneIntrinsic_pivot_curvature (i j : Fin 2) :
    Form.pullback (E := V) (hirzPivotClass 1 i j) (hirzIntrinsicReducedForm 1) =
      Form.pullback (E := V) (hirzOneUnitPivotX i j) (hirzComplexCurvature 2) +
      Form.pullback (E := V) (hirzOneUnitPivotV i) (hirzComplexCurvature 1) := by
  let u := hirzOneUnitPivotU j
  let v := hirzOneUnitPivotV i
  let r := hirzOnePivotRadius j
  let w : V → HopfCoords 1 := fun x ↦ hirzRadial (r x) (v x)
  have hu := hirzOneUnitPivotU_contDiff j
  have hv := hirzOneUnitPivotV_contDiff i
  have hr := hirzOnePivotRadius_contDiff j
  have hw : ContDiff ℝ ∞ w := hirzOneRadialFamily_contDiff r v hr hv
  have hL := hirzIntrinsic_pullback_levelFamily 1 (hirzPivotLevel 1 i j)
    (hirzPivotLevel_contMDiff 1 i j)
  change Form.pullback (E := V) (hirzPivotClass 1 i j) (hirzIntrinsicReducedForm 1) =
    Form.pullback (E := V) (fun x ↦ (u x,w x)) hirzAmbientSymplectic.form at hL
  rw [hL,hirzAmbient_pullback_pair u w (hu.differentiable (by simp)) (hw.differentiable (by simp))]
  exact (hirzOneCurvature_lifts u v r hu hv hr (hirzOneUnitPivotU_unit j)
    (hirzOneUnitPivotV_unit i) (hirzOnePivotRadius_squared j)).symm

end CannasHarness.Delzant.Ch29Hirzebruch
