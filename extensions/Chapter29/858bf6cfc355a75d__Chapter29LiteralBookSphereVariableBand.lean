import CannasHarness.Chapter29LiteralBookSphereScalarInverse
import CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open Set Function Topology Complex
namespace CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookSphereScalarInverse

def bookOpenHeights : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-1 : ℝ) 1,isOpen_Ioo⟩

/-- The true open band of the same sphere, in its inherited topology. -/
def bookSphereOpenBand : TopologicalSpace.Opens BookRoundSphere :=
  ⟨bookSphereHeight ⁻¹' Ioo (-1 : ℝ) 1,isOpen_Ioo.preimage bookSphereHeight_continuous⟩

abbrev BookOpenHeight : Type := bookOpenHeights
abbrev BookOpenSphereBand : Type := bookSphereOpenBand
abbrev BookPhaseHeight : Type := BookUnitPhase × BookOpenHeight

def bookOpenBandLatitude (x : BookPhaseHeight) : BookOpenSphereBand :=
  ⟨(bookPhysicalLatitudeHomeomorph x.2.property x.1).val,by
    change bookSphereHeight ((bookPhysicalLatitudeHomeomorph x.2.property x.1).val) ∈ Ioo (-1 : ℝ) 1
    rw [(bookPhysicalLatitudeHomeomorph x.2.property x.1).property]
    exact x.2.property⟩

def bookOpenBandHeight (p : BookOpenSphereBand) : BookOpenHeight :=
  ⟨bookSphereHeight p.val,p.property⟩

def bookOpenBandPhase (p : BookOpenSphereBand) : BookUnitPhase :=
  (bookPhysicalLatitudeHomeomorph p.property).symm ⟨p.val,rfl⟩

theorem bookOpenBandLatitude_height (x : BookPhaseHeight) :
    bookSphereHeight (bookOpenBandLatitude x).val = x.2.val :=
  (bookPhysicalLatitudeHomeomorph x.2.property x.1).property

theorem bookOpenBandLatitude_identifies_lift (x : BookPhaseHeight) :
    (bookOpenBandLatitude x).val =
      bookCylinderLatitude (x.1,interiorToBookHeight x.2.val x.2.property) := rfl

theorem bookOpenBandLatitude_north (x : BookPhaseHeight) :
    bookNorthSphereChart (bookOpenBandLatitude x).val =
      (literalBandNorthRadius x.2.val : ℂ)*x.1.val :=
  bookPhysicalLatitude_north x.2.property x.1

theorem bookOpenBandLatitude_north_inverse (x : BookPhaseHeight) :
    (bookOpenBandLatitude x).val =
      bookNorthSphereChart.symm ((literalBandNorthRadius x.2.val : ℂ)*x.1.val) :=
  bookPhysicalLatitude_north_parametrization x.2.property x.1

theorem bookOpenBand_north_source (p : BookOpenSphereBand) :
    p.val ∈ bookNorthSphereChart.source :=
  bookPhysicalLatitude_north_source p.property ⟨p.val,rfl⟩

theorem bookOpenBandPhase_horizontal (p : BookOpenSphereBand) :
    (bookOpenBandPhase p).val =
      bookSphereHorizontal p.val / (literalBandRadius (bookSphereHeight p.val) : ℂ) := rfl

theorem bookOpenBandPhase_north (p : BookOpenSphereBand) :
    (bookOpenBandPhase p).val =
      bookNorthSphereChart p.val / (literalBandNorthRadius (bookSphereHeight p.val) : ℂ) :=
  bookPhysicalLatitude_north_inverse p.property ⟨p.val,rfl⟩

theorem bookOpenBandLatitude_continuous : Continuous bookOpenBandLatitude := by
  have hH : Continuous (fun h : BookOpenHeight => interiorToBookHeight h.val h.property) :=
    continuous_subtype_val.subtype_mk _
  have hC : Continuous (fun x : BookPhaseHeight =>
      (x.1,interiorToBookHeight x.2.val x.2.property)) :=
    continuous_fst.prodMk (hH.comp continuous_snd)
  exact (bookCylinderLatitude_continuous.comp hC).subtype_mk _

theorem bookOpenBandHeight_continuous : Continuous bookOpenBandHeight :=
  (bookSphereHeight_continuous.comp continuous_subtype_val).subtype_mk _

theorem bookOpenBandPhase_continuous : Continuous bookOpenBandPhase := by
  have hh : Continuous (fun p : BookOpenSphereBand => bookSphereHeight p.val) :=
    bookSphereHeight_continuous.comp continuous_subtype_val
  have hr : Continuous (fun p : BookOpenSphereBand => literalBandRadius (bookSphereHeight p.val)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hh.pow 2))
  have hc : Continuous (fun p : BookOpenSphereBand =>
      bookSphereHorizontal p.val / (literalBandRadius (bookSphereHeight p.val) : ℂ)) :=
    (bookSphereHorizontal_continuous.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp hr)
      (fun p => Complex.ofReal_ne_zero.mpr (literalBandRadius_pos _ p.property).ne')
  exact hc.subtype_mk _

/-- One actual product over ALL original interior heights at once.
No continuous choice of an ordinary real angle is made. -/
def bookOpenSphereBandHomeomorph : BookPhaseHeight ≃ₜ BookOpenSphereBand where
  toFun := bookOpenBandLatitude
  invFun := fun p => (bookOpenBandPhase p,bookOpenBandHeight p)
  left_inv := by
    intro x
    apply Prod.ext
    · change (bookPhysicalLatitudeHomeomorph x.2.property).symm
        (bookPhysicalLatitudeHomeomorph x.2.property x.1) = x.1
      exact (bookPhysicalLatitudeHomeomorph x.2.property).symm_apply_apply x.1
    · apply Subtype.ext
      exact bookOpenBandLatitude_height x
  right_inv := by
    intro p
    apply Subtype.ext
    let H := bookPhysicalLatitudeHomeomorph p.property
    change (H (H.symm ⟨p.val,rfl⟩)).val = p.val
    exact congrArg Subtype.val (H.apply_symm_apply ⟨p.val,rfl⟩)
  continuous_toFun := bookOpenBandLatitude_continuous
  continuous_invFun := bookOpenBandPhase_continuous.prodMk bookOpenBandHeight_continuous

#print axioms bookOpenBandLatitude_height
#print axioms bookOpenBandLatitude_identifies_lift
#print axioms bookOpenBandLatitude_north
#print axioms bookOpenBandLatitude_north_inverse
#print axioms bookOpenBandPhase_horizontal
#print axioms bookOpenBandPhase_north
#print axioms bookOpenBandLatitude_continuous
#print axioms bookOpenBandPhase_continuous
#print axioms bookOpenSphereBandHomeomorph
end CannasHarness.Chapter29LiteralBookSphereVariableBand

